import TC0SubExp.Uniform.Arith.ProdLawsRecon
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
import TC0SubExp.Uniform.Arith.ModLawsCert
import TC0SubExp.Uniform.Arith.ModLawsOrderCert

/-!
# Certificates of the generators of `Arith/ProdLawsRecon.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/ProdLawsRecon.lean`, in its order, with the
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

section Congr
variable {U V : Type} [DecidableEq V]

/-- The variables of a subformula occurrence are variables of the formula. -/
theorem vars_of_mem_subformulas {B : Formula U} :
    ∀ {C : Formula U}, B ∈ C.subformulas → ∀ v ∈ B.vars, v ∈ C.vars := by
  intro C
  induction C with
  | var w =>
    intro hB v hv
    simp only [subformulas_var, List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB; exact hv
  | neg A ih =>
    intro hB v hv
    simp only [subformulas_neg, List.mem_cons] at hB
    rcases hB with rfl | hB
    · exact hv
    · simpa using ih hB v hv
  | thr j As ih =>
    intro hB v hv
    simp only [subformulas_thr, List.mem_cons, List.mem_flatMap] at hB
    rcases hB with rfl | ⟨A, hA, hB⟩
    · exact hv
    · exact vars_subset_of_mem j hA (ih A hA hB v hv)

/-- The congruence family reads its functions only on the members of the list. -/
theorem congFam_pack_congr {ι : Type} {f g f' g' : ι → Formula V} {σ σ' : ι → Derivation V}
    (Γ X Y : List (Formula V)) (J : ℕ) (π : Derivation V) :
    ∀ l : List ι, (∀ x ∈ l, f x = f' x ∧ g x = g' x ∧ σ x = σ' x) →
      (congFam.pack f g σ Γ X Y J π l).1 = (congFam.pack f' g' σ' Γ X Y J π l).1
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨h1, h2, h3⟩ := h x List.mem_cons_self
    have ih := congFam_pack_congr Γ X Y J π l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hf : l.map f = l.map f' :=
      List.map_congr_left fun y hy => (h y (List.mem_cons_of_mem _ hy)).1
    have hg : l.map g = l.map g' :=
      List.map_congr_left fun y hy => (h y (List.mem_cons_of_mem _ hy)).2.1
    simp only [congFam.pack]
    rw [ih, h1, h2, h3, hf, hg]

/-- The threshold congruence generator reads its functions only on the members of the list. -/
theorem thrCongrMap_gen_congr {ι : Type} {f g f' g' : ι → Formula V}
    {σ σ' : ι → Derivation V}
    (l : List ι) (Γ : List (Formula V)) (j : ℕ)
    (h : ∀ x ∈ l, f x = f' x ∧ g x = g' x ∧ σ x = σ' x) :
    thrCongrMap.gen l f g σ Γ j = thrCongrMap.gen l f' g' σ' Γ j := by
  have hf : l.map f = l.map f' := List.map_congr_left fun y hy => (h y hy).1
  have hg : l.map g = l.map g' := List.map_congr_left fun y hy => (h y hy).2.1
  unfold thrCongrMap.gen
  rw [congFam_pack_congr Γ [] [] (j + 1) _ l h, hf, hg]

/-- The node of the flat congruence generator reads the substitutions only at its variables. -/
theorem substCongrNode_congr {θ θ' η η' : U → Formula V} {Γ : List (Formula V)}
    {ς₁ ς₂ κ₁ κ₂ : U → Derivation V} (B : Formula U)
    (h : ∀ v ∈ B.vars, θ v = η v ∧ θ' v = η' v ∧ ς₁ v = κ₁ v ∧ ς₂ v = κ₂ v) :
    substCongrNode θ θ' Γ ς₁ ς₂ B = substCongrNode η η' Γ κ₁ κ₂ B := by
  have hs : ∀ A : Formula U, (∀ v ∈ A.vars, v ∈ B.vars) →
      A.subst θ = A.subst η ∧ A.subst θ' = A.subst η' := fun A hA =>
    ⟨subst_eq_subst_of_vars A fun v hv => (h v (hA v hv)).1,
      subst_eq_subst_of_vars A fun v hv => (h v (hA v hv)).2.1⟩
  cases B with
  | var v =>
    obtain ⟨-, -, h1, h2⟩ := h v (by simp)
    simp only [substCongrNode, h1, h2]
  | neg A =>
    obtain ⟨e1, e2⟩ := hs A fun v hv => by simpa using hv
    simp only [substCongrNode, e1, e2]
  | thr j As =>
    have hA : ∀ A ∈ As, A.subst θ = A.subst η ∧ A.subst θ' = A.subst η' :=
      fun A hA => hs A fun v hv => vars_subset_of_mem j hA hv
    simp only [substCongrNode]
    exact congrArg₂ (· ++ ·)
      (thrCongrMap_gen_congr As Γ j fun A hA' => by
        obtain ⟨e1, e2⟩ := hA A hA'; exact ⟨e1, e2, by rw [e1, e2]⟩)
      (thrCongrMap_gen_congr As Γ j fun A hA' => by
        obtain ⟨e1, e2⟩ := hA A hA'; exact ⟨e2, e1, by rw [e1, e2]⟩)

/-- The flat congruence generator reads the substitutions and the derivations only at the
variables of the template. -/
theorem iffSeqsSubstCongrFlat_gen_congr {θ θ' η η' : U → Formula V}
    {ς κ : U → List (Derivation V)} (C : Formula U)
    (h : ∀ v ∈ C.vars, θ v = η v ∧ θ' v = η' v ∧ ς v = κ v) :
    iffSeqsSubstCongrFlat.gen θ θ' C ς = iffSeqsSubstCongrFlat.gen η η' C κ := by
  have e1 := subst_eq_subst_of_vars (θ := θ) (θ' := η) C fun v hv => (h v hv).1
  have e2 := subst_eq_subst_of_vars (θ := θ') (θ' := η') C fun v hv => (h v hv).2.1
  have hn : ∀ B ∈ C.subformulas.reverse,
      substCongrNode θ θ' [] (fun v => (ς v).headD []) (fun v => (ς v).tail.headD []) B =
        substCongrNode η η' [] (fun v => (κ v).headD []) (fun v => (κ v).tail.headD []) B :=
    fun B hB => substCongrNode_congr B fun v hv => by
      obtain ⟨a, b, c⟩ := h v (vars_of_mem_subformulas (List.mem_reverse.1 hB) v hv)
      exact ⟨a, b, by rw [c], by rw [c]⟩
  simp only [iffSeqsSubstCongrFlat.gen, substCongrFlat.gen, e1, e2, List.flatMap_congr hn]

end Congr

/-! ### The shift law reads its shift only on the basis, modulo the members -/

section ShiftCongr
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- The shifted family reads the shift only modulo the modulus. -/
private theorem shiftInd_congr_mod {q a b : ℕ} (ρ : ℕ → Formula V) (h : a % q = b % q) :
    shiftInd q a ρ = shiftInd q b ρ := by
  unfold shiftInd; rw [h]

/-- The CRT summand of a member of the basis reads its residue only modulo the member. -/
private theorem crtMul_congr_mod {qs : List ℕ} {x a b : ℕ} (hx : x ∈ qs) (h : a % x = b % x) :
    CRT.crtMul qs x a = CRT.crtMul qs x b := by
  rw [← CRT.crtMul_mod hx, h, CRT.crtMul_mod hx]

/-- The residue of a shifted index reads the shift only modulo the modulus. -/
private theorem add_mod_congr {x a b : ℕ} (h : a % x = b % x) (c : ℕ) :
    (c + a) % x = (c + b) % x := by
  rw [Nat.add_mod, h, ← Nat.add_mod]

/-- `reconShift_step.gen` reads the family and the shift only on the new member and the suffix,
the shift modulo the member. -/
private theorem reconShift_step_gen_congr (τ : TautFam) (qs : List ℕ)
    {ρ ρ' : ℕ → ℕ → Formula V} {d d' : ℕ → ℕ} (p : ℕ) (L : List ℕ) (r n : ℕ)
    (π₁ : ℕ → Derivation V) (π₂ π₃ : Derivation V) (π₄ : List (Derivation V))
    (hm : ∀ x ∈ p :: L, x ∈ qs) (e : ∀ x ∈ p :: L, ρ x = ρ' x ∧ d x % x = d' x % x) :
    reconShift_step.gen τ (carryRecGen τ) V qs ρ d p L r n π₁ π₂ π₃ π₄ =
      reconShift_step.gen τ (carryRecGen τ) V qs ρ' d' p L r n π₁ π₂ π₃ π₄ := by
  have hsh : ∀ M : List ℕ, (∀ x ∈ M, x ∈ p :: L) →
      M.map (fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))) =
      M.map (fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d' x) (ρ' x))) := fun M hM =>
    List.map_congr_left fun x hx => by
      rw [shiftInd_congr_mod (ρ x) (e x (hM x hx)).2, (e x (hM x hx)).1]
  have hpl : ∀ M : List ℕ, (∀ x ∈ M, x ∈ p :: L) →
      M.map (fun x => selSeq x (CRT.crtMul qs x) (ρ x)) =
      M.map (fun x => selSeq x (CRT.crtMul qs x) (ρ' x)) := fun M hM =>
    List.map_congr_left fun x hx => by rw [(e x (hM x hx)).1]
  have hcL : L.map (fun x => CRT.crtMul qs x (d x)) = L.map (fun x => CRT.crtMul qs x (d' x)) :=
    List.map_congr_left fun x hx => crtMul_congr_mod (hm x (List.mem_cons_of_mem _ hx))
      (e x (List.mem_cons_of_mem _ hx)).2
  have ep := e p List.mem_cons_self
  have hcp := crtMul_congr_mod (qs := qs) (hm p List.mem_cons_self) ep.2
  have hshp : ∀ ρ₀ : ℕ → Formula V, shiftInd p (d p) ρ₀ = shiftInd p (d' p) ρ₀ := fun ρ₀ =>
    shiftInd_congr_mod ρ₀ ep.2
  have hL : ∀ x ∈ L, x ∈ p :: L := fun x hx => List.mem_cons_of_mem _ hx
  simp only [reconShift_step.gen, reconShift_step.pack, hsh (p :: L) (fun x hx => hx), hsh L hL,
    hpl (p :: L) (fun x hx => hx), hpl L hL, hcL, hcp, hshp, add_mod_congr ep.2, ep.1, ep.2]

omit [DecidableEq V] in
/-- The invariant generator reads its step only below the number of steps. -/
private theorem invariantGen_congr_lt {π₀ πQ : List (Derivation V)}
    {σ σ' : ℕ → List (Derivation V)} (n : ℕ) (h : ∀ i < n, σ i = σ' i) :
    invariantGen π₀ σ n πQ = invariantGen π₀ σ' n πQ := by
  unfold invariantGen
  rw [List.flatMap_congr fun i hi => by rw [h i (List.mem_range.1 hi)]]

omit [DecidableEq V] in
/-- The invariant generator without steps. -/
private theorem invariantGen_zero' (π₀ πQ : List (Derivation V)) (σ : ℕ → List (Derivation V)) :
    invariantGen π₀ σ 0 πQ = πQ.map (π₀.flatten ++ ·) := by
  simp [invariantGen]

/-- The new member of a nonempty suffix of a nonempty list is in the list. -/
private theorem reconSuffix_headD_mem_of_ne_nil (L : List ℕ) (hL : L ≠ []) (t : ℕ) :
    (reconSuffix L (t + 1)).headD default ∈ L := by
  have h0 : 0 < L.length := List.length_pos_of_ne_nil hL
  unfold reconSuffix
  have : L.length - (t + 1) < L.length := by omega
  rw [List.headD_eq_head?, List.head?_drop, List.getElem?_eq_getElem this]
  simp

/-- `selSum_ult.gen` reads the family and the one-hot derivations only on the members of `L`. -/
private theorem selSum_ult_gen_congr_mem (τ : TautFam) (qs : List ℕ) {ρ ρ' : ℕ → ℕ → Formula V}
    {h h' : ℕ → List (Derivation V)} (L : List ℕ) (n : ℕ) (hs : List (Sequent V))
    (e : ∀ p ∈ L, ρ p = ρ' p ∧ h p = h' p) :
    selSum_ult.gen τ (carryRecGen τ) V qs ρ L n hs h =
      selSum_ult.gen τ (carryRecGen τ) V qs ρ' L n hs h' := by
  have hmap : ∀ j, (reconSuffix L j).map (fun p => selSeq p (CRT.crtMul qs p) (ρ p)) =
      (reconSuffix L j).map (fun p => selSeq p (CRT.crtMul qs p) (ρ' p)) := fun j =>
    List.map_congr_left fun p hp => by rw [(e p (List.mem_of_mem_drop hp)).1]
  have hmapL : L.map (fun p => selSeq p (CRT.crtMul qs p) (ρ p)) =
      L.map (fun p => selSeq p (CRT.crtMul qs p) (ρ' p)) :=
    List.map_congr_left fun p hp => by rw [(e p hp).1]
  simp only [selSum_ult.gen, selSum_ult.pack, hmap, hmapL]
  refine congrArg (List.headD · []) (invariantGen_congr_lt _ fun i hi => ?_)
  obtain ⟨e1, e2⟩ := e _ (reconSuffix_headD_mem_of_ne_nil L
    (List.ne_nil_of_length_pos (by omega)) i)
  simp only [List.map_cons, e1, e2, hmap]

/-- `reconShiftLaw.gen` reads the family only on the basis, and the shift only on the basis and
modulo its members: a shift that is exponential at a modulus outside the basis (a constant `2 ^ k`
at the modulus `0`) can be replaced by its residues modulo the successors `x - 1 + 1`. -/
theorem reconShiftLaw_gen_congr (τ : TautFam) (qs : List ℕ) {ρ ρ' : ℕ → ℕ → Formula V}
    {d d' : ℕ → ℕ} (e : ∀ x ∈ qs, ρ x = ρ' x ∧ d x % x = d' x % x) :
    reconShiftLaw.gen τ (carryRecGen τ) V qs ρ d =
      reconShiftLaw.gen τ (carryRecGen τ) V qs ρ' d' := by
  have hhy : (reconShiftLaw qs ρ d).hyps = (reconShiftLaw qs ρ' d').hyps := by
    simp only [reconShiftLaw]
    exact List.flatMap_congr fun x hx => by rw [(e x hx).1]
  have hsel : ∀ (L : List ℕ), (∀ x ∈ L, x ∈ qs) → ∀ n hs, selSum_ult.gen τ (carryRecGen τ) V qs
      ρ L n hs (fun x => List.map hypLe.gen (oneHotSeqs (ρ x) x)) =
      selSum_ult.gen τ (carryRecGen τ) V qs
      ρ' L n hs (fun x => List.map hypLe.gen (oneHotSeqs (ρ' x) x)) := fun L hL n hs =>
    selSum_ult_gen_congr_mem τ qs _ n hs fun x hx => by rw [(e x (hL x hx)).1]; simp
  rcases eq_or_ne qs [] with rfl | hne
  · have hs : ∀ j, reconSuffix ([] : List ℕ) j = [] := fun j => by simp [reconSuffix]
    simp only [reconShiftLaw.gen, reconShiftLaw.pack, hs, List.length_nil, invariantGen_zero',
      List.map_nil, hhy, hsel [] (fun _ h => h)]
  have hsub : ∀ j, ∀ x ∈ reconSuffix qs j, x ∈ qs := fun _ _ hx => List.mem_of_mem_drop hx
  have hsh : ∀ M : List ℕ, (∀ x ∈ M, x ∈ qs) →
      M.map (fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))) =
      M.map (fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d' x) (ρ' x))) := fun M hM =>
    List.map_congr_left fun x hx => by
      rw [shiftInd_congr_mod (ρ x) (e x (hM x hx)).2, (e x (hM x hx)).1]
  have hpl : ∀ M : List ℕ, (∀ x ∈ M, x ∈ qs) →
      M.map (fun x => selSeq x (CRT.crtMul qs x) (ρ x)) =
      M.map (fun x => selSeq x (CRT.crtMul qs x) (ρ' x)) := fun M hM =>
    List.map_congr_left fun x hx => by rw [(e x (hM x hx)).1]
  have hcM : ∀ M : List ℕ, (∀ x ∈ M, x ∈ qs) →
      M.map (fun x => CRT.crtMul qs x (d x)) = M.map (fun x => CRT.crtMul qs x (d' x)) :=
    fun M hM => List.map_congr_left fun x hx => crtMul_congr_mod (hM x hx) (e x (hM x hx)).2
  have hh := reconSuffix_headD_mem_of_ne_nil qs hne
  have hshj : ∀ j, (reconSuffix qs j).map
      (fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))) =
      (reconSuffix qs j).map (fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d' x) (ρ' x))) :=
    fun j => hsh _ (hsub j)
  have hplj : ∀ j, (reconSuffix qs j).map (fun x => selSeq x (CRT.crtMul qs x) (ρ x)) =
      (reconSuffix qs j).map (fun x => selSeq x (CRT.crtMul qs x) (ρ' x)) :=
    fun j => hpl _ (hsub j)
  have hcj : ∀ j, (reconSuffix qs j).map (fun x => CRT.crtMul qs x (d x)) =
      (reconSuffix qs j).map (fun x => CRT.crtMul qs x (d' x)) := fun j => hcM _ (hsub j)
  have hhs : ∀ t (ρ₀ : ℕ → Formula V), shiftInd ((reconSuffix qs (t + 1)).headD default)
      (d ((reconSuffix qs (t + 1)).headD default)) ρ₀ =
      shiftInd ((reconSuffix qs (t + 1)).headD default)
      (d' ((reconSuffix qs (t + 1)).headD default)) ρ₀ := fun t ρ₀ =>
    shiftInd_congr_mod ρ₀ (e _ (hh t)).2
  have hhc : ∀ t, CRT.crtMul qs ((reconSuffix qs (t + 1)).headD default)
      (d ((reconSuffix qs (t + 1)).headD default)) = CRT.crtMul qs
      ((reconSuffix qs (t + 1)).headD default) (d' ((reconSuffix qs (t + 1)).headD default)) :=
    fun t => crtMul_congr_mod (hh t) (e _ (hh t)).2
  have hhr : ∀ t, ρ ((reconSuffix qs (t + 1)).headD default) =
      ρ' ((reconSuffix qs (t + 1)).headD default) := fun t => (e _ (hh t)).1
  have hst : ∀ t j r n π₁ π₂ π₃ π₄, reconShift_step.gen τ (carryRecGen τ) V qs ρ d
      ((reconSuffix qs (t + 1)).headD default) (reconSuffix qs j) r n π₁ π₂ π₃ π₄ =
      reconShift_step.gen τ (carryRecGen τ) V qs ρ' d'
      ((reconSuffix qs (t + 1)).headD default) (reconSuffix qs j) r n π₁ π₂ π₃ π₄ :=
    fun t j r n π₁ π₂ π₃ π₄ => reconShift_step_gen_congr τ qs _ _ r n π₁ π₂ π₃ π₄
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hh t
        · exact hsub j x hx)
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact e _ (hh t)
        · exact e x (hsub j x hx))
  have hsel' : ∀ j n hs H, selSum_ult.gen τ (carryRecGen τ) V qs
      (fun x => shiftInd x (d x) (ρ x)) (reconSuffix qs j) n hs (fun x =>
        byCasesIdxEach.gen (List.range x) (ρ x) H
          (fun b => oneHotSeqsOfDecSeq.gen (shiftInd x (d x) (ρ x)) x ((b + d x) % x) fun r =>
            oneHotCaseDecSeq.gen (ρ x) x (List.map hypLe.gen (oneHotSeqs (ρ x) x)) b
              ((r + x - d x % x) % x))
          ((List.map hypLe.gen (oneHotSeqs (ρ x) x)).headD [])) =
      selSum_ult.gen τ (carryRecGen τ) V qs
      (fun x => shiftInd x (d' x) (ρ' x)) (reconSuffix qs j) n hs (fun x =>
        byCasesIdxEach.gen (List.range x) (ρ' x) H
          (fun b => oneHotSeqsOfDecSeq.gen (shiftInd x (d' x) (ρ' x)) x ((b + d' x) % x) fun r =>
            oneHotCaseDecSeq.gen (ρ' x) x (List.map hypLe.gen (oneHotSeqs (ρ' x) x)) b
              ((r + x - d' x % x) % x))
          ((List.map hypLe.gen (oneHotSeqs (ρ' x) x)).headD [])) := fun j n hs H =>
    selSum_ult_gen_congr_mem τ qs _ n hs fun x hx => by
      obtain ⟨e1, e2⟩ := e x (hsub j x hx)
      have e3 : ∀ ρ₀ : ℕ → Formula V, shiftInd x (d x) ρ₀ = shiftInd x (d' x) ρ₀ := fun ρ₀ =>
        shiftInd_congr_mod ρ₀ e2
      simp only [e3, add_mod_congr e2, e1, e2, and_self]
  simp only [reconShiftLaw.gen, reconShiftLaw.pack, hshj, hsh qs (fun _ h => h), hplj,
    hpl qs (fun _ h => h), hcj, hcM qs (fun _ h => h), hhs, hhc, hhr, hst, hhy,
    hsel qs (fun _ h => h), fun j => hsel (reconSuffix qs j) (hsub j), hsel', List.map_cons,
    List.map_nil]

end ShiftCongr

/-- The variables `(q, r)` of a reconstruction template have a positive modulus `q`. -/
private theorem reconSeq_var_vars_pos (qs : List ℕ) (i : ℕ) :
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
`(q, r)`: the substitutions are read at the successor form `q - 1 + 1` of the modulus. -/
private theorem iffSeqsSubstCongrFlat_gen_reconSeq {V : Type} [DecidableEq V]
    (θ θ' : ℕ × ℕ → Formula V) (ς : ℕ × ℕ → List (Derivation V)) (qs : List ℕ) (i : ℕ) :
    iffSeqsSubstCongrFlat.gen θ θ' (reconSeq qs (fun q r => var (q, r)) i) ς =
      iffSeqsSubstCongrFlat.gen (fun v => θ (v.1 - 1 + 1, v.2)) (fun v => θ' (v.1 - 1 + 1, v.2))
        (reconSeq qs (fun q r => var (q - 1 + 1, r)) i) (fun v => ς (v.1 - 1 + 1, v.2)) := by
  have e0 := reconSeq_pos qs (fun q r => (var (q, r) : Formula (ℕ × ℕ)))
  rw [← e0]
  refine iffSeqsSubstCongrFlat_gen_congr _ fun v hv => ?_
  have h := reconSeq_var_vars_pos qs i v hv
  have e : (v.1 - 1 + 1, v.2) = v := Prod.ext (by simp only; omega) rfl
  simp only [e, and_self]


/-- `i * Q < 2 ^ n` for the product `Q` of a basis, read from the binary digits of `i * Q` below
the bound `n + i + reconBits qs`. -/
private theorem mul_prod_lt_iff (qs : List ℕ) (i n : ℕ) :
    decide (i * qs.prod < 2 ^ n) =
      ((List.range' n (i + reconBits qs)).filter fun t => (i * qs.prod).testBit t).isEmpty := by
  have hQ : qs.prod < 2 ^ reconBits qs := by
    exact lt_of_le_of_lt (prod_le_two_pow_reconBits qs)
      (Nat.pow_lt_pow_right (by norm_num) (by have := two_le_reconBits qs; omega))
  have hi : i < 2 ^ i := Nat.lt_two_pow_self
  have hM : i * qs.prod < 2 ^ (n + (i + reconBits qs)) := by
    calc i * qs.prod ≤ i * 2 ^ reconBits qs := Nat.mul_le_mul_left _ hQ.le
      _ < 2 ^ i * 2 ^ reconBits qs := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)
      _ = 2 ^ (i + reconBits qs) := (Nat.pow_add 2 i _).symm
      _ ≤ 2 ^ (n + (i + reconBits qs)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.isEmpty_iff, List.filter_eq_nil_iff]
  constructor
  · intro h t _
    simp [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num)
      (List.mem_range'_1.1 ‹_›).1))]
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro t ht
    by_cases hb : t < n + (i + reconBits qs)
    · have := h t (List.mem_range'_1.2 ⟨ht, hb⟩)
      simpa using this
    · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num)
        (by omega)))



/-- The bits of a constant, as a Boolean case distinction on its binary digits. -/
private theorem ofNat_eq_cond {V : Type} (c : ℕ) :
    (BitSeq.ofNat c : BitSeq V) = fun i => bif c.testBit i then Formula.top else Formula.bot := by
  funext i; simp only [BitSeq.ofNat]; cases c.testBit i <;> rfl

/-- `ultConstLowFlag` in closed form (`boolRec_closed`): it reads only binary digits. -/
private theorem ultConstLowFlag_eq (k W t : ℕ) :
    ultConstLowFlag k W t =
      (((List.range t).flatMap fun j => gkEntry (k.testBit (W + j)) false).reverse).headD false :=
  boolRec_closed (s := ultConstLowFlag k W) (fun j => gkEntry (k.testBit (W + j)) false)
    (fun _ => gkEntry_length _ _)
    (fun i => by cases h : k.testBit (W + i) <;> simp [ultConstLowFlag, gkEntry, h]) t

/-- `ultAddConstCarry` in closed form: it reads only binary digits. -/
private theorem ultAddConstCarry_closed (a k i : ℕ) :
    ultAddConstCarry a k i = (((List.range i).flatMap fun j =>
      gkEntry (bif a.testBit j then k.testBit j else false)
        (bif a.testBit j then false else bif k.testBit j then false else true)).reverse).headD
      false :=
  boolRec_closed (s := ultAddConstCarry a k) _ (fun _ => gkEntry_length _ _)
    (fun j => by
      cases h₁ : a.testBit j <;> cases h₂ : k.testBit j <;>
        simp [ultAddConstCarry, gkEntry, h₁, h₂]) i

/-- `ultConstMonoDir` in closed form: it reads only binary digits. -/
private theorem ultConstMonoDir_closed (a a' i : ℕ) :
    ultConstMonoDir a a' i = (((List.range i).flatMap fun j =>
      gkEntry (bif a.testBit j then false else a'.testBit j)
        (bif a.testBit j then (bif a'.testBit j then false else true) else false)).reverse).headD
      true :=
  boolRec_closed (s := ultConstMonoDir a a') _ (fun _ => gkEntry_length _ _)
    (fun j => by
      cases h₁ : a.testBit j <;> cases h₂ : a'.testBit j <;>
        simp [ultConstMonoDir, ultConstNextDir, gkEntry, h₁, h₂]) i

/-- `ultConstMonoDir` is the comparison of the low parts. -/
private theorem ultConstMonoDir_eq' (a a' i : ℕ) :
    ultConstMonoDir a a' i = decide (a % 2 ^ i ≤ a' % 2 ^ i) := by
  induction i with
  | zero => simp [ultConstMonoDir, Nat.mod_one]
  | succ i ih =>
    rw [ultConstMonoDir, ultConstNextDir, ih]
    have hA : a % 2 ^ i < 2 ^ i := Nat.mod_lt a (Nat.two_pow_pos i)
    have hA' : a' % 2 ^ i < 2 ^ i := Nat.mod_lt a' (Nat.two_pow_pos i)
    simp [ultConst_mod_two_pow_succ a i, ultConst_mod_two_pow_succ a' i]
    cases h1 : a.testBit i <;> cases h2 : a'.testBit i <;>
      simp <;> omega

/-- `ultAddConstCarry` is the overflow of the sum of the low parts. -/
private theorem ultAddConstCarry_eq' (a k i : ℕ) :
    ultAddConstCarry a k i = decide (2 ^ i ≤ a % 2 ^ i + k % 2 ^ i) := by
  induction i with
  | zero => simp [ultAddConstCarry, Nat.mod_one]
  | succ i ih =>
    rw [ultAddConstCarry, ih, ultConst_mod_two_pow_succ a i, ultConst_mod_two_pow_succ k i]
    have hA : a % 2 ^ i < 2 ^ i := Nat.mod_lt a (Nat.two_pow_pos i)
    have hA' : k % 2 ^ i < 2 ^ i := Nat.mod_lt k (Nat.two_pow_pos i)
    have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2]
    cases h1 : a.testBit i <;> cases h2 : k.testBit i <;>
      simp <;> omega

/-- The digits of a difference `x - y` for `y ≤ x`: the borrow is a comparison of the low parts. -/
private theorem testBit_sub_eq {x y : ℕ} (h : y ≤ x) (i : ℕ) :
    (x - y).testBit i = xor (xor (x.testBit i) (y.testBit i)) (!ultConstMonoDir y x i) := by
  have hs := ultAddConst_testBit_add (x - y) y i
  rw [Nat.sub_add_cancel h] at hs
  have hm := Nat.add_mod (x - y) y (2 ^ i)
  rw [Nat.sub_add_cancel h] at hm
  have h1 : (x - y) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have h2 : y % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hc : decide (2 ^ i ≤ (x - y) % 2 ^ i + y % 2 ^ i) = !decide (y % 2 ^ i ≤ x % 2 ^ i) := by
    generalize (x - y) % 2 ^ i = A at hm h1 ⊢
    generalize y % 2 ^ i = B at hm h2 ⊢
    generalize x % 2 ^ i = C at hm ⊢
    by_cases hb : 2 ^ i ≤ A + B
    · rw [Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hm
      simp only [hb, decide_true, Bool.true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hm
      simp only [hb, decide_false, Bool.false_eq, Bool.not_eq_false', decide_eq_true_eq]
      omega
  rw [hs, ultAddConstCarry_eq', ultConstMonoDir_eq', hc]
  cases (x - y).testBit i <;> cases y.testBit i <;> cases decide (y % 2 ^ i ≤ x % 2 ^ i) <;> rfl

/-- The digits of `x % Q` for `x < 2 Q` and `Q < 2 ^ N`: a comparison and a subtraction. -/
private theorem testBit_mod_of_lt_two_mul {x Q N : ℕ} (hx : x < 2 * Q) (hQ : Q < 2 ^ N) (i : ℕ) :
    (x % Q).testBit i = bif ultConstMonoDir Q x (N + 1) then
      xor (xor (x.testBit i) (Q.testBit i)) (!ultConstMonoDir Q x i) else x.testBit i := by
  have hx' : x < 2 ^ (N + 1) := by rw [Nat.pow_succ]; omega
  have hQ' : Q < 2 ^ (N + 1) := lt_of_lt_of_le hQ (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [ultConstMonoDir_eq' Q x (N + 1), Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hQ']
  by_cases h : Q ≤ x
  · simp only [h, decide_true, Bool.cond_true]
    rw [← testBit_sub_eq h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, decide_false, Bool.cond_false]
    rw [Nat.mod_eq_of_lt (by omega)]


/-- The residue indicator of the empty prefix, as a function of the residue. -/
private theorem resIs_zero_eta {V : Type} (q : ℕ) (X : BitSeq V) :
    resIs q X 0 = fun r => modIs q r [] := rfl

/-- The rank indicator as a function of the rank. -/
private theorem rankIs_eta {V : Type} (Q n : ℕ) (X : BitSeq V) :
    rankIs Q n X = fun i => Formula.and [geC X (i * Q) n, neg (geC X ((i + 1) * Q) n)] := rfl

section Helpers

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U]

/-- The bits of `umodC Q n X` over the pairs (input, position), with the operands named (a nested
operand under a bound index is then an opaque bit sequence for `fun_prop`). -/
private theorem umodC_bits {Q n : α → ℕ} {X : α → BitSeq U} (hQ : PolyTime Q) (hn : PolyTime n)
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (X p.1) p.2 :=
  OpsModCert.umodC_polyTime (X := fun p : α × ℕ => X p.1) (by fun_prop) (by fun_prop)
    (OpsModCert.pow2Div_comp_fst hR PolyTime.id') (OpsMulCert.bits_reindex hX) (by fun_prop)

/-- The comparison `i * Q < 2 ^ n` with the product of a basis, from the datum `mulProdBit`. -/
private theorem decide_mul_prod_lt_polyTime [PolyTimeCRTData] {qs : α → List ℕ} {n : α → ℕ}
    (hqs : PolyTime qs) (hn : PolyTime n) :
    PolyTime fun p : α × ℕ => decide (p.2 * (qs p.1).prod < 2 ^ n p.1) := by
  have hb : PolyTime fun r : (α × ℕ) × ℕ => (r.1.2 * (qs r.1.1).prod).testBit r.2 :=
    PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2)
      (g := fun r : (α × ℕ) × ℕ => (qs r.1.1, r.1.2, r.2)) PolyTimeCRTData.mulProdBit
      (by fun_prop)
  have h : PolyTime fun p : α × ℕ => ((List.range' (n p.1) (p.2 + reconBits (qs p.1))).filter
      fun t => (p.2 * (qs p.1).prod).testBit t).isEmpty :=
    PolyTime.isEmpty (PolyTime.filter hb (by fun_prop))
  exact h.congr fun p => (mul_prod_lt_iff (qs p.1) p.2 (n p.1)).symm

/-- The reduction modulo the product of a basis at a free horizon `n`, relative to the number of
ranks `2 ^ n / Q`. -/
private theorem umodC_basis_polyTime [PolyTimeCRTData] {qs : α → List ℕ} {n j : α → ℕ}
    {X : α → BitSeq U} (hqs : PolyTime qs) (hn : PolyTime n)
    (hR : PolyTime fun ξ => 2 ^ n ξ / (qs ξ).prod) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hj : PolyTime j) : PolyTime fun x => umodC (qs x).prod (n x) (X x) (j x) :=
  umodC_polyTime_ofBits hn hR
    (PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2)
      (g := fun p : α × ℕ × ℕ => (qs p.1, p.2.1, p.2.2)) PolyTimeCRTData.mulProdBit
      (by fun_prop))
    (decide_mul_prod_lt_polyTime hqs hn) hX hj

/-- The binary digits of the multiples `m * (Q - 1)` of the predecessor of the product `Q` of a
basis, over (input, multiplier, position): the field `mulPredProdBit` of `PolyTimeCRTData`. -/
theorem crtData_mulPredProd_bits [PolyTimeCRTData] {qs : α → List ℕ} (hqs : PolyTime qs) :
    PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
  PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * (p.1.prod - 1)).testBit p.2.2)
    (g := fun p : α × ℕ × ℕ => (qs p.1, p.2.1, p.2.2)) PolyTimeCRTData.mulPredProdBit
    (by fun_prop)

/-- The binary digits of the partial sums modulo `Q` of the CRT summands of the shifts
`x ↦ 2 ^ k % (x - 1 + 1)` over the suffixes of a basis, over (input, `k`, suffix, position):
the field `reconSumBit` of `PolyTimeCRTData`. -/
theorem crtData_reconSum_bits [PolyTimeCRTData] {qs : α → List ℕ} (hqs : PolyTime qs) :
    PolyTime fun p : α × ℕ × ℕ × ℕ => (((reconSuffix (qs p.1) p.2.2.1).map fun x =>
      CRT.crtMul (qs p.1) x (2 ^ p.2.1 % (x - 1 + 1))).sum % (qs p.1).prod).testBit p.2.2.2 :=
  PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ × ℕ =>
      (((p.1.drop (p.1.length - p.2.2.1)).map fun x =>
        CRT.crtMul p.1 x (2 ^ p.2.1 % (x - 1 + 1))).sum % p.1.prod).testBit p.2.2.2)
    (g := fun p : α × ℕ × ℕ × ℕ => (qs p.1, p.2.1, p.2.2.1, p.2.2.2))
    PolyTimeCRTData.reconSumBit (by fun_prop)

/-- `crtData_reconSum_bits` at a shift `2 ^ k ξ` given by a datum `k`, over (input, suffix,
position). -/
theorem crtData_reconSum_bits_at [PolyTimeCRTData] {qs : α → List ℕ} {k : α → ℕ}
    (hqs : PolyTime qs) (hk : PolyTime k) :
    PolyTime fun p : α × ℕ × ℕ => (((reconSuffix (qs p.1) p.2.1).map fun x =>
      CRT.crtMul (qs p.1) x (2 ^ k p.1 % (x - 1 + 1))).sum % (qs p.1).prod).testBit p.2.2 :=
  (crtData_reconSum_bits hqs).comp (g := fun p : α × ℕ × ℕ => (p.1, k p.1, p.2.1, p.2.2))
    (by fun_prop)

end Helpers

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-- Certificate of `ultConstLowLaw.gen` with the constant `k` given by its binary digits (for a
constant of exponential value, such as a product of a basis). -/
theorem ultConstLowLaw.gen_polyTime_ofBits (τ : TautFam) {X : α → BitSeq U} {W k n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hW : PolyTime W)
    (hk : PolyTime fun p : α × ℕ => (k p.1).testBit p.2) (hn : PolyTime n) :
    PolyTime (fun ξ => ultConstLowLaw.gen τ U (X ξ) (W ξ) (k ξ) (n ξ)) := by
  simp only [ultConstLowLaw.gen, ultConstLowLaw.pack, ultConstLowFlag_eq, ofNat_eq_cond]
  obtain ⟨kb, hkb⟩ : ∃ kb : α → ℕ → Bool, kb = fun ξ => (k ξ).testBit := ⟨_, rfl⟩
  have ek : ∀ ξ, (k ξ).testBit = kb ξ := fun ξ => by rw [hkb]
  have hk' : PolyTime fun p : α × ℕ => kb p.1 p.2 := by rw [hkb]; exact hk
  simp only [ek]
  clear ek hkb hk
  bitseq_cert2

/-- Certificate of `umodIdLaw.gen` with the modulus `Q` given by data: the binary digits of its
multiples, their comparison with `2 ^ n`, and the number of ranks `2 ^ n / Q`. -/
theorem umodIdLaw.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q n : α → ℕ}
    {X : α → BitSeq U} (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1))
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodIdLaw.gen τ U (Q ξ) (n ξ) (X ξ)) := by
  simp only [umodIdLaw.gen, umodIdLaw.pack, umodCaseLaw.gen, umodCaseLaw.pack,
    PTK.rank_intro.gen, PTK.rank_intro.pack, PTK.rank_geC_of_not_ult.gen,
    PTK.rank_geC_of_not_ult.pack, PTK.rank_not_geC_of_ult.gen, PTK.rank_not_geC_of_ult.pack,
    rankOneHotLaw.gen, rankOneHotLaw.pack, PTK.rank_not_geC_of_le.gen,
    PTK.rank_not_geC_of_le.pack, PTK.rank_left.gen, PTK.rank_left.pack, PTK.rank_geC_anti.gen,
    PTK.rank_geC_anti.pack, ultConstMonoLaw.gen, ultConstMonoLaw.pack, ultConstMonoDir_closed,
    zero_mul, umodC, rankIs_eta, geC, ofNat_eq_cond]
  obtain ⟨mb, hmb⟩ : ∃ mb : α → ℕ → ℕ → Bool, mb = fun ξ e j => (e * Q ξ).testBit j := ⟨_, rfl⟩
  obtain ⟨ml, hml⟩ : ∃ ml : α → ℕ → Bool, ml = fun ξ e => decide (e * Q ξ < 2 ^ n ξ) := ⟨_, rfl⟩
  obtain ⟨R, hRR⟩ : ∃ R : α → ℕ, R = fun ξ => 2 ^ n ξ / Q ξ := ⟨_, rfl⟩
  have eb : ∀ ξ e j, (e * Q ξ).testBit j = mb ξ e j := fun ξ e j => by rw [hmb]
  have e1 : ∀ ξ j, (Q ξ).testBit j = mb ξ 1 j := fun ξ j => by subst hmb; simp
  have el : ∀ ξ e, (e * Q ξ < 2 ^ n ξ) = (ml ξ e = true) := fun ξ e => by simp [hml]
  have eR : ∀ ξ, 2 ^ n ξ / Q ξ = R ξ := fun ξ => by rw [hRR]
  have hmb' : PolyTime fun p : α × ℕ × ℕ => mb p.1 p.2.1 p.2.2 := by rw [hmb]; exact hQb
  have hml' : PolyTime fun p : α × ℕ => ml p.1 p.2 := by rw [hml]; exact hQl
  have hR' : PolyTime R := by rw [hRR]; exact hR
  simp only [eb, e1, el, eR]
  clear eb e1 el eR hmb hml hRR hQb hQl hR
  bitseq_cert2

/-- The exclusive or of two Booleans. -/
@[fun_prop] private theorem bne_polyTime {f g : α → Bool} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun x => (f x != g x) := by
  have h : PolyTime fun x => bif f x then (bif g x then false else true) else g x := by fun_prop
  refine h.congr fun x => ?_
  cases f x <;> cases g x <;> rfl

/-- Certificate of `ultConst_borrowZero.gen` with the constant given by its binary digits. -/
theorem ultConst_borrowZero.gen_polyTime_ofBits (τ : TautFam) {X : α → BitSeq U} {c W : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hc : PolyTime fun p : α × ℕ => (c p.1).testBit p.2) (hW : PolyTime W) :
    PolyTime (fun ξ => ultConst_borrowZero.gen τ U (X ξ) (c ξ) (W ξ)) := by
  simp only [ultConst_borrowZero.gen, ultConst_borrowZero.pack, ofNat_eq_cond]
  obtain ⟨kb, hkb⟩ : ∃ kb : α → ℕ → Bool, kb = fun ξ => (c ξ).testBit := ⟨_, rfl⟩
  have ek : ∀ ξ, (c ξ).testBit = kb ξ := fun ξ => by rw [hkb]
  have hk' : PolyTime fun p : α × ℕ => kb p.1 p.2 := by rw [hkb]; exact hc
  simp only [ek]
  clear ek hkb hc
  bitseq_cert2

/-- Certificate of `ultAddConstInv.gen` with the constants given by their binary digits. -/
theorem ultAddConstInv.gen_polyTime_ofBits (τ : TautFam) {X : α → BitSeq U} {a k i : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2)
    (hk : PolyTime fun p : α × ℕ => (k p.1).testBit p.2) (hi : PolyTime i) :
    PolyTime (fun ξ => ultAddConstInv.gen τ U (X ξ) (a ξ) (k ξ) (i ξ)) := by
  simp only [ultAddConstInv.gen, ultAddConstInv.pack, ofNat_eq_cond, ultAddConstCarry_closed,
    ultAddConst_testBit_add]
  obtain ⟨kb, hkb⟩ : ∃ kb : α → ℕ → Bool, kb = fun ξ => (k ξ).testBit := ⟨_, rfl⟩
  obtain ⟨ab, hab⟩ : ∃ ab : α → ℕ → Bool, ab = fun ξ => (a ξ).testBit := ⟨_, rfl⟩
  have ek : ∀ ξ, (k ξ).testBit = kb ξ := fun ξ => by rw [hkb]
  have ea : ∀ ξ, (a ξ).testBit = ab ξ := fun ξ => by rw [hab]
  have hk' : PolyTime fun p : α × ℕ => kb p.1 p.2 := by rw [hkb]; exact hk
  have ha' : PolyTime fun p : α × ℕ => ab p.1 p.2 := by rw [hab]; exact ha
  simp only [ek, ea]
  clear ek hkb hk ea hab ha
  bitseq_cert2

/-- Certificate of `ultConstHighLaw.gen` with the constant given by its binary digits. -/
theorem ultConstHighLaw.gen_polyTime_ofBits (τ : TautFam) {X : α → BitSeq U} {W k n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hW : PolyTime W)
    (hk : PolyTime fun p : α × ℕ => (k p.1).testBit p.2) (hn : PolyTime n) :
    PolyTime (fun ξ => ultConstHighLaw.gen τ U (X ξ) (W ξ) (k ξ) (n ξ)) := by
  have hz : PolyTime fun p : α × ℕ => ultConst_borrowZero.gen τ U (X p.1) (k p.1) p.2 :=
    ultConst_borrowZero.gen_polyTime_ofBits τ (OpsMulCert.bits_reindex hX)
      (PolyTime.comp (f := fun p : α × ℕ => (k p.1).testBit p.2)
        (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hk (by fun_prop)) (by fun_prop)
  simp only [ultConstHighLaw.gen, ultConstHighLaw.pack, ofNat_eq_cond]
  obtain ⟨kb, hkb⟩ : ∃ kb : α → ℕ → Bool, kb = fun ξ => (k ξ).testBit := ⟨_, rfl⟩
  have ek : ∀ ξ, (k ξ).testBit = kb ξ := fun ξ => by rw [hkb]
  have hk' : PolyTime fun p : α × ℕ => kb p.1 p.2 := by rw [hkb]; exact hk
  simp only [ek]
  clear ek hkb hk
  bitseq_cert2

/-- Certificate of `ultAddConstLaw.gen` with the constants given by their binary digits. -/
theorem ultAddConstLaw.gen_polyTime_ofBits (τ : TautFam) {X : α → BitSeq U} {a k n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2)
    (hk : PolyTime fun p : α × ℕ => (k p.1).testBit p.2) (hn : PolyTime n) :
    PolyTime (fun ξ => ultAddConstLaw.gen τ U (X ξ) (a ξ) (k ξ) (n ξ)) := by
  have hI : PolyTime fun ξ => ultAddConstInv.gen τ U (X ξ) (a ξ) (k ξ) (n ξ) :=
    ultAddConstInv.gen_polyTime_ofBits τ hX ha hk hn
  simp only [ultAddConstLaw.gen, ultAddConstLaw.pack, ofNat_eq_cond, ultAddConstCarry_closed,
    ultAddConst_testBit_add]
  obtain ⟨kb, hkb⟩ : ∃ kb : α → ℕ → Bool, kb = fun ξ => (k ξ).testBit := ⟨_, rfl⟩
  obtain ⟨ab, hab⟩ : ∃ ab : α → ℕ → Bool, ab = fun ξ => (a ξ).testBit := ⟨_, rfl⟩
  have ek : ∀ ξ, (k ξ).testBit = kb ξ := fun ξ => by rw [hkb]
  have ea : ∀ ξ, (a ξ).testBit = ab ξ := fun ξ => by rw [hab]
  have hk' : PolyTime fun p : α × ℕ => kb p.1 p.2 := by rw [hkb]; exact hk
  have ha' : PolyTime fun p : α × ℕ => ab p.1 p.2 := by rw [hab]; exact ha
  simp only [ek, ea]
  clear ek hkb hk ea hab ha
  bitseq_cert2

/-- The binary digits of a sum, from the digits of the summands (through the carry). -/
private theorem testBit_add_polyTime_ofBits {a k : α → ℕ}
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2)
    (hk : PolyTime fun p : α × ℕ => (k p.1).testBit p.2) :
    PolyTime fun p : α × ℕ => (a p.1 + k p.1).testBit p.2 := by
  simp only [ultAddConst_testBit_add, ultAddConstCarry_closed]
  obtain ⟨kb, hkb⟩ : ∃ kb : α → ℕ → Bool, kb = fun ξ => (k ξ).testBit := ⟨_, rfl⟩
  obtain ⟨ab, hab⟩ : ∃ ab : α → ℕ → Bool, ab = fun ξ => (a ξ).testBit := ⟨_, rfl⟩
  have ek : ∀ ξ, (k ξ).testBit = kb ξ := fun ξ => by rw [hkb]
  have ea : ∀ ξ, (a ξ).testBit = ab ξ := fun ξ => by rw [hab]
  have hk' : PolyTime fun p : α × ℕ => kb p.1 p.2 := by rw [hkb]; exact hk
  have ha' : PolyTime fun p : α × ℕ => ab p.1 p.2 := by rw [hab]; exact ha
  simp only [ek, ea]
  clear ek hkb hk ea hab ha
  bitseq_cert2

omit [DecidableEq U] in
/-- The bits of a constant given by its binary digits, over the pairs (input, position). -/
private theorem ofNat_bits_ofBits {c : α → ℕ} (hc : PolyTime fun p : α × ℕ => (c p.1).testBit p.2) :
    PolyTime fun p : α × ℕ => (BitSeq.ofNat (c p.1) : BitSeq U) p.2 :=
  ofNat_polyTime_ofBits (c := fun p : α × ℕ => c p.1)
    (PolyTime.comp (f := fun p : α × ℕ => (c p.1).testBit p.2)
      (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hc (by fun_prop)) (by fun_prop)

/-- Certificate of `reconUltConst_uadd.gen` with the constants `k`, `a` given by their binary
digits. -/
theorem reconUltConst_uadd.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims]
    [PolyTimeCRTData]
    {X : α → BitSeq U} {k a n : α → ℕ} {π₁ : α → Derivation U}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hk : PolyTime fun p : α × ℕ => (k p.1).testBit p.2)
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2) (hn : PolyTime n)
    (hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => reconUltConst_uadd.gen τ (carryRecGen τ) U (X ξ) (k ξ) (a ξ) (n ξ) (π₁ ξ)) :=
      by
  have hka := testBit_add_polyTime_ofBits hk ha
  have bA : PolyTime fun p : α × ℕ => (BitSeq.ofNat (a p.1) : BitSeq U) p.2 := ofNat_bits_ofBits ha
  have bK : PolyTime fun p : α × ℕ => (BitSeq.ofNat (k p.1) : BitSeq U) p.2 := ofNat_bits_ofBits hk
  have bKA : PolyTime fun p : α × ℕ => (BitSeq.ofNat (k p.1 + a p.1) : BitSeq U) p.2 :=
    ofNat_bits_ofBits (c := fun ξ => k ξ + a ξ) hka
  have hXa : PolyTime fun p : α × ℕ => uadd (X p.1) (BitSeq.ofNat (a p.1)) p.2 :=
    uadd_polyTime (X := fun p : α × ℕ => X p.1) (OpsMulCert.bits_reindex hX)
      (OpsMulCert.bits_reindex (F := fun ξ => (BitSeq.ofNat (a ξ) : BitSeq U)) bA) (by fun_prop)
  have h1 : PolyTime fun ξ => ultConstHighLaw.gen τ U (X ξ) (n ξ - 2) (k ξ) (n ξ) :=
    ultConstHighLaw.gen_polyTime_ofBits τ hX (by fun_prop) hk hn
  have h2 : PolyTime fun ξ => ultConstHighLaw.gen τ U (uadd (X ξ) (BitSeq.ofNat (a ξ))) (n ξ - 2)
      (k ξ + a ξ) (n ξ) := ultConstHighLaw.gen_polyTime_ofBits τ hXa (by fun_prop) hka hn
  have h3 : PolyTime fun ξ => uaddHighLaw.gen τ (carryRecGen τ) U (X ξ) (BitSeq.ofNat (a ξ))
      (n ξ - 2) (n ξ) := uaddHighLaw.gen_polyTime_rec τ hX bA (by fun_prop) hn
  have h4 : PolyTime fun ξ => ultAddConstLaw.gen τ U (X ξ) (k ξ) (a ξ) (n ξ) :=
    ultAddConstLaw.gen_polyTime_ofBits τ hX hk ha hn
  have h5 : PolyTime fun ξ => (uadd (X ξ) (BitSeq.ofNat (a ξ))).zeroSeqs (n ξ - 2 + 1) (n ξ) :=
    zeroSeqs_polyTime hXa (by fun_prop) hn
  have h6 : PolyTime fun ξ => ult (X ξ) (BitSeq.ofNat (k ξ)) (n ξ) := ult_polyTime hX bK hn
  have h7 : PolyTime fun ξ => ult (uadd (X ξ) (BitSeq.ofNat (a ξ))) (BitSeq.ofNat (k ξ + a ξ))
      (n ξ) := ult_polyTime hXa bKA hn
  have h8 : PolyTime fun ξ => (List.range' (n ξ - 2) (n ξ - (n ξ - 2))).map fun i =>
      zero_congr.gen U bot (BitSeq.ofNat (a ξ) i) (rule₀Le.gen ([bot] ⟹ [])) := by
    have hz : PolyTime fun p : α × ℕ => zero_congr.gen U bot (BitSeq.ofNat (a p.1) p.2)
        (rule₀Le.gen ([bot] ⟹ [])) := by fun_prop
    exact PolyTime.map hz (by fun_prop)
  clear hk ha hka
  bitseq_cert2 [reconUltConst_uadd.gen, reconUltConst_uadd.pack]

/-- Certificate of `selSum_cons.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:selsum-cons-gen-poly-time"
  (statement := /-- The generator of `selSum\_cons` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem selSum_cons.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {b k : α → ℕ}
    {w : α → ℕ → ℕ} {ρ : α → ℕ → Formula U} {Xs : α → List (BitSeq U)} {b₀ n : α → ℕ}
    {π₁ : α → ℕ → Derivation U} (hb : PolyTime b) (hk : PolyTime k)
    (hw : PolyTime fun p : α × ℕ => w p.1 p.2) (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hb₀ : PolyTime b₀)
    (hn : PolyTime n) (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => selSum_cons.gen τ (carryRecGen τ) U (b ξ) (k ξ) (w ξ) (ρ ξ) (Xs ξ) (b₀ ξ) (n ξ)
        (π₁ ξ)) := by
  have hS : PolyTime fun p : α × ℕ => usumB (b p.1) (Xs p.1) p.2 :=
    OpsMulCert.usumB_bits hb hpow_b hXs
  have hS' : PolyTime fun p : α × ℕ =>
      usumB (b p.1) (selSeq (k p.1) (w p.1) (ρ p.1) :: Xs p.1) p.2 :=
    OpsMulCert.usumB_bits (Xs := fun ξ => selSeq (k ξ) (w ξ) (ρ ξ) :: Xs ξ) hb hpow_b
      (rows_cons (X := fun p : α × ℕ => selSeq (k p.1) (w p.1) (ρ p.1))
        (Xs := fun p : α × ℕ => Xs p.1) (by fun_prop)
        (OpsSumCert.rows_comp (g := fun q : α × ℕ => q.1) hXs (by fun_prop)) (by fun_prop))
  have hU1 : PolyTime fun p : α × ℕ =>
      uadd (usumB (b p.1) (Xs p.1)) (selSeq (k p.1) (w p.1) (ρ p.1)) p.2 :=
    uadd_polyTime (X := fun p : α × ℕ => usumB (b p.1) (Xs p.1))
      (OpsMulCert.bits_reindex (F := fun ξ => usumB (b ξ) (Xs ξ)) hS) (by fun_prop) (by fun_prop)
  have hU2 : PolyTime fun p : α × ℕ =>
      uadd (usumB (b p.1) (Xs p.1)) (BitSeq.ofNat (w p.1 (b₀ p.1))) p.2 :=
    uadd_polyTime (X := fun p : α × ℕ => usumB (b p.1) (Xs p.1))
      (OpsMulCert.bits_reindex (F := fun ξ => usumB (b ξ) (Xs ξ)) hS) (by fun_prop) (by fun_prop)
  have hC : PolyTime fun ξ => usumConsLaw.gen τ (carryRecGen τ) U (b ξ)
      (selSeq (k ξ) (w ξ) (ρ ξ)) (Xs ξ) (n ξ) := by
    fun_prop
  have hG : PolyTime fun ξ => uaddCongr.gen τ (carryRecGen τ) U (usumB (b ξ) (Xs ξ))
      (usumB (b ξ) (Xs ξ)) (selSeq (k ξ) (w ξ) (ρ ξ)) (BitSeq.ofNat (w ξ (b₀ ξ))) (n ξ)
      ((List.range (n ξ)).flatMap fun i =>
        [ax.gen (usumB (b ξ) (Xs ξ) i), ax.gen (usumB (b ξ) (Xs ξ) i)])
      (eqSeqsSelSeqOfNat.gen (ρ ξ) (k ξ) (b₀ ξ) (w ξ) (n ξ) (π₁ ξ)) := by
    fun_prop
  bitseq_cert2 [selSum_cons.gen, selSum_cons.pack]

/-- Certificate of `reconUltConst_uadd.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:reconultconst-uadd-gen-poly-time"
  (statement := /-- The generator of `reconUltConst\_uadd` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUltConst_uadd.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {X : α → BitSeq U} {k a n : α → ℕ} {π₁ : α → Derivation U}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hk : PolyTime k) (ha : PolyTime a) (hn : PolyTime n)
    (hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => reconUltConst_uadd.gen τ (carryRecGen τ) U (X ξ) (k ξ) (a ξ) (n ξ) (π₁ ξ)) :=
      by
  have hXa : PolyTime fun p : α × ℕ => uadd (X p.1) (BitSeq.ofNat (a p.1)) p.2 := by fun_prop
  have h1 : PolyTime fun ξ => ultConstHighLaw.gen τ U (X ξ) (n ξ - 2) (k ξ) (n ξ) := by fun_prop
  have h2 : PolyTime fun ξ => ultConstHighLaw.gen τ U (uadd (X ξ) (BitSeq.ofNat (a ξ))) (n ξ - 2)
      (k ξ + a ξ) (n ξ) := by fun_prop
  have h3 : PolyTime fun ξ => uaddHighLaw.gen τ (carryRecGen τ) U (X ξ) (BitSeq.ofNat (a ξ))
      (n ξ - 2) (n ξ) := by fun_prop
  have h4 : PolyTime fun ξ => ultAddConstLaw.gen τ U (X ξ) (k ξ) (a ξ) (n ξ) := by fun_prop
  have h5 : PolyTime fun ξ => (uadd (X ξ) (BitSeq.ofNat (a ξ))).zeroSeqs (n ξ - 2 + 1) (n ξ) := by
    fun_prop
  have h6 : PolyTime fun ξ => ult (X ξ) (BitSeq.ofNat (k ξ)) (n ξ) := by fun_prop
  have h7 : PolyTime fun ξ => ult (uadd (X ξ) (BitSeq.ofNat (a ξ))) (BitSeq.ofNat (k ξ + a ξ))
      (n ξ) := by fun_prop
  have h8 : PolyTime fun ξ => (List.range' (n ξ - 2) (n ξ - (n ξ - 2))).map fun i =>
      zero_congr.gen U bot (BitSeq.ofNat (a ξ) i) (rule₀Le.gen ([bot] ⟹ [])) := by fun_prop
  bitseq_cert2 [reconUltConst_uadd.gen, reconUltConst_uadd.pack]

omit [DecidableEq U] in
/-- Certificate of `count_iff_ofNat.gen` with the constant read only through the digit at the
position. -/
theorem count_iff_ofNat.gen_polyTime_ofBits {F : α → Formula U} {c i : α → ℕ}
    {π : α → Derivation U} (hF : PolyTime F) (hb : PolyTime fun x => (c x).testBit (i x))
    (hπ : PolyTime π) :
    PolyTime fun x => count_iff_ofNat.gen (F x) (c x) (i x) (π x) := by
  have h : PolyTime fun x => bif (c x).testBit (i x) then
      [weakenLe.gen [] [(Formula.top : Formula U)] [F x] [Formula.top]
          (thrZero.gen ([] : List (Formula U))),
        weakenLe.gen [] [F x] [Formula.top] [F x] (π x)]
    else
      [weakenLe.gen [F x] [] [F x] [(Formula.bot : Formula U)] (π x),
        weakenLe.gen [(Formula.bot : Formula U)] [] [Formula.bot] [F x]
          (rule₀Le.gen ([(Formula.bot : Formula U)] ⟹ []))] := by
    fun_prop
  refine h.congr fun x => ?_
  simp only [count_iff_ofNat.gen, tallyVal_ofNat_true.gen, tallyVal_ofNat_false.gen,
    BitSeq.ofNat]
  cases (c x).testBit (i x) <;> rfl

/-- Certificate of `eqSeqsSelSeqOfNat.gen` with the table `w` given by its binary digits. -/
theorem eqSeqsSelSeqOfNat.gen_polyTime_ofBits {ρ : α → ℕ → Formula U} {k b n : α → ℕ}
    {w : α → ℕ → ℕ} {σ : α → ℕ → Derivation U} (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hk : PolyTime k) (hb : PolyTime b)
    (hw : PolyTime fun p : α × ℕ × ℕ => (w p.1 p.2.1).testBit p.2.2)
    (hn : PolyTime n) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun x => eqSeqsSelSeqOfNat.gen (ρ x) (k x) (b x) (w x) (n x) (σ x) := by
  have hw' : PolyTime fun p : (α × ℕ) × ℕ × ℕ => (w p.1.1 p.2.1).testBit p.2.2 :=
    PolyTime.comp (f := fun p : α × ℕ × ℕ => (w p.1 p.2.1).testBit p.2.2)
      (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) hw (by fun_prop)
  have hV : PolyTime fun q : α × ℕ => selSeq (k q.1) (w q.1) var q.2 :=
    selSeq_polyTime_ofBits (k := fun q : α × ℕ => k q.1) (w := fun q : α × ℕ => w q.1)
      (ρ := fun (_ : α × ℕ) r => (var r : Formula ℕ)) (by fun_prop) hw' (by fun_prop)
      (by fun_prop)
  have hS : PolyTime fun q : α × ℕ => selSeq (k q.1) (w q.1) (ρ q.1) q.2 :=
    selSeq_polyTime_ofBits (k := fun q : α × ℕ => k q.1) (w := fun q : α × ℕ => w q.1)
      (ρ := fun (q : α × ℕ) r => ρ q.1 r) (by fun_prop) hw'
      (PolyTime.comp (f := fun p : α × ℕ => ρ p.1 p.2)
        (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) hρ (by fun_prop)) (by fun_prop)
  have hD : PolyTime fun q : α × ℕ => decSeqSubst.gen (fun r => r = b q.1) (ρ q.1)
      (selSeq (k q.1) (w q.1) var q.2) (σ q.1) :=
    decSeqSubst.gen_polyTime (τ := fun (q : α × ℕ) r => r = b q.1)
      (PTK.LawCalcIndCert.decide_natEq_polyTime (by fun_prop) (by fun_prop)) (by fun_prop) hV
      (by fun_prop)
  have hC : PolyTime fun q : α × ℕ => count_iff_ofNat.gen (selSeq (k q.1) (w q.1) (ρ q.1) q.2)
      (w q.1 (b q.1)) q.2 (decSeqSubst.gen (fun r => r = b q.1) (ρ q.1)
        (selSeq (k q.1) (w q.1) var q.2) (σ q.1)) :=
    count_iff_ofNat.gen_polyTime_ofBits hS
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => (w p.1 p.2.1).testBit p.2.2)
        (g := fun q : α × ℕ => (q.1, b q.1, q.2)) hw (by fun_prop)) hD
  delta eqSeqsSelSeqOfNat.gen eqSeqsSelSeqOfNat.pack
  dsimp only
  exact PolyTime.flatMap hC (by fun_prop)

/-- Certificate of `selSum_cons.gen` with the table `w` given by its binary digits. -/
theorem selSum_cons.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {b k : α → ℕ} {w : α → ℕ → ℕ} {ρ : α → ℕ → Formula U} {Xs : α → List (BitSeq U)}
    {b₀ n : α → ℕ} {π₁ : α → ℕ → Derivation U} (hb : PolyTime b) (hk : PolyTime k)
    (hw : PolyTime fun p : α × ℕ × ℕ => (w p.1 p.2.1).testBit p.2.2)
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hb₀ : PolyTime b₀)
    (hn : PolyTime n) (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => selSum_cons.gen τ (carryRecGen τ) U (b ξ) (k ξ) (w ξ) (ρ ξ) (Xs ξ) (b₀ ξ) (n ξ)
        (π₁ ξ)) := by
  have hsel : PolyTime fun p : α × ℕ => selSeq (k p.1) (w p.1) (ρ p.1) p.2 :=
    selSeq_polyTime_ofBits (k := fun q : α × ℕ => k q.1) (w := fun q : α × ℕ => w q.1)
      (ρ := fun (q : α × ℕ) r => ρ q.1 r) (by fun_prop)
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => (w p.1 p.2.1).testBit p.2.2)
        (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) hw (by fun_prop))
      (PolyTime.comp (f := fun p : α × ℕ => ρ p.1 p.2)
        (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) hρ (by fun_prop)) (by fun_prop)
  have hwb : PolyTime fun p : α × ℕ => (w p.1 (b₀ p.1)).testBit p.2 :=
    PolyTime.comp (f := fun p : α × ℕ × ℕ => (w p.1 p.2.1).testBit p.2.2)
      (g := fun p : α × ℕ => (p.1, b₀ p.1, p.2)) hw (by fun_prop)
  have hC0 : PolyTime fun p : α × ℕ => (BitSeq.ofNat (w p.1 (b₀ p.1)) : BitSeq U) p.2 :=
    ofNat_bits_ofBits (c := fun ξ => w ξ (b₀ ξ)) hwb
  have hS : PolyTime fun p : α × ℕ => usumB (b p.1) (Xs p.1) p.2 :=
    OpsMulCert.usumB_bits hb hpow_b hXs
  have hS' : PolyTime fun p : α × ℕ =>
      usumB (b p.1) (selSeq (k p.1) (w p.1) (ρ p.1) :: Xs p.1) p.2 :=
    OpsMulCert.usumB_bits (Xs := fun ξ => selSeq (k ξ) (w ξ) (ρ ξ) :: Xs ξ) hb hpow_b
      (rows_cons (X := fun p : α × ℕ => selSeq (k p.1) (w p.1) (ρ p.1))
        (Xs := fun p : α × ℕ => Xs p.1)
        (OpsMulCert.bits_reindex (F := fun ξ => selSeq (k ξ) (w ξ) (ρ ξ)) hsel)
        (OpsSumCert.rows_comp (g := fun q : α × ℕ => q.1) hXs (by fun_prop)) (by fun_prop))
  have hU1 : PolyTime fun p : α × ℕ =>
      uadd (usumB (b p.1) (Xs p.1)) (selSeq (k p.1) (w p.1) (ρ p.1)) p.2 :=
    uadd_polyTime (X := fun p : α × ℕ => usumB (b p.1) (Xs p.1))
      (OpsMulCert.bits_reindex (F := fun ξ => usumB (b ξ) (Xs ξ)) hS)
      (OpsMulCert.bits_reindex (F := fun ξ => selSeq (k ξ) (w ξ) (ρ ξ)) hsel) (by fun_prop)
  have hU2 : PolyTime fun p : α × ℕ =>
      uadd (usumB (b p.1) (Xs p.1)) (BitSeq.ofNat (w p.1 (b₀ p.1))) p.2 :=
    uadd_polyTime (X := fun p : α × ℕ => usumB (b p.1) (Xs p.1))
      (OpsMulCert.bits_reindex (F := fun ξ => usumB (b ξ) (Xs ξ)) hS)
      (OpsMulCert.bits_reindex (F := fun ξ => (BitSeq.ofNat (w ξ (b₀ ξ)) : BitSeq U)) hC0)
      (by fun_prop)
  have hC : PolyTime fun ξ => usumConsLaw.gen τ (carryRecGen τ) U (b ξ)
      (selSeq (k ξ) (w ξ) (ρ ξ)) (Xs ξ) (n ξ) :=
    usumConsLaw.gen_polyTime τ hb hsel hXs hn hpow_b
  have hE : PolyTime fun ξ => eqSeqsSelSeqOfNat.gen (ρ ξ) (k ξ) (b₀ ξ) (w ξ) (n ξ) (π₁ ξ) :=
    eqSeqsSelSeqOfNat.gen_polyTime_ofBits hρ hk hb₀ hw hn hπ₁
  have hG : PolyTime fun ξ => uaddCongr.gen τ (carryRecGen τ) U (usumB (b ξ) (Xs ξ))
      (usumB (b ξ) (Xs ξ)) (selSeq (k ξ) (w ξ) (ρ ξ)) (BitSeq.ofNat (w ξ (b₀ ξ))) (n ξ)
      ((List.range (n ξ)).flatMap fun i =>
        [ax.gen (usumB (b ξ) (Xs ξ) i), ax.gen (usumB (b ξ) (Xs ξ) i)])
      (eqSeqsSelSeqOfNat.gen (ρ ξ) (k ξ) (b₀ ξ) (w ξ) (n ξ) (π₁ ξ)) :=
    uaddCongr.gen_polyTime_rec τ hS hS hsel hC0 hn (by fun_prop) hE
  bitseq_cert2 [selSum_cons.gen, selSum_cons.pack]

/-- Certificate of `ultConstMonoLaw.gen` with the constants given by their binary digits. -/
theorem ultConstMonoLaw.gen_polyTime_ofBits (τ : TautFam) {X : α → BitSeq U} {a a' n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2)
    (ha' : PolyTime fun p : α × ℕ => (a' p.1).testBit p.2) (hn : PolyTime n) :
    PolyTime (fun ξ => ultConstMonoLaw.gen τ U (X ξ) (a ξ) (a' ξ) (n ξ)) := by
  simp only [ultConstMonoLaw.gen, ultConstMonoLaw.pack, ultConstMonoDir_closed, ofNat_eq_cond]
  obtain ⟨kb, hkb⟩ : ∃ kb : α → ℕ → Bool, kb = fun ξ => (a' ξ).testBit := ⟨_, rfl⟩
  obtain ⟨ab, hab⟩ : ∃ ab : α → ℕ → Bool, ab = fun ξ => (a ξ).testBit := ⟨_, rfl⟩
  have ek : ∀ ξ, (a' ξ).testBit = kb ξ := fun ξ => by rw [hkb]
  have ea : ∀ ξ, (a ξ).testBit = ab ξ := fun ξ => by rw [hab]
  have hk' : PolyTime fun p : α × ℕ => kb p.1 p.2 := by rw [hkb]; exact ha'
  have ha'' : PolyTime fun p : α × ℕ => ab p.1 p.2 := by rw [hab]; exact ha
  simp only [ek, ea]
  clear ek hkb ha' ea hab ha
  bitseq_cert2

omit [HasCode U] [DecidableEq U] in
/-- The chain of suffixes of a list. -/
@[fun_prop] private theorem reconSuffix_polyTime {l : α → List ℕ} {t : α → ℕ} (hl : PolyTime l)
    (ht : PolyTime t) : PolyTime fun x => reconSuffix (l x) (t x) := by
  unfold reconSuffix
  fun_prop

omit [DecidableEq U] in
/-- The bits of the selected constants of a basis, over (input, modulus, position). -/
private theorem crtSel_bits [PolyTimeCRTData] {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U}
    (hqs : PolyTime qs) (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) :
    PolyTime fun x : α × ℕ × ℕ =>
      selSeq x.2.1 (CRT.crtMul (qs x.1) x.2.1) (ρ x.1 x.2.1) x.2.2 :=
  selSeq_polyTime_ofBits (k := fun x : α × ℕ × ℕ => x.2.1)
    (w := fun x : α × ℕ × ℕ => CRT.crtMul (qs x.1) x.2.1) (ρ := fun x => ρ x.1 x.2.1)
    (by fun_prop) (by fun_prop)
    (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
      (g := fun p : (α × ℕ × ℕ) × ℕ => (p.1.1, p.1.2.1, p.2)) hρ (by fun_prop)) (by fun_prop)

omit [DecidableEq U] in
/-- The rows of the selected constants of a list of moduli. -/
private theorem crtSel_rows [PolyTimeCRTData] {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U}
    {Ys : α → List ℕ} (hqs : PolyTime qs) (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
    (hYs : PolyTime Ys) :
    PolyTime fun p : α × ℕ =>
      ((Ys p.1).map fun q => selSeq q (CRT.crtMul (qs p.1) q) (ρ p.1 q)).map fun X => X p.2 := by
  have h' : PolyTime fun p : α × ℕ =>
      (Ys p.1).map fun q => selSeq q (CRT.crtMul (qs p.1) q) (ρ p.1 q) p.2 :=
    PolyTime.map (f := fun (p : α × ℕ) q => selSeq q (CRT.crtMul (qs p.1) q) (ρ p.1 q) p.2)
      (PolyTime.comp (f := fun x : α × ℕ × ℕ =>
          selSeq x.2.1 (CRT.crtMul (qs x.1) x.2.1) (ρ x.1 x.2.1) x.2.2)
        (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2, r.1.2)) (crtSel_bits hqs hρ) (by fun_prop))
      (by fun_prop)
  exact h'.congr fun p => by simp only [List.map_map, Function.comp_def]

set_option maxHeartbeats 400000 in
-- The generator is large (an unrolled induction with a case distinction per step).
/-- Certificate of `selSum_ult.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). The multiples `m * (Q - 1)` of the product `Q` of the basis less one are of
exponential value: their binary digits are a field of the data `PolyTimeCRTData`
(`mulPredProdBit`, `crtData_mulPredProd_bits`). -/
@[fun_prop, blueprint "uni:selsum-ult-gen-poly-time"
  (statement := /-- The generator of `selSum\_ult` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem selSum_ult.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {qs : α → List ℕ}
    {ρ : α → ℕ → ℕ → Formula U} {L : α → List ℕ} {n : α → ℕ} {hs : α → List (Sequent U)}
    {π₁ : α → ℕ → List (Derivation U)} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) (hL : PolyTime L) (hn : PolyTime n)
    (hhs : PolyTime hs) (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2)
    (_hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (_hq1_L : ∀ ξ, ∀ q ∈ L ξ, 1 ≤ q) :
    PolyTime (fun ξ => selSum_ult.gen τ (carryRecGen τ) U (qs ξ) (ρ ξ) (L ξ) (n ξ) (hs ξ) (π₁ ξ)) :=
      by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  /- Digits of the numbers of exponential value, over (input, multiplier, position). -/
  have d0 : PolyTime fun p : (α × ℕ) × ℕ => (p.1.2 * ((qs p.1.1).prod - 1)).testBit p.2 :=
    PolyTime.comp (f := fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2)
      (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) hmQ (by fun_prop)
  have d1 : PolyTime fun p : (α × ℕ) × ℕ =>
      (p.1.2 * ((qs p.1.1).prod - 1) + 1).testBit p.2 :=
    testBit_add_polyTime_ofBits (a := fun y : α × ℕ => y.2 * ((qs y.1).prod - 1))
      (k := fun _ => 1) d0 (by fun_prop)
  have dQ : PolyTime fun p : (α × ℕ) × ℕ => ((qs p.1.1).prod - 1).testBit p.2 :=
    (PolyTime.comp (f := fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2)
      (g := fun p : (α × ℕ) × ℕ => (p.1.1, 1, p.2)) hmQ (by fun_prop)).congr fun p => by
        simp only [one_mul]
  have d2 : PolyTime fun p : (α × ℕ) × ℕ =>
      (p.1.2 * ((qs p.1.1).prod - 1) + 1 + ((qs p.1.1).prod - 1)).testBit p.2 :=
    testBit_add_polyTime_ofBits (a := fun y : α × ℕ => y.2 * ((qs y.1).prod - 1) + 1)
      (k := fun y => (qs y.1).prod - 1) d1 dQ
  have d3 : PolyTime fun p : (α × ℕ × ℕ × ℕ) × ℕ =>
      (p.1.2.1 * ((qs p.1.1).prod - 1) + 1 + CRT.crtMul (qs p.1.1) p.1.2.2.1 p.1.2.2.2).testBit
        p.2 :=
    testBit_add_polyTime_ofBits (a := fun y : α × ℕ × ℕ × ℕ => y.2.1 * ((qs y.1).prod - 1) + 1)
      (k := fun y => CRT.crtMul (qs y.1) y.2.2.1 y.2.2.2)
      (PolyTime.comp (f := fun p : (α × ℕ) × ℕ => (p.1.2 * ((qs p.1.1).prod - 1) + 1).testBit p.2)
        (g := fun p : (α × ℕ × ℕ × ℕ) × ℕ => ((p.1.1, p.1.2.1), p.2)) d1 (by fun_prop))
      (by fun_prop)
  /- The bits of the constants and of the sums of selected constants. -/
  have b1 : PolyTime fun x : α × ℕ × ℕ =>
      (BitSeq.ofNat (x.2.1 * ((qs x.1).prod - 1) + 1) : BitSeq U) x.2.2 :=
    ofNat_polyTime_ofBits (c := fun x : α × ℕ × ℕ => x.2.1 * ((qs x.1).prod - 1) + 1)
      (PolyTime.comp (f := fun p : (α × ℕ) × ℕ => (p.1.2 * ((qs p.1.1).prod - 1) + 1).testBit p.2)
        (g := fun p : (α × ℕ × ℕ) × ℕ => ((p.1.1, p.1.2.1), p.2)) d1 (by fun_prop))
      (by fun_prop)
  have b2 : PolyTime fun x : α × ℕ × ℕ =>
      (BitSeq.ofNat (x.2.1 * ((qs x.1).prod - 1) + 1 + ((qs x.1).prod - 1)) : BitSeq U) x.2.2 :=
    ofNat_polyTime_ofBits
      (c := fun x : α × ℕ × ℕ => x.2.1 * ((qs x.1).prod - 1) + 1 + ((qs x.1).prod - 1))
      (PolyTime.comp (f := fun p : (α × ℕ) × ℕ =>
          (p.1.2 * ((qs p.1.1).prod - 1) + 1 + ((qs p.1.1).prod - 1)).testBit p.2)
        (g := fun p : (α × ℕ × ℕ) × ℕ => ((p.1.1, p.1.2.1), p.2)) d2 (by fun_prop))
      (by fun_prop)
  have b3 : PolyTime fun x : α × ℕ × ℕ × ℕ × ℕ =>
      (BitSeq.ofNat (x.2.1 * ((qs x.1).prod - 1) + 1 + CRT.crtMul (qs x.1) x.2.2.1 x.2.2.2.1) :
        BitSeq U) x.2.2.2.2 :=
    ofNat_polyTime_ofBits (c := fun x : α × ℕ × ℕ × ℕ × ℕ =>
        x.2.1 * ((qs x.1).prod - 1) + 1 + CRT.crtMul (qs x.1) x.2.2.1 x.2.2.2.1)
      (PolyTime.comp (f := fun p : (α × ℕ × ℕ × ℕ) × ℕ =>
          (p.1.2.1 * ((qs p.1.1).prod - 1) + 1 + CRT.crtMul (qs p.1.1) p.1.2.2.1
            p.1.2.2.2).testBit p.2)
        (g := fun p : (α × ℕ × ℕ × ℕ × ℕ) × ℕ =>
          ((p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1), p.2)) d3 (by fun_prop))
      (by fun_prop)
  have b4 : PolyTime fun x : α × ℕ × ℕ × ℕ =>
      (BitSeq.ofNat (CRT.crtMul (qs x.1) x.2.1 x.2.2.1) : BitSeq U) x.2.2.2 :=
    ofNat_polyTime_ofBits (by fun_prop) (by fun_prop)
  have bA : PolyTime fun x : α × List ℕ × ℕ => usumB (sumBlock (qs x.1).length)
      (x.2.1.map fun p => selSeq p (CRT.crtMul (qs x.1) p) (ρ x.1 p)) x.2.2 :=
    (OpsMulCert.usumB_bits (b := fun y : α × List ℕ => sumBlock (qs y.1).length)
      (Xs := fun y : α × List ℕ => y.2.map fun p => selSeq p (CRT.crtMul (qs y.1) p) (ρ y.1 p))
      (by fun_prop) (by fun_prop)
      (crtSel_rows (qs := fun y : α × List ℕ => qs y.1) (ρ := fun y => ρ y.1)
        (Ys := fun y : α × List ℕ => y.2) (by fun_prop)
        (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
          (g := fun p : (α × List ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) hρ (by fun_prop))
        (by fun_prop))).comp (g := fun x : α × List ℕ × ℕ => ((x.1, x.2.1), x.2.2))
      (by fun_prop)
  /- The callees that read numbers of exponential value, at (input, step, residue). -/
  have xA : PolyTime fun q : (α × ℕ × ℕ) × ℕ => usumB (sumBlock (qs q.1.1).length)
      ((reconSuffix (L q.1.1) q.1.2.1).map fun p => selSeq p (CRT.crtMul (qs q.1.1) p)
        (ρ q.1.1 p)) q.2 :=
    bA.comp (g := fun q : (α × ℕ × ℕ) × ℕ => (q.1.1, reconSuffix (L q.1.1) q.1.2.1, q.2))
      (by fun_prop)
  have xK : PolyTime fun q : (α × ℕ × ℕ) × ℕ => (BitSeq.ofNat
      ((reconSuffix (L q.1.1) q.1.2.1).length * ((qs q.1.1).prod - 1) + 1) : BitSeq U) q.2 :=
    b1.comp (g := fun q : (α × ℕ × ℕ) × ℕ =>
      (q.1.1, (reconSuffix (L q.1.1) q.1.2.1).length, q.2)) (by fun_prop)
  have xC : PolyTime fun q : (α × ℕ × ℕ) × ℕ => (BitSeq.ofNat (CRT.crtMul (qs q.1.1)
      ((reconSuffix (L q.1.1) (q.1.2.1 + 1)).headD default) q.1.2.2) : BitSeq U) q.2 :=
    b4.comp (g := fun q : (α × ℕ × ℕ) × ℕ =>
      (q.1.1, (reconSuffix (L q.1.1) (q.1.2.1 + 1)).headD default, q.1.2.2, q.2)) (by fun_prop)
  have uK : PolyTime fun p : α × ℕ × ℕ => ult (usumB (sumBlock (qs p.1).length)
      ((reconSuffix (L p.1) p.2.1).map fun p' => selSeq p' (CRT.crtMul (qs p.1) p') (ρ p.1 p')))
      (BitSeq.ofNat ((reconSuffix (L p.1) p.2.1).length * ((qs p.1).prod - 1) + 1)) (n p.1) :=
    ult_polyTime xA xK (by fun_prop)
  have H1 : PolyTime fun p : α × ℕ × ℕ => reconUltConst_uadd.gen τ (carryRecGen τ) U
      (usumB (sumBlock (qs p.1).length)
        ((reconSuffix (L p.1) p.2.1).map fun p' => selSeq p' (CRT.crtMul (qs p.1) p') (ρ p.1 p')))
      ((reconSuffix (L p.1) p.2.1).length * ((qs p.1).prod - 1) + 1)
      (CRT.crtMul (qs p.1) ((reconSuffix (L p.1) (p.2.1 + 1)).headD default) p.2.2) (n p.1)
      (hypLe.gen ([] ⟹ [ult (usumB (sumBlock (qs p.1).length)
        ((reconSuffix (L p.1) p.2.1).map fun p' => selSeq p' (CRT.crtMul (qs p.1) p') (ρ p.1 p')))
        (BitSeq.ofNat ((reconSuffix (L p.1) p.2.1).length * ((qs p.1).prod - 1) + 1))
        (n p.1)])) :=
    reconUltConst_uadd.gen_polyTime_ofBits τ xA
      (d1.comp (g := fun q : (α × ℕ × ℕ) × ℕ =>
        ((q.1.1, (reconSuffix (L q.1.1) q.1.2.1).length), q.2)) (by fun_prop))
      (CRT.crtMul_testBit_polyTime (qs := fun q : (α × ℕ × ℕ) × ℕ => qs q.1.1)
        (q := fun q => (reconSuffix (L q.1.1) (q.1.2.1 + 1)).headD default)
        (k := fun q => q.1.2.2) (i := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)) (by fun_prop)
      (PolyTime.comp (f := fun A : Formula U => hypLe.gen ([] ⟹ [A])) (by fun_prop) uK)
  have xU : PolyTime fun q : (α × ℕ × ℕ) × ℕ => uadd (usumB (sumBlock (qs q.1.1).length)
      ((reconSuffix (L q.1.1) q.1.2.1).map fun p => selSeq p (CRT.crtMul (qs q.1.1) p)
        (ρ q.1.1 p))) (BitSeq.ofNat (CRT.crtMul (qs q.1.1)
          ((reconSuffix (L q.1.1) (q.1.2.1 + 1)).headD default) q.1.2.2)) q.2 :=
    uadd_polyTime
      (OpsMulCert.bits_reindex (F := fun p : α × ℕ × ℕ => usumB (sumBlock (qs p.1).length)
        ((reconSuffix (L p.1) p.2.1).map fun p' => selSeq p' (CRT.crtMul (qs p.1) p') (ρ p.1 p')))
        xA)
      (OpsMulCert.bits_reindex (F := fun p : α × ℕ × ℕ => (BitSeq.ofNat (CRT.crtMul (qs p.1)
        ((reconSuffix (L p.1) (p.2.1 + 1)).headD default) p.2.2) : BitSeq U)) xC) (by fun_prop)
  have H2 : PolyTime fun p : α × ℕ × ℕ => ultConstMonoLaw.gen τ U
      (uadd (usumB (sumBlock (qs p.1).length)
        ((reconSuffix (L p.1) p.2.1).map fun p' => selSeq p' (CRT.crtMul (qs p.1) p') (ρ p.1 p')))
        (BitSeq.ofNat (CRT.crtMul (qs p.1) ((reconSuffix (L p.1) (p.2.1 + 1)).headD default)
          p.2.2)))
      ((reconSuffix (L p.1) p.2.1).length * ((qs p.1).prod - 1) + 1 +
        CRT.crtMul (qs p.1) ((reconSuffix (L p.1) (p.2.1 + 1)).headD default) p.2.2)
      ((reconSuffix (L p.1) p.2.1).length * ((qs p.1).prod - 1) + 1 + ((qs p.1).prod - 1))
      (n p.1) :=
    ultConstMonoLaw.gen_polyTime_ofBits τ xU
      (d3.comp (g := fun q : (α × ℕ × ℕ) × ℕ => ((q.1.1, (reconSuffix (L q.1.1) q.1.2.1).length,
        (reconSuffix (L q.1.1) (q.1.2.1 + 1)).headD default, q.1.2.2), q.2)) (by fun_prop))
      (d2.comp (g := fun q : (α × ℕ × ℕ) × ℕ =>
        ((q.1.1, (reconSuffix (L q.1.1) q.1.2.1).length), q.2)) (by fun_prop))
      (by fun_prop)
  have H3 : PolyTime fun p : α × ℕ × ℕ => selSum_cons.gen τ (carryRecGen τ) U
      (sumBlock (qs p.1).length) ((reconSuffix (L p.1) (p.2.1 + 1)).headD default)
      (CRT.crtMul (qs p.1) ((reconSuffix (L p.1) (p.2.1 + 1)).headD default))
      (ρ p.1 ((reconSuffix (L p.1) (p.2.1 + 1)).headD default))
      ((reconSuffix (L p.1) p.2.1).map fun p' => selSeq p' (CRT.crtMul (qs p.1) p') (ρ p.1 p'))
      p.2.2 (n p.1)
      (oneHotCaseDecSeq.gen (ρ p.1 ((reconSuffix (L p.1) (p.2.1 + 1)).headD default))
        ((reconSuffix (L p.1) (p.2.1 + 1)).headD default)
        (π₁ p.1 ((reconSuffix (L p.1) (p.2.1 + 1)).headD default)) p.2.2) :=
    selSum_cons.gen_polyTime_ofBits τ (by fun_prop) (by fun_prop) (by fun_prop)
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
        (g := fun q : (α × ℕ × ℕ) × ℕ =>
          (q.1.1, (reconSuffix (L q.1.1) (q.1.2.1 + 1)).headD default, q.2)) hρ (by fun_prop))
      (crtSel_rows (qs := fun p : α × ℕ × ℕ => qs p.1) (ρ := fun p => ρ p.1)
        (Ys := fun p : α × ℕ × ℕ => reconSuffix (L p.1) p.2.1) (by fun_prop)
        (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
          (g := fun p : (α × ℕ × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) hρ (by fun_prop))
        (by fun_prop))
      (by fun_prop) (by fun_prop)
      (oneHotCaseDecSeq.gen_polyTime
        (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
          (g := fun q : ((α × ℕ × ℕ) × ℕ) × ℕ =>
            (q.1.1.1, (reconSuffix (L q.1.1.1) (q.1.1.2.1 + 1)).headD default, q.2)) hρ
          (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (by fun_prop)
  have H0 : PolyTime fun ξ => ultConstLowLaw.gen τ U
      (usumB (sumBlock (qs ξ).length) ([] : List (BitSeq U))) 0 (0 * ((qs ξ).prod - 1) + 1)
      (n ξ) := by
    simp only [zero_mul, zero_add]
    fun_prop
  have H0c : PolyTime fun ξ => (ultConstLowLaw
      (usumB (sumBlock (qs ξ).length) ([] : List (BitSeq U))) 0 (0 * ((qs ξ).prod - 1) + 1)
      (n ξ)).concl := by
    simp only [zero_mul, zero_add]
    exact OpsModCert.ultConstLowLaw_concl_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
  clear xA xK xC uK xU d0 d1 d2 d3 dQ
  /- The numbers of exponential value and the sums of selected constants made opaque. -/
  obtain ⟨A, hA⟩ : ∃ A : α → List ℕ → BitSeq U, A = fun ξ Ys => usumB (sumBlock (qs ξ).length)
      (Ys.map fun p => selSeq p (CRT.crtMul (qs ξ) p) (ρ ξ p)) := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : α → ℕ → BitSeq U, B1 = fun ξ m =>
      BitSeq.ofNat (m * ((qs ξ).prod - 1) + 1) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : α → ℕ → BitSeq U, B2 = fun ξ m =>
      BitSeq.ofNat (m * ((qs ξ).prod - 1) + 1 + ((qs ξ).prod - 1)) := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3 : α → ℕ → ℕ → ℕ → BitSeq U, B3 = fun ξ m p r =>
      BitSeq.ofNat (m * ((qs ξ).prod - 1) + 1 + CRT.crtMul (qs ξ) p r) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B4 : α → ℕ → ℕ → BitSeq U, B4 = fun ξ p r =>
      BitSeq.ofNat (CRT.crtMul (qs ξ) p r) := ⟨_, rfl⟩
  have eA : ∀ ξ Ys, usumB (sumBlock (qs ξ).length)
      (Ys.map fun p => selSeq p (CRT.crtMul (qs ξ) p) (ρ ξ p)) = A ξ Ys := fun ξ Ys => by rw [hA]
  have eA' : ∀ ξ P Ys, usumB (sumBlock (qs ξ).length)
      (selSeq P (CRT.crtMul (qs ξ) P) (ρ ξ P) ::
        Ys.map fun p => selSeq p (CRT.crtMul (qs ξ) p) (ρ ξ p)) = A ξ (P :: Ys) :=
    fun ξ P Ys => by subst hA; rfl
  have eB1 : ∀ ξ m, (BitSeq.ofNat (m * ((qs ξ).prod - 1) + 1) : BitSeq U) = B1 ξ m :=
    fun ξ m => by rw [hB1]
  have eB2 : ∀ ξ m, (BitSeq.ofNat (m * ((qs ξ).prod - 1) + 1 + ((qs ξ).prod - 1)) : BitSeq U) =
      B2 ξ m := fun ξ m => by rw [hB2]
  have eB3 : ∀ ξ m p r, (BitSeq.ofNat (m * ((qs ξ).prod - 1) + 1 + CRT.crtMul (qs ξ) p r) :
      BitSeq U) = B3 ξ m p r := fun ξ m p r => by rw [hB3]
  have eB4 : ∀ ξ p r, (BitSeq.ofNat (CRT.crtMul (qs ξ) p r) : BitSeq U) = B4 ξ p r :=
    fun ξ p r => by rw [hB4]
  clear hA hB1 hB2 hB3 hB4
  simp only [selSum_ult.gen, selSum_ult.pack]
  simp only [eA', eA, eB1, eB2, eB3, eB4] at b1 b2 b3 b4 bA H1 H2 H3 ⊢
  clear eA eA' eB1 eB2 eB3 eB4
  cert_params2
  have G4 : PolyTime fun p : α × ℕ × ℕ => iffSeqsSubstCongrFlat.gen
      (Sum.elim
        (A p.1 ((reconSuffix (L p.1) (p.2.1 + 1)).headD default :: reconSuffix (L p.1) p.2.1))
        (B2 p.1 (reconSuffix (L p.1) p.2.1).length))
      (Sum.elim (uadd (A p.1 (reconSuffix (L p.1) p.2.1))
          (B4 p.1 ((reconSuffix (L p.1) (p.2.1 + 1)).headD default) p.2.2))
        (B2 p.1 (reconSuffix (L p.1) p.2.1).length))
      (ult (fun i => var (Sum.inl i)) (fun i => var (Sum.inr i)) (n p.1))
      (Sum.elim (fun i₁ => List.take 2 (List.drop (2 * i₁) (H3_fn (p.1, p.2.1, p.2.2))))
        fun i₁ =>
        List.take 2 (List.drop (2 * i₁) ((List.range (n p.1)).flatMap fun i₂ =>
          [ax.gen (B2 p.1 (reconSuffix (L p.1) p.2.1).length i₂),
            ax.gen (B2 p.1 (reconSuffix (L p.1) p.2.1).length i₂)]))) := by
    have hθ : PolyTime fun q : (α × ℕ × ℕ) × (ℕ ⊕ ℕ) => Sum.elim
        (A q.1.1 ((reconSuffix (L q.1.1) (q.1.2.1 + 1)).headD default ::
          reconSuffix (L q.1.1) q.1.2.1))
        (B2 q.1.1 (reconSuffix (L q.1.1) q.1.2.1).length) q.2 :=
      PolyTime.sumElim (by fun_prop) (by fun_prop) (by fun_prop)
    have hθ' : PolyTime fun q : (α × ℕ × ℕ) × (ℕ ⊕ ℕ) => Sum.elim
        (uadd (A q.1.1 (reconSuffix (L q.1.1) q.1.2.1))
          (B4 q.1.1 ((reconSuffix (L q.1.1) (q.1.2.1 + 1)).headD default) q.1.2.2))
        (B2 q.1.1 (reconSuffix (L q.1.1) q.1.2.1).length) q.2 :=
      PolyTime.sumElim (by fun_prop) (by fun_prop) (by fun_prop)
    have h3 : PolyTime fun r : ((α × ℕ × ℕ) × (ℕ ⊕ ℕ)) × ℕ =>
        List.take 2 (List.drop (2 * r.2) (H3_fn (r.1.1.1, r.1.1.2.1, r.1.1.2.2))) := by
      have := H3.comp (g := fun r : ((α × ℕ × ℕ) × (ℕ ⊕ ℕ)) × ℕ =>
        (r.1.1.1, r.1.1.2.1, r.1.1.2.2)) (by fun_prop)
      fun_prop
    have hς : PolyTime fun q : (α × ℕ × ℕ) × (ℕ ⊕ ℕ) =>
        Sum.elim (fun i₁ => List.take 2 (List.drop (2 * i₁) (H3_fn (q.1.1, q.1.2.1, q.1.2.2))))
          (fun i₁ =>
          List.take 2 (List.drop (2 * i₁) ((List.range (n q.1.1)).flatMap fun i₂ =>
            [ax.gen (B2 q.1.1 (reconSuffix (L q.1.1) q.1.2.1).length i₂),
              ax.gen (B2 q.1.1 (reconSuffix (L q.1.1) q.1.2.1).length i₂)]))) q.2 :=
      PolyTime.sumElim (by fun_prop) h3 (by fun_prop)
    exact iffSeqsSubstCongrFlat.gen_polyTime hθ hθ' (by fun_prop) hς
  bitseq_cert2

/-- Certificate of `reconRangeMap_each.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:reconrangemap-each-gen-poly-time"
  (statement := /-- The generator of `reconRangeMap\_each` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.reconRangeMap_each.gen_polyTime {k : α → ℕ} {f : α → ℕ → Sequent U}
    {π₁ : α → ℕ → Derivation U} (_hk : PolyTime k) (_hf : PolyTime fun p : α × ℕ => f p.1 p.2)
    (_hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.reconRangeMap_each.gen U (k ξ) (f ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.reconRangeMap_each.gen,
    _root_.TC0SubExp.PTK.reconRangeMap_each.pack]

/-- Certificate of `reconResAddConst.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:reconresaddconst-gen-poly-time"
  (statement := /-- The generator of `reconResAddConst` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconResAddConst.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {X X' : α → BitSeq U} {P : α → Formula U} {a w n : α → ℕ} {π₁ : α → List (Derivation U)}
    {π₂ π₃ : α → Derivation U} (_hq : PolyTime q) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (_hP : PolyTime P) (_ha : PolyTime a)
    (_hw : PolyTime w) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂)
    (_hπ₃ : PolyTime π₃) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => reconResAddConst.gen τ (carryRecGen τ) U (q ξ) (X ξ) (X' ξ) (P ξ) (a ξ) (w ξ) (n ξ)
        (π₁ ξ) (π₂ ξ) (π₃ ξ)) := by
  bitseq_cert2 [reconResAddConst.gen, reconResAddConst.pack]

omit [PolyTimeFormulaModel] in
/-- The residue modulo `q` of the first `n` binary digits of a number, as the length of a list
built from the digits and the powers of two modulo `q` (a computation on the digits). -/
private theorem mod_two_pow_mod_eq (c n q : ℕ) : c % 2 ^ n % q =
    ((List.range n).flatMap fun t => List.range (bif c.testBit t then 2 ^ t % q else 0)).length
      % q := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.add_mod, ← ih,
      Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases h : c.testBit n <;> simp [h, Nat.add_mod]

/-- Certificate of `reconResAddConst.gen` with the constant `w` given by its binary digits. -/
theorem reconResAddConst.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {q : α → ℕ} {X X' : α → BitSeq U} {P : α → Formula U} {a w n : α → ℕ}
    {π₁ : α → List (Derivation U)} {π₂ π₃ : α → Derivation U} (hq : PolyTime q)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2)
    (hP : PolyTime P) (ha : PolyTime a) (hw : PolyTime fun p : α × ℕ => (w p.1).testBit p.2)
    (hn : PolyTime n) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) (hπ₃ : PolyTime π₃)
    (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => reconResAddConst.gen τ (carryRecGen τ) U (q ξ) (X ξ) (X' ξ) (P ξ) (a ξ) (w ξ) (n ξ)
        (π₁ ξ) (π₂ ξ) (π₃ ξ)) := by
  simp only [reconResAddConst.gen, reconResAddConst.pack, resOfNatLaw.gen, resOfNatLaw.pack,
    mod_two_pow_mod_eq]
  obtain ⟨Bw, hBw⟩ : ∃ Bw : α → BitSeq U, Bw = fun ξ => BitSeq.ofNat (w ξ) := ⟨_, rfl⟩
  obtain ⟨wb, hwb⟩ : ∃ wb : α → ℕ → Bool, wb = fun ξ => (w ξ).testBit := ⟨_, rfl⟩
  have eB : ∀ ξ, (BitSeq.ofNat (w ξ) : BitSeq U) = Bw ξ := fun ξ => by rw [hBw]
  have ew : ∀ ξ, (w ξ).testBit = wb ξ := fun ξ => by rw [hwb]
  have hB' : PolyTime fun p : α × ℕ => Bw p.1 p.2 := by
    rw [hBw]; exact ofNat_bits_ofBits hw
  have hw' : PolyTime fun p : α × ℕ => wb p.1 p.2 := by rw [hwb]; exact hw
  simp only [eB, ew]
  clear eB ew hBw hwb hw
  bitseq_cert2

omit [DecidableEq U] in
/-- The bits of the sum of the selected constants of a list of moduli, over (input, list,
position). -/
private theorem crtSum_bits [PolyTimeCRTData] {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U}
    (hqs : PolyTime qs) (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) :
    PolyTime fun x : α × List ℕ × ℕ => usumB (sumBlock (qs x.1).length)
      (x.2.1.map fun p => selSeq p (CRT.crtMul (qs x.1) p) (ρ x.1 p)) x.2.2 :=
  (OpsMulCert.usumB_bits (b := fun y : α × List ℕ => sumBlock (qs y.1).length)
    (Xs := fun y : α × List ℕ => y.2.map fun p => selSeq p (CRT.crtMul (qs y.1) p) (ρ y.1 p))
    (by fun_prop) (by fun_prop)
    (crtSel_rows (qs := fun y : α × List ℕ => qs y.1) (ρ := fun y => ρ y.1)
      (Ys := fun y : α × List ℕ => y.2) (by fun_prop)
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
        (g := fun p : (α × List ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) hρ (by fun_prop))
      (by fun_prop))).comp (g := fun x : α × List ℕ × ℕ => ((x.1, x.2.1), x.2.2))
    (by fun_prop)

/-- The step of the sum of the selected constants along the chain of suffixes of a list `Lf` of
moduli, at (input, step, residue). -/
private theorem selSum_cons_step_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U} {Lf : α → List ℕ} {n : α → ℕ}
    {π₁ : α → ℕ → List (Derivation U)} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) (hLf : PolyTime Lf) (hn : PolyTime n)
    (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime fun p : α × ℕ × ℕ => selSum_cons.gen τ (carryRecGen τ) U
      (sumBlock (qs p.1).length) ((reconSuffix (Lf p.1) (p.2.1 + 1)).headD default)
      (CRT.crtMul (qs p.1) ((reconSuffix (Lf p.1) (p.2.1 + 1)).headD default))
      (ρ p.1 ((reconSuffix (Lf p.1) (p.2.1 + 1)).headD default))
      ((reconSuffix (Lf p.1) p.2.1).map fun p' => selSeq p' (CRT.crtMul (qs p.1) p') (ρ p.1 p'))
      p.2.2 (n p.1)
      (oneHotCaseDecSeq.gen (ρ p.1 ((reconSuffix (Lf p.1) (p.2.1 + 1)).headD default))
        ((reconSuffix (Lf p.1) (p.2.1 + 1)).headD default)
        (π₁ p.1 ((reconSuffix (Lf p.1) (p.2.1 + 1)).headD default)) p.2.2) :=
  selSum_cons.gen_polyTime_ofBits τ (by fun_prop) (by fun_prop) (by fun_prop)
    (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
      (g := fun q : (α × ℕ × ℕ) × ℕ =>
        (q.1.1, (reconSuffix (Lf q.1.1) (q.1.2.1 + 1)).headD default, q.2)) hρ (by fun_prop))
    (crtSel_rows (qs := fun p : α × ℕ × ℕ => qs p.1) (ρ := fun p => ρ p.1)
      (Ys := fun p : α × ℕ × ℕ => reconSuffix (Lf p.1) p.2.1) (by fun_prop)
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
        (g := fun p : (α × ℕ × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) hρ (by fun_prop))
      (by fun_prop))
    (by fun_prop) (by fun_prop)
    (oneHotCaseDecSeq.gen_polyTime
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
        (g := fun q : ((α × ℕ × ℕ) × ℕ) × ℕ =>
          (q.1.1.1, (reconSuffix (Lf q.1.1.1) (q.1.1.2.1 + 1)).headD default, q.2)) hρ
        (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (by fun_prop)

/-- Certificate of `reconSum_res.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` of the product `Q` of the basis
less one come from `PolyTimeCRTData` (`crtData_mulPredProd_bits`), as for `selSum_ult`. -/
@[fun_prop, blueprint "uni:reconsum-res-gen-poly-time"
  (statement := /-- The generator of `reconSum\_res` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconSum_res.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U} {q n : α → ℕ} {hs : α → List (Sequent U)}
    {π₁ : α → ℕ → List (Derivation U)} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) (hq : PolyTime q) (hn : PolyTime n)
    (hhs : PolyTime hs) (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2)
    (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => reconSum_res.gen τ (carryRecGen τ) U (qs ξ) (ρ ξ) (q ξ) (n ξ) (hs ξ) (π₁ ξ))
      := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  have bA := crtSum_bits hqs hρ
  have d1 : PolyTime fun p : (α × ℕ) × ℕ =>
      (p.1.2 * ((qs p.1.1).prod - 1) + 1).testBit p.2 :=
    testBit_add_polyTime_ofBits (a := fun y : α × ℕ => y.2 * ((qs y.1).prod - 1))
      (k := fun _ => 1)
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2)
        (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) hmQ (by fun_prop)) (by fun_prop)
  have HS := selSum_cons_step_polyTime τ (Lf := qs) hqs hρ hqs hn hπ₁
  simp only [reconSum_res.gen, reconSum_res.pack]
  obtain ⟨A, hA⟩ : ∃ A : α → List ℕ → BitSeq U, A = fun ξ Ys => usumB (sumBlock (qs ξ).length)
      (Ys.map fun p => selSeq p (CRT.crtMul (qs ξ) p) (ρ ξ p)) := ⟨_, rfl⟩
  have eA : ∀ ξ Ys, usumB (sumBlock (qs ξ).length)
      (Ys.map fun p => selSeq p (CRT.crtMul (qs ξ) p) (ρ ξ p)) = A ξ Ys := fun ξ Ys => by rw [hA]
  simp only [eA]
  clear eA
  have hA' : PolyTime fun x : α × List ℕ × ℕ => A x.1 x.2.1 x.2.2 := by subst hA; exact bA
  have hhs' : PolyTime fun p : α × ℕ × ℕ => ([] ⟹ [ρ p.1
      ((reconSuffix (qs p.1) (p.2.1 + 1)).headD default) p.2.2]) :: (hs p.1 ++
      (List.range (p.2.1 + 1)).flatMap fun j => (List.range (q p.1)).map fun r =>
        [ρ p.1 (q p.1) r] ⟹ [resIs (q p.1) (A p.1 (reconSuffix (qs p.1) j)) (n p.1)
          (if q p.1 ∈ reconSuffix (qs p.1) j then r else 0)]) := by
    fun_prop (disch := cert_disch)
  have xA : PolyTime fun x : (α × ℕ × ℕ) × ℕ => A x.1.1 (reconSuffix (qs x.1.1) x.1.2.1) x.2 :=
    hA'.comp (g := fun x : (α × ℕ × ℕ) × ℕ => (x.1.1, reconSuffix (qs x.1.1) x.1.2.1, x.2))
      (by fun_prop)
  have HU : PolyTime fun p : α × ℕ × ℕ => reconUltConst_uadd.gen τ (carryRecGen τ) U
      (A p.1 (reconSuffix (qs p.1) p.2.1))
      ((reconSuffix (qs p.1) p.2.1).length * ((qs p.1).prod - 1) + 1)
      (CRT.crtMul (qs p.1) ((reconSuffix (qs p.1) (p.2.1 + 1)).headD default) p.2.2) (n p.1)
      (selSum_ult.gen τ (carryRecGen τ) U (qs p.1) (ρ p.1) (reconSuffix (qs p.1) p.2.1) (n p.1)
        (([] ⟹ [ρ p.1 ((reconSuffix (qs p.1) (p.2.1 + 1)).headD default) p.2.2]) :: (hs p.1 ++
          (List.range (p.2.1 + 1)).flatMap fun j => (List.range (q p.1)).map fun r =>
            [ρ p.1 (q p.1) r] ⟹ [resIs (q p.1) (A p.1 (reconSuffix (qs p.1) j)) (n p.1)
              (if q p.1 ∈ reconSuffix (qs p.1) j then r else 0)]))
        (π₁ p.1)) := by
    have hU := selSum_ult.gen_polyTime (α := α × ℕ × ℕ) τ (qs := fun p => qs p.1)
      (ρ := fun p => ρ p.1) (L := fun p => reconSuffix (qs p.1) p.2.1) (n := fun p => n p.1)
      (π₁ := fun p => π₁ p.1) (by fun_prop)
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
        (g := fun p : (α × ℕ × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) hρ (by fun_prop))
      (by fun_prop) (by fun_prop) hhs'
      (PolyTime.comp (f := fun p : α × ℕ => π₁ p.1 p.2)
        (g := fun p : (α × ℕ × ℕ) × ℕ => (p.1.1, p.2)) hπ₁ (by fun_prop))
      (fun p => hq1_qs p.1) (fun p r hr => hq1_qs p.1 r (List.mem_of_mem_drop hr))
    exact reconUltConst_uadd.gen_polyTime_ofBits τ xA
      (d1.comp (g := fun q : (α × ℕ × ℕ) × ℕ =>
        ((q.1.1, (reconSuffix (qs q.1.1) q.1.2.1).length), q.2)) (by fun_prop))
      (CRT.crtMul_testBit_polyTime (qs := fun q : (α × ℕ × ℕ) × ℕ => qs q.1.1)
        (q := fun q => (reconSuffix (qs q.1.1) (q.1.2.1 + 1)).headD default)
        (k := fun q => q.1.2.2) (i := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)) (by fun_prop) hU
  cert_params2
  have HR : PolyTime fun p : α × ℕ × ℕ × ℕ => reconResAddConst.gen τ (carryRecGen τ) U (q p.1)
      (A p.1 (reconSuffix (qs p.1) p.2.1))
      (A p.1 ((reconSuffix (qs p.1) (p.2.1 + 1)).headD default :: reconSuffix (qs p.1) p.2.1))
      (ρ p.1 (q p.1) p.2.2.2) (if q p.1 ∈ reconSuffix (qs p.1) p.2.1 then p.2.2.2 else 0)
      (CRT.crtMul (qs p.1) ((reconSuffix (qs p.1) (p.2.1 + 1)).headD default) p.2.2.1) (n p.1)
      (HS_fn (p.1, p.2.1, p.2.2.1))
      ((List.drop ((A p.1 (reconSuffix (qs p.1) p.2.1)).zeroSeqs (n p.1 - 2) (n p.1) ++
          (uadd (A p.1 (reconSuffix (qs p.1) p.2.1)) (BitSeq.ofNat (CRT.crtMul (qs p.1)
            ((reconSuffix (qs p.1) (p.2.1 + 1)).headD default) p.2.2.1))).zeroSeqs
            (n p.1 - 2) (n p.1)).length (HU_fn (p.1, p.2.1, p.2.2.1))).headD [])
      (hypLe.gen ([ρ p.1 (q p.1) p.2.2.2] ⟹ [resIs (q p.1) (A p.1 (reconSuffix (qs p.1) p.2.1))
        (n p.1) (if q p.1 ∈ reconSuffix (qs p.1) p.2.1 then p.2.2.2 else 0)])) := by
    have h1 := HS.comp (g := fun p : α × ℕ × ℕ × ℕ => (p.1, p.2.1, p.2.2.1)) (by fun_prop)
    have h2 := HU.comp (g := fun p : α × ℕ × ℕ × ℕ => (p.1, p.2.1, p.2.2.1)) (by fun_prop)
    have hw : PolyTime fun x : (α × ℕ × ℕ × ℕ) × ℕ => (CRT.crtMul (qs x.1.1)
        ((reconSuffix (qs x.1.1) (x.1.2.1 + 1)).headD default) x.1.2.2.1).testBit x.2 := by
      fun_prop
    have hC : PolyTime fun x : (α × ℕ × ℕ × ℕ) × ℕ => (BitSeq.ofNat (CRT.crtMul (qs x.1.1)
        ((reconSuffix (qs x.1.1) (x.1.2.1 + 1)).headD default) x.1.2.2.1) : BitSeq U) x.2 :=
      ofNat_polyTime_ofBits
        (hw.comp (g := fun y : ((α × ℕ × ℕ × ℕ) × ℕ) × ℕ => (y.1.1, y.2)) (by fun_prop))
        (by fun_prop)
    simp only [← Bool.cond_decide]
    exact reconResAddConst.gen_polyTime_ofBits τ (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop (disch := cert_disch)) (by fun_prop) hw (by fun_prop) h1
      (by fun_prop) (by fun_prop (disch := cert_disch)) (fun p => hq1 p.1)
  cert_params2
  bitseq_cert2

/-- Certificate of `reconUmodC_res_imp.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:reconumodc-res-imp-gen-poly-time"
  (statement := /-- The generator of `reconUmodC\_res\_imp` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUmodC_res_imp.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q q n : α → ℕ} {R : α → BitSeq U} {a : α → ℕ} {hs : α → List (Sequent U)} (hQ : PolyTime Q)
    (hq : PolyTime q) (hn : PolyTime n) (hR : PolyTime fun p : α × ℕ => R p.1 p.2) (ha : PolyTime a)
    (hhs : PolyTime hs) (hq1 : ∀ ξ, 1 ≤ q ξ) (hpow_nQ : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime
      (fun ξ => reconUmodC_res_imp.gen τ (carryRecGen τ) U (Q ξ) (q ξ) (n ξ) (R ξ) (a ξ) (hs ξ)) :=
      by
  bitseq_cert2 [reconUmodC_res_imp.gen, reconUmodC_res_imp.pack]

/-- Certificate of `umodCaseLaw.gen` with the modulus `Q` given by data (as
`umodIdLaw.gen_polyTime_ofBits`). -/
theorem umodCaseLaw.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q n i : α → ℕ} {X : α → BitSeq U} (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1))
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodCaseLaw.gen τ U (Q ξ) (n ξ) (X ξ) (i ξ)) := by
  simp only [umodCaseLaw.gen, umodCaseLaw.pack, PTK.rank_geC_of_not_ult.gen,
    PTK.rank_geC_of_not_ult.pack, rankOneHotLaw.gen, rankOneHotLaw.pack, PTK.rank_not_geC_of_le.gen,
    PTK.rank_not_geC_of_le.pack, PTK.rank_left.gen, PTK.rank_left.pack, PTK.rank_geC_anti.gen,
    PTK.rank_geC_anti.pack, ultConstMonoLaw.gen, ultConstMonoLaw.pack, ultConstMonoDir_closed,
    zero_mul, umodC, rankIs_eta, geC, ofNat_eq_cond]
  obtain ⟨mb, hmb⟩ : ∃ mb : α → ℕ → ℕ → Bool, mb = fun ξ e j => (e * Q ξ).testBit j := ⟨_, rfl⟩
  obtain ⟨ml, hml⟩ : ∃ ml : α → ℕ → Bool, ml = fun ξ e => decide (e * Q ξ < 2 ^ n ξ) := ⟨_, rfl⟩
  obtain ⟨R, hRR⟩ : ∃ R : α → ℕ, R = fun ξ => 2 ^ n ξ / Q ξ := ⟨_, rfl⟩
  have eb : ∀ ξ e j, (e * Q ξ).testBit j = mb ξ e j := fun ξ e j => by rw [hmb]
  have el : ∀ ξ e, (e * Q ξ < 2 ^ n ξ) = (ml ξ e = true) := fun ξ e => by simp [hml]
  have eR : ∀ ξ, 2 ^ n ξ / Q ξ = R ξ := fun ξ => by rw [hRR]
  have hmb' : PolyTime fun p : α × ℕ × ℕ => mb p.1 p.2.1 p.2.2 := by rw [hmb]; exact hQb
  have hml' : PolyTime fun p : α × ℕ => ml p.1 p.2 := by rw [hml]; exact hQl
  have hR' : PolyTime R := by rw [hRR]; exact hR
  simp only [eb, el, eR]
  clear eb el eR hmb hml hRR hQb hQl hR
  bitseq_cert2

/-- Certificate of `rankOneHotLaw.gen` with the modulus `Q` given by data (as
`umodIdLaw.gen_polyTime_ofBits`). -/
theorem rankOneHotLaw.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q n : α → ℕ} {X : α → BitSeq U} (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1))
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => rankOneHotLaw.gen τ U (Q ξ) (n ξ) (X ξ)) := by
  simp only [PTK.rank_geC_of_not_ult.gen, PTK.rank_geC_of_not_ult.pack,
    rankOneHotLaw.gen, rankOneHotLaw.pack, PTK.rank_not_geC_of_le.gen,
    PTK.rank_not_geC_of_le.pack, PTK.rank_geC_anti.gen,
    PTK.rank_geC_anti.pack, ultConstMonoLaw.gen, ultConstMonoLaw.pack, ultConstMonoDir_closed,
    zero_mul, rankIs_eta, geC, ofNat_eq_cond]
  obtain ⟨mb, hmb⟩ : ∃ mb : α → ℕ → ℕ → Bool, mb = fun ξ e j => (e * Q ξ).testBit j := ⟨_, rfl⟩
  obtain ⟨ml, hml⟩ : ∃ ml : α → ℕ → Bool, ml = fun ξ e => decide (e * Q ξ < 2 ^ n ξ) := ⟨_, rfl⟩
  obtain ⟨R, hRR⟩ : ∃ R : α → ℕ, R = fun ξ => 2 ^ n ξ / Q ξ := ⟨_, rfl⟩
  have eb : ∀ ξ e j, (e * Q ξ).testBit j = mb ξ e j := fun ξ e j => by rw [hmb]
  have el : ∀ ξ e, (e * Q ξ < 2 ^ n ξ) = (ml ξ e = true) := fun ξ e => by simp [hml]
  have eR : ∀ ξ, 2 ^ n ξ / Q ξ = R ξ := fun ξ => by rw [hRR]
  have hmb' : PolyTime fun p : α × ℕ × ℕ => mb p.1 p.2.1 p.2.2 := by rw [hmb]; exact hQb
  have hml' : PolyTime fun p : α × ℕ => ml p.1 p.2 := by rw [hml]; exact hQl
  have hR' : PolyTime R := by rw [hRR]; exact hR
  simp only [eb, el, eR]
  clear eb el eR hmb hml hRR hQb hQl hR
  bitseq_cert2

/-- Certificate of `reconUmodC_res_imp.gen` with the modulus `Q` given by data: the binary digits
of its multiples, their comparison with `2 ^ n`, and the number of ranks `2 ^ n / Q`. -/
theorem reconUmodC_res_imp.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q q n : α → ℕ} {R : α → BitSeq U} {a : α → ℕ} {hs : α → List (Sequent U)}
    (hq : PolyTime q) (hn : PolyTime n) (hR : PolyTime fun p : α × ℕ => R p.1 p.2)
    (ha : PolyTime a) (hhs : PolyTime hs) (hq1 : ∀ ξ, 1 ≤ q ξ)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1))
    (hK : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime
      (fun ξ => reconUmodC_res_imp.gen τ (carryRecGen τ) U (Q ξ) (q ξ) (n ξ) (R ξ) (a ξ) (hs ξ)) :=
      by
  have hQb' : PolyTime fun p : (α × ℕ) × ℕ × ℕ => (p.2.1 * Q p.1.1).testBit p.2.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop)
  have hQl' : PolyTime fun p : (α × ℕ) × ℕ => decide (p.2 * Q p.1.1 < 2 ^ n p.1.1) :=
    hQl.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop)
  have HC : PolyTime fun p : α × ℕ => umodCaseLaw.gen τ U (Q p.1) (n p.1) (R p.1) p.2 :=
    umodCaseLaw.gen_polyTime_ofBits τ (Q := fun p : α × ℕ => Q p.1) (by fun_prop)
      (OpsMulCert.bits_reindex hR) (by fun_prop) hQb' hQl'
      (hK.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
  have HK : PolyTime fun ξ => rankOneHotLaw.gen τ U (Q ξ) (n ξ) (R ξ) :=
    rankOneHotLaw.gen_polyTime_ofBits τ hn hR hQb hQl hK
  have bQ : PolyTime fun p : α × ℕ × ℕ => (BitSeq.ofNat (p.2.1 * Q p.1) : BitSeq U) p.2.2 :=
    ofNat_polyTime_ofBits (c := fun p : α × ℕ × ℕ => p.2.1 * Q p.1)
      (hQb.comp (g := fun p : (α × ℕ × ℕ) × ℕ => (p.1.1, p.1.2.1, p.2)) (by fun_prop))
      (by fun_prop)
  have bG : PolyTime fun p : α × ℕ => geC (R p.1) (p.2 * Q p.1) (n p.1) :=
    geC_polyTime_ofBits (X := fun p : α × ℕ => R p.1) (c := fun p : α × ℕ => p.2 * Q p.1)
      (OpsMulCert.bits_reindex hR)
      (hQb.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) (by fun_prop)) hQl
      (by fun_prop)
  have bU : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (R p.1) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop)
      (hK.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) hQb' hQl'
      (OpsMulCert.bits_reindex hR) (by fun_prop)
  simp only [reconUmodC_res_imp.gen, reconUmodC_res_imp.pack, rankIs_eta]
  obtain ⟨BQ, hBQ⟩ : ∃ BQ : α → ℕ → BitSeq U, BQ = fun ξ i => BitSeq.ofNat (i * Q ξ) := ⟨_, rfl⟩
  obtain ⟨GQ, hGQ⟩ : ∃ GQ : α → ℕ → Formula U, GQ = fun ξ e => geC (R ξ) (e * Q ξ) (n ξ) :=
    ⟨_, rfl⟩
  obtain ⟨UM, hUM⟩ : ∃ UM : α → BitSeq U, UM = fun ξ => umodC (Q ξ) (n ξ) (R ξ) := ⟨_, rfl⟩
  obtain ⟨ml, hml⟩ : ∃ ml : α → ℕ → Bool, ml = fun ξ e => decide (e * Q ξ < 2 ^ n ξ) := ⟨_, rfl⟩
  obtain ⟨K, hKK⟩ : ∃ K : α → ℕ, K = fun ξ => 2 ^ n ξ / Q ξ := ⟨_, rfl⟩
  have eBQ : ∀ ξ i, (BitSeq.ofNat (i * Q ξ) : BitSeq U) = BQ ξ i := fun ξ i => by rw [hBQ]
  have eGQ : ∀ ξ e, geC (R ξ) (e * Q ξ) (n ξ) = GQ ξ e := fun ξ e => by rw [hGQ]
  have eUM : ∀ ξ, umodC (Q ξ) (n ξ) (R ξ) = UM ξ := fun ξ => by rw [hUM]
  have el : ∀ ξ e, (e * Q ξ < 2 ^ n ξ) = (ml ξ e = true) := fun ξ e => by simp [hml]
  have eK : ∀ ξ, 2 ^ n ξ / Q ξ = K ξ := fun ξ => by rw [hKK]
  have bQ' : PolyTime fun p : α × ℕ × ℕ => BQ p.1 p.2.1 p.2.2 := by rw [hBQ]; exact bQ
  have bG' : PolyTime fun p : α × ℕ => GQ p.1 p.2 := by rw [hGQ]; exact bG
  have bU' : PolyTime fun p : α × ℕ => UM p.1 p.2 := by rw [hUM]; exact bU
  have hml' : PolyTime fun p : α × ℕ => ml p.1 p.2 := by rw [hml]; exact hQl
  have hK' : PolyTime K := by rw [hKK]; exact hK
  simp only [eBQ, eGQ, eUM, el, eK]
  have hw : PolyTime fun x : (α × ℕ) × ℕ => (x.1.2 * Q x.1.1).testBit x.2 :=
    hQb.comp (g := fun x : (α × ℕ) × ℕ => (x.1.1, x.1.2, x.2)) (by fun_prop)
  clear eBQ eGQ eUM el eK hBQ hGQ hUM hml hKK bQ bG bU hQb hQl hK hQb' hQl'
  cert_params2
  have HR : PolyTime fun p : α × ℕ => reconResAddConst.gen τ (carryRecGen τ) U (q p.1)
      (usub (R p.1) (BQ p.1 p.2)) (R p.1) (resIs (q p.1) (UM p.1) (n p.1) (a p.1)) (a p.1)
      (p.2 * Q p.1) (n p.1)
      ((List.range (n p.1)).flatMap fun i₁ =>
        [(List.take 2 (List.drop (2 * i₁)
            (List.take
              ((uadd (usub (R p.1) (BQ p.1 p.2)) (BQ p.1 p.2)).eqSeqs (R p.1) (n p.1)).length
              (usubAddLaw.gen τ (carryRecGen τ) U (R p.1) (BQ p.1 p.2) (n p.1))))).tail.headD [],
          (List.take 2 (List.drop (2 * i₁)
            (List.take
              ((uadd (usub (R p.1) (BQ p.1 p.2)) (BQ p.1 p.2)).eqSeqs (R p.1) (n p.1)).length
              (usubAddLaw.gen τ (carryRecGen τ) U (R p.1) (BQ p.1 p.2) (n p.1))))).headD []])
      (cutAppendLe.gen (borrow (R p.1) (BQ p.1 p.2) (n p.1))
        [carry (usub (R p.1) (BQ p.1 p.2)) (BQ p.1 p.2) (n p.1)] [] [] []
        ((List.drop ((uadd (usub (R p.1) (BQ p.1 p.2)) (BQ p.1 p.2)).eqSeqs (R p.1) (n p.1)).length
          (usubAddLaw.gen τ (carryRecGen τ) U (R p.1) (BQ p.1 p.2) (n p.1))).headD [])
        ((stepOfAbstract.gen τ (reconRankNoBorrowLaw (var 0) (var 1))
          ![ult (R p.1) (BQ p.1 p.2) (n p.1), (GQ p.1 (p.2 + 1)).neg]
          (of_eq_each.gen U [[] ⟹ [Formula.and [GQ p.1 p.2, (GQ p.1 (p.2 + 1)).neg]]]
            (reconRankNoBorrowLaw (ult (R p.1) (BQ p.1 p.2) (n p.1)) (GQ p.1 (p.2 + 1)).neg).hyps
            [hypLe.gen ([] ⟹ [Formula.and [GQ p.1 p.2, (GQ p.1 (p.2 + 1)).neg]])])).headD []))
      ((iffSeqsSubstCongrFlat.gen (UM p.1) (usub (R p.1) (BQ p.1 p.2))
        (resIs (q p.1) var (n p.1) (a p.1)) fun i₁ => List.take 2 (List.drop (2 * i₁)
          (List.map (fun x =>
            [hypLe.gen ([] ⟹ [Formula.and [GQ p.1 p.2, (GQ p.1 (p.2 + 1)).neg]])].flatten ++ x)
            (HC_fn (p.1, p.2))))).headD []) := by
    have h3 := HC.comp (g := fun x : (α × ℕ) × ℕ => (x.1.1, x.1.2)) (by fun_prop)
    exact reconResAddConst.gen_polyTime_ofBits τ (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop (disch := cert_disch)) (by fun_prop) hw (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop (disch := cert_disch)) (fun p => hq1 p.1)
  cert_params2
  bitseq_cert2

/-- Certificate of `reconResLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` of the product `Q` of the basis
less one come from `PolyTimeCRTData` (`crtData_mulPredProd_bits`), as for `selSum_ult`. -/
@[fun_prop, blueprint "uni:reconreslaw-gen-poly-time"
  (statement := /-- The generator of `reconResLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconResLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U} {q : α → ℕ} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) (hq : PolyTime q)
    (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => reconResLaw.gen τ (carryRecGen τ) U (qs ξ) (ρ ξ) (q ξ)) := by
  have hhs : PolyTime fun ξ => (reconResLaw (qs ξ) (ρ ξ) (q ξ)).hyps :=
    reconResLaw_hyps_polyTime hqs hρ
  have HS : PolyTime fun ξ => reconSum_res.gen τ (carryRecGen τ) U (qs ξ) (ρ ξ) (q ξ)
      (reconBits (qs ξ)) (reconResLaw (qs ξ) (ρ ξ) (q ξ)).hyps
      (fun p => List.map hypLe.gen (oneHotSeqs (ρ ξ p) p)) :=
    reconSum_res.gen_polyTime τ hqs hρ hq (by fun_prop) hhs (by fun_prop) hq1_qs hq1
  have hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * (qs p.1).prod).testBit p.2.2 :=
    PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2)
      (g := fun p : α × ℕ × ℕ => (qs p.1, p.2.1, p.2.2)) PolyTimeCRTData.mulProdBit
      (by fun_prop)
  have hQl : PolyTime fun p : α × ℕ => decide (p.2 * (qs p.1).prod < 2 ^ reconBits (qs p.1)) :=
    PolyTime.comp (f := fun p : List ℕ × ℕ => decide (p.2 * p.1.prod < 2 ^ reconBits p.1))
      (g := fun p : α × ℕ => (qs p.1, p.2)) PolyTimeCRTData.mulProdLt (by fun_prop)
  have hK : PolyTime fun ξ => 2 ^ reconBits (qs ξ) / (qs ξ).prod :=
    PolyTime.comp (f := fun qs : List ℕ => 2 ^ reconBits qs / qs.prod)
      PolyTimeCRTData.rankCount hqs
  have hS : PolyTime fun p : α × ℕ => reconSum (qs p.1) (ρ p.1) p.2 := by fun_prop
  have HI : PolyTime fun p : α × ℕ => reconUmodC_res_imp.gen τ (carryRecGen τ) U
      (qs p.1).prod (q p.1) (reconBits (qs p.1)) (reconSum (qs p.1) (ρ p.1)) p.2
      (reconResLaw (qs p.1) (ρ p.1) (q p.1)).hyps :=
    reconUmodC_res_imp.gen_polyTime_ofBits τ (Q := fun p : α × ℕ => (qs p.1).prod)
      (by fun_prop) (by fun_prop)
      (OpsMulCert.bits_reindex (F := fun ξ => reconSum (qs ξ) (ρ ξ)) hS) (by fun_prop)
      (by fun_prop) (fun p => hq1 p.1)
      (hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop))
      (hQl.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop))
      (hK.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
  bitseq_cert2 [reconResLaw.gen, reconResLaw.pack]

/-- Certificate of `reconUlt_ofNat.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:reconult-ofnat-gen-poly-time"
  (statement := /-- The generator of `reconUlt\_ofNat` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUlt_ofNat.gen_polyTime {a c n : α → ℕ} (_ha : PolyTime a) (_hc : PolyTime c)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => reconUlt_ofNat.gen U (a ξ) (c ξ) (n ξ)) := by
  bitseq_cert2 [reconUlt_ofNat.gen, reconUlt_ofNat.pack]

/-- Certificate of `reconUlt_ofNat.gen` with the constants given by their binary digits. -/
theorem reconUlt_ofNat.gen_polyTime_ofBits {a c n : α → ℕ}
    (_ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2)
    (_hc : PolyTime fun p : α × ℕ => (c p.1).testBit p.2) (_hn : PolyTime n) :
    PolyTime (fun ξ => reconUlt_ofNat.gen U (a ξ) (c ξ) (n ξ)) := by
  have bA := ofNat_bits_ofBits (U := U) _ha
  have bC := ofNat_bits_ofBits (U := U) _hc
  simp only [reconUlt_ofNat.gen, reconUlt_ofNat.pack]
  obtain ⟨Ba, hBa⟩ : ∃ B : α → BitSeq U, B = fun ξ => BitSeq.ofNat (a ξ) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ B : α → BitSeq U, B = fun ξ => BitSeq.ofNat (c ξ) := ⟨_, rfl⟩
  have ea : ∀ ξ, (BitSeq.ofNat (a ξ) : BitSeq U) = Ba ξ := fun ξ => by rw [hBa]
  have ec : ∀ ξ, (BitSeq.ofNat (c ξ) : BitSeq U) = Bc ξ := fun ξ => by rw [hBc]
  have bA' : PolyTime fun p : α × ℕ => Ba p.1 p.2 := by rw [hBa]; exact bA
  have bC' : PolyTime fun p : α × ℕ => Bc p.1 p.2 := by rw [hBc]; exact bC
  simp only [ea, ec]
  clear ea ec hBa hBc bA bC _ha _hc
  bitseq_cert2

/-- Certificate of `reconUaddConstAssoc.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:reconuaddconstassoc-gen-poly-time"
  (statement := /-- The generator of `reconUaddConstAssoc` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUaddConstAssoc.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {a b n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_ha : PolyTime a) (_hb : PolyTime b)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => reconUaddConstAssoc.gen τ (carryRecGen τ) U (X ξ) (a ξ) (b ξ) (n ξ)) := by
  bitseq_cert2 [reconUaddConstAssoc.gen, reconUaddConstAssoc.pack]

/-- Certificate of `reconUaddConstAssoc.gen` with the constants given by their binary digits. -/
theorem reconUaddConstAssoc.gen_polyTime_ofBits (τ : TautFam) {X : α → BitSeq U} {a b n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2)
    (hb : PolyTime fun p : α × ℕ => (b p.1).testBit p.2) (hn : PolyTime n) :
    PolyTime (fun ξ => reconUaddConstAssoc.gen τ (carryRecGen τ) U (X ξ) (a ξ) (b ξ) (n ξ)) := by
  have hab := testBit_add_polyTime_ofBits ha hb
  simp only [reconUaddConstAssoc.gen, reconUaddConstAssoc.pack, ofNatAddLaw.gen, ofNatAddLaw.pack,
    count_iff_ofNat.gen, tallyVal_ofNat_true.gen, tallyVal_ofNat_false.gen]
  obtain ⟨Ba, hBa⟩ : ∃ Ba : α → BitSeq U, Ba = fun ξ => BitSeq.ofNat (a ξ) := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb : α → BitSeq U, Bb = fun ξ => BitSeq.ofNat (b ξ) := ⟨_, rfl⟩
  obtain ⟨Bab, hBab⟩ : ∃ Bab : α → BitSeq U, Bab = fun ξ => BitSeq.ofNat (a ξ + b ξ) := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : α → ℕ → Bool, sb = fun ξ => (a ξ + b ξ).testBit := ⟨_, rfl⟩
  have e1 : ∀ ξ, (BitSeq.ofNat (a ξ) : BitSeq U) = Ba ξ := fun ξ => by rw [hBa]
  have e2 : ∀ ξ, (BitSeq.ofNat (b ξ) : BitSeq U) = Bb ξ := fun ξ => by rw [hBb]
  have e3 : ∀ ξ, (BitSeq.ofNat (a ξ + b ξ) : BitSeq U) = Bab ξ := fun ξ => by rw [hBab]
  have e4 : ∀ ξ, (a ξ + b ξ).testBit = sb ξ := fun ξ => by rw [hsb]
  have hBa' : PolyTime fun p : α × ℕ => Ba p.1 p.2 := by rw [hBa]; exact ofNat_bits_ofBits ha
  have hBb' : PolyTime fun p : α × ℕ => Bb p.1 p.2 := by rw [hBb]; exact ofNat_bits_ofBits hb
  have hBab' : PolyTime fun p : α × ℕ => Bab p.1 p.2 := by
    rw [hBab]; exact ofNat_bits_ofBits (c := fun ξ => a ξ + b ξ) hab
  have hsb' : PolyTime fun p : α × ℕ => sb p.1 p.2 := by rw [hsb]; exact hab
  simp only [e3, e1, e2, e4]
  clear e1 e2 e3 e4 hBa hBb hBab hsb ha hb hab
  bitseq_cert2

/-- Certificate of `reconUmodC_addMul.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:reconumodc-addmul-gen-poly-time"
  (statement := /-- The generator of `reconUmodC\_addMul` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUmodC_addMul.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q n : α → ℕ} {X : α → BitSeq U} {a k : α → ℕ} {π₁ : α → List (Derivation U)} (hQ : PolyTime Q)
    (hn : PolyTime n) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a) (hk : PolyTime k)
    (hπ₁ : PolyTime π₁) (hpow_nQ : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime
      (fun ξ => reconUmodC_addMul.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ) (a ξ) (k ξ) (π₁ ξ)) :=
      by
  have bA : PolyTime fun p : α × ℕ =>
      uadd (X p.1) (BitSeq.ofNat (a p.1 + k p.1 * Q p.1)) p.2 := by
    fun_prop
  have bB : PolyTime fun p : α × ℕ =>
      uadd (uadd (X p.1) (BitSeq.ofNat (a p.1))) (BitSeq.ofNat (k p.1 * Q p.1)) p.2 := by fun_prop
  have bC : PolyTime fun p : α × ℕ => uadd (X p.1) (BitSeq.ofNat (a p.1)) p.2 := by fun_prop
  have uA : PolyTime fun p : α × ℕ =>
      umodC (Q p.1) (n p.1) (uadd (X p.1) (BitSeq.ofNat (a p.1 + k p.1 * Q p.1))) p.2 :=
    umodC_bits (X := fun ξ => uadd (X ξ) (BitSeq.ofNat (a ξ + k ξ * Q ξ))) hQ hn hpow_nQ bA
  have uB : PolyTime fun p : α × ℕ =>
      umodC (Q p.1) (n p.1)
        (uadd (uadd (X p.1) (BitSeq.ofNat (a p.1))) (BitSeq.ofNat (k p.1 * Q p.1))) p.2 :=
    umodC_bits (X := fun ξ => uadd (uadd (X ξ) (BitSeq.ofNat (a ξ))) (BitSeq.ofNat (k ξ * Q ξ)))
      hQ hn hpow_nQ bB
  have uC : PolyTime fun p : α × ℕ =>
      umodC (Q p.1) (n p.1) (uadd (X p.1) (BitSeq.ofNat (a p.1))) p.2 :=
    umodC_bits (X := fun ξ => uadd (X ξ) (BitSeq.ofNat (a ξ))) hQ hn hpow_nQ bC
  have g1 : PolyTime fun ξ =>
      reconUaddConstAssoc.gen τ (carryRecGen τ) U (X ξ) (a ξ) (k ξ * Q ξ) (n ξ) := by
    fun_prop
  have g2 : PolyTime fun ξ => uaddHighLaw.gen τ (carryRecGen τ) U (X ξ) (BitSeq.ofNat (a ξ))
      (n ξ - 2) (n ξ) := by fun_prop
  have g3 : PolyTime fun ξ => umodAddMulLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ)
      (uadd (X ξ) (BitSeq.ofNat (a ξ))) (k ξ) := by
    fun_prop
  have g4 : PolyTime fun ξ => (uadd (X ξ) (BitSeq.ofNat (a ξ))).zeroSeqs (n ξ - 2 + 1) (n ξ) := by
    fun_prop
  bitseq_cert2 [reconUmodC_addMul.gen, reconUmodC_addMul.pack]

/-- Certificate of `reconUmodC_addConst_congr.gen`: polynomial time in the model of the context, as
a function of its data (one hypothesis per argument, no hypothesis about another generator, the
carry generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:reconumodc-addconst-congr-gen-poly-time"
  (statement := /-- The generator of `reconUmodC\_addConst\_congr` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem reconUmodC_addConst_congr.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q n : α → ℕ} {X Y : α → BitSeq U} {a : α → ℕ} {π₁ π₂ π₃ : α → List (Derivation U)}
    (hQ : PolyTime Q) (hn : PolyTime n) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (ha : PolyTime a) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) (hπ₃ : PolyTime π₃) (hpow_nQ : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime
      (fun ξ => reconUmodC_addConst_congr.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ) (Y ξ) (a ξ)
        (π₁ ξ) (π₂ ξ) (π₃ ξ)) := by
  have mX := umodC_bits hQ hn hpow_nQ hX
  have mY := umodC_bits hQ hn hpow_nQ hY
  have mA := umodC_bits (X := fun ξ => (BitSeq.ofNat (a ξ) : BitSeq U)) hQ hn hpow_nQ
    (by fun_prop)
  have s1 : PolyTime fun p : α × ℕ =>
      uadd (umodC (Q p.1) (n p.1) (X p.1)) (umodC (Q p.1) (n p.1) (BitSeq.ofNat (a p.1))) p.2 :=
    uadd_polyTime (X := fun p : α × ℕ => umodC (Q p.1) (n p.1) (X p.1))
      (Y := fun p : α × ℕ => umodC (Q p.1) (n p.1) (BitSeq.ofNat (a p.1)))
      (OpsMulCert.bits_reindex (F := fun ξ => umodC (Q ξ) (n ξ) (X ξ)) mX)
      (OpsMulCert.bits_reindex (F := fun ξ => umodC (Q ξ) (n ξ) (BitSeq.ofNat (a ξ))) mA)
      (by fun_prop)
  have s2 : PolyTime fun p : α × ℕ =>
      uadd (umodC (Q p.1) (n p.1) (Y p.1)) (umodC (Q p.1) (n p.1) (BitSeq.ofNat (a p.1))) p.2 :=
    uadd_polyTime (X := fun p : α × ℕ => umodC (Q p.1) (n p.1) (Y p.1))
      (Y := fun p : α × ℕ => umodC (Q p.1) (n p.1) (BitSeq.ofNat (a p.1)))
      (OpsMulCert.bits_reindex (F := fun ξ => umodC (Q ξ) (n ξ) (Y ξ)) mY)
      (OpsMulCert.bits_reindex (F := fun ξ => umodC (Q ξ) (n ξ) (BitSeq.ofNat (a ξ))) mA)
      (by fun_prop)
  have o1 := umodC_bits (X := fun ξ =>
    uadd (umodC (Q ξ) (n ξ) (X ξ)) (umodC (Q ξ) (n ξ) (BitSeq.ofNat (a ξ)))) hQ hn hpow_nQ s1
  have o2 := umodC_bits (X := fun ξ =>
    uadd (umodC (Q ξ) (n ξ) (Y ξ)) (umodC (Q ξ) (n ξ) (BitSeq.ofNat (a ξ)))) hQ hn hpow_nQ s2
  have bX : PolyTime fun p : α × ℕ => uadd (X p.1) (BitSeq.ofNat (a p.1)) p.2 := by fun_prop
  have bY : PolyTime fun p : α × ℕ => uadd (Y p.1) (BitSeq.ofNat (a p.1)) p.2 := by fun_prop
  have o3 := umodC_bits (X := fun ξ => uadd (X ξ) (BitSeq.ofNat (a ξ))) hQ hn hpow_nQ bX
  have o4 := umodC_bits (X := fun ξ => uadd (Y ξ) (BitSeq.ofNat (a ξ))) hQ hn hpow_nQ bY
  have g1 : PolyTime fun ξ => umodAddLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ)
      (BitSeq.ofNat (a ξ)) := by fun_prop
  have g2 : PolyTime fun ξ => umodAddLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (Y ξ)
      (BitSeq.ofNat (a ξ)) := by fun_prop
  have g3 : PolyTime fun ξ => uaddCongr.gen τ (carryRecGen τ) U (umodC (Q ξ) (n ξ) (X ξ))
      (umodC (Q ξ) (n ξ) (Y ξ)) (umodC (Q ξ) (n ξ) (BitSeq.ofNat (a ξ)))
      (umodC (Q ξ) (n ξ) (BitSeq.ofNat (a ξ))) (n ξ) (π₃ ξ)
      ((List.range (n ξ)).flatMap fun i =>
        [ax.gen (umodC (Q ξ) (n ξ) (BitSeq.ofNat (a ξ)) i),
          ax.gen (umodC (Q ξ) (n ξ) (BitSeq.ofNat (a ξ)) i)]) := by fun_prop
  have z : PolyTime fun ξ => (List.range' (n ξ - 2) (n ξ - (n ξ - 2))).map fun i =>
      zero_congr.gen U bot (BitSeq.ofNat (a ξ) i) (rule₀Le.gen ([bot] ⟹ [])) := by fun_prop
  bitseq_cert2 [reconUmodC_addConst_congr.gen, reconUmodC_addConst_congr.pack]

omit [DecidableEq U] in
/-- The bits of a sum of two bit sequences given by their bits. -/
private theorem uadd_bits' {A B : α → BitSeq U} (hA : PolyTime fun p : α × ℕ => A p.1 p.2)
    (hB : PolyTime fun p : α × ℕ => B p.1 p.2) :
    PolyTime fun p : α × ℕ => uadd (A p.1) (B p.1) p.2 :=
  uadd_polyTime (X := fun p : α × ℕ => A p.1) (OpsMulCert.bits_reindex hA)
    (OpsMulCert.bits_reindex hB) (by fun_prop)

/-- The binary digits of `x % Q` for `x < 2 Q` and `Q < 2 ^ N`, from the digits of `x` and `Q`
(a comparison and a subtraction with the borrow in closed form). -/
private theorem testBit_mod_polyTime_ofBits {x Q N : α → ℕ}
    (hx : PolyTime fun p : α × ℕ => (x p.1).testBit p.2)
    (hQ : PolyTime fun p : α × ℕ => (Q p.1).testBit p.2) (hN : PolyTime N)
    (hx2 : ∀ ξ, x ξ < 2 * Q ξ) (hQN : ∀ ξ, Q ξ < 2 ^ N ξ) :
    PolyTime fun p : α × ℕ => (x p.1 % Q p.1).testBit p.2 := by
  have e : ∀ p : α × ℕ, (x p.1 % Q p.1).testBit p.2 = _ := fun p =>
    testBit_mod_of_lt_two_mul (hx2 p.1) (hQN p.1) p.2
  refine PolyTime.congr ?_ fun p => (e p).symm
  simp only [ultConstMonoDir_closed]
  obtain ⟨xb, hxb⟩ : ∃ xb : α → ℕ → Bool, xb = fun ξ => (x ξ).testBit := ⟨_, rfl⟩
  obtain ⟨qb, hqb⟩ : ∃ qb : α → ℕ → Bool, qb = fun ξ => (Q ξ).testBit := ⟨_, rfl⟩
  have ex : ∀ ξ, (x ξ).testBit = xb ξ := fun ξ => by rw [hxb]
  have eq : ∀ ξ, (Q ξ).testBit = qb ξ := fun ξ => by rw [hqb]
  have hx' : PolyTime fun p : α × ℕ => xb p.1 p.2 := by rw [hxb]; exact hx
  have hq' : PolyTime fun p : α × ℕ => qb p.1 p.2 := by rw [hqb]; exact hQ
  simp only [ex, eq]
  clear ex eq hxb hqb hx hQ e hx2 hQN
  bitseq_cert2

/-- Certificate of `usubAddConst.gen` with the constants given by their binary digits. -/
theorem usubAddConst.gen_polyTime_ofBits (τ : TautFam) {X : α → BitSeq U} {a k n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2)
    (hk : PolyTime fun p : α × ℕ => (k p.1).testBit p.2) (hn : PolyTime n) :
    PolyTime (fun ξ => usubAddConst.gen τ U (X ξ) (a ξ) (k ξ) (n ξ)) := by
  have hI : PolyTime fun p : α × ℕ => ultAddConstInv.gen τ U (X p.1) (a p.1) (k p.1) p.2 :=
    ultAddConstInv.gen_polyTime_ofBits τ (OpsMulCert.bits_reindex hX)
      (ha.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
      (hk.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)) (by fun_prop)
  simp only [usubAddConst.gen, usubAddConst.pack, ofNat_eq_cond, ultAddConstCarry_closed,
    ultAddConst_testBit_add]
  obtain ⟨kb, hkb⟩ : ∃ kb : α → ℕ → Bool, kb = fun ξ => (k ξ).testBit := ⟨_, rfl⟩
  obtain ⟨ab, hab⟩ : ∃ ab : α → ℕ → Bool, ab = fun ξ => (a ξ).testBit := ⟨_, rfl⟩
  have ek : ∀ ξ, (k ξ).testBit = kb ξ := fun ξ => by rw [hkb]
  have ea : ∀ ξ, (a ξ).testBit = ab ξ := fun ξ => by rw [hab]
  have hk' : PolyTime fun p : α × ℕ => kb p.1 p.2 := by rw [hkb]; exact hk
  have ha' : PolyTime fun p : α × ℕ => ab p.1 p.2 := by rw [hab]; exact ha
  simp only [ek, ea]
  clear ek hkb hk ea hab ha
  bitseq_cert2

set_option maxHeartbeats 400000 in
-- The generator is large (a case distinction per rank, with the comparisons unfolded).
/-- Certificate of `umodAddMulLaw.gen` with the modulus `Q` given by data: the binary digits of its
multiples, their comparisons with the powers of two, and the number of ranks `2 ^ n / Q`. -/
theorem umodAddMulLaw.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q n : α → ℕ} {X : α → BitSeq U} {i : α → ℕ} (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ × ℕ => decide (p.2.1 * Q p.1 < 2 ^ p.2.2))
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodAddMulLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ) (i ξ)) := by
  have hQl' : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1) :=
    hQl.comp (g := fun p : α × ℕ => (p.1, p.2, n p.1)) (by fun_prop)
  have hQb' : PolyTime fun p : (α × ℕ) × ℕ => (p.1.2 * Q p.1.1).testBit p.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) (by fun_prop)
  have hQb1 : PolyTime fun p : (α × ℕ) × ℕ => ((p.1.2 + 1) * Q p.1.1).testBit p.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2 + 1, p.2)) (by fun_prop)
  have hQi : PolyTime fun p : (α × ℕ) × ℕ => (i p.1.1 * Q p.1.1).testBit p.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, i p.1.1, p.2)) (by fun_prop)
  have hQi0 : PolyTime fun p : α × ℕ => (i p.1 * Q p.1).testBit p.2 :=
    hQb.comp (g := fun p : α × ℕ => (p.1, i p.1, p.2)) (by fun_prop)
  have hQR : PolyTime fun p : α × ℕ => 2 ^ n p.1 / Q p.1 :=
    hR.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hQb2 : PolyTime fun p : (α × ℕ) × ℕ × ℕ => (p.2.1 * Q p.1.1).testBit p.2.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop)
  have hQl2 : PolyTime fun p : (α × ℕ) × ℕ => decide (p.2 * Q p.1.1 < 2 ^ n p.1.1) :=
    hQl'.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop)
  have bI : PolyTime fun p : α × ℕ => (BitSeq.ofNat (i p.1 * Q p.1) : BitSeq U) p.2 :=
    ofNat_polyTime_ofBits (c := fun p : α × ℕ => i p.1 * Q p.1) hQi (by fun_prop)
  have bY : PolyTime fun p : α × ℕ => uadd (X p.1) (BitSeq.ofNat (i p.1 * Q p.1)) p.2 :=
    uadd_polyTime (X := fun p : α × ℕ => X p.1) (OpsMulCert.bits_reindex hX)
      (OpsMulCert.bits_reindex (F := fun ξ => (BitSeq.ofNat (i ξ * Q ξ) : BitSeq U)) bI)
      (by fun_prop)
  have hX2 := OpsMulCert.bits_reindex hX
  have hY2 := OpsMulCert.bits_reindex (F := fun ξ => uadd (X ξ) (BitSeq.ofNat (i ξ * Q ξ))) bY
  have c1 : PolyTime fun p : α × ℕ => umodCaseLaw.gen τ U (Q p.1) (n p.1) (X p.1) p.2 :=
    umodCaseLaw.gen_polyTime_ofBits τ (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hX2
      (by fun_prop) hQb2 hQl2 hQR
  have c2 : PolyTime fun p : α × ℕ => umodCaseLaw.gen τ U (Q p.1) (n p.1)
      (uadd (X p.1) (BitSeq.ofNat (i p.1 * Q p.1))) (i p.1 + p.2) :=
    umodCaseLaw.gen_polyTime_ofBits τ (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hY2
      (by fun_prop) hQb2 hQl2 hQR
  have c3 : PolyTime fun p : α × ℕ =>
      ultAddConstLaw.gen τ U (X p.1) (p.2 * Q p.1) (i p.1 * Q p.1) (n p.1) :=
    ultAddConstLaw.gen_polyTime_ofBits τ (X := fun p : α × ℕ => X p.1) hX2 hQb' hQi
      (by fun_prop)
  have c4 : PolyTime fun p : α × ℕ =>
      ultAddConstLaw.gen τ U (X p.1) ((p.2 + 1) * Q p.1) (i p.1 * Q p.1) (n p.1) :=
    ultAddConstLaw.gen_polyTime_ofBits τ (X := fun p : α × ℕ => X p.1) hX2 hQb1 hQi
      (by fun_prop)
  have c5 : PolyTime fun p : α × ℕ =>
      ultConstLowLaw.gen τ U (X p.1) (n p.1 - 1) (p.2 * Q p.1) (n p.1) :=
    ultConstLowLaw.gen_polyTime_ofBits τ (X := fun p : α × ℕ => X p.1) hX2 (by fun_prop) hQb'
      (by fun_prop)
  have c6 : PolyTime fun p : α × ℕ =>
      usubAddConst.gen τ U (X p.1) (p.2 * Q p.1) (i p.1 * Q p.1) (n p.1) :=
    usubAddConst.gen_polyTime_ofBits τ (X := fun p : α × ℕ => X p.1) hX2 hQb' hQi
      (by fun_prop)
  have c7 : PolyTime fun ξ => rankOneHotLaw.gen τ U (Q ξ) (n ξ) (X ξ) :=
    rankOneHotLaw.gen_polyTime_ofBits τ hn hX hQb hQl' hR
  simp only [umodAddMulLaw.gen, umodAddMulLaw.pack,
    PTK.rank_intro.gen, PTK.rank_intro.pack, PTK.rank_geC_of_not_ult.gen,
    PTK.rank_geC_of_not_ult.pack, PTK.rank_not_geC_of_ult.gen, PTK.rank_not_geC_of_ult.pack,
    PTK.rank_not_geC_of_le.gen, PTK.rank_not_geC_of_le.pack, PTK.rank_left.gen,
    PTK.rank_left.pack, PTK.rank_right.gen, PTK.rank_right.pack,
    PTK.rank_not_ult_of_geC.gen, PTK.rank_not_ult_of_geC.pack, PTK.rank_ult_of_not_geC.gen,
    PTK.rank_ult_of_not_geC.pack, PTK.rank_high_contra.gen, PTK.rank_high_contra.pack,
    ← add_mul, umodAddMulLaw, rankIs_eta]
  have gX : PolyTime fun p : α × ℕ => geC (X p.1) (p.2 * Q p.1) (n p.1) :=
    geC_polyTime_ofBits (X := fun p : α × ℕ => X p.1) (c := fun p : α × ℕ => p.2 * Q p.1)
      (OpsMulCert.bits_reindex hX) hQb' hQl' (by fun_prop)
  have gY : PolyTime fun p : α × ℕ =>
      geC (uadd (X p.1) (BitSeq.ofNat (i p.1 * Q p.1))) (p.2 * Q p.1) (n p.1) :=
    geC_polyTime_ofBits (X := fun p : α × ℕ => uadd (X p.1) (BitSeq.ofNat (i p.1 * Q p.1)))
      (c := fun p : α × ℕ => p.2 * Q p.1)
      (OpsMulCert.bits_reindex (F := fun ξ => uadd (X ξ) (BitSeq.ofNat (i ξ * Q ξ))) bY)
      hQb' hQl' (by fun_prop)
  have uX : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (X p.1) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop)
      (hR.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
      (hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop))
      (hQl'.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop))
      (OpsMulCert.bits_reindex hX) (by fun_prop)
  have uY : PolyTime fun p : α × ℕ =>
      umodC (Q p.1) (n p.1) (uadd (X p.1) (BitSeq.ofNat (i p.1 * Q p.1))) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop)
      (hR.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
      (hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop))
      (hQl'.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop))
      (OpsMulCert.bits_reindex (F := fun ξ => uadd (X ξ) (BitSeq.ofNat (i ξ * Q ξ))) bY)
      (by fun_prop)
  have bQ : PolyTime fun p : α × ℕ × ℕ => (BitSeq.ofNat (p.2.1 * Q p.1) : BitSeq U) p.2.2 :=
    ofNat_polyTime_ofBits (c := fun p : α × ℕ × ℕ => p.2.1 * Q p.1)
      (hQb.comp (g := fun p : (α × ℕ × ℕ) × ℕ => (p.1.1, p.1.2.1, p.2)) (by fun_prop))
      (by fun_prop)
  obtain ⟨GX, hGX⟩ : ∃ G : α → ℕ → Formula U, G = fun ξ e => geC (X ξ) (e * Q ξ) (n ξ) :=
    ⟨_, rfl⟩
  obtain ⟨GY, hGY⟩ : ∃ G : α → ℕ → Formula U,
      G = fun ξ e => geC (uadd (X ξ) (BitSeq.ofNat (i ξ * Q ξ))) (e * Q ξ) (n ξ) := ⟨_, rfl⟩
  obtain ⟨UX, hUX⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (X ξ) := ⟨_, rfl⟩
  obtain ⟨UY, hUY⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (Q ξ) (n ξ) (uadd (X ξ) (BitSeq.ofNat (i ξ * Q ξ))) := ⟨_, rfl⟩
  have eGX : ∀ ξ e, geC (X ξ) (e * Q ξ) (n ξ) = GX ξ e := fun ξ e => by rw [hGX]
  have eGY : ∀ ξ e, geC (uadd (X ξ) (BitSeq.ofNat (i ξ * Q ξ))) (e * Q ξ) (n ξ) = GY ξ e :=
    fun ξ e => by rw [hGY]
  have eUX : ∀ ξ, umodC (Q ξ) (n ξ) (X ξ) = UX ξ := fun ξ => by rw [hUX]
  have eUY : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (X ξ) (BitSeq.ofNat (i ξ * Q ξ))) = UY ξ :=
    fun ξ => by rw [hUY]
  have gX' : PolyTime fun p : α × ℕ => GX p.1 p.2 := by rw [hGX]; exact gX
  have gY' : PolyTime fun p : α × ℕ => GY p.1 p.2 := by rw [hGY]; exact gY
  have uX' : PolyTime fun p : α × ℕ => UX p.1 p.2 := by rw [hUX]; exact uX
  have uY' : PolyTime fun p : α × ℕ => UY p.1 p.2 := by rw [hUY]; exact uY
  simp only [eGX, eGY, eUX, eUY]
  clear eGX eGY eUX eUY hGX hGY hUX hUY gX gY uX uY
  obtain ⟨BQ, hBQ⟩ : ∃ B : α → ℕ → BitSeq U, B = fun ξ e => BitSeq.ofNat (e * Q ξ) := ⟨_, rfl⟩
  have eBQ : ∀ ξ e, (BitSeq.ofNat (e * Q ξ) : BitSeq U) = BQ ξ e := fun ξ e => by rw [hBQ]
  have bQ' : PolyTime fun p : α × ℕ × ℕ => BQ p.1 p.2.1 p.2.2 := by rw [hBQ]; exact bQ
  simp only [eBQ] at c2 ⊢
  clear eBQ hBQ bQ bY bI hY2
  obtain ⟨ml, hml⟩ : ∃ ml : α → ℕ → ℕ → Bool, ml = fun ξ e m => decide (e * Q ξ < 2 ^ m) :=
    ⟨_, rfl⟩
  obtain ⟨R, hRR⟩ : ∃ R : α → ℕ, R = fun ξ => 2 ^ n ξ / Q ξ := ⟨_, rfl⟩
  have el : ∀ ξ e m, (e * Q ξ < 2 ^ m) = (ml ξ e m = true) := fun ξ e m => by simp [hml]
  have eR : ∀ ξ, 2 ^ n ξ / Q ξ = R ξ := fun ξ => by rw [hRR]
  have hml' : PolyTime fun p : α × ℕ × ℕ => ml p.1 p.2.1 p.2.2 := by rw [hml]; exact hQl
  have hR' : PolyTime R := by rw [hRR]; exact hR
  simp only [el, eR]
  clear el eR hml hRR hQl hQl' hQb hQb' hQb1 hQi hQi0 hQR hQb2 hQl2 hR
  bitseq_cert2

/-- Certificate of `ofNatAddLaw.gen` with the constants given by their binary digits. -/
theorem ofNatAddLaw.gen_polyTime_ofBits {a c n : α → ℕ}
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2)
    (hc : PolyTime fun p : α × ℕ => (c p.1).testBit p.2) (hn : PolyTime n) :
    PolyTime (fun ξ => ofNatAddLaw.gen U (a ξ) (c ξ) (n ξ)) := by
  have hac := testBit_add_polyTime_ofBits ha hc
  simp only [ofNatAddLaw.gen, ofNatAddLaw.pack, count_iff_ofNat.gen, tallyVal_ofNat_true.gen,
    tallyVal_ofNat_false.gen, ofNat_eq_cond]
  obtain ⟨ab, hab⟩ : ∃ ab : α → ℕ → Bool, ab = fun ξ => (a ξ).testBit := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb : α → ℕ → Bool, cb = fun ξ => (c ξ).testBit := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : α → ℕ → Bool, sb = fun ξ => (a ξ + c ξ).testBit := ⟨_, rfl⟩
  have e3 : ∀ ξ, (a ξ + c ξ).testBit = sb ξ := fun ξ => by rw [hsb]
  have e1 : ∀ ξ, (a ξ).testBit = ab ξ := fun ξ => by rw [hab]
  have e2 : ∀ ξ, (c ξ).testBit = cb ξ := fun ξ => by rw [hcb]
  have ha' : PolyTime fun p : α × ℕ => ab p.1 p.2 := by rw [hab]; exact ha
  have hc' : PolyTime fun p : α × ℕ => cb p.1 p.2 := by rw [hcb]; exact hc
  have hs' : PolyTime fun p : α × ℕ => sb p.1 p.2 := by rw [hsb]; exact hac
  simp only [e3, e1, e2]
  clear e1 e2 e3 hab hcb hsb ha hc hac
  bitseq_cert2

set_option maxHeartbeats 400000 in
-- The generator is large (a case distinction per pair of ranks).
/-- Certificate of `umodAddLaw.gen` with the modulus `Q` given by data (as
`umodAddMulLaw.gen_polyTime_ofBits`). -/
theorem umodAddLaw.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Q n : α → ℕ} {X Y : α → BitSeq U} (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ × ℕ => decide (p.2.1 * Q p.1 < 2 ^ p.2.2))
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodAddLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ) (Y ξ)) := by
  have hQl' : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1) :=
    hQl.comp (g := fun p : α × ℕ => (p.1, p.2, n p.1)) (by fun_prop)
  have hQb' : PolyTime fun p : (α × ℕ) × ℕ => (p.1.2 * Q p.1.1).testBit p.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) (by fun_prop)
  have hQR : PolyTime fun p : α × ℕ => 2 ^ n p.1 / Q p.1 :=
    hR.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hQb2 : PolyTime fun p : (α × ℕ) × ℕ × ℕ => (p.2.1 * Q p.1.1).testBit p.2.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop)
  have hQl2 : PolyTime fun p : (α × ℕ) × ℕ => decide (p.2 * Q p.1.1 < 2 ^ n p.1.1) :=
    hQl'.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop)
  have hX2 := OpsMulCert.bits_reindex hX
  have hY2 := OpsMulCert.bits_reindex hY
  have c1X : PolyTime fun p : α × ℕ => umodCaseLaw.gen τ U (Q p.1) (n p.1) (X p.1) p.2 :=
    umodCaseLaw.gen_polyTime_ofBits τ (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hX2
      (by fun_prop) hQb2 hQl2 hQR
  have c1Y : PolyTime fun p : α × ℕ => umodCaseLaw.gen τ U (Q p.1) (n p.1) (Y p.1) p.2 :=
    umodCaseLaw.gen_polyTime_ofBits τ (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hY2
      (by fun_prop) hQb2 hQl2 hQR
  have c5X : PolyTime fun p : α × ℕ =>
      ultConstLowLaw.gen τ U (X p.1) (n p.1 - 2) (p.2 * Q p.1) (n p.1) :=
    ultConstLowLaw.gen_polyTime_ofBits τ (X := fun p : α × ℕ => X p.1) hX2 (by fun_prop) hQb'
      (by fun_prop)
  have c5Y : PolyTime fun p : α × ℕ =>
      ultConstLowLaw.gen τ U (Y p.1) (n p.1 - 2) (p.2 * Q p.1) (n p.1) :=
    ultConstLowLaw.gen_polyTime_ofBits τ (X := fun p : α × ℕ => Y p.1) hY2 (by fun_prop) hQb'
      (by fun_prop)
  have c7X : PolyTime fun ξ => rankOneHotLaw.gen τ U (Q ξ) (n ξ) (X ξ) :=
    rankOneHotLaw.gen_polyTime_ofBits τ hn hX hQb hQl' hR
  have c7Y : PolyTime fun ξ => rankOneHotLaw.gen τ U (Q ξ) (n ξ) (Y ξ) :=
    rankOneHotLaw.gen_polyTime_ofBits τ hn hY hQb hQl' hR
  have uX : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (X p.1) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hQR hQb2 hQl2 hX2
      (by fun_prop)
  have uY : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (Y p.1) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hQR hQb2 hQl2 hY2
      (by fun_prop)
  have gX : PolyTime fun p : α × ℕ => geC (X p.1) (p.2 * Q p.1) (n p.1) :=
    geC_polyTime_ofBits (X := fun p : α × ℕ => X p.1) (c := fun p : α × ℕ => p.2 * Q p.1)
      hX2 hQb' hQl' (by fun_prop)
  have gY : PolyTime fun p : α × ℕ => geC (Y p.1) (p.2 * Q p.1) (n p.1) :=
    geC_polyTime_ofBits (X := fun p : α × ℕ => Y p.1) (c := fun p : α × ℕ => p.2 * Q p.1)
      hY2 hQb' hQl' (by fun_prop)
  have bXY : PolyTime fun p : α × ℕ => uadd (X p.1) (Y p.1) p.2 := by fun_prop
  have uXY : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (uadd (X p.1) (Y p.1)) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hQR hQb2 hQl2
      (OpsMulCert.bits_reindex (F := fun ξ => uadd (X ξ) (Y ξ)) bXY) (by fun_prop)
  simp only [umodAddLaw.gen, umodAddLaw.pack,
    PTK.rank_left.gen, PTK.rank_left.pack,
    PTK.rank_not_ult_of_geC.gen, PTK.rank_not_ult_of_geC.pack,
    PTK.rank_high_contra.gen, PTK.rank_high_contra.pack, PTK.rank_not_geC_of_le.gen,
    PTK.rank_not_geC_of_le.pack, ofNatAddLaw.gen, ofNatAddLaw.pack, count_iff_ofNat.gen,
    tallyVal_ofNat_true.gen, ← add_mul, umodAddLaw, rankIs_eta]
  have mv : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (var : BitSeq ℕ) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (X := fun _ : α × ℕ => (var : BitSeq ℕ))
      (by fun_prop) hQR hQb2 hQl2 (by fun_prop) (by fun_prop)
  obtain ⟨T, hT⟩ : ∃ T : α → ℕ → Formula ℕ, T = fun ξ i => umodC (Q ξ) (n ξ) var i :=
    ⟨_, rfl⟩
  have eT : ∀ ξ i, umodC (Q ξ) (n ξ) var i = T ξ i := fun ξ i => by rw [hT]
  have hT' : PolyTime fun p : α × ℕ => T p.1 p.2 := by rw [hT]; exact mv
  simp only [eT]
  clear eT hT mv
  obtain ⟨GX, hGX⟩ : ∃ G : α → ℕ → Formula U, G = fun ξ e => geC (X ξ) (e * Q ξ) (n ξ) :=
    ⟨_, rfl⟩
  obtain ⟨GY, hGY⟩ : ∃ G : α → ℕ → Formula U, G = fun ξ e => geC (Y ξ) (e * Q ξ) (n ξ) :=
    ⟨_, rfl⟩
  obtain ⟨UX, hUX⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (X ξ) := ⟨_, rfl⟩
  obtain ⟨UY, hUY⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (Y ξ) := ⟨_, rfl⟩
  obtain ⟨UXY, hUXY⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (uadd (X ξ) (Y ξ)) :=
    ⟨_, rfl⟩
  have eGX : ∀ ξ e, geC (X ξ) (e * Q ξ) (n ξ) = GX ξ e := fun ξ e => by rw [hGX]
  have eGY : ∀ ξ e, geC (Y ξ) (e * Q ξ) (n ξ) = GY ξ e := fun ξ e => by rw [hGY]
  have eUX : ∀ ξ, umodC (Q ξ) (n ξ) (X ξ) = UX ξ := fun ξ => by rw [hUX]
  have eUY : ∀ ξ, umodC (Q ξ) (n ξ) (Y ξ) = UY ξ := fun ξ => by rw [hUY]
  have eUXY : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (X ξ) (Y ξ)) = UXY ξ := fun ξ => by rw [hUXY]
  have gX' : PolyTime fun p : α × ℕ => GX p.1 p.2 := by rw [hGX]; exact gX
  have gY' : PolyTime fun p : α × ℕ => GY p.1 p.2 := by rw [hGY]; exact gY
  have uX' : PolyTime fun p : α × ℕ => UX p.1 p.2 := by rw [hUX]; exact uX
  have uY' : PolyTime fun p : α × ℕ => UY p.1 p.2 := by rw [hUY]; exact uY
  have uXY' : PolyTime fun p : α × ℕ => UXY p.1 p.2 := by rw [hUXY]; exact uXY
  simp only [eGX, eGY, eUXY, eUX, eUY]
  clear eGX eGY eUX eUY eUXY hGX hGY hUX hUY hUXY gX gY uX uY uXY bXY
  have bS : PolyTime fun p : α × ℕ => uadd (UX p.1) (UY p.1) p.2 := by fun_prop
  have bZ : PolyTime fun p : (α × ℕ) × ℕ =>
      uadd (uadd (UX p.1.1) (UY p.1.1)) (BitSeq.ofNat (p.1.2 * Q p.1.1)) p.2 := by
    have hb : PolyTime fun p : (α × ℕ) × ℕ => (BitSeq.ofNat (p.1.2 * Q p.1.1) : BitSeq U) p.2 :=
      ofNat_polyTime_ofBits (c := fun p : (α × ℕ) × ℕ => p.1.2 * Q p.1.1)
        (hQb.comp (g := fun p : ((α × ℕ) × ℕ) × ℕ => (p.1.1.1, p.1.1.2, p.2)) (by fun_prop))
        (by fun_prop)
    exact uadd_polyTime (X := fun p : (α × ℕ) × ℕ => uadd (UX p.1.1) (UY p.1.1))
      (by fun_prop) (OpsMulCert.bits_reindex
        (F := fun p : α × ℕ => (BitSeq.ofNat (p.2 * Q p.1) : BitSeq U)) hb) (by fun_prop)
  have uS : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (uadd (UX p.1) (UY p.1)) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hQR hQb2 hQl2
      (OpsMulCert.bits_reindex (F := fun ξ => uadd (UX ξ) (UY ξ)) bS) (by fun_prop)
  have uZ : PolyTime fun p : (α × ℕ) × ℕ => umodC (Q p.1.1) (n p.1.1)
      (uadd (uadd (UX p.1.1) (UY p.1.1)) (BitSeq.ofNat (p.1.2 * Q p.1.1))) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : (α × ℕ) × ℕ => Q p.1.1) (by fun_prop)
      (hR.comp (g := fun p : (α × ℕ) × ℕ => p.1.1) (by fun_prop))
      (hQb.comp (g := fun p : ((α × ℕ) × ℕ) × ℕ × ℕ => (p.1.1.1, p.2.1, p.2.2)) (by fun_prop))
      (hQl'.comp (g := fun p : ((α × ℕ) × ℕ) × ℕ => (p.1.1.1, p.2)) (by fun_prop))
      (OpsMulCert.bits_reindex (F := fun p : α × ℕ =>
        uadd (uadd (UX p.1) (UY p.1)) (BitSeq.ofNat (p.2 * Q p.1))) bZ) (by fun_prop)
  have cM : PolyTime fun p : α × ℕ => umodAddMulLaw.gen τ (carryRecGen τ) U (Q p.1) (n p.1)
      (uadd (UX p.1) (UY p.1)) p.2 :=
    umodAddMulLaw.gen_polyTime_ofBits τ (Q := fun p : α × ℕ => Q p.1) (by fun_prop)
      (OpsMulCert.bits_reindex (F := fun ξ => uadd (UX ξ) (UY ξ)) bS) (by fun_prop)
      (hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop))
      (hQl.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop)) hQR
  obtain ⟨US, hUS⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (uadd (UX ξ) (UY ξ)) :=
    ⟨_, rfl⟩
  obtain ⟨UZ, hUZ⟩ : ∃ G : α → ℕ → BitSeq U, G = fun ξ e => umodC (Q ξ) (n ξ)
      (uadd (uadd (UX ξ) (UY ξ)) (BitSeq.ofNat (e * Q ξ))) := ⟨_, rfl⟩
  have eUS : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (UX ξ) (UY ξ)) = US ξ := fun ξ => by rw [hUS]
  have eUZ : ∀ ξ e, umodC (Q ξ) (n ξ) (uadd (uadd (UX ξ) (UY ξ)) (BitSeq.ofNat (e * Q ξ))) =
      UZ ξ e := fun ξ e => by rw [hUZ]
  have uS' : PolyTime fun p : α × ℕ => US p.1 p.2 := by rw [hUS]; exact uS
  have uZ' : PolyTime fun p : α × ℕ × ℕ => UZ p.1 p.2.1 p.2.2 := by
    rw [hUZ]; exact uZ.comp (g := fun p : α × ℕ × ℕ => ((p.1, p.2.1), p.2.2)) (by fun_prop)
  simp only [eUZ, eUS]
  clear eUS eUZ hUS hUZ uS uZ bZ
  have bQ : PolyTime fun p : α × ℕ × ℕ => (BitSeq.ofNat (p.2.1 * Q p.1) : BitSeq U) p.2.2 :=
    ofNat_polyTime_ofBits (c := fun p : α × ℕ × ℕ => p.2.1 * Q p.1)
      (hQb.comp (g := fun p : (α × ℕ × ℕ) × ℕ => (p.1.1, p.1.2.1, p.2)) (by fun_prop))
      (by fun_prop)
  obtain ⟨BQ, hBQ⟩ : ∃ B : α → ℕ → BitSeq U, B = fun ξ e => BitSeq.ofNat (e * Q ξ) := ⟨_, rfl⟩
  have eBQ : ∀ ξ e, (BitSeq.ofNat (e * Q ξ) : BitSeq U) = BQ ξ e := fun ξ e => by rw [hBQ]
  have bQ' : PolyTime fun p : α × ℕ × ℕ => BQ p.1 p.2.1 p.2.2 := by rw [hBQ]; exact bQ
  simp only [eBQ]
  clear eBQ hBQ bQ
  obtain ⟨mb, hmb⟩ : ∃ mb : α → ℕ → ℕ → Bool, mb = fun ξ e j => (e * Q ξ).testBit j := ⟨_, rfl⟩
  obtain ⟨ml, hml⟩ : ∃ ml : α → ℕ → ℕ → Bool, ml = fun ξ e m => decide (e * Q ξ < 2 ^ m) :=
    ⟨_, rfl⟩
  obtain ⟨R, hRR⟩ : ∃ R : α → ℕ, R = fun ξ => 2 ^ n ξ / Q ξ := ⟨_, rfl⟩
  have eb : ∀ ξ e j, (e * Q ξ).testBit j = mb ξ e j := fun ξ e j => by rw [hmb]
  have el : ∀ ξ e m, (e * Q ξ < 2 ^ m) = (ml ξ e m = true) := fun ξ e m => by simp [hml]
  have eR : ∀ ξ, 2 ^ n ξ / Q ξ = R ξ := fun ξ => by rw [hRR]
  have hmb' : PolyTime fun p : α × ℕ × ℕ => mb p.1 p.2.1 p.2.2 := by rw [hmb]; exact hQb
  have hml' : PolyTime fun p : α × ℕ × ℕ => ml p.1 p.2.1 p.2.2 := by rw [hml]; exact hQl
  have hR' : PolyTime R := by rw [hRR]; exact hR
  simp only [eb, el, eR]
  clear eb el eR hmb hml hRR hQl hQl' hQb hQb' hQR hQb2 hQl2 hR
  bitseq_cert2

/-- Certificate of `reconUmodC_addMul.gen` with the constant `a` given by its binary digits and the
modulus `Q` by data (as `umodAddMulLaw.gen_polyTime_ofBits`). -/
theorem reconUmodC_addMul.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims]
    [PolyTimeCRTData] {Q n : α → ℕ} {X : α → BitSeq U} {a k : α → ℕ}
    {π₁ : α → List (Derivation U)} (hn : PolyTime n) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2) (hk : PolyTime k)
    (hπ₁ : PolyTime π₁)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ × ℕ => decide (p.2.1 * Q p.1 < 2 ^ p.2.2))
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime
      (fun ξ => reconUmodC_addMul.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ) (a ξ) (k ξ) (π₁ ξ)) :=
      by
  have hQl' : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1) :=
    hQl.comp (g := fun p : α × ℕ => (p.1, p.2, n p.1)) (by fun_prop)
  have hQR : PolyTime fun p : α × ℕ => 2 ^ n p.1 / Q p.1 :=
    hR.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hQb2 : PolyTime fun p : (α × ℕ) × ℕ × ℕ => (p.2.1 * Q p.1.1).testBit p.2.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop)
  have hQl2 : PolyTime fun p : (α × ℕ) × ℕ => decide (p.2 * Q p.1.1 < 2 ^ n p.1.1) :=
    hQl'.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop)
  have hkQ : PolyTime fun p : α × ℕ => (k p.1 * Q p.1).testBit p.2 :=
    hQb.comp (g := fun p : α × ℕ => (p.1, k p.1, p.2)) (by fun_prop)
  have hakQ := testBit_add_polyTime_ofBits (k := fun ξ => k ξ * Q ξ) ha hkQ
  have bA : PolyTime fun p : α × ℕ => (BitSeq.ofNat (a p.1) : BitSeq U) p.2 :=
    ofNat_bits_ofBits ha
  have bK : PolyTime fun p : α × ℕ => (BitSeq.ofNat (k p.1 * Q p.1) : BitSeq U) p.2 :=
    ofNat_bits_ofBits (c := fun ξ => k ξ * Q ξ) hkQ
  have bAK : PolyTime fun p : α × ℕ => (BitSeq.ofNat (a p.1 + k p.1 * Q p.1) : BitSeq U) p.2 :=
    ofNat_bits_ofBits (c := fun ξ => a ξ + k ξ * Q ξ) hakQ
  have bXA : PolyTime fun p : α × ℕ => uadd (X p.1) (BitSeq.ofNat (a p.1)) p.2 :=
    uadd_bits' (B := fun ξ => BitSeq.ofNat (a ξ)) hX bA
  have g1 : PolyTime fun ξ =>
      reconUaddConstAssoc.gen τ (carryRecGen τ) U (X ξ) (a ξ) (k ξ * Q ξ) (n ξ) :=
    reconUaddConstAssoc.gen_polyTime_ofBits τ (b := fun ξ => k ξ * Q ξ) hX ha hkQ hn
  have gM : PolyTime fun ξ => umodAddMulLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ)
      (uadd (X ξ) (BitSeq.ofNat (a ξ))) (k ξ) :=
    umodAddMulLaw.gen_polyTime_ofBits τ hn bXA hk hQb hQl hR
  have u1 : PolyTime fun p : α × ℕ =>
      umodC (Q p.1) (n p.1) (uadd (X p.1) (BitSeq.ofNat (a p.1 + k p.1 * Q p.1))) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hQR hQb2 hQl2
      (OpsMulCert.bits_reindex (F := fun ξ => uadd (X ξ) (BitSeq.ofNat (a ξ + k ξ * Q ξ)))
        (uadd_bits' (B := fun ξ => BitSeq.ofNat (a ξ + k ξ * Q ξ)) hX bAK)) (by fun_prop)
  have u2 : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1)
      (uadd (uadd (X p.1) (BitSeq.ofNat (a p.1))) (BitSeq.ofNat (k p.1 * Q p.1))) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hQR hQb2 hQl2
      (OpsMulCert.bits_reindex (F := fun ξ =>
        uadd (uadd (X ξ) (BitSeq.ofNat (a ξ))) (BitSeq.ofNat (k ξ * Q ξ)))
        (uadd_bits' (A := fun ξ => uadd (X ξ) (BitSeq.ofNat (a ξ)))
          (B := fun ξ => BitSeq.ofNat (k ξ * Q ξ)) bXA bK))
      (by fun_prop)
  have u3 : PolyTime fun p : α × ℕ =>
      umodC (Q p.1) (n p.1) (uadd (X p.1) (BitSeq.ofNat (a p.1))) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hQR hQb2 hQl2
      (OpsMulCert.bits_reindex (F := fun ξ => uadd (X ξ) (BitSeq.ofNat (a ξ))) bXA)
      (by fun_prop)
  have mv : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (var : BitSeq ℕ) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (X := fun _ : α × ℕ => (var : BitSeq ℕ))
      (by fun_prop) hQR hQb2 hQl2 (by fun_prop) (by fun_prop)
  simp only [reconUmodC_addMul.gen, reconUmodC_addMul.pack]
  obtain ⟨T, hT⟩ : ∃ T : α → ℕ → Formula ℕ, T = fun ξ i => umodC (Q ξ) (n ξ) var i := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (Q ξ) (n ξ) (uadd (X ξ) (BitSeq.ofNat (a ξ + k ξ * Q ξ))) := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ)
      (uadd (uadd (X ξ) (BitSeq.ofNat (a ξ))) (BitSeq.ofNat (k ξ * Q ξ))) := ⟨_, rfl⟩
  obtain ⟨U3, hU3⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (Q ξ) (n ξ) (uadd (X ξ) (BitSeq.ofNat (a ξ))) := ⟨_, rfl⟩
  have eT : ∀ ξ i, umodC (Q ξ) (n ξ) var i = T ξ i := fun ξ i => by rw [hT]
  have e1 : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (X ξ) (BitSeq.ofNat (a ξ + k ξ * Q ξ))) = U1 ξ :=
    fun ξ => by rw [hU1]
  have e2 : ∀ ξ, umodC (Q ξ) (n ξ)
      (uadd (uadd (X ξ) (BitSeq.ofNat (a ξ))) (BitSeq.ofNat (k ξ * Q ξ))) = U2 ξ :=
    fun ξ => by rw [hU2]
  have e3 : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (X ξ) (BitSeq.ofNat (a ξ))) = U3 ξ :=
    fun ξ => by rw [hU3]
  have hT' : PolyTime fun p : α × ℕ => T p.1 p.2 := by rw [hT]; exact mv
  have u1' : PolyTime fun p : α × ℕ => U1 p.1 p.2 := by rw [hU1]; exact u1
  have u2' : PolyTime fun p : α × ℕ => U2 p.1 p.2 := by rw [hU2]; exact u2
  have u3' : PolyTime fun p : α × ℕ => U3 p.1 p.2 := by rw [hU3]; exact u3
  simp only [eT, e1, e2, e3]
  clear eT e1 e2 e3 hT hU1 hU2 hU3 mv u1 u2 u3
  obtain ⟨Ba, hBa⟩ : ∃ B : α → BitSeq U, B = fun ξ => BitSeq.ofNat (a ξ) := ⟨_, rfl⟩
  obtain ⟨Bk, hBk⟩ : ∃ B : α → BitSeq U, B = fun ξ => BitSeq.ofNat (k ξ * Q ξ) := ⟨_, rfl⟩
  obtain ⟨Bak, hBak⟩ : ∃ B : α → BitSeq U, B = fun ξ => BitSeq.ofNat (a ξ + k ξ * Q ξ) :=
    ⟨_, rfl⟩
  have ea : ∀ ξ, (BitSeq.ofNat (a ξ) : BitSeq U) = Ba ξ := fun ξ => by rw [hBa]
  have ek : ∀ ξ, (BitSeq.ofNat (k ξ * Q ξ) : BitSeq U) = Bk ξ := fun ξ => by rw [hBk]
  have eak : ∀ ξ, (BitSeq.ofNat (a ξ + k ξ * Q ξ) : BitSeq U) = Bak ξ := fun ξ => by rw [hBak]
  have bA' : PolyTime fun p : α × ℕ => Ba p.1 p.2 := by rw [hBa]; exact bA
  have bK' : PolyTime fun p : α × ℕ => Bk p.1 p.2 := by rw [hBk]; exact bK
  have bAK' : PolyTime fun p : α × ℕ => Bak p.1 p.2 := by rw [hBak]; exact bAK
  simp only [ea, ek, eak] at gM ⊢
  clear ea ek eak hBa hBk hBak bA bK bAK bXA hakQ
  bitseq_cert2

/-- Certificate of `reconUmodC_addConst_congr.gen` with the constant `a` given by its binary digits
and the modulus `Q` by data (as `umodAddMulLaw.gen_polyTime_ofBits`). -/
theorem reconUmodC_addConst_congr.gen_polyTime_ofBits (τ : TautFam) [PolyTimeModPrims]
    [PolyTimeCRTData] {Q n : α → ℕ} {X Y : α → BitSeq U} {a : α → ℕ}
    {π₁ π₂ π₃ : α → List (Derivation U)} (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (ha : PolyTime fun p : α × ℕ => (a p.1).testBit p.2) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) (hπ₃ : PolyTime π₃)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ × ℕ => decide (p.2.1 * Q p.1 < 2 ^ p.2.2))
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime
      (fun ξ => reconUmodC_addConst_congr.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ) (Y ξ) (a ξ)
        (π₁ ξ) (π₂ ξ) (π₃ ξ)) := by
  have hQl' : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1) :=
    hQl.comp (g := fun p : α × ℕ => (p.1, p.2, n p.1)) (by fun_prop)
  have hQR : PolyTime fun p : α × ℕ => 2 ^ n p.1 / Q p.1 :=
    hR.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hQb2 : PolyTime fun p : (α × ℕ) × ℕ × ℕ => (p.2.1 * Q p.1.1).testBit p.2.2 :=
    hQb.comp (g := fun p : (α × ℕ) × ℕ × ℕ => (p.1.1, p.2.1, p.2.2)) (by fun_prop)
  have hQl2 : PolyTime fun p : (α × ℕ) × ℕ => decide (p.2 * Q p.1.1 < 2 ^ n p.1.1) :=
    hQl'.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop)
  have bA : PolyTime fun p : α × ℕ => (BitSeq.ofNat (a p.1) : BitSeq U) p.2 :=
    ofNat_bits_ofBits ha
  have gX : PolyTime fun ξ => umodAddLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ)
      (BitSeq.ofNat (a ξ)) := umodAddLaw.gen_polyTime_ofBits τ hn hX bA hQb hQl hR
  have gY : PolyTime fun ξ => umodAddLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (Y ξ)
      (BitSeq.ofNat (a ξ)) := umodAddLaw.gen_polyTime_ofBits τ hn hY bA hQb hQl hR
  have mv : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (var : BitSeq ℕ) p.2 :=
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (X := fun _ : α × ℕ => (var : BitSeq ℕ))
      (by fun_prop) hQR hQb2 hQl2 (by fun_prop) (by fun_prop)
  have mU : ∀ {Z : α → BitSeq U}, (PolyTime fun p : α × ℕ => Z p.1 p.2) →
      PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (Z p.1) p.2 := fun hZ =>
    umodC_polyTime_ofBits (Q := fun p : α × ℕ => Q p.1) (by fun_prop) hQR hQb2 hQl2
      (OpsMulCert.bits_reindex hZ) (by fun_prop)
  simp only [reconUmodC_addConst_congr.gen, reconUmodC_addConst_congr.pack]
  obtain ⟨T, hT⟩ : ∃ T : α → ℕ → Formula ℕ, T = fun ξ i => umodC (Q ξ) (n ξ) var i := ⟨_, rfl⟩
  have eT : ∀ ξ i, umodC (Q ξ) (n ξ) var i = T ξ i := fun ξ i => by rw [hT]
  have hT' : PolyTime fun p : α × ℕ => T p.1 p.2 := by rw [hT]; exact mv
  simp only [eT]
  clear eT hT mv
  obtain ⟨Ba, hBa⟩ : ∃ B : α → BitSeq U, B = fun ξ => BitSeq.ofNat (a ξ) := ⟨_, rfl⟩
  have ea : ∀ ξ, (BitSeq.ofNat (a ξ) : BitSeq U) = Ba ξ := fun ξ => by rw [hBa]
  have bA' : PolyTime fun p : α × ℕ => Ba p.1 p.2 := by rw [hBa]; exact bA
  simp only [ea] at gX gY ⊢
  clear ea hBa bA
  have uX := mU hX
  have uY := mU hY
  have uA := mU bA'
  obtain ⟨UX, hUX⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (X ξ) := ⟨_, rfl⟩
  obtain ⟨UY, hUY⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (Y ξ) := ⟨_, rfl⟩
  obtain ⟨UA, hUA⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (Ba ξ) := ⟨_, rfl⟩
  obtain ⟨VX, hVX⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (uadd (X ξ) (Ba ξ)) :=
    ⟨_, rfl⟩
  obtain ⟨VY, hVY⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (uadd (Y ξ) (Ba ξ)) :=
    ⟨_, rfl⟩
  have vX := mU (Z := fun ξ => uadd (X ξ) (Ba ξ)) (uadd_bits' hX bA')
  have vY := mU (Z := fun ξ => uadd (Y ξ) (Ba ξ)) (uadd_bits' hY bA')
  have eX : ∀ ξ, umodC (Q ξ) (n ξ) (X ξ) = UX ξ := fun ξ => by rw [hUX]
  have eY : ∀ ξ, umodC (Q ξ) (n ξ) (Y ξ) = UY ξ := fun ξ => by rw [hUY]
  have eA : ∀ ξ, umodC (Q ξ) (n ξ) (Ba ξ) = UA ξ := fun ξ => by rw [hUA]
  have fX : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (X ξ) (Ba ξ)) = VX ξ := fun ξ => by rw [hVX]
  have fY : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (Y ξ) (Ba ξ)) = VY ξ := fun ξ => by rw [hVY]
  have uX' : PolyTime fun p : α × ℕ => UX p.1 p.2 := by rw [hUX]; exact uX
  have uY' : PolyTime fun p : α × ℕ => UY p.1 p.2 := by rw [hUY]; exact uY
  have uA' : PolyTime fun p : α × ℕ => UA p.1 p.2 := by rw [hUA]; exact uA
  have vX' : PolyTime fun p : α × ℕ => VX p.1 p.2 := by rw [hVX]; exact vX
  have vY' : PolyTime fun p : α × ℕ => VY p.1 p.2 := by rw [hVY]; exact vY
  simp only [fX, fY, eX, eY, eA]
  clear eX eY eA fX fY hUX hUY hUA hVX hVY uX uY uA vX vY
  have wX := mU (Z := fun ξ => uadd (UX ξ) (UA ξ)) (uadd_bits' uX' uA')
  have wY := mU (Z := fun ξ => uadd (UY ξ) (UA ξ)) (uadd_bits' uY' uA')
  obtain ⟨WX, hWX⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (uadd (UX ξ) (UA ξ)) :=
    ⟨_, rfl⟩
  obtain ⟨WY, hWY⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Q ξ) (n ξ) (uadd (UY ξ) (UA ξ)) :=
    ⟨_, rfl⟩
  have gX' : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (UX ξ) (UA ξ)) = WX ξ := fun ξ => by rw [hWX]
  have gY' : ∀ ξ, umodC (Q ξ) (n ξ) (uadd (UY ξ) (UA ξ)) = WY ξ := fun ξ => by rw [hWY]
  have wX' : PolyTime fun p : α × ℕ => WX p.1 p.2 := by rw [hWX]; exact wX
  have wY' : PolyTime fun p : α × ℕ => WY p.1 p.2 := by rw [hWY]; exact wY
  simp only [gX', gY']
  clear gX' gY' hWX hWY wX wY mU hQb2 hQl2 hQR hQl' hQb hQl hR
  bitseq_cert2


omit [PolyTimeFormulaModel] in
/-- The product of a basis is below `2 ^ reconBits qs`. -/
private theorem prod_lt_two_pow_reconBits (qs : List ℕ) : qs.prod < 2 ^ reconBits qs :=
  lt_of_le_of_lt (prod_le_two_pow_reconBits qs)
    (Nat.pow_lt_pow_right (by norm_num) (by have := two_le_reconBits qs; omega))

omit [PolyTimeFormulaModel] in
/-- The quotient `x / Q` for `x < 2 Q` and `Q < 2 ^ N`: a comparison. -/
private theorem div_eq_of_lt_two_mul {x Q N : ℕ} (hx : x < 2 * Q) (hQ : Q < 2 ^ N) :
    x / Q = bif ultConstMonoDir Q x (N + 1) then 1 else 0 := by
  have hx' : x < 2 ^ (N + 1) := by rw [Nat.pow_succ]; omega
  have hQ' : Q < 2 ^ (N + 1) := lt_of_lt_of_le hQ (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [ultConstMonoDir_eq' Q x (N + 1), Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hQ']
  by_cases h : Q ≤ x
  · simp only [h, decide_true, Bool.cond_true]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · simp only [h, decide_false, Bool.cond_false]
    exact Nat.div_eq_of_lt (by omega)

/-- The quotient `x / Q` for `x < 2 Q` and `Q < 2 ^ N`, from the digits of `x` and `Q`. -/
private theorem div_polyTime_ofBits {x Q N : α → ℕ}
    (hx : PolyTime fun p : α × ℕ => (x p.1).testBit p.2)
    (hQ : PolyTime fun p : α × ℕ => (Q p.1).testBit p.2) (hN : PolyTime N)
    (hx2 : ∀ ξ, x ξ < 2 * Q ξ) (hQN : ∀ ξ, Q ξ < 2 ^ N ξ) :
    PolyTime fun ξ => x ξ / Q ξ := by
  refine PolyTime.congr ?_ fun ξ => (div_eq_of_lt_two_mul (hx2 ξ) (hQN ξ)).symm
  simp only [ultConstMonoDir_closed]
  obtain ⟨xb, hxb⟩ : ∃ xb : α → ℕ → Bool, xb = fun ξ => (x ξ).testBit := ⟨_, rfl⟩
  obtain ⟨qb, hqb⟩ : ∃ qb : α → ℕ → Bool, qb = fun ξ => (Q ξ).testBit := ⟨_, rfl⟩
  have ex : ∀ ξ, (x ξ).testBit = xb ξ := fun ξ => by rw [hxb]
  have eq : ∀ ξ, (Q ξ).testBit = qb ξ := fun ξ => by rw [hqb]
  have hx' : PolyTime fun p : α × ℕ => xb p.1 p.2 := by rw [hxb]; exact hx
  have hq' : PolyTime fun p : α × ℕ => qb p.1 p.2 := by rw [hqb]; exact hQ
  simp only [ex, eq]
  clear ex eq hxb hqb hx hQ hx2 hQN
  bitseq_cert2

omit [DecidableEq U] in
/-- The bits of the shifted indicator families of a basis, with the shift given by its residues
`d ξ x % x` (the shift itself may be of exponential value). -/
private theorem shiftInd_polyTime_ofMod {ρ : α → ℕ → ℕ → Formula U} {d : α → ℕ → ℕ}
    (hρ : PolyTime fun ζ : α × ℕ × ℕ => ρ ζ.1 ζ.2.1 ζ.2.2)
    (hd : PolyTime fun ζ : α × ℕ => d ζ.1 ζ.2 % ζ.2) :
    PolyTime fun z : α × ℕ × ℕ => shiftInd z.2.1 (d z.1 z.2.1) (ρ z.1 z.2.1) z.2.2 := by
  have h1 : PolyTime fun z : α × ℕ × ℕ => d z.1 z.2.1 % z.2.1 :=
    hd.comp (g := fun z : α × ℕ × ℕ => (z.1, z.2.1)) (by fun_prop)
  have h2 : PolyTime fun z : α × ℕ × ℕ => (z.2.2 + z.2.1 - d z.1 z.2.1 % z.2.1) % z.2.1 := by
    fun_prop
  exact hρ.comp (g := fun z : α × ℕ × ℕ => (z.1, z.2.1, (z.2.2 + z.2.1 - d z.1 z.2.1 % z.2.1) %
    z.2.1)) (by fun_prop)

omit [PolyTimeFormulaModel] in
/-- The multiple `crtMul qs h k` at the head `h` of a suffix of the basis (or at the default `0`)
depends only on `k % h`. -/
private theorem crtMul_headD_mod (qs : List ℕ) (m k : ℕ) :
    CRT.crtMul qs ((reconSuffix qs m).headD default) (k % (reconSuffix qs m).headD default) =
      CRT.crtMul qs ((reconSuffix qs m).headD default) k := by
  unfold reconSuffix
  rcases hl : qs.drop (qs.length - m) with _ | ⟨a, t⟩
  · simp
  · have ha : a ∈ qs.drop (qs.length - m) := by rw [hl]; exact List.mem_cons_self
    exact CRT.crtMul_mod (List.mem_of_mem_drop ha) k

/-- Certificate of `reconShift_step.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). The numbers of exponential value are data by their binary digits: the
multiples `m * (Q - 1)` (from `PolyTimeCRTData`, as for `selSum_ult`) and the reduced sum
`S = (Σ_{x ∈ L} crtMul qs x (d x)) % Q` (`hS`); with the number of ranks `2 ^ n / Q` (`hpow_nQ`).
The other numbers (`(c_r + c_d) % Q`, `(c_d + S) % Q`, their quotients by `Q`, the sums) are
derived from these, from the fields of `PolyTimeCRTData`, by comparison and subtraction. The shift
`d` enters by its residues `d x % x` only (`hd`; it may be of exponential value, as `2 ^ k` in
`reconUnique_stepTrue`), and `c_d = crtMul qs p (d p)` by its digits (`hcd'`). -/
@[fun_prop, blueprint "uni:reconshift-step-gen-poly-time"
  (statement := /-- The generator of `reconShift\_step` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconShift_step.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U} {d : α → ℕ → ℕ} {p : α → ℕ} {L : α → List ℕ}
    {r n : α → ℕ} {π₁ : α → ℕ → Derivation U} {π₂ π₃ : α → Derivation U}
    {π₄ : α → List (Derivation U)} (hqs : PolyTime qs)
    (hρ : PolyTime fun ζ : α × ℕ × ℕ => ρ ζ.1 ζ.2.1 ζ.2.2)
    (hd : PolyTime fun ζ : α × ℕ => d ζ.1 ζ.2 % ζ.2) (hp : PolyTime p) (hL : PolyTime L)
    (hr : PolyTime r)
    (hn : PolyTime n) (hπ₁ : PolyTime fun ζ : α × ℕ => π₁ ζ.1 ζ.2) (hπ₂ : PolyTime π₂)
    (hπ₃ : PolyTime π₃) (hπ₄ : PolyTime π₄) (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q)
    (_hq1_L : ∀ ξ, ∀ q ∈ L ξ, 1 ≤ q) (hpow_nQ : PolyTime fun ξ => 2 ^ n ξ / (qs ξ).prod)
    (hS : PolyTime fun p : α × ℕ =>
      (((L p.1).map fun x => CRT.crtMul (qs p.1) x (d p.1 x)).sum % (qs p.1).prod).testBit p.2)
    (hcd' : PolyTime fun z : α × ℕ =>
      (CRT.crtMul (qs z.1) (p z.1) (d z.1 (p z.1))).testBit z.2) :
    PolyTime
      (fun ξ => reconShift_step.gen τ (carryRecGen τ) U (qs ξ) (ρ ξ) (d ξ) (p ξ) (L ξ) (r ξ) (n ξ)
        (π₁ ξ) (π₂ ξ) (π₃ ξ) (π₄ ξ)) := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  /- Bits of the sums of selected constants. -/
  have hρs : PolyTime fun z : α × ℕ × ℕ => shiftInd z.2.1 (d z.1 z.2.1) (ρ z.1 z.2.1) z.2.2 :=
    shiftInd_polyTime_ofMod hρ hd
  have sR := crtSum_bits (U := U) hqs hρ
  have sH := crtSum_bits (U := U) (ρ := fun ξ x i => shiftInd x (d ξ x) (ρ ξ x) i) hqs hρs
  have bSL := sR.comp (g := fun z : α × ℕ => (z.1, L z.1, z.2)) (by fun_prop)
  have bSPL := sR.comp (g := fun z : α × ℕ => (z.1, p z.1 :: L z.1, z.2)) (by fun_prop)
  have bSHL := sH.comp (g := fun z : α × ℕ => (z.1, L z.1, z.2)) (by fun_prop)
  have bSHPL := sH.comp (g := fun z : α × ℕ => (z.1, p z.1 :: L z.1, z.2)) (by fun_prop)
  have hdp : PolyTime fun ξ => d ξ (p ξ) % p ξ := hd.comp (g := fun ξ => (ξ, p ξ)) (by fun_prop)
  have hrd : PolyTime fun ξ => (r ξ + d ξ (p ξ)) % p ξ :=
    (show PolyTime fun ξ => (r ξ + d ξ (p ξ) % p ξ) % p ξ by fun_prop).congr fun ξ => by
      rw [Nat.add_mod_mod]
  /- The callees `selSum_cons` (a table of constants by its digits). -/
  have hw : PolyTime fun z : α × ℕ × ℕ => (CRT.crtMul (qs z.1) (p z.1) z.2.1).testBit z.2.2 :=
    PolyTimeCRTData.crtMulBit.comp (g := fun z : α × ℕ × ℕ => (qs z.1, p z.1, z.2.1, z.2.2))
      (by fun_prop)
  have SC1 : PolyTime fun ξ => selSum_cons.gen τ (carryRecGen τ) U (sumBlock (qs ξ).length) (p ξ)
      (CRT.crtMul (qs ξ) (p ξ)) (ρ ξ (p ξ))
      ((L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) (r ξ) (n ξ) (π₁ ξ) :=
    selSum_cons.gen_polyTime_ofBits τ (by fun_prop) hp hw
      (hρ.comp (g := fun z : α × ℕ => (z.1, p z.1, z.2)) (by fun_prop))
      (crtSel_rows hqs hρ hL) hr hn hπ₁ (by fun_prop)
  have SC2 : PolyTime fun ξ => selSum_cons.gen τ (carryRecGen τ) U (sumBlock (qs ξ).length) (p ξ)
      (CRT.crtMul (qs ξ) (p ξ)) (shiftInd (p ξ) (d ξ (p ξ)) (ρ ξ (p ξ)))
      ((L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x)))
      ((r ξ + d ξ (p ξ)) % p ξ) (n ξ) fun r => π₁ ξ ((r + p ξ - d ξ (p ξ) % p ξ) % p ξ) :=
    selSum_cons.gen_polyTime_ofBits τ (by fun_prop) hp hw
      (hρs.comp (g := fun z : α × ℕ => (z.1, p z.1, z.2)) (by fun_prop))
      (crtSel_rows (ρ := fun ξ x i => shiftInd x (d ξ x) (ρ ξ x) i) hqs hρs hL) hrd hn
      (hπ₁.comp (g := fun z : α × ℕ => (z.1, (z.2 + p z.1 - d z.1 (p z.1) % p z.1) % p z.1))
        (by have := hdp.comp (g := fun z : α × ℕ => z.1) (by fun_prop); fun_prop)) (by fun_prop)
  /- The numbers of exponential value, named; their digits. -/
  obtain ⟨Qf, hQf⟩ : ∃ G : α → ℕ, G = fun ξ => (qs ξ).prod := ⟨_, rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ G : α → ℕ, G = fun ξ => CRT.crtMul (qs ξ) (p ξ) (r ξ) := ⟨_, rfl⟩
  obtain ⟨cd, hcd⟩ : ∃ G : α → ℕ, G = fun ξ => CRT.crtMul (qs ξ) (p ξ) (d ξ (p ξ)) := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ G : α → ℕ, G = fun ξ => CRT.crtMul (qs ξ) (p ξ) ((r ξ + d ξ (p ξ)) % p ξ) :=
    ⟨_, rfl⟩
  obtain ⟨S, hSS⟩ : ∃ G : α → ℕ,
      G = fun ξ => ((L ξ).map fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ G : α → ℕ, G = fun ξ => (cr ξ + cd ξ) % Qf ξ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ G : α → ℕ, G = fun ξ => (cd ξ + S ξ) % Qf ξ := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ G : α → ℕ, G = fun ξ => (cr ξ + cd ξ) / Qf ξ := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ G : α → ℕ, G = fun ξ => (cd ξ + S ξ) / Qf ξ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ G : α → ℕ, G = fun ξ => (L ξ).length * (Qf ξ - 1) + 1 := ⟨_, rfl⟩
  have hQpos : ∀ ξ, 0 < Qf ξ := fun ξ => by
    subst hQf; exact List.prod_pos fun q hq => hq1_qs ξ q hq
  have dQm : PolyTime fun z : α × ℕ × ℕ => (z.2.1 * Qf z.1).testBit z.2.2 := by
    rw [hQf]
    exact PolyTimeCRTData.mulProdBit.comp (g := fun z : α × ℕ × ℕ => (qs z.1, z.2.1, z.2.2))
      (by fun_prop)
  have dQ : PolyTime fun z : α × ℕ => (Qf z.1).testBit z.2 :=
    (dQm.comp (g := fun z : α × ℕ => (z.1, 1, z.2)) (by fun_prop)).congr fun z => by simp
  have hQl : PolyTime fun z : α × ℕ × ℕ => decide (z.2.1 * Qf z.1 < 2 ^ z.2.2) := by
    rw [hQf]
    exact (decide_mul_prod_lt_polyTime (α := α × ℕ) (qs := fun y => qs y.1) (n := fun y => y.2)
      (by fun_prop) (by fun_prop)).comp
      (g := fun z : α × ℕ × ℕ => ((z.1, z.2.2), z.2.1)) (by fun_prop)
  have hRQ : PolyTime fun ξ => 2 ^ n ξ / Qf ξ := by rw [hQf]; exact hpow_nQ
  have hQN : ∀ ξ, Qf ξ < 2 ^ reconBits (qs ξ) := fun ξ => by
    rw [hQf]; exact prod_lt_two_pow_reconBits _
  have dcr : PolyTime fun z : α × ℕ => (cr z.1).testBit z.2 := by
    rw [hcr]
    exact PolyTimeCRTData.crtMulBit.comp (g := fun z : α × ℕ => (qs z.1, p z.1, r z.1, z.2))
      (by fun_prop)
  have dcd : PolyTime fun z : α × ℕ => (cd z.1).testBit z.2 := by
    rw [hcd]; exact hcd'
  have dcs : PolyTime fun z : α × ℕ => (cs z.1).testBit z.2 := by
    rw [hcs]
    exact PolyTimeCRTData.crtMulBit.comp
      (g := fun z : α × ℕ => (qs z.1, p z.1, (r z.1 + d z.1 (p z.1)) % p z.1, z.2))
      (by have := hrd.comp (g := fun z : α × ℕ => z.1) (by fun_prop); fun_prop)
  have dS : PolyTime fun z : α × ℕ => (S z.1).testBit z.2 := by rw [hSS, hQf]; exact hS
  have ltr : ∀ ξ, cr ξ < Qf ξ := fun ξ => by
    have := hQpos ξ; subst hcr hQf; exact Nat.mod_lt _ this
  have ltd : ∀ ξ, cd ξ < Qf ξ := fun ξ => by
    have := hQpos ξ; subst hcd hQf; exact Nat.mod_lt _ this
  have ltS : ∀ ξ, S ξ < Qf ξ := fun ξ => by rw [hSS]; exact Nat.mod_lt _ (hQpos ξ)
  have dSum1 := testBit_add_polyTime_ofBits dcr dcd
  have dSum2 := testBit_add_polyTime_ofBits dcd dS
  have dA : PolyTime fun z : α × ℕ => (A z.1).testBit z.2 := by
    rw [hA]
    exact testBit_mod_polyTime_ofBits (x := fun ξ => cr ξ + cd ξ)
      (N := fun ξ => reconBits (qs ξ)) dSum1 dQ (by fun_prop)
      (fun ξ => by have := ltr ξ; have := ltd ξ; omega) hQN
  have dB : PolyTime fun z : α × ℕ => (B z.1).testBit z.2 := by
    rw [hB]
    exact testBit_mod_polyTime_ofBits (x := fun ξ => cd ξ + S ξ)
      (N := fun ξ => reconBits (qs ξ)) dSum2 dQ (by fun_prop)
      (fun ξ => by have := ltd ξ; have := ltS ξ; omega) hQN
  have hk₁' : PolyTime k₁ := by
    rw [hk₁]
    exact div_polyTime_ofBits (x := fun ξ => cr ξ + cd ξ)
      (N := fun ξ => reconBits (qs ξ)) dSum1 dQ (by fun_prop)
      (fun ξ => by have := ltr ξ; have := ltd ξ; omega) hQN
  have hk₂' : PolyTime k₂ := by
    rw [hk₂]
    exact div_polyTime_ofBits (x := fun ξ => cd ξ + S ξ)
      (N := fun ξ => reconBits (qs ξ)) dSum2 dQ (by fun_prop)
      (fun ξ => by have := ltd ξ; have := ltS ξ; omega) hQN
  have dK : PolyTime fun z : α × ℕ => (K z.1).testBit z.2 := by
    subst hK hQf
    beta_reduce
    exact testBit_add_polyTime_ofBits (a := fun ξ => (L ξ).length * ((qs ξ).prod - 1))
      (k := fun _ : α => 1)
      (hmQ.comp (g := fun z : α × ℕ => (z.1, (L z.1).length, z.2)) (by fun_prop))
      ((PolyTime.cond (show PolyTime fun z : α × ℕ => decide (z.2 = 0) by fun_prop)
        (PolyTime.const true) (PolyTime.const false)).congr fun z => by
          rcases z with ⟨_, _ | k⟩ <;> simp [Nat.testBit_succ])
  have dSA := testBit_add_polyTime_ofBits dS dA
  have dScc := testBit_add_polyTime_ofBits (a := fun ξ => S ξ + cr ξ)
    (testBit_add_polyTime_ofBits dS dcr) dcd
  have dcB := testBit_add_polyTime_ofBits dcr dB
  have dSAk : PolyTime fun z : α × ℕ => (S z.1 + A z.1 + k₁ z.1 * Qf z.1).testBit z.2 :=
    (testBit_add_polyTime_ofBits (k := fun ξ => cr ξ + cd ξ) dS dSum1).congr fun z => by
      rw [Nat.add_assoc, hA, hk₁, Nat.mod_add_div']
  have dcBk : PolyTime fun z : α × ℕ => (cr z.1 + B z.1 + k₂ z.1 * Qf z.1).testBit z.2 :=
    (testBit_add_polyTime_ofBits (k := fun ξ => cd ξ + S ξ) dcr dSum2).congr fun z => by
      rw [Nat.add_assoc, hB, hk₂, Nat.mod_add_div']
  simp only [reconShift_step.gen, reconShift_step.pack]
  obtain ⟨SL, hSL⟩ : ∃ G : α → BitSeq U, G = fun ξ => usumB (sumBlock (qs ξ).length)
      ((L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) := ⟨_, rfl⟩
  obtain ⟨SPL, hSPL⟩ : ∃ G : α → BitSeq U, G = fun ξ => usumB (sumBlock (qs ξ).length)
      ((p ξ :: L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) := ⟨_, rfl⟩
  obtain ⟨SHL, hSHL⟩ : ∃ G : α → BitSeq U, G = fun ξ => usumB (sumBlock (qs ξ).length)
      ((L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) :=
    ⟨_, rfl⟩
  obtain ⟨SHPL, hSHPL⟩ : ∃ G : α → BitSeq U, G = fun ξ => usumB (sumBlock (qs ξ).length)
      ((p ξ :: L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) :=
    ⟨_, rfl⟩
  have e1 : ∀ ξ, usumB (sumBlock (qs ξ).length)
      ((L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) = SL ξ := fun ξ => by rw [hSL]
  have e2 : ∀ ξ, usumB (sumBlock (qs ξ).length)
      ((p ξ :: L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) = SPL ξ := fun ξ => by
    rw [hSPL]
  have e3 : ∀ ξ, usumB (sumBlock (qs ξ).length)
      ((L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) =
      SHL ξ := fun ξ => by rw [hSHL]
  have e4 : ∀ ξ, usumB (sumBlock (qs ξ).length)
      ((p ξ :: L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) =
      SHPL ξ := fun ξ => by rw [hSHPL]
  have e4' : ∀ ξ, usumB (sumBlock (qs ξ).length)
      (selSeq (p ξ) (CRT.crtMul (qs ξ) (p ξ)) (shiftInd (p ξ) (d ξ (p ξ)) (ρ ξ (p ξ))) ::
        (L ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) =
      SHPL ξ := fun ξ => by rw [hSHPL]; rfl
  simp only [e1, e2, e3, e4, e4']
  clear e1 e2 e3 e4 e4'
  have fQ : ∀ ξ, (qs ξ).prod = Qf ξ := fun ξ => by rw [hQf]
  have fcr : ∀ ξ, CRT.crtMul (qs ξ) (p ξ) (r ξ) = cr ξ := fun ξ => by rw [hcr]
  have fcd : ∀ ξ, CRT.crtMul (qs ξ) (p ξ) (d ξ (p ξ)) = cd ξ := fun ξ => by rw [hcd]
  have fcs : ∀ ξ, CRT.crtMul (qs ξ) (p ξ) ((r ξ + d ξ (p ξ)) % p ξ) = cs ξ := fun ξ => by rw [hcs]
  have fS : ∀ ξ, ((L ξ).map fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ = S ξ := fun ξ => by
    rw [hSS]
  have fA : ∀ ξ, (cr ξ + cd ξ) % Qf ξ = A ξ := fun ξ => by rw [hA]
  have fB : ∀ ξ, (cd ξ + S ξ) % Qf ξ = B ξ := fun ξ => by rw [hB]
  have fk₁ : ∀ ξ, (cr ξ + cd ξ) / Qf ξ = k₁ ξ := fun ξ => by rw [hk₁]
  have fk₂ : ∀ ξ, (cd ξ + S ξ) / Qf ξ = k₂ ξ := fun ξ => by rw [hk₂]
  have fK : ∀ ξ, (L ξ).length * (Qf ξ - 1) + 1 = K ξ := fun ξ => by rw [hK]
  simp only [fQ, fcr, fcd, fcs, fS, fA, fB, fk₁, fk₂, fK]
  clear fQ fcr fcd fcs fS fA fB fk₁ fk₂ fK hQf hcr hcd hcs hSS hA hB hk₁ hk₂ hK ltr ltd ltS hQN
    hQpos dSum1 dSum2 hS hmQ hpow_nQ hcd' hrd
  /- The constants as bit sequences. -/
  have nS := ofNat_bits_ofBits (U := U) dS
  have nA := ofNat_bits_ofBits (U := U) dA
  have nB := ofNat_bits_ofBits (U := U) dB
  have ncr := ofNat_bits_ofBits (U := U) dcr
  have ncs := ofNat_bits_ofBits (U := U) dcs
  have nSA := ofNat_bits_ofBits (U := U) (c := fun ξ => S ξ + A ξ) dSA
  have nScc := ofNat_bits_ofBits (U := U) (c := fun ξ => S ξ + cr ξ + cd ξ) dScc
  have ncB := ofNat_bits_ofBits (U := U) (c := fun ξ => cr ξ + B ξ) dcB
  have nSAk := ofNat_bits_ofBits (U := U) (c := fun ξ => S ξ + A ξ + k₁ ξ * Qf ξ) dSAk
  have ncBk := ofNat_bits_ofBits (U := U) (c := fun ξ => cr ξ + B ξ + k₂ ξ * Qf ξ) dcBk
  obtain ⟨NS, hNS⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (S ξ) := ⟨_, rfl⟩
  obtain ⟨NA, hNA⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (A ξ) := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (B ξ) := ⟨_, rfl⟩
  obtain ⟨Ncr, hNcr⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (cr ξ) := ⟨_, rfl⟩
  obtain ⟨Ncs, hNcs⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (cs ξ) := ⟨_, rfl⟩
  obtain ⟨NSA, hNSA⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (S ξ + A ξ) := ⟨_, rfl⟩
  obtain ⟨NScc, hNScc⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (S ξ + cr ξ + cd ξ) :=
    ⟨_, rfl⟩
  obtain ⟨NcB, hNcB⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (cr ξ + B ξ) := ⟨_, rfl⟩
  obtain ⟨NSAk, hNSAk⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => BitSeq.ofNat (S ξ + A ξ + k₁ ξ * Qf ξ) := ⟨_, rfl⟩
  obtain ⟨NcBk, hNcBk⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => BitSeq.ofNat (cr ξ + B ξ + k₂ ξ * Qf ξ) := ⟨_, rfl⟩
  have gS : ∀ ξ, (BitSeq.ofNat (S ξ) : BitSeq U) = NS ξ := fun ξ => by rw [hNS]
  have gA : ∀ ξ, (BitSeq.ofNat (A ξ) : BitSeq U) = NA ξ := fun ξ => by rw [hNA]
  have gB : ∀ ξ, (BitSeq.ofNat (B ξ) : BitSeq U) = NB ξ := fun ξ => by rw [hNB]
  have gcr : ∀ ξ, (BitSeq.ofNat (cr ξ) : BitSeq U) = Ncr ξ := fun ξ => by rw [hNcr]
  have gcs : ∀ ξ, (BitSeq.ofNat (cs ξ) : BitSeq U) = Ncs ξ := fun ξ => by rw [hNcs]
  have gSA : ∀ ξ, (BitSeq.ofNat (S ξ + A ξ) : BitSeq U) = NSA ξ := fun ξ => by rw [hNSA]
  have gScc : ∀ ξ, (BitSeq.ofNat (S ξ + cr ξ + cd ξ) : BitSeq U) = NScc ξ := fun ξ => by
    rw [hNScc]
  have gcB : ∀ ξ, (BitSeq.ofNat (cr ξ + B ξ) : BitSeq U) = NcB ξ := fun ξ => by rw [hNcB]
  have gSAk : ∀ ξ, (BitSeq.ofNat (S ξ + A ξ + k₁ ξ * Qf ξ) : BitSeq U) = NSAk ξ := fun ξ => by
    rw [hNSAk]
  have gcBk : ∀ ξ, (BitSeq.ofNat (cr ξ + B ξ + k₂ ξ * Qf ξ) : BitSeq U) = NcBk ξ := fun ξ => by
    rw [hNcBk]
  have nS' : PolyTime fun z : α × ℕ => NS z.1 z.2 := by rw [hNS]; exact nS
  have nA' : PolyTime fun z : α × ℕ => NA z.1 z.2 := by rw [hNA]; exact nA
  have nB' : PolyTime fun z : α × ℕ => NB z.1 z.2 := by rw [hNB]; exact nB
  have ncr' : PolyTime fun z : α × ℕ => Ncr z.1 z.2 := by rw [hNcr]; exact ncr
  have ncs' : PolyTime fun z : α × ℕ => Ncs z.1 z.2 := by rw [hNcs]; exact ncs
  have nSA' : PolyTime fun z : α × ℕ => NSA z.1 z.2 := by rw [hNSA]; exact nSA
  have nScc' : PolyTime fun z : α × ℕ => NScc z.1 z.2 := by rw [hNScc]; exact nScc
  have ncB' : PolyTime fun z : α × ℕ => NcB z.1 z.2 := by rw [hNcB]; exact ncB
  have nSAk' : PolyTime fun z : α × ℕ => NSAk z.1 z.2 := by rw [hNSAk]; exact nSAk
  have ncBk' : PolyTime fun z : α × ℕ => NcBk z.1 z.2 := by rw [hNcBk]; exact ncBk
  simp only [gS, gA, gB, gcr, gcs, gSA, gScc, gcB, gSAk, gcBk]
  clear gS gA gB gcr gcs gSA gScc gcB gSAk gcBk hNS hNA hNB hNcr hNcs hNSA hNScc hNcB hNSAk hNcBk
    nS nA nB ncr ncs nSA nScc ncB nSAk ncBk
  have bSL' : PolyTime fun z : α × ℕ => SL z.1 z.2 := by rw [hSL]; exact bSL
  have bSPL' : PolyTime fun z : α × ℕ => SPL z.1 z.2 := by rw [hSPL]; exact bSPL
  have bSHL' : PolyTime fun z : α × ℕ => SHL z.1 z.2 := by rw [hSHL]; exact bSHL
  have bSHPL' : PolyTime fun z : α × ℕ => SHPL z.1 z.2 := by rw [hSHPL]; exact bSHPL
  clear hSL hSPL hSHL hSHPL bSL bSPL bSHL bSHPL sR sH
  /- The callees that read a number of exponential value, by its digits. -/
  have d0 : PolyTime fun z : α × ℕ => (0 : ℕ).testBit z.2 :=
    (PolyTime.const false).congr fun z => by simp
  have RU1 : PolyTime fun ξ => reconUltConst_uadd.gen τ (carryRecGen τ) U (SHL ξ) (K ξ) 0 (n ξ)
      (π₃ ξ) := reconUltConst_uadd.gen_polyTime_ofBits τ (a := fun _ => 0) bSHL' dK d0 hn hπ₃
  have RU2 : PolyTime fun ξ => reconUltConst_uadd.gen τ (carryRecGen τ) U (SL ξ) (K ξ) (S ξ) (n ξ)
      (π₂ ξ) := reconUltConst_uadd.gen_polyTime_ofBits τ bSL' dK dS hn hπ₂
  have RA1 : PolyTime fun ξ => reconUaddConstAssoc.gen τ (carryRecGen τ) U (SL ξ) (S ξ) (A ξ)
      (n ξ) := reconUaddConstAssoc.gen_polyTime_ofBits τ bSL' dS dA hn
  have RA2 : PolyTime fun ξ => reconUaddConstAssoc.gen τ (carryRecGen τ) U (SL ξ) (cr ξ) (B ξ)
      (n ξ) := reconUaddConstAssoc.gen_polyTime_ofBits τ bSL' dcr dB hn
  have P2 : PolyTime fun ξ => List.take ((SL ξ).zeroSeqs (n ξ - 2) (n ξ)).length
      (List.take ((SL ξ).zeroSeqs (n ξ - 2) (n ξ) ++
        (uadd (SL ξ) (NS ξ)).zeroSeqs (n ξ - 2) (n ξ)).length
        (reconUltConst_uadd.gen τ (carryRecGen τ) U (SL ξ) (K ξ) (S ξ) (n ξ) (π₂ ξ))) := by
    fun_prop
  have RM1 : PolyTime fun ξ => reconUmodC_addMul.gen τ (carryRecGen τ) U (Qf ξ) (n ξ) (SL ξ)
      (S ξ + A ξ) (k₁ ξ) (List.take ((SL ξ).zeroSeqs (n ξ - 2) (n ξ)).length
      (List.take ((SL ξ).zeroSeqs (n ξ - 2) (n ξ) ++
        (uadd (SL ξ) (NS ξ)).zeroSeqs (n ξ - 2) (n ξ)).length
        (reconUltConst_uadd.gen τ (carryRecGen τ) U (SL ξ) (K ξ) (S ξ) (n ξ) (π₂ ξ)))) :=
    reconUmodC_addMul.gen_polyTime_ofBits τ (a := fun ξ => S ξ + A ξ) hn bSL' dSA hk₁' P2 dQm
      hQl hRQ
  have RM2 : PolyTime fun ξ => reconUmodC_addMul.gen τ (carryRecGen τ) U (Qf ξ) (n ξ) (SL ξ)
      (cr ξ + B ξ) (k₂ ξ) (List.take ((SL ξ).zeroSeqs (n ξ - 2) (n ξ)).length
      (List.take ((SL ξ).zeroSeqs (n ξ - 2) (n ξ) ++
        (uadd (SL ξ) (NS ξ)).zeroSeqs (n ξ - 2) (n ξ)).length
        (reconUltConst_uadd.gen τ (carryRecGen τ) U (SL ξ) (K ξ) (S ξ) (n ξ) (π₂ ξ)))) :=
    reconUmodC_addMul.gen_polyTime_ofBits τ (a := fun ξ => cr ξ + B ξ) hn bSL' dcB hk₂' P2 dQm
      hQl hRQ
  have RK : PolyTime fun ξ => reconUmodC_addConst_congr.gen τ (carryRecGen τ) U (Qf ξ) (n ξ)
      (SHL ξ) (uadd (SL ξ) (NS ξ)) (A ξ)
      (List.take ((SHL ξ).zeroSeqs (n ξ - 2) (n ξ)).length
        (List.take ((SHL ξ).zeroSeqs (n ξ - 2) (n ξ) ++
          (uadd (SHL ξ) (BitSeq.ofNat 0)).zeroSeqs (n ξ - 2) (n ξ)).length
          (reconUltConst_uadd.gen τ (carryRecGen τ) U (SHL ξ) (K ξ) 0 (n ξ) (π₃ ξ))))
      (List.drop ((SL ξ).zeroSeqs (n ξ - 2) (n ξ)).length
        (List.take ((SL ξ).zeroSeqs (n ξ - 2) (n ξ) ++
          (uadd (SL ξ) (NS ξ)).zeroSeqs (n ξ - 2) (n ξ)).length
          (reconUltConst_uadd.gen τ (carryRecGen τ) U (SL ξ) (K ξ) (S ξ) (n ξ) (π₂ ξ))))
      (π₄ ξ) :=
    reconUmodC_addConst_congr.gen_polyTime_ofBits τ (Y := fun ξ => uadd (SL ξ) (NS ξ)) hn bSHL'
      (uadd_bits' bSL' nS') dA (by fun_prop) (by fun_prop) hπ₄ dQm hQl hRQ
  /- The reductions modulo `Q` of the bit sequences of the generator, named. -/
  have hQl2 : PolyTime fun z : (α × ℕ) × ℕ => decide (z.2 * Qf z.1.1 < 2 ^ n z.1.1) :=
    hQl.comp (g := fun z : (α × ℕ) × ℕ => (z.1.1, z.2, n z.1.1)) (by fun_prop)
  have mU : ∀ {Z : α → BitSeq U}, (PolyTime fun z : α × ℕ => Z z.1 z.2) →
      PolyTime fun z : α × ℕ => umodC (Qf z.1) (n z.1) (Z z.1) z.2 := fun hZ =>
    umodC_polyTime_ofBits (Q := fun z : α × ℕ => Qf z.1) (by fun_prop)
      (hRQ.comp (g := fun z : α × ℕ => z.1) (by fun_prop))
      (dQm.comp (g := fun z : (α × ℕ) × ℕ × ℕ => (z.1.1, z.2.1, z.2.2)) (by fun_prop)) hQl2
      (OpsMulCert.bits_reindex hZ) (by fun_prop)
  have mv : PolyTime fun z : α × ℕ => umodC (Qf z.1) (n z.1) (var : BitSeq ℕ) z.2 :=
    umodC_polyTime_ofBits (Q := fun z : α × ℕ => Qf z.1) (X := fun _ : α × ℕ => (var : BitSeq ℕ))
      (by fun_prop) (hRQ.comp (g := fun z : α × ℕ => z.1) (by fun_prop))
      (dQm.comp (g := fun z : (α × ℕ) × ℕ × ℕ => (z.1.1, z.2.1, z.2.2)) (by fun_prop)) hQl2
      (by fun_prop) (by fun_prop)
  obtain ⟨T, hT⟩ : ∃ T : α → ℕ → Formula ℕ, T = fun ξ i => umodC (Qf ξ) (n ξ) var i := ⟨_, rfl⟩
  have eT : ∀ ξ i, umodC (Qf ξ) (n ξ) var i = T ξ i := fun ξ i => by rw [hT]
  have hT' : PolyTime fun z : α × ℕ => T z.1 z.2 := by rw [hT]; exact mv
  have uM1 := mU (Z := fun ξ => SHPL ξ) (bSHPL')
  obtain ⟨M1, hM1⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (n ξ) (SHPL ξ) := ⟨_, rfl⟩
  have eM1 : ∀ ξ, umodC (Qf ξ) (n ξ) (SHPL ξ) = M1 ξ := fun ξ => by rw [hM1]
  have uM1' : PolyTime fun z : α × ℕ => M1 z.1 z.2 := by rw [hM1]; exact uM1
  have uM2 := mU (Z := fun ξ => uadd (SHL ξ) (NA ξ)) (uadd_bits' bSHL' nA')
  obtain ⟨M2, hM2⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (n ξ) (uadd (SHL ξ) (NA ξ)) :=
    ⟨_, rfl⟩
  have eM2 : ∀ ξ, umodC (Qf ξ) (n ξ) (uadd (SHL ξ) (NA ξ)) = M2 ξ := fun ξ => by rw [hM2]
  have uM2' : PolyTime fun z : α × ℕ => M2 z.1 z.2 := by rw [hM2]; exact uM2
  have uM3 := mU (Z := fun ξ => uadd (SL ξ) (NSA ξ)) (uadd_bits' bSL' nSA')
  obtain ⟨M3, hM3⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NSA ξ)) :=
    ⟨_, rfl⟩
  have eM3 : ∀ ξ, umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NSA ξ)) = M3 ξ := fun ξ => by rw [hM3]
  have uM3' : PolyTime fun z : α × ℕ => M3 z.1 z.2 := by rw [hM3]; exact uM3
  have uM4 := mU (Z := fun ξ => uadd (SL ξ) (NSAk ξ)) (uadd_bits' bSL' nSAk')
  obtain ⟨M4, hM4⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NSAk ξ)) :=
    ⟨_, rfl⟩
  have eM4 : ∀ ξ, umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NSAk ξ)) = M4 ξ := fun ξ => by rw [hM4]
  have uM4' : PolyTime fun z : α × ℕ => M4 z.1 z.2 := by rw [hM4]; exact uM4
  have uM5 := mU (Z := fun ξ => uadd (SL ξ) (NScc ξ)) (uadd_bits' bSL' nScc')
  obtain ⟨M5, hM5⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NScc ξ)) :=
    ⟨_, rfl⟩
  have eM5 : ∀ ξ, umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NScc ξ)) = M5 ξ := fun ξ => by rw [hM5]
  have uM5' : PolyTime fun z : α × ℕ => M5 z.1 z.2 := by rw [hM5]; exact uM5
  have uM6 := mU (Z := fun ξ => uadd (SL ξ) (NcB ξ)) (uadd_bits' bSL' ncB')
  obtain ⟨M6, hM6⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NcB ξ)) :=
    ⟨_, rfl⟩
  have eM6 : ∀ ξ, umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NcB ξ)) = M6 ξ := fun ξ => by rw [hM6]
  have uM6' : PolyTime fun z : α × ℕ => M6 z.1 z.2 := by rw [hM6]; exact uM6
  have uM7 := mU (Z := fun ξ => uadd (SL ξ) (NcBk ξ)) (uadd_bits' bSL' ncBk')
  obtain ⟨M7, hM7⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NcBk ξ)) :=
    ⟨_, rfl⟩
  have eM7 : ∀ ξ, umodC (Qf ξ) (n ξ) (uadd (SL ξ) (NcBk ξ)) = M7 ξ := fun ξ => by rw [hM7]
  have uM7' : PolyTime fun z : α × ℕ => M7 z.1 z.2 := by rw [hM7]; exact uM7
  have uM8 := mU (Z := fun ξ => uadd (SPL ξ) (NB ξ)) (uadd_bits' bSPL' nB')
  obtain ⟨M8, hM8⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (n ξ) (uadd (SPL ξ) (NB ξ)) :=
    ⟨_, rfl⟩
  have eM8 : ∀ ξ, umodC (Qf ξ) (n ξ) (uadd (SPL ξ) (NB ξ)) = M8 ξ := fun ξ => by rw [hM8]
  have uM8' : PolyTime fun z : α × ℕ => M8 z.1 z.2 := by rw [hM8]; exact uM8
  have uM9 := mU (Z := fun ξ => uadd (uadd (SL ξ) (NS ξ)) (NA ξ))
    (uadd_bits' (A := fun ξ => uadd (SL ξ) (NS ξ)) (uadd_bits' bSL' nS') nA')
  obtain ⟨M9, hM9⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (Qf ξ) (n ξ) (uadd (uadd (SL ξ) (NS ξ)) (NA ξ)) := ⟨_, rfl⟩
  have eM9 : ∀ ξ, umodC (Qf ξ) (n ξ) (uadd (uadd (SL ξ) (NS ξ)) (NA ξ)) = M9 ξ := fun ξ => by
    rw [hM9]
  have uM9' : PolyTime fun z : α × ℕ => M9 z.1 z.2 := by rw [hM9]; exact uM9
  simp only [eT, eM1, eM2, eM3, eM4, eM5, eM6, eM7, eM8, eM9]
  clear eT eM1 eM2 eM3 eM4 eM5 eM6 eM7 eM8 eM9 hT hM1 hM2 hM3 hM4 hM5 hM6 hM7 hM8 hM9
    uM1 uM2 uM3 uM4 uM5 uM6 uM7 uM8 uM9 mv mU hQl2 P2
  clear dQm hQl hRQ dQ dcr dcd dcs dS dA dB dK dSA dScc dcB dSAk dcBk d0 hw hρs hdp
  bitseq_cert2

/-- The case family of the shifted indicator families in `reconShiftLaw.gen`, over (input, suffix
index, residue) and the modulus, with the residues of the shift named (`dm`). -/
private theorem reconShiftLaw_caseFam_polyTime {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U}
    {d dm : α → ℕ → ℕ} (hqs : PolyTime qs) (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
    (hd : PolyTime fun p : α × ℕ => d p.1 p.2 % p.2) (hdm : PolyTime fun p : α × ℕ => dm p.1 p.2) :
    PolyTime fun p : (α × ℕ × ℕ) × ℕ =>
      byCasesIdxEach.gen (List.range p.2) (ρ p.1.1 p.2)
        (reconShiftLaw (qs p.1.1) (ρ p.1.1) (d p.1.1)).hyps
        (fun b =>
          oneHotSeqsOfDecSeq.gen (shiftInd p.2 (d p.1.1 p.2) (ρ p.1.1 p.2)) p.2
            ((b + dm p.1.1 p.2) % p.2) fun r =>
            oneHotCaseDecSeq.gen (ρ p.1.1 p.2) p.2
              (List.map hypLe.gen (oneHotSeqs (ρ p.1.1 p.2) p.2)) b
              ((r + p.2 - dm p.1.1 p.2) % p.2))
        ((List.map hypLe.gen (oneHotSeqs (ρ p.1.1 p.2) p.2)).headD []) := by
  have hhy := reconShiftLaw_hyps_polyTime (d := d) hqs hρ
  have hsh := shiftInd_polyTime_ofMod hρ hd
  have hρ2 : PolyTime fun q : ((α × ℕ × ℕ) × ℕ) × ℕ => ρ q.1.1.1 q.1.2 q.2 :=
    hρ.comp (g := fun q : ((α × ℕ × ℕ) × ℕ) × ℕ => (q.1.1.1, q.1.2, q.2)) (by fun_prop)
  have hsh2 : PolyTime fun s : (((α × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      shiftInd s.1.1.2 (d s.1.1.1.1 s.1.1.2) (ρ s.1.1.1.1 s.1.1.2) s.2 :=
    hsh.comp (g := fun s : (((α × ℕ × ℕ) × ℕ) × ℕ) × ℕ => (s.1.1.1.1, s.1.1.2, s.2))
      (by fun_prop)
  have hdm2 : PolyTime fun s : ((α × ℕ × ℕ) × ℕ) × ℕ => dm s.1.1.1 s.1.2 :=
    hdm.comp (g := fun s : ((α × ℕ × ℕ) × ℕ) × ℕ => (s.1.1.1, s.1.2)) (by fun_prop)
  have hdm3 : PolyTime fun s : (((α × ℕ × ℕ) × ℕ) × ℕ) × ℕ => dm s.1.1.1.1 s.1.1.2 :=
    hdm.comp (g := fun s : (((α × ℕ × ℕ) × ℕ) × ℕ) × ℕ => (s.1.1.1.1, s.1.1.2)) (by fun_prop)
  have hρ4 : PolyTime fun t : ((((α × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      ρ t.1.1.1.1.1 t.1.1.1.2 t.2 :=
    hρ.comp (g := fun t : ((((α × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => (t.1.1.1.1.1, t.1.1.1.2, t.2))
      (by fun_prop)
  have hC : PolyTime fun s : (((α × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      oneHotCaseDecSeq.gen (ρ s.1.1.1.1 s.1.1.2) s.1.1.2
        (List.map hypLe.gen (oneHotSeqs (ρ s.1.1.1.1 s.1.1.2) s.1.1.2)) s.1.2
        ((s.2 + s.1.1.2 - dm s.1.1.1.1 s.1.1.2) % s.1.1.2) :=
    oneHotCaseDecSeq.gen_polyTime (ρ := fun s : (((α × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      ρ s.1.1.1.1 s.1.1.2) hρ4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hσ : PolyTime fun q : ((α × ℕ × ℕ) × ℕ) × ℕ =>
      oneHotSeqsOfDecSeq.gen (shiftInd q.1.2 (d q.1.1.1 q.1.2) (ρ q.1.1.1 q.1.2)) q.1.2
        ((q.2 + dm q.1.1.1 q.1.2) % q.1.2) fun r =>
        oneHotCaseDecSeq.gen (ρ q.1.1.1 q.1.2) q.1.2
          (List.map hypLe.gen (oneHotSeqs (ρ q.1.1.1 q.1.2) q.1.2)) q.2
          ((r + q.1.2 - dm q.1.1.1 q.1.2) % q.1.2) :=
    oneHotSeqsOfDecSeq.gen_polyTime
      (ρ := fun q : ((α × ℕ × ℕ) × ℕ) × ℕ => shiftInd q.1.2 (d q.1.1.1 q.1.2) (ρ q.1.1.1 q.1.2))
      hsh2 (by fun_prop) (by fun_prop) hC
  exact byCasesIdxEach.gen_polyTime (g := fun p : (α × ℕ × ℕ) × ℕ => ρ p.1.1 p.2) (by fun_prop)
    hρ2 (by fun_prop) hσ (by fun_prop)

/-- The step of `reconShiftLaw.gen` at (input, suffix index, residue), with the reductions modulo
`Q` of the invariant named (`A1`, `A2`) and the residues of the shift named (`dm`). -/
private theorem reconShiftLaw_step_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U} {d dm : α → ℕ → ℕ}
    {A1 A2 : α → ℕ → BitSeq U} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
    (hd : PolyTime fun p : α × ℕ => d p.1 p.2 % p.2)
    (hdm : PolyTime fun p : α × ℕ => dm p.1 p.2) (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q)
    (hS : PolyTime fun p : α × ℕ × ℕ => (((reconSuffix (qs p.1) p.2.1).map fun x =>
      CRT.crtMul (qs p.1) x (d p.1 x)).sum % (qs p.1).prod).testBit p.2.2)
    (bA1 : PolyTime fun z : α × ℕ × ℕ => A1 z.1 z.2.1 z.2.2)
    (bA2 : PolyTime fun z : α × ℕ × ℕ => A2 z.1 z.2.1 z.2.2) :
    PolyTime fun z : α × ℕ × ℕ => reconShift_step.gen τ (carryRecGen τ) U (qs z.1) (ρ z.1)
      (d z.1) ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default) (reconSuffix (qs z.1) z.2.1)
      z.2.2 (reconBits (qs z.1))
      (oneHotCaseDecSeq.gen (ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default))
        ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default)
        (List.map hypLe.gen (oneHotSeqs (ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default))
          ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default))) z.2.2)
      (selSum_ult.gen τ (carryRecGen τ) U (qs z.1) (ρ z.1) (reconSuffix (qs z.1) z.2.1)
        (reconBits (qs z.1))
        (([] ⟹ [ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default) z.2.2]) ::
          ((reconShiftLaw (qs z.1) (ρ z.1) (d z.1)).hyps ++
            List.flatMap (fun j => (A1 z.1 j).eqSeqs (A2 z.1 j) (reconBits (qs z.1)))
              (List.range (z.2.1 + 1))))
        fun x => List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x))
      (selSum_ult.gen τ (carryRecGen τ) U (qs z.1) (fun x => shiftInd x (d z.1 x) (ρ z.1 x))
        (reconSuffix (qs z.1) z.2.1) (reconBits (qs z.1))
        (([] ⟹ [ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default) z.2.2]) ::
          ((reconShiftLaw (qs z.1) (ρ z.1) (d z.1)).hyps ++
            List.flatMap (fun j => (A1 z.1 j).eqSeqs (A2 z.1 j) (reconBits (qs z.1)))
              (List.range (z.2.1 + 1))))
        fun x =>
        byCasesIdxEach.gen (List.range x) (ρ z.1 x) (reconShiftLaw (qs z.1) (ρ z.1) (d z.1)).hyps
          (fun b =>
            oneHotSeqsOfDecSeq.gen (shiftInd x (d z.1 x) (ρ z.1 x)) x ((b + dm z.1 x) % x)
              fun r =>
              oneHotCaseDecSeq.gen (ρ z.1 x) x (List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x)) b
                ((r + x - dm z.1 x) % x))
          ((List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x)).headD []))
      (List.flatMap (fun i => List.map hypLe.gen ((A1 z.1 z.2.1 i).iffSeqs (A2 z.1 z.2.1 i)))
        (List.range (reconBits (qs z.1)))) := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  have hπb := reconShiftLaw_caseFam_polyTime hqs hρ hd hdm
  have hhy := reconShiftLaw_hyps_polyTime (d := d) hqs hρ
  have hEq : PolyTime fun z : α × ℕ => (A1 z.1 z.2).eqSeqs (A2 z.1 z.2) (reconBits (qs z.1)) :=
    eqSeqs_polyTime (X := fun z : α × ℕ => A1 z.1 z.2) (Y := fun z : α × ℕ => A2 z.1 z.2)
      (bA1.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop))
      (bA2.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop)) (by fun_prop)
  have hFl : PolyTime fun z : α × ℕ × ℕ => List.flatMap
      (fun j => (A1 z.1 j).eqSeqs (A2 z.1 j) (reconBits (qs z.1))) (List.range (z.2.1 + 1)) :=
    PolyTime.flatMap (f := fun (z : α × ℕ × ℕ) j => (A1 z.1 j).eqSeqs (A2 z.1 j)
      (reconBits (qs z.1))) (hEq.comp (g := fun q : (α × ℕ × ℕ) × ℕ => (q.1.1, q.2))
        (by fun_prop)) (by fun_prop)
  have hhs : PolyTime fun z : α × ℕ × ℕ =>
      (([] ⟹ [ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default) z.2.2]) ::
          ((reconShiftLaw (qs z.1) (ρ z.1) (d z.1)).hyps ++
            List.flatMap (fun j => (A1 z.1 j).eqSeqs (A2 z.1 j) (reconBits (qs z.1)))
              (List.range (z.2.1 + 1)))) := by
    clear hπb; fun_prop
  have hπa : PolyTime fun p : (α × ℕ × ℕ) × ℕ =>
      List.map hypLe.gen (oneHotSeqs (ρ p.1.1 p.2) p.2) := by
    clear hπb; fun_prop
  have h4 : PolyTime fun z : α × ℕ × ℕ =>
      List.flatMap (fun i => List.map hypLe.gen ((A1 z.1 z.2.1 i).iffSeqs (A2 z.1 z.2.1 i)))
        (List.range (reconBits (qs z.1))) := by
    clear hπb; fun_prop
  have hL : PolyTime fun z : α × ℕ × ℕ => reconSuffix (qs z.1) z.2.1 := by fun_prop
  have hn : PolyTime fun z : α × ℕ × ℕ => reconBits (qs z.1) := by fun_prop
  have hq : PolyTime fun z : α × ℕ × ℕ => qs z.1 := by fun_prop
  have hr : PolyTime fun z : α × ℕ × ℕ => z.2.2 := by fun_prop
  have hh : PolyTime fun z : α × ℕ × ℕ => (reconSuffix (qs z.1) (z.2.1 + 1)).headD default := by
    fun_prop
  clear hhy hEq hFl
  have hL1 : ∀ z : α × ℕ × ℕ, ∀ q ∈ reconSuffix (qs z.1) z.2.1, 1 ≤ q := fun z q hq =>
    hq1_qs z.1 q (List.mem_of_mem_drop hq)
  have hρ' : PolyTime fun ζ : (α × ℕ × ℕ) × ℕ × ℕ => ρ ζ.1.1 ζ.2.1 ζ.2.2 :=
    hρ.comp (g := fun ζ : (α × ℕ × ℕ) × ℕ × ℕ => (ζ.1.1, ζ.2.1, ζ.2.2)) (by fun_prop)
  have hsh' : PolyTime fun ζ : (α × ℕ × ℕ) × ℕ × ℕ =>
      shiftInd ζ.2.1 (d ζ.1.1 ζ.2.1) (ρ ζ.1.1 ζ.2.1) ζ.2.2 := (shiftInd_polyTime_ofMod hρ hd).comp
    (g := fun ζ : (α × ℕ × ℕ) × ℕ × ℕ => (ζ.1.1, ζ.2.1, ζ.2.2)) (by fun_prop)
  have hd' : PolyTime fun ζ : (α × ℕ × ℕ) × ℕ => d ζ.1.1 ζ.2 % ζ.2 :=
    hd.comp (g := fun ζ : (α × ℕ × ℕ) × ℕ => (ζ.1.1, ζ.2)) (by fun_prop)
  have hR : PolyTime fun z : α × ℕ × ℕ => 2 ^ reconBits (qs z.1) / (qs z.1).prod :=
    PolyTimeCRTData.rankCount.comp (g := fun z : α × ℕ × ℕ => qs z.1) (by fun_prop)
  have hS' : PolyTime fun z : (α × ℕ × ℕ) × ℕ => (((reconSuffix (qs z.1.1) z.1.2.1).map fun x =>
      CRT.crtMul (qs z.1.1) x (d z.1.1 x)).sum % (qs z.1.1).prod).testBit z.2 :=
    hS.comp (g := fun z : (α × ℕ × ℕ) × ℕ => (z.1.1, z.1.2.1, z.2)) (by fun_prop)
  have dch : PolyTime fun z : (α × ℕ × ℕ) × ℕ => (CRT.crtMul (qs z.1.1)
      ((reconSuffix (qs z.1.1) (z.1.2.1 + 1)).headD default)
      (d z.1.1 ((reconSuffix (qs z.1.1) (z.1.2.1 + 1)).headD default))).testBit z.2 := by
    have hdmh : PolyTime fun z : (α × ℕ × ℕ) × ℕ =>
        d z.1.1 ((reconSuffix (qs z.1.1) (z.1.2.1 + 1)).headD default) %
          (reconSuffix (qs z.1.1) (z.1.2.1 + 1)).headD default :=
      hd.comp (g := fun z : (α × ℕ × ℕ) × ℕ =>
        (z.1.1, (reconSuffix (qs z.1.1) (z.1.2.1 + 1)).headD default)) (by fun_prop)
    refine (PolyTimeCRTData.crtMulBit.comp (g := fun z : (α × ℕ × ℕ) × ℕ =>
      (qs z.1.1, (reconSuffix (qs z.1.1) (z.1.2.1 + 1)).headD default,
        d z.1.1 ((reconSuffix (qs z.1.1) (z.1.2.1 + 1)).headD default) %
          (reconSuffix (qs z.1.1) (z.1.2.1 + 1)).headD default, z.2))
      (by fun_prop)).congr fun z => ?_
    rw [crtMul_headD_mod]
  have hπ₁ : PolyTime fun ζ : (α × ℕ × ℕ) × ℕ =>
      oneHotCaseDecSeq.gen (ρ ζ.1.1 ((reconSuffix (qs ζ.1.1) (ζ.1.2.1 + 1)).headD default))
        ((reconSuffix (qs ζ.1.1) (ζ.1.2.1 + 1)).headD default)
        (List.map hypLe.gen (oneHotSeqs (ρ ζ.1.1 ((reconSuffix (qs ζ.1.1) (ζ.1.2.1 + 1)).headD
          default)) ((reconSuffix (qs ζ.1.1) (ζ.1.2.1 + 1)).headD default))) ζ.1.2.2 ζ.2 :=
    oneHotCaseDecSeq.gen_polyTime (hρ.comp (g := fun p : ((α × ℕ × ℕ) × ℕ) × ℕ =>
        (p.1.1.1, (reconSuffix (qs p.1.1.1) (p.1.1.2.1 + 1)).headD default, p.2)) (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have SU1 := selSum_ult.gen_polyTime τ (qs := fun z => qs z.1) (ρ := fun z => ρ z.1)
    (L := fun z => reconSuffix (qs z.1) z.2.1)
    (π₁ := fun z x => List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x)) hq hρ' hL hn hhs hπa
    (fun z => hq1_qs z.1) hL1
  have SU2 := selSum_ult.gen_polyTime τ (qs := fun z => qs z.1)
    (ρ := fun z x i => shiftInd x (d z.1 x) (ρ z.1 x) i)
    (L := fun z => reconSuffix (qs z.1) z.2.1)
    (π₁ := fun z x => byCasesIdxEach.gen (List.range x) (ρ z.1 x)
      (reconShiftLaw (qs z.1) (ρ z.1) (d z.1)).hyps
      (fun b => oneHotSeqsOfDecSeq.gen (shiftInd x (d z.1 x) (ρ z.1 x)) x ((b + dm z.1 x) % x)
        fun r => oneHotCaseDecSeq.gen (ρ z.1 x) x (List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x)) b
          ((r + x - dm z.1 x) % x))
      ((List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x)).headD [])) hq hsh' hL hn hhs hπb
    (fun z => hq1_qs z.1) hL1
  exact reconShift_step.gen_polyTime τ (α := α × ℕ × ℕ) (qs := fun z => qs z.1)
    (ρ := fun z => ρ z.1)
    (d := fun z => d z.1) (L := fun z => reconSuffix (qs z.1) z.2.1) (r := fun z => z.2.2)
    (n := fun z => reconBits (qs z.1))
    (p := fun z => (reconSuffix (qs z.1) (z.2.1 + 1)).headD default)
    (π₁ := fun z => oneHotCaseDecSeq.gen (ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default))
        ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default)
        (List.map hypLe.gen (oneHotSeqs (ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default))
          ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default))) z.2.2)
    (π₂ := fun z => selSum_ult.gen τ (carryRecGen τ) U (qs z.1) (ρ z.1) (reconSuffix (qs z.1) z.2.1)
        (reconBits (qs z.1))
        (([] ⟹ [ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default) z.2.2]) ::
          ((reconShiftLaw (qs z.1) (ρ z.1) (d z.1)).hyps ++
            List.flatMap (fun j => (A1 z.1 j).eqSeqs (A2 z.1 j) (reconBits (qs z.1)))
              (List.range (z.2.1 + 1))))
        fun x => List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x))
    (π₃ := fun z => selSum_ult.gen τ (carryRecGen τ) U (qs z.1)
        (fun x => shiftInd x (d z.1 x) (ρ z.1 x))
        (reconSuffix (qs z.1) z.2.1) (reconBits (qs z.1))
        (([] ⟹ [ρ z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default) z.2.2]) ::
          ((reconShiftLaw (qs z.1) (ρ z.1) (d z.1)).hyps ++
            List.flatMap (fun j => (A1 z.1 j).eqSeqs (A2 z.1 j) (reconBits (qs z.1)))
              (List.range (z.2.1 + 1))))
        fun x =>
        byCasesIdxEach.gen (List.range x) (ρ z.1 x) (reconShiftLaw (qs z.1) (ρ z.1) (d z.1)).hyps
          (fun b =>
            oneHotSeqsOfDecSeq.gen (shiftInd x (d z.1 x) (ρ z.1 x)) x ((b + dm z.1 x) % x)
              fun r =>
              oneHotCaseDecSeq.gen (ρ z.1 x) x (List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x)) b
                ((r + x - dm z.1 x) % x))
          ((List.map hypLe.gen (oneHotSeqs (ρ z.1 x) x)).headD []))
    (π₄ := fun z => List.flatMap
      (fun i => List.map hypLe.gen ((A1 z.1 z.2.1 i).iffSeqs (A2 z.1 z.2.1 i)))
        (List.range (reconBits (qs z.1))))
    hq hρ' hd' hh hL hr hn hπ₁ SU1 SU2 h4
    (fun z => hq1_qs z.1) hL1 hR hS' dch

/-- Certificate of `reconShiftLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). The shift `d` enters by its residues `d x % x` (`hd`); the numbers of
exponential value are data by their binary digits: the multiples `m * (Q - 1)` (from the data
`PolyTimeCRTData`, `crtData_mulPredProd_bits`) and the
reduced sums `(Σ_{x ∈ L_j} crtMul qs x (d x)) % Q` over the suffixes `L_j = reconSuffix qs j` of the
basis (`hS`). The step of the invariant is `reconShiftLaw_step_polyTime`. -/
@[fun_prop, blueprint "uni:reconshiftlaw-gen-poly-time"
  (statement := /-- The generator of `reconShiftLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconShiftLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {ρ : α → ℕ → ℕ → Formula U} {d : α → ℕ → ℕ} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
    (hd : PolyTime fun p : α × ℕ => d p.1 p.2 % p.2) (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q)
    (hS : PolyTime fun p : α × ℕ × ℕ => (((reconSuffix (qs p.1) p.2.1).map fun x =>
      CRT.crtMul (qs p.1) x (d p.1 x)).sum % (qs p.1).prod).testBit p.2.2) :
    PolyTime (fun ξ => reconShiftLaw.gen τ (carryRecGen τ) U (qs ξ) (ρ ξ) (d ξ)) := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  simp only [reconShiftLaw.gen, reconShiftLaw.pack]
  obtain ⟨SL, hSL⟩ : ∃ G : α → ℕ → BitSeq U, G = fun ξ j => usumB (sumBlock (qs ξ).length)
      ((reconSuffix (qs ξ) j).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) := ⟨_, rfl⟩
  obtain ⟨SH, hSH⟩ : ∃ G : α → ℕ → BitSeq U, G = fun ξ j => usumB (sumBlock (qs ξ).length)
      ((reconSuffix (qs ξ) j).map fun x =>
        selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) := ⟨_, rfl⟩
  obtain ⟨SLc, hSLc⟩ : ∃ G : α → ℕ → BitSeq U, G = fun ξ j => usumB (sumBlock (qs ξ).length)
      (((reconSuffix (qs ξ) (j + 1)).headD default :: reconSuffix (qs ξ) j).map fun x =>
        selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) := ⟨_, rfl⟩
  obtain ⟨SHc, hSHc⟩ : ∃ G : α → ℕ → BitSeq U, G = fun ξ j => usumB (sumBlock (qs ξ).length)
      (((reconSuffix (qs ξ) (j + 1)).headD default :: reconSuffix (qs ξ) j).map fun x =>
        selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) := ⟨_, rfl⟩
  obtain ⟨SLq, hSLq⟩ : ∃ G : α → BitSeq U, G = fun ξ => usumB (sumBlock (qs ξ).length)
      ((qs ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) := ⟨_, rfl⟩
  obtain ⟨SHq, hSHq⟩ : ∃ G : α → BitSeq U, G = fun ξ => usumB (sumBlock (qs ξ).length)
      ((qs ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) :=
    ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ G : α → BitSeq U, G = fun ξ => usumB (sumBlock (qs ξ).length) [] :=
    ⟨_, rfl⟩
  have e1 : ∀ ξ j, usumB (sumBlock (qs ξ).length)
      ((reconSuffix (qs ξ) j).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) = SL ξ j :=
    fun ξ j => by rw [hSL]
  have e2 : ∀ ξ j, usumB (sumBlock (qs ξ).length) ((reconSuffix (qs ξ) j).map fun x =>
      selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) = SH ξ j :=
    fun ξ j => by rw [hSH]
  have e3 : ∀ ξ j, usumB (sumBlock (qs ξ).length)
      (((reconSuffix (qs ξ) (j + 1)).headD default :: reconSuffix (qs ξ) j).map fun x =>
        selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) = SLc ξ j := fun ξ j => by rw [hSLc]
  have e4 : ∀ ξ j, usumB (sumBlock (qs ξ).length)
      (((reconSuffix (qs ξ) (j + 1)).headD default :: reconSuffix (qs ξ) j).map fun x =>
        selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) = SHc ξ j :=
    fun ξ j => by rw [hSHc]
  have e5 : ∀ ξ, usumB (sumBlock (qs ξ).length)
      ((qs ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (ρ ξ x)) = SLq ξ := fun ξ => by
    rw [hSLq]
  have e6 : ∀ ξ, usumB (sumBlock (qs ξ).length)
      ((qs ξ).map fun x => selSeq x (CRT.crtMul (qs ξ) x) (shiftInd x (d ξ x) (ρ ξ x))) =
      SHq ξ := fun ξ => by rw [hSHq]
  have e7 : ∀ ξ, (usumB (sumBlock (qs ξ).length) [] : BitSeq U) = E0 ξ := fun ξ => by rw [hE0]
  simp only [e1, e2, e3, e4, e5, e6, e7]
  clear e1 e2 e3 e4 e5 e6 e7
  obtain ⟨dm, hdm⟩ : ∃ G : α → ℕ → ℕ, G = fun ξ x => d ξ x % x := ⟨_, rfl⟩
  have edm : ∀ ξ x, d ξ x % x = dm ξ x := fun ξ x => by rw [hdm]
  have edm' : ∀ ξ b x, (b + d ξ x) % x = (b + dm ξ x) % x := fun ξ b x => by
    rw [hdm, Nat.add_mod_mod]
  have hdm' : PolyTime fun z : α × ℕ => dm z.1 z.2 := by rw [hdm]; exact hd
  simp only [edm, edm']
  obtain ⟨Qf, hQf⟩ : ∃ G : α → ℕ, G = fun ξ => (qs ξ).prod := ⟨_, rfl⟩
  obtain ⟨Sj, hSj⟩ : ∃ G : α → ℕ → ℕ, G = fun ξ j =>
      ((reconSuffix (qs ξ) j).map fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ := ⟨_, rfl⟩
  obtain ⟨Sc, hSc⟩ : ∃ G : α → ℕ → ℕ, G = fun ξ j =>
      (((reconSuffix (qs ξ) (j + 1)).headD default :: reconSuffix (qs ξ) j).map fun x =>
        CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ := ⟨_, rfl⟩
  obtain ⟨Sq, hSq⟩ : ∃ G : α → ℕ, G = fun ξ =>
      ((qs ξ).map fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ G : α → ℕ, G = fun ξ =>
      (([] : List ℕ).map fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ G : α → ℕ, G = fun ξ => (qs ξ).length * (Qf ξ - 1) + 1 := ⟨_, rfl⟩
  have fQ : ∀ ξ, (qs ξ).prod = Qf ξ := fun ξ => by rw [hQf]
  have fSj : ∀ ξ j, ((reconSuffix (qs ξ) j).map fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum %
      Qf ξ = Sj ξ j := fun ξ j => by rw [hSj]
  have fSc : ∀ ξ j, (((reconSuffix (qs ξ) (j + 1)).headD default :: reconSuffix (qs ξ) j).map
      fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ = Sc ξ j := fun ξ j => by rw [hSc]
  have fSq : ∀ ξ, ((qs ξ).map fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ = Sq ξ :=
    fun ξ => by rw [hSq]
  have fS0 : ∀ ξ, (([] : List ℕ).map fun x => CRT.crtMul (qs ξ) x (d ξ x)).sum % Qf ξ = S0 ξ :=
    fun ξ => by rw [hS0]
  have fK : ∀ ξ, (qs ξ).length * (Qf ξ - 1) + 1 = K ξ := fun ξ => by rw [hK]
  simp only [fQ, fSj, fSc, fSq, fS0, fK]
  clear fQ fSj fSc fSq fS0 fK
  obtain ⟨NSj, hNSj⟩ : ∃ G : α → ℕ → BitSeq U, G = fun ξ j => BitSeq.ofNat (Sj ξ j) := ⟨_, rfl⟩
  have gNSj : ∀ ξ j, (BitSeq.ofNat (Sj ξ j) : BitSeq U) = NSj ξ j := fun ξ j => by rw [hNSj]
  obtain ⟨NSc, hNSc⟩ : ∃ G : α → ℕ → BitSeq U, G = fun ξ j => BitSeq.ofNat (Sc ξ j) := ⟨_, rfl⟩
  have gNSc : ∀ ξ j, (BitSeq.ofNat (Sc ξ j) : BitSeq U) = NSc ξ j := fun ξ j => by rw [hNSc]
  obtain ⟨NSq, hNSq⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (Sq ξ) := ⟨_, rfl⟩
  have gNSq : ∀ ξ, (BitSeq.ofNat (Sq ξ) : BitSeq U) = NSq ξ := fun ξ => by rw [hNSq]
  obtain ⟨NS0, hNS0⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (S0 ξ) := ⟨_, rfl⟩
  have gNS0 : ∀ ξ, (BitSeq.ofNat (S0 ξ) : BitSeq U) = NS0 ξ := fun ξ => by rw [hNS0]
  simp only [gNSj, gNSc, gNSq, gNS0]
  obtain ⟨A1, hA1⟩ : ∃ G : α → ℕ → BitSeq U,
      G = fun ξ j => umodC (Qf ξ) (reconBits (qs ξ)) (SH ξ j) := ⟨_, rfl⟩
  have gA1 : ∀ ξ j, umodC (Qf ξ) (reconBits (qs ξ)) (SH ξ j) = A1 ξ j := fun ξ j => by rw [hA1]
  obtain ⟨A2, hA2⟩ : ∃ G : α → ℕ → BitSeq U,
      G = fun ξ j => umodC (Qf ξ) (reconBits (qs ξ)) (uadd (SL ξ j) (NSj ξ j)) := ⟨_, rfl⟩
  have gA2 : ∀ ξ j, umodC (Qf ξ) (reconBits (qs ξ)) (uadd (SL ξ j) (NSj ξ j)) = A2 ξ j :=
    fun ξ j => by rw [hA2]
  obtain ⟨A3, hA3⟩ : ∃ G : α → ℕ → BitSeq U,
      G = fun ξ j => umodC (Qf ξ) (reconBits (qs ξ)) (SHc ξ j) := ⟨_, rfl⟩
  have gA3 : ∀ ξ j, umodC (Qf ξ) (reconBits (qs ξ)) (SHc ξ j) = A3 ξ j := fun ξ j => by rw [hA3]
  obtain ⟨A4, hA4⟩ : ∃ G : α → ℕ → BitSeq U,
      G = fun ξ j => umodC (Qf ξ) (reconBits (qs ξ)) (uadd (SLc ξ j) (NSc ξ j)) := ⟨_, rfl⟩
  have gA4 : ∀ ξ j, umodC (Qf ξ) (reconBits (qs ξ)) (uadd (SLc ξ j) (NSc ξ j)) = A4 ξ j :=
    fun ξ j => by rw [hA4]
  obtain ⟨A5, hA5⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (reconBits (qs ξ)) (SHq ξ) :=
    ⟨_, rfl⟩
  have gA5 : ∀ ξ, umodC (Qf ξ) (reconBits (qs ξ)) (SHq ξ) = A5 ξ := fun ξ => by rw [hA5]
  obtain ⟨A6, hA6⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (Qf ξ) (reconBits (qs ξ)) (uadd (SLq ξ) (NSq ξ)) :=
    ⟨_, rfl⟩
  have gA6 : ∀ ξ, umodC (Qf ξ) (reconBits (qs ξ)) (uadd (SLq ξ) (NSq ξ)) = A6 ξ :=
    fun ξ => by rw [hA6]
  obtain ⟨A7, hA7⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (reconBits (qs ξ)) (SLq ξ) :=
    ⟨_, rfl⟩
  have gA7 : ∀ ξ, umodC (Qf ξ) (reconBits (qs ξ)) (SLq ξ) = A7 ξ := fun ξ => by rw [hA7]
  obtain ⟨A8, hA8⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (reconBits (qs ξ)) (NSq ξ) :=
    ⟨_, rfl⟩
  have gA8 : ∀ ξ, umodC (Qf ξ) (reconBits (qs ξ)) (NSq ξ) = A8 ξ := fun ξ => by rw [hA8]
  obtain ⟨A11, hA11⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (Qf ξ) (reconBits (qs ξ)) (E0 ξ) :=
    ⟨_, rfl⟩
  have gA11 : ∀ ξ, umodC (Qf ξ) (reconBits (qs ξ)) (E0 ξ) = A11 ξ := fun ξ => by rw [hA11]
  obtain ⟨A12, hA12⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (Qf ξ) (reconBits (qs ξ)) (uadd (E0 ξ) (NS0 ξ)) :=
    ⟨_, rfl⟩
  have gA12 : ∀ ξ, umodC (Qf ξ) (reconBits (qs ξ)) (uadd (E0 ξ) (NS0 ξ)) = A12 ξ :=
    fun ξ => by rw [hA12]
  simp only [gA1, gA2, gA3, gA4, gA5, gA6, gA7, gA8, gA11, gA12]
  obtain ⟨A9, hA9⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (Qf ξ) (reconBits (qs ξ)) (uadd (A7 ξ) (A8 ξ)) :=
    ⟨_, rfl⟩
  have gA9 : ∀ ξ, umodC (Qf ξ) (reconBits (qs ξ)) (uadd (A7 ξ) (A8 ξ)) = A9 ξ :=
    fun ξ => by rw [hA9]
  obtain ⟨A10, hA10⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (Qf ξ) (reconBits (qs ξ)) (uadd (A7 ξ) (NSq ξ)) :=
    ⟨_, rfl⟩
  have gA10 : ∀ ξ, umodC (Qf ξ) (reconBits (qs ξ)) (uadd (A7 ξ) (NSq ξ)) = A10 ξ :=
    fun ξ => by rw [hA10]
  obtain ⟨T, hT⟩ : ∃ T : α → ℕ → Formula ℕ, T = fun ξ i => umodC (Qf ξ) (reconBits (qs ξ)) var i :=
    ⟨_, rfl⟩
  have gT : ∀ ξ i, umodC (Qf ξ) (reconBits (qs ξ)) var i = T ξ i := fun ξ i => by rw [hT]
  simp only [gA9, gA10, gT]
  /- Bits of the named objects. -/
  have hsh := shiftInd_polyTime_ofMod hρ hd
  have sR := crtSum_bits (U := U) hqs hρ
  have sH := crtSum_bits (U := U) (ρ := fun ξ x i => shiftInd x (d ξ x) (ρ ξ x) i) hqs hsh
  have bSL : PolyTime fun z : α × ℕ × ℕ => SL z.1 z.2.1 z.2.2 := by
    rw [hSL]; exact sR.comp (g := fun z : α × ℕ × ℕ => (z.1, reconSuffix (qs z.1) z.2.1, z.2.2))
      (by fun_prop)
  have bSH : PolyTime fun z : α × ℕ × ℕ => SH z.1 z.2.1 z.2.2 := by
    rw [hSH]; exact sH.comp (g := fun z : α × ℕ × ℕ => (z.1, reconSuffix (qs z.1) z.2.1, z.2.2))
      (by fun_prop)
  have bSLc : PolyTime fun z : α × ℕ × ℕ => SLc z.1 z.2.1 z.2.2 := by
    rw [hSLc]; exact sR.comp (g := fun z : α × ℕ × ℕ => (z.1, (reconSuffix (qs z.1)
      (z.2.1 + 1)).headD default :: reconSuffix (qs z.1) z.2.1, z.2.2)) (by fun_prop)
  have bSHc : PolyTime fun z : α × ℕ × ℕ => SHc z.1 z.2.1 z.2.2 := by
    rw [hSHc]; exact sH.comp (g := fun z : α × ℕ × ℕ => (z.1, (reconSuffix (qs z.1)
      (z.2.1 + 1)).headD default :: reconSuffix (qs z.1) z.2.1, z.2.2)) (by fun_prop)
  have bSLq : PolyTime fun z : α × ℕ => SLq z.1 z.2 := by
    rw [hSLq]; exact sR.comp (g := fun z : α × ℕ => (z.1, qs z.1, z.2)) (by fun_prop)
  have bSHq : PolyTime fun z : α × ℕ => SHq z.1 z.2 := by
    rw [hSHq]; exact sH.comp (g := fun z : α × ℕ => (z.1, qs z.1, z.2)) (by fun_prop)
  have bE0 : PolyTime fun z : α × ℕ => E0 z.1 z.2 := by
    rw [hE0]; exact sR.comp (g := fun z : α × ℕ => (z.1, [], z.2)) (by fun_prop)
  have hQpos : ∀ ξ, 0 < Qf ξ := fun ξ => by
    subst hQf; exact List.prod_pos fun q hq => hq1_qs ξ q hq
  have hQN : ∀ ξ, Qf ξ < 2 ^ reconBits (qs ξ) := fun ξ => by
    subst hQf; exact prod_lt_two_pow_reconBits _
  have dQm : PolyTime fun z : α × ℕ × ℕ => (z.2.1 * Qf z.1).testBit z.2.2 := by
    rw [hQf]
    exact PolyTimeCRTData.mulProdBit.comp (g := fun z : α × ℕ × ℕ => (qs z.1, z.2.1, z.2.2))
      (by fun_prop)
  have dQ : PolyTime fun z : α × ℕ => (Qf z.1).testBit z.2 :=
    (dQm.comp (g := fun z : α × ℕ => (z.1, 1, z.2)) (by fun_prop)).congr fun z => by simp
  have hQl : PolyTime fun z : α × ℕ × ℕ => decide (z.2.1 * Qf z.1 < 2 ^ z.2.2) := by
    rw [hQf]
    exact (decide_mul_prod_lt_polyTime (α := α × ℕ) (qs := fun y => qs y.1) (n := fun y => y.2)
      (by fun_prop) (by fun_prop)).comp
      (g := fun z : α × ℕ × ℕ => ((z.1, z.2.2), z.2.1)) (by fun_prop)
  have hRQ : PolyTime fun ξ => 2 ^ reconBits (qs ξ) / Qf ξ := by
    rw [hQf]; exact PolyTimeCRTData.rankCount.comp hqs
  have hn : PolyTime fun ξ => reconBits (qs ξ) := by fun_prop
  have mU1 : ∀ {Z : α → BitSeq U}, (PolyTime fun z : α × ℕ => Z z.1 z.2) →
      PolyTime fun z : α × ℕ => umodC (Qf z.1) (reconBits (qs z.1)) (Z z.1) z.2 := fun {Z} hZ =>
    umodC_polyTime_ofBits (Q := fun z : α × ℕ => Qf z.1) (by fun_prop)
      (hRQ.comp (g := fun z : α × ℕ => z.1) (by fun_prop))
      (dQm.comp (g := fun z : (α × ℕ) × ℕ × ℕ => (z.1.1, z.2.1, z.2.2)) (by fun_prop))
      (hQl.comp (g := fun z : (α × ℕ) × ℕ => (z.1.1, z.2, reconBits (qs z.1.1))) (by fun_prop))
      (OpsMulCert.bits_reindex hZ) (by fun_prop)
  have mU2 : ∀ {Z : α → ℕ → BitSeq U}, (PolyTime fun z : α × ℕ × ℕ => Z z.1 z.2.1 z.2.2) →
      PolyTime fun z : α × ℕ × ℕ => umodC (Qf z.1) (reconBits (qs z.1)) (Z z.1 z.2.1) z.2.2 :=
    fun {Z} hZ => umodC_polyTime_ofBits (Q := fun z : α × ℕ × ℕ => Qf z.1)
      (n := fun z : α × ℕ × ℕ => reconBits (qs z.1)) (X := fun z => Z z.1 z.2.1)
      (j := fun z => z.2.2) (by fun_prop)
      (hRQ.comp (g := fun z : α × ℕ × ℕ => z.1) (by fun_prop))
      (dQm.comp (g := fun z : (α × ℕ × ℕ) × ℕ × ℕ => (z.1.1, z.2.1, z.2.2)) (by fun_prop))
      (hQl.comp (g := fun z : (α × ℕ × ℕ) × ℕ => (z.1.1, z.2, reconBits (qs z.1.1)))
        (by fun_prop))
      (hZ.comp (g := fun z : (α × ℕ × ℕ) × ℕ => (z.1.1, z.1.2.1, z.2)) (by fun_prop))
      (by fun_prop)
  have mN2 : ∀ {c : α → ℕ → ℕ}, (PolyTime fun z : α × ℕ × ℕ => (c z.1 z.2.1).testBit z.2.2) →
      PolyTime fun z : α × ℕ × ℕ => (BitSeq.ofNat (c z.1 z.2.1) : BitSeq U) z.2.2 := fun {c} hc =>
    ofNat_polyTime_ofBits (c := fun z : α × ℕ × ℕ => c z.1 z.2.1)
      (hc.comp (g := fun z : (α × ℕ × ℕ) × ℕ => (z.1.1, z.1.2.1, z.2)) (by fun_prop))
      (by fun_prop)
  have dSj : PolyTime fun z : α × ℕ × ℕ => (Sj z.1 z.2.1).testBit z.2.2 := by
    rw [hSj, hQf]; exact hS
  have dSq : PolyTime fun z : α × ℕ => (Sq z.1).testBit z.2 := by
    refine (dSj.comp (g := fun z : α × ℕ => (z.1, (qs z.1).length, z.2)) (by fun_prop)).congr
      fun z => ?_
    rw [hSj, hSq]; simp [reconSuffix]
  have dch : PolyTime fun z : α × ℕ × ℕ => (CRT.crtMul (qs z.1)
      ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default)
      (d z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default))).testBit z.2.2 := by
    have hdmh : PolyTime fun z : α × ℕ × ℕ =>
        dm z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default) :=
      hdm'.comp (g := fun z : α × ℕ × ℕ =>
        (z.1, (reconSuffix (qs z.1) (z.2.1 + 1)).headD default)) (by fun_prop)
    refine (PolyTimeCRTData.crtMulBit.comp (g := fun z : α × ℕ × ℕ =>
      (qs z.1, (reconSuffix (qs z.1) (z.2.1 + 1)).headD default,
        dm z.1 ((reconSuffix (qs z.1) (z.2.1 + 1)).headD default), z.2.2))
      (by fun_prop)).congr fun z => ?_
    simp only [hdm]; rw [crtMul_headD_mod]
  obtain ⟨chf, hchf⟩ : ∃ G : α → ℕ → ℕ, G = fun ξ j => CRT.crtMul (qs ξ)
      ((reconSuffix (qs ξ) (j + 1)).headD default)
      (d ξ ((reconSuffix (qs ξ) (j + 1)).headD default)) := ⟨_, rfl⟩
  have dch' : PolyTime fun z : α × ℕ × ℕ => (chf z.1 z.2.1).testBit z.2.2 := by
    rw [hchf]; exact dch
  have ltch : ∀ ξ j, chf ξ j < Qf ξ := fun ξ j => by
    have := hQpos ξ; subst hchf hQf; exact Nat.mod_lt _ this
  have ltSj : ∀ ξ j, Sj ξ j < Qf ξ := fun ξ j => by rw [hSj]; exact Nat.mod_lt _ (hQpos ξ)
  have dSc : PolyTime fun z : α × ℕ × ℕ => (Sc z.1 z.2.1).testBit z.2.2 := by
    have e : ∀ ξ j, Sc ξ j = (chf ξ j + Sj ξ j) % Qf ξ := fun ξ j => by
      rw [hSc, hSj, hchf]; simp only [List.map_cons, List.sum_cons, Nat.add_mod_mod]
    have hx := testBit_add_polyTime_ofBits (α := α × ℕ) (a := fun y => chf y.1 y.2)
      (k := fun y => Sj y.1 y.2)
      (dch'.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) (by fun_prop))
      (dSj.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) (by fun_prop))
    have hm := testBit_mod_polyTime_ofBits (α := α × ℕ) (x := fun y => chf y.1 y.2 + Sj y.1 y.2)
      (Q := fun y => Qf y.1) (N := fun y => reconBits (qs y.1)) hx
      (dQ.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop)) (by fun_prop)
      (fun y => by have := ltch y.1 y.2; have := ltSj y.1 y.2; omega) (fun y => hQN y.1)
    exact (hm.comp (g := fun z : α × ℕ × ℕ => ((z.1, z.2.1), z.2.2)) (by fun_prop)).congr
      fun z => by rw [e]
  have bNSj : PolyTime fun z : α × ℕ × ℕ => NSj z.1 z.2.1 z.2.2 := by rw [hNSj]; exact mN2 dSj
  have bNSc : PolyTime fun z : α × ℕ × ℕ => NSc z.1 z.2.1 z.2.2 := by rw [hNSc]; exact mN2 dSc
  have bNSq : PolyTime fun z : α × ℕ => NSq z.1 z.2 := by rw [hNSq]; exact ofNat_bits_ofBits dSq
  have bNS0 : PolyTime fun z : α × ℕ => NS0 z.1 z.2 := by
    rw [hNS0]; exact (PolyTime.const (Formula.bot : Formula U)).congr fun z => by
      simp [hS0, BitSeq.ofNat]
  have bA1 : PolyTime fun z : α × ℕ × ℕ => A1 z.1 z.2.1 z.2.2 := by rw [hA1]; exact mU2 bSH
  have bA2 : PolyTime fun z : α × ℕ × ℕ => A2 z.1 z.2.1 z.2.2 := by
    rw [hA2]; exact mU2 (Z := fun ξ j => uadd (SL ξ j) (NSj ξ j)) (by fun_prop)
  have bA3 : PolyTime fun z : α × ℕ × ℕ => A3 z.1 z.2.1 z.2.2 := by rw [hA3]; exact mU2 bSHc
  have bA4 : PolyTime fun z : α × ℕ × ℕ => A4 z.1 z.2.1 z.2.2 := by
    rw [hA4]; exact mU2 (Z := fun ξ j => uadd (SLc ξ j) (NSc ξ j)) (by fun_prop)
  have bA5 : PolyTime fun z : α × ℕ => A5 z.1 z.2 := by rw [hA5]; exact mU1 bSHq
  have bA6 : PolyTime fun z : α × ℕ => A6 z.1 z.2 := by
    rw [hA6]; exact mU1 (Z := fun ξ => uadd (SLq ξ) (NSq ξ)) (uadd_bits' bSLq bNSq)
  have bA7 : PolyTime fun z : α × ℕ => A7 z.1 z.2 := by rw [hA7]; exact mU1 bSLq
  have bA8 : PolyTime fun z : α × ℕ => A8 z.1 z.2 := by rw [hA8]; exact mU1 bNSq
  have bA9 : PolyTime fun z : α × ℕ => A9 z.1 z.2 := by
    rw [hA9]; exact mU1 (Z := fun ξ => uadd (A7 ξ) (A8 ξ)) (uadd_bits' bA7 bA8)
  have bA10 : PolyTime fun z : α × ℕ => A10 z.1 z.2 := by
    rw [hA10]; exact mU1 (Z := fun ξ => uadd (A7 ξ) (NSq ξ)) (uadd_bits' bA7 bNSq)
  have bA11 : PolyTime fun z : α × ℕ => A11 z.1 z.2 := by rw [hA11]; exact mU1 bE0
  have bA12 : PolyTime fun z : α × ℕ => A12 z.1 z.2 := by
    rw [hA12]; exact mU1 (Z := fun ξ => uadd (E0 ξ) (NS0 ξ)) (uadd_bits' bE0 bNS0)
  have bT : PolyTime fun z : α × ℕ => T z.1 z.2 := by
    rw [hT]
    exact umodC_polyTime_ofBits (Q := fun z : α × ℕ => Qf z.1)
      (X := fun _ : α × ℕ => (var : BitSeq ℕ)) (by fun_prop)
      (hRQ.comp (g := fun z : α × ℕ => z.1) (by fun_prop))
      (dQm.comp (g := fun z : (α × ℕ) × ℕ × ℕ => (z.1.1, z.2.1, z.2.2)) (by fun_prop))
      (hQl.comp (g := fun z : (α × ℕ) × ℕ => (z.1.1, z.2, reconBits (qs z.1.1))) (by fun_prop))
      (by fun_prop) (by fun_prop)
  have dK : PolyTime fun z : α × ℕ => (K z.1).testBit z.2 := by
    subst hK hQf
    beta_reduce
    exact testBit_add_polyTime_ofBits (a := fun ξ => (qs ξ).length * ((qs ξ).prod - 1))
      (k := fun _ : α => 1)
      (hmQ.comp (g := fun z : α × ℕ => (z.1, (qs z.1).length, z.2)) (by fun_prop))
      ((PolyTime.cond (show PolyTime fun z : α × ℕ => decide (z.2 = 0) by fun_prop)
        (PolyTime.const true) (PolyTime.const false)).congr fun z => by
          rcases z with ⟨_, _ | k⟩ <;> simp [Nat.testBit_succ])
  have d0 : PolyTime fun z : α × ℕ => (0 : ℕ).testBit z.2 :=
    (PolyTime.const false).congr fun z => by simp
  have SU0 : PolyTime fun ξ => selSum_ult.gen τ (carryRecGen τ) U (qs ξ) (ρ ξ) (qs ξ)
      (reconBits (qs ξ)) (reconShiftLaw (qs ξ) (ρ ξ) (d ξ)).hyps
      (fun x => List.map hypLe.gen (oneHotSeqs (ρ ξ x) x)) :=
    selSum_ult.gen_polyTime τ hqs hρ hqs hn (reconShiftLaw_hyps_polyTime hqs hρ) (by fun_prop)
      hq1_qs hq1_qs
  have RUq : PolyTime fun ξ => reconUltConst_uadd.gen τ (carryRecGen τ) U (SLq ξ) (K ξ) 0
      (reconBits (qs ξ)) (selSum_ult.gen τ (carryRecGen τ) U (qs ξ) (ρ ξ) (qs ξ)
        (reconBits (qs ξ)) (reconShiftLaw (qs ξ) (ρ ξ) (d ξ)).hyps
        (fun x => List.map hypLe.gen (oneHotSeqs (ρ ξ x) x))) :=
    reconUltConst_uadd.gen_polyTime_ofBits τ (a := fun _ => 0) bSLq dK d0 hn SU0
  have UAL : PolyTime fun ξ => umodAddLaw.gen τ (carryRecGen τ) U (Qf ξ) (reconBits (qs ξ))
      (SLq ξ) (NSq ξ) := umodAddLaw.gen_polyTime_ofBits τ hn bSLq bNSq dQm hQl hRQ
  have UIL : PolyTime fun ξ => umodIdLaw.gen τ U (Qf ξ) (reconBits (qs ξ)) (NSq ξ) :=
    umodIdLaw.gen_polyTime_ofBits τ hn bNSq dQm
      (hQl.comp (g := fun z : α × ℕ => (z.1, z.2, reconBits (qs z.1))) (by fun_prop)) hRQ
  have ROL : PolyTime fun ξ => reconUlt_ofNat.gen U (Sq ξ) (Qf ξ) (reconBits (qs ξ)) :=
    reconUlt_ofNat.gen_polyTime_ofBits dSq dQ hn
  have ST := reconShiftLaw_step_polyTime τ hqs hρ hd hdm' hq1_qs hS bA1 bA2
  clear hSL hSH hSLc hSHc hSLq hSHq hE0 hdm edm edm' hQf hSj hSc hSq hS0 hK hNSj hNSc hNSq hNS0
    gNSj gNSc gNSq gNS0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10 hA11 hA12 hT gA1 gA2 gA3 gA4
    gA5 gA6 gA7 gA8 gA9 gA10 gA11 gA12 gT hS hmQ hd hchf
  obtain ⟨RO, hRO⟩ : ∃ G : α → Derivation U,
      G = fun ξ => reconUlt_ofNat.gen U (Sq ξ) (Qf ξ) (reconBits (qs ξ)) := ⟨_, rfl⟩
  have gRO : ∀ ξ, reconUlt_ofNat.gen U (Sq ξ) (Qf ξ) (reconBits (qs ξ)) = RO ξ := fun ξ => by
    rw [hRO]
  have ROL' : PolyTime RO := by rw [hRO]; exact ROL
  simp only [gRO]
  clear gRO hRO ROL
  bitseq_cert2

/-- Certificate of `reconResIs_zero_decSeq.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:reconresis-zero-decseq-gen-poly-time"
  (statement := /-- The generator of `reconResIs\_zero\_decSeq` is polynomial-time, in every model
    of polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconResIs_zero_decSeq.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q r : α → ℕ}
    {U₀ : α → BitSeq U} (_hq : PolyTime q) (_hr : PolyTime r)
    (_hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => reconResIs_zero_decSeq.gen U (q ξ) (r ξ) (U₀ ξ)) := by
  bitseq_cert2 [reconResIs_zero_decSeq.gen, reconResIs_zero_decSeq.pack]

/-- Certificate of `reconUnique_base.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:reconunique-base-gen-poly-time"
  (statement := /-- The generator of `reconUnique\_base` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUnique_base.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {U₀ : α → BitSeq U} {n : α → ℕ} (hqs : PolyTime qs)
    (hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2) (hn : PolyTime n)
    (_hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (hpow_nQ : PolyTime fun ξ => 2 ^ n ξ / (qs ξ).prod) :
    PolyTime (fun ξ => reconUnique_base.gen τ U (qs ξ) (U₀ ξ) (n ξ)) := by
  have hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * (qs p.1).prod).testBit p.2.2 :=
    PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2)
      (g := fun p : α × ℕ × ℕ => (qs p.1, p.2.1, p.2.2)) PolyTimeCRTData.mulProdBit
      (by fun_prop)
  have h0 : PolyTime fun p : α × ℕ => BitSeq.take 0 (U₀ p.1) p.2 := by fun_prop
  have hL : PolyTime fun ξ => ultConstLowLaw.gen τ U (BitSeq.take 0 (U₀ ξ)) 0 (qs ξ).prod (n ξ) :=
    ultConstLowLaw.gen_polyTime_ofBits τ h0 (by fun_prop)
      ((PolyTime.comp (f := fun p : α × ℕ × ℕ => (p.2.1 * (qs p.1).prod).testBit p.2.2)
        (g := fun p : α × ℕ => (p.1, 1, p.2)) hQb (by fun_prop)).congr fun p => by simp) hn
  have hI : PolyTime fun ξ => umodIdLaw.gen τ U (qs ξ).prod (n ξ) (BitSeq.take 0 (U₀ ξ)) :=
    umodIdLaw.gen_polyTime_ofBits τ hn h0 hQb (decide_mul_prod_lt_polyTime hqs hn) hpow_nQ
  have m0 : PolyTime fun p : α × ℕ =>
      umodC (qs p.1).prod (n p.1) (BitSeq.take 0 (U₀ p.1)) p.2 :=
    umodC_basis_polyTime (X := fun p : α × ℕ => BitSeq.take 0 (U₀ p.1)) (by fun_prop)
      (by fun_prop) (PolyTime.comp (f := fun ξ => 2 ^ n ξ / (qs ξ).prod) hpow_nQ (by fun_prop))
      (OpsMulCert.bits_reindex (F := fun ξ => BitSeq.take 0 (U₀ ξ)) h0) (by fun_prop)
  simp only [reconUnique_base.gen, reconUnique_base.pack, reconResIs_zero_decSeq.gen,
    reconResIs_zero_decSeq.pack, resIs_zero_eta]
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : α → BitSeq U, W₀ = fun ξ => umodC (qs ξ).prod (n ξ)
      (BitSeq.take 0 (U₀ ξ)) := ⟨_, rfl⟩
  have e₀ : ∀ ξ, umodC (qs ξ).prod (n ξ) (BitSeq.take 0 (U₀ ξ)) = W₀ ξ := fun ξ => by rw [hW₀]
  have hW₀' : PolyTime fun p : α × ℕ => W₀ p.1 p.2 := by rw [hW₀]; exact m0
  simp only [e₀]
  clear e₀ hW₀ m0
  bitseq_cert2

/-- Certificate of `reconUnique_stepFalse.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:reconunique-stepfalse-gen-poly-time"
  (statement := /-- The generator of `reconUnique\_stepFalse` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUnique_stepFalse.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {U₀ : α → BitSeq U} {k n : α → ℕ} {π₁ : α → Derivation U}
    {π₂ : α → List (Derivation U)} (hqs : PolyTime qs) (hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2)
    (hk : PolyTime k) (hn : PolyTime n) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (_hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (hpow_nQ : PolyTime fun ξ => 2 ^ n ξ / (qs ξ).prod) :
    PolyTime (fun ξ => reconUnique_stepFalse.gen τ U (qs ξ) (U₀ ξ) (k ξ) (n ξ) (π₁ ξ) (π₂ ξ)) := by
  have t0 : PolyTime fun p : α × ℕ => BitSeq.take (k p.1) (U₀ p.1) p.2 := by fun_prop
  have t1 : PolyTime fun p : α × ℕ => BitSeq.take (k p.1 + 1) (U₀ p.1) p.2 := by fun_prop
  have m0 : PolyTime fun p : α × ℕ =>
      umodC (qs p.1).prod (n p.1) (BitSeq.take (k p.1) (U₀ p.1)) p.2 :=
    umodC_basis_polyTime (X := fun p : α × ℕ => BitSeq.take (k p.1) (U₀ p.1)) (by fun_prop)
      (by fun_prop)
      (PolyTime.comp (f := fun ξ => 2 ^ n ξ / (qs ξ).prod) hpow_nQ (by fun_prop))
      (OpsMulCert.bits_reindex (F := fun ξ => BitSeq.take (k ξ) (U₀ ξ)) t0) (by fun_prop)
  have m1 : PolyTime fun p : α × ℕ =>
      umodC (qs p.1).prod (n p.1) (BitSeq.take (k p.1 + 1) (U₀ p.1)) p.2 :=
    umodC_basis_polyTime (X := fun p : α × ℕ => BitSeq.take (k p.1 + 1) (U₀ p.1)) (by fun_prop)
      (by fun_prop)
      (PolyTime.comp (f := fun ξ => 2 ^ n ξ / (qs ξ).prod) hpow_nQ (by fun_prop))
      (OpsMulCert.bits_reindex (F := fun ξ => BitSeq.take (k ξ + 1) (U₀ ξ)) t1) (by fun_prop)
  have mv : PolyTime fun p : α × ℕ => umodC (qs p.1).prod (n p.1) (var : BitSeq ℕ) p.2 :=
    umodC_basis_polyTime (X := fun _ : α × ℕ => (var : BitSeq ℕ)) (by fun_prop) (by fun_prop)
      (PolyTime.comp (f := fun ξ => 2 ^ n ξ / (qs ξ).prod) hpow_nQ (by fun_prop))
      (by fun_prop) (by fun_prop)
  have r0 : PolyTime fun p : α × ℕ => reconSeq (qs p.1) (fun q => resIs q (U₀ p.1) (k p.1)) p.2 :=
    reconSeq_polyTime_pos (ρ := fun (p : α × ℕ) q => resIs q (U₀ p.1) (k p.1)) (by fun_prop)
      (by fun_prop (disch := cert_disch)) (by fun_prop)
  have r1 : PolyTime fun p : α × ℕ =>
      reconSeq (qs p.1) (fun q => resIs q (U₀ p.1) (k p.1 + 1)) p.2 :=
    reconSeq_polyTime_pos (ρ := fun (p : α × ℕ) q => resIs q (U₀ p.1) (k p.1 + 1)) (by fun_prop)
      (by fun_prop (disch := cert_disch)) (by fun_prop)
  simp only [reconUnique_stepFalse.gen, reconUnique_stepFalse.pack,
    iffSeqsSubstCongrFlat_gen_reconSeq]
  obtain ⟨T, hT⟩ : ∃ T : α → ℕ → Formula ℕ, T = fun ξ i => umodC (qs ξ).prod (n ξ) var i :=
    ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : α → BitSeq U, W₀ = fun ξ => umodC (qs ξ).prod (n ξ)
      (BitSeq.take (k ξ) (U₀ ξ)) := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : α → BitSeq U, W₁ = fun ξ => umodC (qs ξ).prod (n ξ)
      (BitSeq.take (k ξ + 1) (U₀ ξ)) := ⟨_, rfl⟩
  have eT : ∀ ξ i, umodC (qs ξ).prod (n ξ) var i = T ξ i := fun ξ i => by rw [hT]
  have e₀ : ∀ ξ, umodC (qs ξ).prod (n ξ) (BitSeq.take (k ξ) (U₀ ξ)) = W₀ ξ := fun ξ => by
    rw [hW₀]
  have e₁ : ∀ ξ, umodC (qs ξ).prod (n ξ) (BitSeq.take (k ξ + 1) (U₀ ξ)) = W₁ ξ := fun ξ => by
    rw [hW₁]
  have hT' : PolyTime fun p : α × ℕ => T p.1 p.2 := by rw [hT]; exact mv
  have hW₀' : PolyTime fun p : α × ℕ => W₀ p.1 p.2 := by rw [hW₀]; exact m0
  have hW₁' : PolyTime fun p : α × ℕ => W₁ p.1 p.2 := by rw [hW₁]; exact m1
  simp only [eT, e₀, e₁]
  clear eT e₀ e₁ hT hW₀ hW₁ m0 m1 mv
  bitseq_cert2

/-- Certificate of `reconUnique_stepTrue.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, the carry generator at `carryRecGen τ`), with
the number of ranks `2 ^ n / Q` at the free horizon `n` (`hpow_nQ`, as `reconUnique_stepFalse`),
and the digits that its callee `reconShiftLaw.gen_polyTime` reads: those of the multiples
`m * (Q - 1)` and of the partial sums of the CRT summands of the shift, both from the data
`PolyTimeCRTData` (`crtData_mulPredProd_bits`, `crtData_reconSum_bits_at`). The callee
is certified at the shift `x ↦ 2 ^ k % (x - 1 + 1)` and the family at the moduli `q - 1 + 1`, and
`reconShiftLaw_gen_congr` gives the same generator as at the constant shift `2 ^ k` (equal modulo
every member of the basis; at the modulus `0` the residue of `2 ^ k` would be `2 ^ k` itself,
exponential in unary). The number `2 ^ k` enters otherwise by its digits
(`Nat.testBit_two_pow`) and by its residues modulo the successors `q - 1 + 1` (`pow2Mod`). -/
@[fun_prop, blueprint "uni:reconunique-steptrue-gen-poly-time"
  (statement := /-- The generator of `reconUnique\_stepTrue` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUnique_stepTrue.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {U₀ : α → BitSeq U} {k n : α → ℕ} {π₁ : α → Derivation U}
    {π₂ : α → List (Derivation U)} (hqs : PolyTime qs) (hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2)
    (hk : PolyTime k) (hn : PolyTime n) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (hpow_nQ : PolyTime fun ξ => 2 ^ n ξ / (qs ξ).prod) :
    PolyTime
      (fun ξ => reconUnique_stepTrue.gen τ (carryRecGen τ) U (qs ξ) (U₀ ξ) (k ξ) (n ξ) (π₁ ξ)
        (π₂ ξ)) := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  have hS : PolyTime fun p : α × ℕ × ℕ => (((reconSuffix (qs p.1) p.2.1).map fun x =>
      CRT.crtMul (qs p.1) x (2 ^ k p.1 % (x - 1 + 1))).sum % (qs p.1).prod).testBit p.2.2 :=
    crtData_reconSum_bits_at hqs hk
  /- The callee `reconShiftLaw.gen` at the constant shift `2 ^ k`: the same generator as at the
  shift `x ↦ 2 ^ k % (x - 1 + 1)` and the family at the moduli `q - 1 + 1`, which agree with the
  constant shift modulo every member of the basis (`reconShiftLaw_gen_congr`). -/
  have hShift : PolyTime fun ξ => reconShiftLaw.gen τ (carryRecGen τ) U (qs ξ)
      (fun q => resIs q (U₀ ξ) (k ξ)) fun _ => 2 ^ k ξ := by
    have hρ' : PolyTime fun p : α × ℕ × ℕ => resIs (p.2.1 - 1 + 1) (U₀ p.1) (k p.1) p.2.2 := by
      fun_prop (disch := cert_disch)
    have hd' : PolyTime fun p : α × ℕ => 2 ^ k p.1 % (p.2 - 1 + 1) % p.2 :=
      (OpsModCert.pow2ModSucc_polyTime (q := fun p : α × ℕ => p.2 - 1) (k := fun p => k p.1)
        (by fun_prop) (by fun_prop)).congr fun p => by
        rcases Nat.eq_zero_or_pos p.2 with h | h
        · simp [h]
        · have e : p.2 - 1 + 1 = p.2 := by omega
          rw [e, Nat.mod_mod]
    refine (reconShiftLaw.gen_polyTime τ (ρ := fun ξ q => resIs (q - 1 + 1) (U₀ ξ) (k ξ))
      (d := fun ξ x => 2 ^ k ξ % (x - 1 + 1)) hqs hρ' hd' hq1_qs hS).congr fun ξ =>
        reconShiftLaw_gen_congr τ _ fun x hx => ?_
    simp only [Nat.sub_add_cancel (hq1_qs ξ x hx), Nat.mod_mod, and_self]
  have hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * (qs p.1).prod).testBit p.2.2 :=
    PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2)
      (g := fun p : α × ℕ × ℕ => (qs p.1, p.2.1, p.2.2)) PolyTimeCRTData.mulProdBit
      (by fun_prop)
  have hQ : PolyTime fun p : α × ℕ => ((qs p.1).prod).testBit p.2 :=
    (hQb.comp (g := fun p : α × ℕ => (p.1, 1, p.2)) (by fun_prop)).congr fun p => by simp
  have hQl : PolyTime fun p : α × ℕ × ℕ => decide (p.2.1 * (qs p.1).prod < 2 ^ p.2.2) :=
    (decide_mul_prod_lt_polyTime (α := α × ℕ) (qs := fun y => qs y.1) (n := fun y => y.2)
      (by fun_prop) (by fun_prop)).comp
      (g := fun z : α × ℕ × ℕ => ((z.1, z.2.2), z.2.1)) (by fun_prop)
  have hQl' : PolyTime fun p : α × ℕ => decide (p.2 * (qs p.1).prod < 2 ^ n p.1) :=
    decide_mul_prod_lt_polyTime hqs hn
  have d2k : PolyTime fun p : α × ℕ => (2 ^ k p.1).testBit p.2 :=
    (show PolyTime fun p : α × ℕ => decide (k p.1 = p.2) by fun_prop).congr fun p => by
      rw [Nat.testBit_two_pow]
  have hB : PolyTime fun p : α × ℕ => (BitSeq.ofNat (2 ^ k p.1) : BitSeq U) p.2 :=
    ofNat_bits_ofBits (c := fun ξ => 2 ^ k ξ) d2k
  have t0 : PolyTime fun p : α × ℕ => BitSeq.take (k p.1) (U₀ p.1) p.2 := by fun_prop
  have t1 : PolyTime fun p : α × ℕ => BitSeq.take (k p.1 + 1) (U₀ p.1) p.2 := by fun_prop
  have UA : PolyTime fun ξ => umodAddLaw.gen τ (carryRecGen τ) U (qs ξ).prod (n ξ)
      (BitSeq.take (k ξ) (U₀ ξ)) (BitSeq.ofNat (2 ^ k ξ)) :=
    umodAddLaw.gen_polyTime_ofBits τ hn t0 hB hQb hQl hpow_nQ
  have UI : PolyTime fun ξ => umodIdLaw.gen τ U (qs ξ).prod (n ξ) (BitSeq.ofNat (2 ^ k ξ)) :=
    umodIdLaw.gen_polyTime_ofBits τ hn hB hQb hQl' hpow_nQ
  have RO : PolyTime fun ξ => reconUlt_ofNat.gen U (2 ^ k ξ) (qs ξ).prod (n ξ) :=
    reconUlt_ofNat.gen_polyTime_ofBits d2k hQ hn
  have MO : PolyTime fun ξ => List.flatMap
      (fun q => modOneHotLaw.gen τ U q (modList q (U₀ ξ) (k ξ))) (qs ξ) := by
    have h : PolyTime fun ξ => List.flatMap
        (fun q => modOneHotLaw.gen τ U (q - 1 + 1) (modList (q - 1 + 1) (U₀ ξ) (k ξ)))
        (qs ξ) := by
      have h1 : PolyTime fun p : α × ℕ =>
          modOneHotLaw.gen τ U (p.2 - 1 + 1) (modList (p.2 - 1 + 1) (U₀ p.1) (k p.1)) :=
        modOneHotLaw.gen_polyTime τ (by fun_prop)
          (OpsModCert.modList_polyTime (fun _ => by omega) (by fun_prop) (by fun_prop)
            (by fun_prop))
          (fun _ => by omega)
      exact PolyTime.flatMap h1 hqs
    refine h.congr fun ξ => List.flatMap_congr fun q hq => ?_
    rw [Nat.sub_add_cancel (hq1_qs ξ q hq)]
  have RS' : PolyTime fun p : α × ℕ =>
      reconSeq (qs p.1) (fun q => shiftInd q (2 ^ k p.1) (resIs q (U₀ p.1) (k p.1))) p.2 :=
    reconSeq_polyTime_pos (by fun_prop) (by unfold shiftInd; fun_prop (disch := cert_disch))
      (by fun_prop)
  have R0 : PolyTime fun p : α × ℕ => reconSeq (qs p.1) (fun q => resIs q (U₀ p.1) (k p.1)) p.2 :=
    reconSeq_polyTime_pos (ρ := fun (p : α × ℕ) q => resIs q (U₀ p.1) (k p.1)) (by fun_prop)
      (by fun_prop (disch := cert_disch)) (by fun_prop)
  have R1 : PolyTime fun p : α × ℕ =>
      reconSeq (qs p.1) (fun q => resIs q (U₀ p.1) (k p.1 + 1)) p.2 :=
    reconSeq_polyTime_pos (ρ := fun (p : α × ℕ) q => resIs q (U₀ p.1) (k p.1 + 1)) (by fun_prop)
      (by fun_prop (disch := cert_disch)) (by fun_prop)
  have mU : ∀ {Z : α → BitSeq U}, (PolyTime fun p : α × ℕ => Z p.1 p.2) →
      PolyTime fun p : α × ℕ => umodC (qs p.1).prod (n p.1) (Z p.1) p.2 := fun {Z} hZ =>
    umodC_basis_polyTime (X := fun p : α × ℕ => Z p.1) (by fun_prop) (by fun_prop)
      (hpow_nQ.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) (OpsMulCert.bits_reindex hZ)
      (by fun_prop)
  have mv : PolyTime fun p : α × ℕ => umodC (qs p.1).prod (n p.1) (var : BitSeq ℕ) p.2 :=
    umodC_basis_polyTime (X := fun _ : α × ℕ => (var : BitSeq ℕ)) (by fun_prop) (by fun_prop)
      (hpow_nQ.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop) (by fun_prop)
  simp only [reconUnique_stepTrue.gen, reconUnique_stepTrue.pack,
    iffSeqsSubstCongrFlat_gen_reconSeq, of_eq_each.gen, of_eq_each.pack]
  obtain ⟨T, hT⟩ : ∃ T : α → ℕ → Formula ℕ, T = fun ξ i => umodC (qs ξ).prod (n ξ) var i :=
    ⟨_, rfl⟩
  have eT : ∀ ξ i, umodC (qs ξ).prod (n ξ) var i = T ξ i := fun ξ i => by rw [hT]
  have hT' : PolyTime fun p : α × ℕ => T p.1 p.2 := by rw [hT]; exact mv
  obtain ⟨Rk, hRk⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => reconSeq (qs ξ) fun q => resIs q (U₀ ξ) (k ξ) := ⟨_, rfl⟩
  have eRk : ∀ ξ, (reconSeq (qs ξ) fun q => resIs q (U₀ ξ) (k ξ)) = Rk ξ := fun ξ => by rw [hRk]
  have bRk : PolyTime fun p : α × ℕ => Rk p.1 p.2 := by rw [hRk]; exact R0
  obtain ⟨Rk1, hRk1⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => reconSeq (qs ξ) fun q => resIs q (U₀ ξ) (k ξ + 1) := ⟨_, rfl⟩
  have eRk1 : ∀ ξ, (reconSeq (qs ξ) fun q => resIs q (U₀ ξ) (k ξ + 1)) = Rk1 ξ := fun ξ => by
    rw [hRk1]
  have bRk1 : PolyTime fun p : α × ℕ => Rk1 p.1 p.2 := by rw [hRk1]; exact R1
  obtain ⟨RS, hRS⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => reconSeq (qs ξ) fun q => shiftInd q (2 ^ k ξ) (resIs q (U₀ ξ) (k ξ)) :=
    ⟨_, rfl⟩
  have eRS : ∀ ξ, (reconSeq (qs ξ) fun q => shiftInd q (2 ^ k ξ) (resIs q (U₀ ξ) (k ξ))) =
      RS ξ := fun ξ => by rw [hRS]
  have bRS : PolyTime fun p : α × ℕ => RS p.1 p.2 := by rw [hRS]; exact RS'
  obtain ⟨B, hBB⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (2 ^ k ξ) := ⟨_, rfl⟩
  have eB : ∀ ξ, (BitSeq.ofNat (2 ^ k ξ) : BitSeq U) = B ξ := fun ξ => by rw [hBB]
  have bB : PolyTime fun p : α × ℕ => B p.1 p.2 := by rw [hBB]; exact hB
  simp only [eT, eRk, eRk1, eRS, eB] at UA UI ⊢
  clear eT eRk eRk1 eRS eB hT hRk hRk1 hRS hBB mv R0 R1 RS' hB
  obtain ⟨W₀, hW₀⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (qs ξ).prod (n ξ)
      (BitSeq.take (k ξ) (U₀ ξ)) := ⟨_, rfl⟩
  have e₀ : ∀ ξ, umodC (qs ξ).prod (n ξ) (BitSeq.take (k ξ) (U₀ ξ)) = W₀ ξ := fun ξ => by
    rw [hW₀]
  have b₀ : PolyTime fun p : α × ℕ => W₀ p.1 p.2 := by
    rw [hW₀]; exact mU (Z := fun ξ => BitSeq.take (k ξ) (U₀ ξ)) t0
  obtain ⟨W₁, hW₁⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (qs ξ).prod (n ξ)
      (BitSeq.take (k ξ + 1) (U₀ ξ)) := ⟨_, rfl⟩
  have e₁ : ∀ ξ, umodC (qs ξ).prod (n ξ) (BitSeq.take (k ξ + 1) (U₀ ξ)) = W₁ ξ := fun ξ => by
    rw [hW₁]
  have b₁ : PolyTime fun p : α × ℕ => W₁ p.1 p.2 := by
    rw [hW₁]; exact mU (Z := fun ξ => BitSeq.take (k ξ + 1) (U₀ ξ)) t1
  obtain ⟨WB, hWB⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (qs ξ).prod (n ξ) (B ξ) := ⟨_, rfl⟩
  have eWB : ∀ ξ, umodC (qs ξ).prod (n ξ) (B ξ) = WB ξ := fun ξ => by rw [hWB]
  have bWB : PolyTime fun p : α × ℕ => WB p.1 p.2 := by rw [hWB]; exact mU (Z := B) bB
  obtain ⟨M1, hM1⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (qs ξ).prod (n ξ)
      (uadd (BitSeq.take (k ξ) (U₀ ξ)) (B ξ)) := ⟨_, rfl⟩
  have eM1 : ∀ ξ, umodC (qs ξ).prod (n ξ) (uadd (BitSeq.take (k ξ) (U₀ ξ)) (B ξ)) = M1 ξ :=
    fun ξ => by rw [hM1]
  have bM1 : PolyTime fun p : α × ℕ => M1 p.1 p.2 := by
    rw [hM1]; exact mU (Z := fun ξ => uadd (BitSeq.take (k ξ) (U₀ ξ)) (B ξ)) (by fun_prop)
  obtain ⟨M4, hM4⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (qs ξ).prod (n ξ)
      (uadd (Rk ξ) (B ξ)) := ⟨_, rfl⟩
  have eM4 : ∀ ξ, umodC (qs ξ).prod (n ξ) (uadd (Rk ξ) (B ξ)) = M4 ξ := fun ξ => by rw [hM4]
  have bM4 : PolyTime fun p : α × ℕ => M4 p.1 p.2 := by
    rw [hM4]; exact mU (Z := fun ξ => uadd (Rk ξ) (B ξ)) (by fun_prop)
  simp only [e₀, e₁, eWB, eM1, eM4]
  clear e₀ e₁ eWB eM1 eM4 hW₀ hW₁ hWB hM1 hM4
  obtain ⟨M2, hM2⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (qs ξ).prod (n ξ)
      (uadd (W₀ ξ) (WB ξ)) := ⟨_, rfl⟩
  have eM2 : ∀ ξ, umodC (qs ξ).prod (n ξ) (uadd (W₀ ξ) (WB ξ)) = M2 ξ := fun ξ => by rw [hM2]
  have bM2 : PolyTime fun p : α × ℕ => M2 p.1 p.2 := by
    rw [hM2]; exact mU (Z := fun ξ => uadd (W₀ ξ) (WB ξ)) (by fun_prop)
  obtain ⟨M3, hM3⟩ : ∃ G : α → BitSeq U, G = fun ξ => umodC (qs ξ).prod (n ξ)
      (uadd (W₀ ξ) (B ξ)) := ⟨_, rfl⟩
  have eM3 : ∀ ξ, umodC (qs ξ).prod (n ξ) (uadd (W₀ ξ) (B ξ)) = M3 ξ := fun ξ => by rw [hM3]
  have bM3 : PolyTime fun p : α × ℕ => M3 p.1 p.2 := by
    rw [hM3]; exact mU (Z := fun ξ => uadd (W₀ ξ) (B ξ)) (by fun_prop)
  simp only [eM2, eM3]
  clear eM2 eM3 hM2 hM3 mU t0 t1
  have eD : ∀ {q : ℕ} (La : Law (Fin q)) (θ : Fin q → Formula U),
      (derivableOfAbstract.pack τ La θ).1 = derivableOfAbstract.gen τ La θ := fun _ _ => rfl
  have DL : PolyTime fun p : α × ℕ =>
      derivableOfAbstract.gen τ (uaddDisjointLeftLaw (var 0)) ![U₀ p.1 p.2] :=
    derivableOfAbstract.gen_polyTime τ _ fun v => PolyTime.vecCons v hU₀ fun w => w.elim0
  have DB : PolyTime fun _ : α =>
      derivableOfAbstract.gen τ (uaddDisjointLeftLaw (var 0)) ![(bot : Formula U)] :=
    PolyTime.const _
  have hUk : PolyTime fun ξ => U₀ ξ (k ξ) := by fun_prop
  have SB : PolyTime fun ξ =>
      stepOfAbstract.gen τ (reconBitTrueLaw (var 0)) ![U₀ ξ (k ξ)] [π₁ ξ] :=
    stepOfAbstract.gen_polyTime τ _ (fun v => PolyTime.vecCons v hUk fun w => w.elim0)
      (by fun_prop)
  have hr1 : PolyTime fun p : α × ℕ × ℕ =>
      resIs (p.2.1 - 1 + 1) (U₀ p.1) (k p.1 + 1) p.2.2 := by
    fun_prop (disch := cert_disch)
  have hr2 : PolyTime fun p : α × ℕ × ℕ => resIs (p.2.1 - 1 + 1) (U₀ p.1) (k p.1)
      ((p.2.2 + (p.2.1 - 1 + 1) - 2 ^ k p.1 % (p.2.1 - 1 + 1)) % (p.2.1 - 1 + 1)) := by
    fun_prop (disch := cert_disch)
  have hr3 : PolyTime fun p : α × ℕ × ℕ => resIs (p.2.1 - 1 + 1) (U₀ p.1) (k p.1) p.2.2 := by
    fun_prop (disch := cert_disch)
  have hUk' : PolyTime fun p : α × ℕ × ℕ => U₀ p.1 (k p.1) := by fun_prop
  have hRL : PolyTime fun p : α × ℕ × ℕ =>
      resStepLaw.gen τ U (p.2.1 - 1 + 1) (U₀ p.1) (k p.1) :=
    resStepLaw.gen_polyTime τ (by fun_prop) (by fun_prop) (by fun_prop) fun _ => by omega
  have SM : PolyTime fun p : α × ℕ × ℕ =>
      stepOfAbstract.gen τ (reconMuxTrueLaw (var 0) (var 1) (var 2) (var 3))
        ![U₀ p.1 (k p.1), resIs (p.2.1 - 1 + 1) (U₀ p.1) (k p.1 + 1) p.2.2,
          resIs (p.2.1 - 1 + 1) (U₀ p.1) (k p.1)
            ((p.2.2 + (p.2.1 - 1 + 1) - 2 ^ k p.1 % (p.2.1 - 1 + 1)) % (p.2.1 - 1 + 1)),
          resIs (p.2.1 - 1 + 1) (U₀ p.1) (k p.1) p.2.2]
        (π₁ p.1 :: List.take 2 (List.drop (2 * p.2.2)
          (resStepLaw.gen τ U (p.2.1 - 1 + 1) (U₀ p.1) (k p.1)))) :=
    stepOfAbstract.gen_polyTime τ _ (fun v => PolyTime.vecCons v hUk' fun w =>
      PolyTime.vecCons w hr1 fun u => PolyTime.vecCons u hr2 fun z =>
        PolyTime.vecCons z hr3 fun y => y.elim0) (by fun_prop)
  simp only [eD]
  clear eD
  obtain ⟨RO', hRO'⟩ : ∃ G : α → Derivation U,
      G = fun ξ => reconUlt_ofNat.gen U (2 ^ k ξ) (qs ξ).prod (n ξ) := ⟨_, rfl⟩
  have eRO : ∀ ξ, reconUlt_ofNat.gen U (2 ^ k ξ) (qs ξ).prod (n ξ) = RO' ξ := fun ξ => by
    rw [hRO']
  have bRO : PolyTime RO' := by rw [hRO']; exact RO
  simp only [eRO, shiftInd]
  clear eRO hRO' RO
  bitseq_cert2

/-- Certificate of `reconUniqueLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, the carry generator at `carryRecGen τ`). The digits of
the multiples `m * (Q - 1)` and of the partial sums of the CRT summands of the shifts
`x ↦ 2 ^ k % (x - 1 + 1)` that `reconUnique_stepTrue.gen_polyTime` reads come from the data
`PolyTimeCRTData`. -/
@[fun_prop, blueprint "uni:reconuniquelaw-gen-poly-time"
  (statement := /-- The generator of `reconUniqueLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem reconUniqueLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {U₀ : α → BitSeq U} (hqs : PolyTime qs)
    (hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2) (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) :
    PolyTime (fun ξ => reconUniqueLaw.gen τ (carryRecGen τ) U (qs ξ) (U₀ ξ)) := by
  have hn : PolyTime fun ξ => reconBits (qs ξ) := by fun_prop
  have hR : PolyTime fun ξ => 2 ^ reconBits (qs ξ) / (qs ξ).prod :=
    PolyTimeCRTData.rankCount.comp hqs
  have hR' : PolyTime fun p : α × ℕ => 2 ^ reconBits (qs p.1) / (qs p.1).prod :=
    hR.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * (qs p.1).prod).testBit p.2.2 :=
    PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2)
      (g := fun p : α × ℕ × ℕ => (qs p.1, p.2.1, p.2.2)) PolyTimeCRTData.mulProdBit
      (by fun_prop)
  have hQ : PolyTime fun p : α × ℕ => ((qs p.1).prod).testBit p.2 :=
    (hQb.comp (g := fun p : α × ℕ => (p.1, 1, p.2)) (by fun_prop)).congr fun p => by simp
  have hQl : PolyTime fun p : α × ℕ => decide (p.2 * (qs p.1).prod < 2 ^ reconBits (qs p.1)) :=
    decide_mul_prod_lt_polyTime hqs hn
  have hcl : PolyTime fun ξ => Nat.clog 2 (qs ξ).prod := PolyTimeCRTData.clogProd.comp hqs
  have BA := reconUnique_base.gen_polyTime τ hqs hU₀ hn hq1_qs hR
  have UI : PolyTime fun ξ => umodIdLaw.gen τ U (qs ξ).prod (reconBits (qs ξ)) (U₀ ξ) :=
    umodIdLaw.gen_polyTime_ofBits τ hn hU₀ hQb hQl hR
  have hQo : PolyTime fun p : α × ℕ => (BitSeq.ofNat (qs p.1).prod : BitSeq U) p.2 :=
    ofNat_bits_ofBits (c := fun ξ => (qs ξ).prod) hQ
  have r0 : PolyTime fun z : α × ℕ × ℕ =>
      reconSeq (qs z.1) (fun q => resIs q (U₀ z.1) z.2.1) z.2.2 :=
    reconSeq_polyTime_pos (ρ := fun (z : α × ℕ × ℕ) q => resIs q (U₀ z.1) z.2.1)
      (by fun_prop) (by fun_prop (disch := cert_disch)) (by fun_prop)
  have m0 : PolyTime fun z : α × ℕ × ℕ =>
      umodC (qs z.1).prod (reconBits (qs z.1)) (BitSeq.take z.2.1 (U₀ z.1)) z.2.2 :=
    umodC_basis_polyTime (X := fun z : α × ℕ × ℕ => BitSeq.take z.2.1 (U₀ z.1))
      (by fun_prop) (by fun_prop) (hR.comp (g := fun z : α × ℕ × ℕ => z.1) (by fun_prop))
      (by fun_prop) (by fun_prop)
  have mU : PolyTime fun p : α × ℕ => umodC (qs p.1).prod (reconBits (qs p.1)) (U₀ p.1) p.2 :=
    umodC_basis_polyTime (X := fun p : α × ℕ => U₀ p.1) (by fun_prop) (by fun_prop) hR'
      (OpsMulCert.bits_reindex hU₀) (by fun_prop)
  have mv : PolyTime fun p : α × ℕ =>
      umodC (qs p.1).prod (reconBits (qs p.1)) (var : BitSeq ℕ) p.2 :=
    umodC_basis_polyTime (X := fun _ : α × ℕ => (var : BitSeq ℕ)) (by fun_prop) (by fun_prop) hR'
      (by fun_prop) (by fun_prop)
  obtain ⟨Rk, hRk⟩ : ∃ G : α → ℕ → BitSeq U,
      G = fun ξ k => reconSeq (qs ξ) fun q => resIs q (U₀ ξ) k := ⟨_, rfl⟩
  have eRk : ∀ ξ k, (reconSeq (qs ξ) fun q => resIs q (U₀ ξ) k) = Rk ξ k := fun ξ k => by
    rw [hRk]
  have bRk : PolyTime fun z : α × ℕ × ℕ => Rk z.1 z.2.1 z.2.2 := by rw [hRk]; exact r0
  obtain ⟨Wk, hWk⟩ : ∃ G : α → ℕ → BitSeq U,
      G = fun ξ k => umodC (qs ξ).prod (reconBits (qs ξ)) (BitSeq.take k (U₀ ξ)) := ⟨_, rfl⟩
  have eWk : ∀ ξ k, umodC (qs ξ).prod (reconBits (qs ξ)) (BitSeq.take k (U₀ ξ)) = Wk ξ k :=
    fun ξ k => by rw [hWk]
  have bWk : PolyTime fun z : α × ℕ × ℕ => Wk z.1 z.2.1 z.2.2 := by rw [hWk]; exact m0
  have hπ₂ : PolyTime fun p : α × ℕ => List.flatMap
      (fun i => List.map hypLe.gen ((Rk p.1 p.2 i).iffSeqs (Wk p.1 p.2 i)))
      (List.range (reconBits (qs p.1))) := by fun_prop
  have ST := reconUnique_stepTrue.gen_polyTime τ (qs := fun p : α × ℕ => qs p.1)
    (U₀ := fun p => U₀ p.1) (k := fun p => p.2) (n := fun p => reconBits (qs p.1))
    (π₁ := fun p => hypLe.gen ([] ⟹ [U₀ p.1 p.2])) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (hπ₂.congr fun p => by rw [hRk, hWk]) (fun p => hq1_qs p.1)
    hR'
  have SF := reconUnique_stepFalse.gen_polyTime τ (qs := fun p : α × ℕ => qs p.1)
    (U₀ := fun p => U₀ p.1) (k := fun p => p.2) (n := fun p => reconBits (qs p.1))
    (π₁ := fun p => hypLe.gen ([U₀ p.1 p.2] ⟹ [])) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (hπ₂.congr fun p => by rw [hRk, hWk]) (fun p => hq1_qs p.1)
    hR'
  simp only [reconUniqueLaw.gen, reconUniqueLaw.pack]
  simp only [eRk, eWk] at ST SF ⊢
  obtain ⟨T, hT⟩ : ∃ T : α → ℕ → Formula ℕ,
      T = fun ξ i => umodC (qs ξ).prod (reconBits (qs ξ)) var i := ⟨_, rfl⟩
  have eT : ∀ ξ i, umodC (qs ξ).prod (reconBits (qs ξ)) var i = T ξ i := fun ξ i => by rw [hT]
  have bT : PolyTime fun p : α × ℕ => T p.1 p.2 := by rw [hT]; exact mv
  obtain ⟨W, hW⟩ : ∃ G : α → BitSeq U,
      G = fun ξ => umodC (qs ξ).prod (reconBits (qs ξ)) (U₀ ξ) := ⟨_, rfl⟩
  have eW : ∀ ξ, umodC (qs ξ).prod (reconBits (qs ξ)) (U₀ ξ) = W ξ := fun ξ => by rw [hW]
  have bW : PolyTime fun p : α × ℕ => W p.1 p.2 := by rw [hW]; exact mU
  obtain ⟨B, hBB⟩ : ∃ G : α → BitSeq U, G = fun ξ => BitSeq.ofNat (qs ξ).prod := ⟨_, rfl⟩
  have eB : ∀ ξ, (BitSeq.ofNat (qs ξ).prod : BitSeq U) = B ξ := fun ξ => by rw [hBB]
  have bB : PolyTime fun p : α × ℕ => B p.1 p.2 := by rw [hBB]; exact hQo
  simp only [eT, eW, eB]
  clear eT eW eB eRk eWk hT hW hBB hRk hWk mv mU hQo r0 m0
  bitseq_cert2

end

end ArithImpl

end TC0SubExp
