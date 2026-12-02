import TC0SubExp.Uniform.Compile.Laws

/-!
# The erased laws of the constructed package and the package with law generators (part P2a)

The 19 erased laws that are not templates (`Laws.lean`, Section 5, proves `addCanLawN`,
`sumSuccLawN`, `mulEqZeroLawN`): for each, its generator (the interface-level generator of the
twin at `V = ℕ` on the erased formal inputs `inputN B t`) and its realized statement, with the
depth constant and the size bound of the twin. The 19 realized statements are proved:
each is the proof of the twin's pack with `input` replaced by `inputN`.

Then the bundle `arithLawsN_realized` (one constant for the 22 erased laws, at the constants of
the constructed package `arithPackage`) and the instance `arithPackageGen : ArithPackageGen`
(templates and `d₀` of `arithPackage`, `c₀` raised to the constant of the bundle).
-/

namespace TC0SubExp

open Formula ArithVar PTK

namespace ArithImpl

/-! ## 1. The 19 erased laws -/

/-- The erased generator of `addPaddingLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def addPaddingLawN.gen (B B' : ℕ) (h : B ≤ B') : List (Derivation ℕ) :=
  addI_pad.gen tautFam (carryRecGen tautFam) ℕ B B' (inputN B 0) (inputN B 1) h

@[blueprint "uni:addpaddinglaw-n-realized"
  (statement := /-- The erasure of the law `addPaddingLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem addPaddingLawN_realized : ∃ c : ℕ, ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h)).Realized
      (addPaddingLawN.gen B B' h) addD₀ (c * B' ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := addI_pad_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B' => c₁ * ((B' + 1) * (B' + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B B' h hB =>
    Law.Realized.of_le ?core le_rfl (hc B' (hB.trans h))⟩
  case core =>
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h)).hyps}
      (inputN B 0) (inputN B 1) h (B' + 1) 0 ((depth_size_inputN B 0).2.le.trans (by omega))
      ((depth_size_inputN B 1).2.le.trans (by omega)) (depth_size_inputN B 0).1.le
      (depth_size_inputN B 1).1.le
    refine Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl) ?_
    simp only [Law.erase, Law.subst_hyps_concl, addPaddingLaw_concl, Interface.eqSeqs_subst,
      addI_subst, input_subst_code, Interface.subst_pad]
    rfl
  case hg => poly_bdd

/-- The erased generator of `addCommLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def addCommLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  addI_comm.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (inputN B 1)

@[blueprint "uni:addcommlaw-n-realized"
  (statement := /-- The erasure of the law `addCommLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem addCommLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addCommLaw B)).Realized
      (addCommLawN.gen B) addD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := addI_comm_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have key := h₁ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addCommLaw B)).hyps}
      (inputN B 0) (inputN B 1) (B + 1) 0 (depth_size_inputN B 0).2.le
      (depth_size_inputN B 1).2.le (depth_size_inputN B 0).1.le (depth_size_inputN B 1).1.le
    refine Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl) ?_
    simp only [Law.erase, Law.subst_hyps_concl, addCommLaw_concl, Interface.eqSeqs_subst,
      addI_subst, input_subst_code]
    rfl
  case hg => poly_bdd

/-- The erased generator of `addAssocLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def addAssocLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  addI_assoc.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (inputN B 1) (inputN B 2)

@[blueprint "uni:addassoclaw-n-realized"
  (statement := /-- The erasure of the law `addAssocLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem addAssocLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addAssocLaw B)).Realized
      (addAssocLawN.gen B) addD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := addI_assoc_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have hin₀ := depth_size_inputN B 0
    have hin₁ := depth_size_inputN B 1
    have hin₂ := depth_size_inputN B 2
    have key := h₁ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addAssocLaw B)).hyps}
      (inputN B 0) (inputN B 1) (inputN B 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le
      hin₁.1.le hin₂.1.le
    refine Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl) ?_
    simp only [Law.erase, Law.subst_hyps_concl, addAssocLaw_concl, Interface.eqSeqs_subst,
      addI_subst, input_subst_code, Interface.subst_pad]
    rfl
  case hg => poly_bdd

/-- The erased generator of `addZeroLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def addZeroLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  addI_zero.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (hypLe.gen (inputN B 0).canSeq)

@[blueprint "uni:addzerolaw-n-realized"
  (statement := /-- The erasure of the law `addZeroLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem addZeroLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addZeroLaw B)).Realized
      (addZeroLawN.gen B) addD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := addI_zero_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + (B + 2) + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB => Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have hsd := size_depth_canSeq_le (x := inputN B 0) le_rfl le_rfl
    have hin := depth_size_inputN B 0
    have hcan : Realizes _ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addZeroLaw
          B)).hyps} (0 + 58) (B + 2) (inputN B 0).canSeq :=
      Realizes.hyp_le (by exact mem_canSeqs_erase (m := 1) (B := B) 0) (by omega)
        (by omega)
    have key := h₁ _ (inputN B 0) (B + 1) 0 (B + 2) hin.2.le hin.1.le hcan
    refine Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl) ?_
    simp only [Law.erase, Law.subst_hyps_concl, addZeroLaw_concl, Interface.eqSeqs_subst,
      addI_subst, input_subst_code, Interface.subst_const]
    rfl
  case hg => poly_bdd

/-- The erased generator of `addNegLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def addNegLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  addI_neg.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0)

@[blueprint "uni:addneglaw-n-realized"
  (statement := /-- The erasure of the law `addNegLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem addNegLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addNegLaw B)).Realized
      (addNegLawN.gen B) addD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := addI_neg_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have hin := depth_size_inputN B 0
    have key := h₁ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addNegLaw B)).hyps}
      (inputN B 0) (B + 1) 0 hin.2.le hin.1.le
    refine Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl) ?_
    simp only [Law.erase, Law.subst_hyps_concl, addNegLaw_concl, Interface.eqSeqs_subst,
      addI_subst, input_subst_code, Interface.subst_neg, Interface.subst_const]
    rfl
  case hg => poly_bdd

/-- The erased generator of `addNonnegLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def addNonnegLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  [addI_nonneg.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (inputN B 1)
    (hypLe.gen (inputN B 0).nnSeq) (hypLe.gen (inputN B 1).nnSeq)]

@[blueprint "uni:addnonneglaw-n-realized"
  (statement := /-- The erasure of the law `addNonnegLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem addNonnegLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B)).Realized
      (addNonnegLawN.gen B) addD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := addI_nonneg_realizes isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one
    (g := fun B => c₁ * ((B + 1) * (B + 1 + (B + 2) + (B + 2) + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB => Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have hin₀ := depth_size_inputN B 0
    have hin₁ := depth_size_inputN B 1
    have hs₀ := size_depth_nnSeq (inputN B 0)
    have hs₁ := size_depth_nnSeq (inputN B 1)
    have hn₀ : Realizes _ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addNonnegLaw
          B)).hyps} (0 + 32) (B + 2) (inputN B 0).nnSeq :=
      Realizes.hyp_le (by simp [ArithTemplates.addNonnegLaw, Interface.nnSeq_subst,
        input_subst_code]) (by omega) (by omega)
    have hn₁ : Realizes _ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addNonnegLaw
          B)).hyps} (0 + 32) (B + 2) (inputN B 1).nnSeq :=
      Realizes.hyp_le (by simp [ArithTemplates.addNonnegLaw, Interface.nnSeq_subst,
        input_subst_code]) (by omega) (by omega)
    have key := h₁ _ (inputN B 0) (inputN B 1) (B + 1) 0 _ _ hin₀.2.le hin₁.2.le hin₀.1.le
      hin₁.1.le hn₀ hn₁
    refine Law.Realized.of_concl_eq
      ((RealizesEach.single key).mono_bounds (d' := addD₀) (by decide) le_rfl) ?_
    simp only [Law.erase, Law.subst_hyps_concl, addNonnegLaw_concl, List.map_cons,
      List.map_nil, Interface.nnSeq_subst, addI_subst, input_subst_code]
    rfl
  case hg => poly_bdd

/-- The erased generator of `addEqZeroLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def addEqZeroLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  addI_eqZero.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (inputN B 1)
    (hypLe.gen (inputN B 0).nnSeq) (hypLe.gen (inputN B 1).nnSeq)
    ((addI (inputN B 0) (inputN B 1) ≐ Interface.const (B + 1) 0).map hypLe.gen)

@[blueprint "uni:addeqzerolaw-n-realized"
  (statement := /-- The erasure of the law `addEqZeroLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem addEqZeroLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B)).Realized
      (addEqZeroLawN.gen B) addD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := addI_eqZero_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + (B + 2) + (B + 2) +
      (2 * (30 * (12 * (2 * (B + 1) + 3) * (B + 1) ^ 2 + 1) * (B + 1 + 1) ^ 3 + (B + 1 + 1)) + 3) +
      1)) ^ c₁) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have hH : ∀ P, P ∈ (canSeqs 2 B).map (Sequent.subst fun v => Formula.var v.code) ++
        [(inputN B 0).nnSeq, (inputN B 1).nnSeq] ++
        (addI (inputN B 0) (inputN B 1) ≐ Interface.const (B + 1) 0) →
        P ∈ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B)).hyps} :=
      fun P hP => by
        rw [Set.mem_ofPred_eq]
        simp only [Law.erase, Law.subst_hyps_concl, addEqZeroLaw_hyps, List.map_append,
          List.map_cons, List.map_nil, Interface.nnSeq_subst, Interface.eqSeqs_subst,
          addI_subst, Interface.subst_const, input_subst_code]
        exact hP
    have hin₀ := depth_size_inputN B 0
    have hin₁ := depth_size_inputN B 1
    have hs₀ := size_depth_nnSeq (inputN B 0)
    have hs₁ := size_depth_nnSeq (inputN B 1)
    have hn₀ : Realizes _ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw
          B)).hyps} (0 + 32) (B + 2) (inputN B 0).nnSeq :=
      Realizes.hyp_le (hH _ (by simp)) (by omega) (by omega)
    have hn₁ : Realizes _ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw
          B)).hyps} (0 + 32) (B + 2) (inputN B 1).nnSeq :=
      Realizes.hyp_le (hH _ (by simp)) (by omega) (by omega)
    have hb := bounded_sumParts hin₀.2.le hin₁.2.le hin₀.1.le hin₁.1.le (B + 1)
    have hw := size_depth_normI_of_le (le_refl (B + 1)) hb.1 hb.2
    have ho := size_depth_const_zero (V := ℕ) (B + 1)
    have hsd := fun S hS => size_depth_of_mem_interface_eqSeqs
      (w := addI (inputN B 0) (inputN B 1))
      (w' := (Interface.const (B + 1) 0 : Interface ℕ (B + 1)))
      (M := 30 * (12 * (2 * (B + 1) + 3) * (B + 1) ^ 2 + 1) * (B + 1 + 1) ^ 3 + (B + 1 + 1))
      (e := 0 + 9 + 10) (S := S) (hw.1.trans (Nat.le_add_right _ _))
      (ho.1.trans (Nat.le_add_left _ _)) hw.2 (ho.2.trans (by omega)) hS
    have hweq := RealizesEach.of_hyps (d := 0 + 32)
      (fun S hS => hH S (List.mem_append_right _ hS)) (fun S hS => (hsd S hS).2.trans (by omega))
      (fun S hS => (hsd S hS).1)
    have key := h₁ _ (inputN B 0) (inputN B 1) (B + 1) 0 _ _ _ hin₀.2.le hin₁.2.le hin₀.1.le
      hin₁.1.le hn₀ hn₁ hweq
    refine Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl) ?_
    simp only [Law.erase, Law.subst_hyps_concl, ArithTemplates.addEqZeroLaw,
      Interface.eqSeqs_subst, Interface.subst_const, input_subst_code]
    rfl
  case hg => poly_bdd

/-- The erased generator of `mulCanLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def mulCanLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  [mulI_can.gen ℕ B (inputN B 0) (inputN B 1)]

@[blueprint "uni:mulcanlaw-n-realized"
  (statement := /-- The erasure of the law `mulCanLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem mulCanLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw
    B)).Realized
      (mulCanLawN.gen B) mulD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := mulI_can_realizes.{0}
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
          mulTemplate).mulCanLaw B)).hyps}
      (inputN B 0) (inputN B 1) (B + 1) 0 (depth_size_inputN B 0).2.le
      (depth_size_inputN B 1).2.le (depth_size_inputN B 0).1.le (depth_size_inputN B 1).1.le
    refine Law.Realized.of_concl_eq
      ((RealizesEach.single key).mono_depth (d' := mulD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, mulCanLaw_concl, List.map_cons, List.map_nil,
      Interface.canSeq_subst, mulI_subst, input_subst_code]
    rfl
  case hg => poly_bdd

/-- The erased generator of `mulPaddingLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def mulPaddingLawN.gen (B B' : ℕ) (h : B ≤ B') : List (Derivation ℕ) :=
  mulI_pad.gen tautFam (carryRecGen tautFam) ℕ B B' (inputN B 0) (inputN B 1) h

@[blueprint "uni:mulpaddinglaw-n-realized"
  (statement := /-- The erasure of the law `mulPaddingLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem mulPaddingLawN_realized : ∃ c : ℕ, ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw B B'
    h)).Realized
      (mulPaddingLawN.gen B B' h) mulD₀ (c * B' ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := mulI_pad_realizesEach.{0} isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B' => c₁ * ((B' + 1) * (B' + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B B' h hB =>
    Law.Realized.of_le ?core le_rfl (hc B' (hB.trans h))⟩
  case core =>
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
          mulTemplate).mulPaddingLaw B B' h)).hyps}
      (inputN B 0) (inputN B 1) h (B' + 1) 0 ((depth_size_inputN B 0).2.le.trans (by omega))
      ((depth_size_inputN B 1).2.le.trans (by omega)) (depth_size_inputN B 0).1.le
      (depth_size_inputN B 1).1.le
    refine Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, mulPaddingLaw_concl, Interface.eqSeqs_subst,
      mulI_subst, input_subst_code, Interface.subst_pad]
    rfl
  case hg => poly_bdd

/-- The erased generator of `mulOneLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def mulOneLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  mulI_one.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (hypLe.gen (inputN B 0).canSeq)

@[blueprint "uni:mulonelaw-n-realized"
  (statement := /-- The erasure of the law `mulOneLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem mulOneLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw
    B)).Realized
      (mulOneLawN.gen B) mulD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := mulI_one_realizesEach.{0} isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + (B + 2) + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have hsd := size_depth_canSeq_le (x := inputN B 0) le_rfl le_rfl
    have hin := depth_size_inputN B 0
    have hcan : Realizes _ {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
        mulTemplate).mulOneLaw
          B)).hyps} (0 + 46) (B + 2) (inputN B 0).canSeq :=
      Realizes.hyp_le (by exact mem_canSeqs_erase (m := 1) (B := B) 0) (by omega) (by omega)
    have key := h₁ _ (inputN B 0) (B + 1) 0 (B + 2) hB hin.2.le hin.1.le hcan
    refine Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, mulOneLaw_concl, Interface.eqSeqs_subst,
      mulI_subst, input_subst_code, Interface.subst_const]
    rfl
  case hg => poly_bdd

/-- The erased generator of `sqNonnegLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def sqNonnegLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  [mulI_sq_nonneg.gen tautFam ℕ B (inputN B 0)]

@[blueprint "uni:sqnonneglaw-n-realized"
  (statement := /-- The erasure of the law `sqNonnegLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem sqNonnegLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw
    B)).Realized
      (sqNonnegLawN.gen B) mulD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := mulI_sq_nonneg_realizes.{0} isTautGen_tautFam
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have key := h₁ {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
        mulTemplate).sqNonnegLaw B)).hyps}
      (inputN B 0) (B + 1) 0 (depth_size_inputN B 0).2.le (depth_size_inputN B 0).1.le
    refine Law.Realized.of_concl_eq
      ((RealizesEach.single key).mono_depth (d' := mulD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, sqNonnegLaw_concl, List.map_cons, List.map_nil,
      Interface.nnSeq_subst, mulI_subst, input_subst_code]
    rfl
  case hg => poly_bdd

/-- The erased generator of `mulCommLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def mulCommLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  mulI_comm.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (inputN B 1)

@[blueprint "uni:mulcommlaw-n-realized"
  (statement := /-- The erasure of the law `mulCommLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem mulCommLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw
    B)).Realized
      (mulCommLawN.gen B) mulD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := mulI_comm_realizesEach.{0} isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
          mulTemplate).mulCommLaw B)).hyps}
      (inputN B 0) (inputN B 1) (B + 1) 0 (depth_size_inputN B 0).2.le
      (depth_size_inputN B 1).2.le (depth_size_inputN B 0).1.le (depth_size_inputN B 1).1.le
    refine Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, mulCommLaw_concl, Interface.eqSeqs_subst,
      mulI_subst, input_subst_code]
    rfl
  case hg => poly_bdd

/-- The erased generator of `mulAssocLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def mulAssocLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  mulI_assoc.gen tautFam (carryRecGen tautFam) ℕ B
    (List.ofFn fun t : Fin 3 => (inputN B t).canSeq)
    (inputN B 0) (inputN B 1) (inputN B 2)

@[blueprint "uni:mulassoclaw-n-realized"
  (statement := /-- The erasure of the law `mulAssocLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem mulAssocLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw
    B)).Realized
      (mulAssocLawN.gen B) mulD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := mulI_assoc_realizesEach.{0} isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB => Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have := listHyps_erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
      mulTemplate).mulAssocLaw B) rfl
    have hin₀ := depth_size_inputN B 0
    have hin₁ := depth_size_inputN B 1
    have hin₂ := depth_size_inputN B 2
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
        mulTemplate).mulAssocLaw B)).hyps}
      (hs := List.ofFn fun t : Fin 3 => (inputN B t).canSeq)
      (inputN B 0) (inputN B 1) (inputN B 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le
      hin₁.1.le hin₂.1.le
    refine Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, mulAssocLaw_concl, Interface.eqSeqs_subst,
      mulI_subst, input_subst_code, Interface.subst_pad]
    rfl
  case hg => poly_bdd

/-- The erased generator of `mulAddLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def mulAddLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  mulI_add.gen tautFam (carryRecGen tautFam) ℕ B
    (List.ofFn fun t : Fin 3 => (inputN B t).canSeq)
    (inputN B 0) (inputN B 1) (inputN B 2)

@[blueprint "uni:muladdlaw-n-realized"
  (statement := /-- The erasure of the law `mulAddLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem mulAddLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw
    B)).Realized
      (mulAddLawN.gen B) mulD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := mulI_add_realizesEach.{0} isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun B => c₁ * ((B + 1) * (B + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun B hB => Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have := listHyps_erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
      mulTemplate).mulAddLaw B) rfl
    have hin₀ := depth_size_inputN B 0
    have hin₁ := depth_size_inputN B 1
    have hin₂ := depth_size_inputN B 2
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
        mulTemplate).mulAddLaw B)).hyps}
      (hs := List.ofFn fun t : Fin 3 => (inputN B t).canSeq)
      (inputN B 0) (inputN B 1) (inputN B 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le
      hin₁.1.le hin₂.1.le
    refine Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, mulAddLaw_concl, Interface.eqSeqs_subst,
      mulI_subst, input_subst_code, addI_subst, Interface.subst_pad]
    rfl
  case hg => poly_bdd

/-- The erased generator of `sumCanLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def sumCanLawN.gen (m B : ℕ) : List (Derivation ℕ) :=
  [sumI_can.gen tautFam (carryRecGen tautFam) ℕ m B fun t => inputN B t]

@[blueprint "uni:sumcanlaw-n-realized"
  (statement := /-- The erasure of the law `sumCanLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem sumCanLawN_realized : ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B)).Realized
      (sumCanLawN.gen m B) sumD₀ (c * (m + B) ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := sumI_can_realizes isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun k => c₁ * ((k + 1) * (k + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun m B hB => ?main⟩
  case main =>
    obtain ⟨k, hk⟩ : ∃ k, k = m + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B)).hyps}
      (fun t : Fin m => inputN B t) k (k + 1) 0 (by omega)
      (fun t => (depth_size_inputN B t).2.le.trans (by omega))
      (fun t => (depth_size_inputN B t).1.le)
    refine Law.Realized.of_concl_eq
      ((RealizesEach.single key).mono_depth (d' := sumD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, sumCanLaw_concl, List.map_cons,
      List.map_nil, Interface.canSeq_subst,
      sumI_subst, input_subst_code]
  case hg => poly_bdd

/-- The erased generator of `sumPaddingLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def sumPaddingLawN.gen (m B B' : ℕ) (h : B ≤ B') : List (Derivation ℕ) :=
  sumI_pad.gen tautFam (carryRecGen tautFam) ℕ m B B' (fun t => inputN B t) h

@[blueprint "uni:sumpaddinglaw-n-realized"
  (statement := /-- The erasure of the law `sumPaddingLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem sumPaddingLawN_realized : ∃ c : ℕ, ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h)).Realized
      (sumPaddingLawN.gen m B B' h) sumD₀ (c * (m + B') ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := sumI_pad_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun k => c₁ * ((k + 1) * (k + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun m B B' h hB => ?main⟩
  case main =>
    obtain ⟨k, hk⟩ : ∃ k, k = m + B' := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B
        B' h)).hyps}
      (fun t : Fin m => inputN B t) h k (k + 1) 0 (by omega)
      (fun t => (depth_size_inputN B t).2.le.trans (by omega))
      (fun t => (depth_size_inputN B t).1.le)
    refine Law.Realized.of_concl_eq
      (key.mono_depth (d' := sumD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, sumPaddingLaw_concl, Interface.eqSeqs_subst,
      sumI_subst, input_subst_code, Interface.subst_pad]
  case hg => poly_bdd

/-- The erased generator of `prodCanLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def prodCanLawN.gen (m B : ℕ) : List (Derivation ℕ) :=
  [prodI_can.gen ℕ m B fun t => inputN B t]

@[blueprint "uni:prodcanlaw-n-realized"
  (statement := /-- The erasure of the law `prodCanLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem prodCanLawN_realized : ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B →
    (Law.erase ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodCanLaw
    m B)).Realized
      (prodCanLawN.gen m B) prodD₀ (c * (m + B) ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := prodI_can_realizes.{0}
  refine PolyBdd.elim_one (g := fun k => c₁ * ((k + 1) * (k + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun m B hB => ?main⟩
  case main =>
    obtain ⟨k, hk⟩ : ∃ k, k = m + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ (Law.erase ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
        ArithTemplates).prodCanLaw m B)).hyps}
      (fun t : Fin m => inputN B t) k (k + 1) 0 (by omega)
      (fun t => (depth_size_inputN B t).2.le.trans (by omega))
      (fun t => (depth_size_inputN B t).1.le)
    refine Law.Realized.of_concl_eq
      ((RealizesEach.single key).mono_depth (d' := prodD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, prodCanLaw_concl, List.map_cons,
      List.map_nil, Interface.canSeq_subst,
      prodI_subst, input_subst_code]
  case hg => poly_bdd

/-- The erased generator of `prodPaddingLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def prodPaddingLawN.gen (m B B' : ℕ) (h : B ≤ B') : List (Derivation ℕ) :=
  prodI_pad.gen tautFam (carryRecGen tautFam) ℕ m B B' (fun t => inputN B t) h

@[blueprint "uni:prodpaddinglaw-n-realized"
  (statement := /-- The erasure of the law `prodPaddingLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem prodPaddingLawN_realized : ∃ c : ℕ, ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (Law.erase ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
    ArithTemplates).prodPaddingLaw m B B' h)).Realized
      (prodPaddingLawN.gen m B B' h) prodD₀ (c * (m + B') ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := prodI_pad_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun k => c₁ * ((k + 1) * (k + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun m B B' h hB => ?main⟩
  case main =>
    obtain ⟨k, hk⟩ : ∃ k, k = m + B' := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ (Law.erase ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
        ArithTemplates).prodPaddingLaw m B B' h)).hyps}
      (fun t : Fin m => inputN B t) h k (k + 1) 0 hB (by omega)
      (fun t => (depth_size_inputN B t).2.le.trans (by omega))
      (fun t => (depth_size_inputN B t).1.le)
    refine Law.Realized.of_concl_eq
      (key.mono_depth (d' := prodD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, prodPaddingLaw_concl, Interface.eqSeqs_subst,
      prodI_subst, input_subst_code, Interface.subst_pad]
  case hg => poly_bdd

/-- The erased generator of `prodSuccLaw`: the twin's interface-level generator at `V = ℕ` on the
erased formal inputs. -/
def prodSuccLawN.gen (m B : ℕ) : List (Derivation ℕ) :=
  prodI_succ.gen tautFam (carryRecGen tautFam) ℕ m B fun t => inputN B t

@[blueprint "uni:prodsucclaw-n-realized"
  (statement := /-- The erasure of the law `prodSuccLaw` of the constructed templates is
    realized by its erased generator, with the depth constant and the size bound of the twin. -/)]
theorem prodSuccLawN_realized : ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B →
    (Law.erase ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
    ArithTemplates).prodSuccLaw m B)).Realized
      (prodSuccLawN.gen m B) prodD₀ (c * (m + 1 + B) ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := prodI_succ_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := fun k => c₁ * ((k + 1) * (k + 1 + 1)) ^ c₁) ?hg
    fun c hc => ⟨c, fun m B hB => ?main⟩
  case main =>
    obtain ⟨k, hk⟩ : ∃ k, k = m + 1 + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ (Law.erase ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
        ArithTemplates).prodSuccLaw m B)).hyps}
      (fun t : Fin (m + 1) => inputN B t) k (k + 1) 0 hB (by omega)
      (fun t => (depth_size_inputN B t).2.le.trans (by omega))
      (fun t => (depth_size_inputN B t).1.le)
    refine Law.Realized.of_concl_eq (key.mono_depth (d' := prodD₀) (by decide)) ?_
    simp only [Law.erase, Law.subst_hyps_concl, prodSuccLaw_concl, Interface.eqSeqs_subst,
      mulI_subst, Interface.subst_pad, prodI_subst, input_subst_code]
  case hg => poly_bdd


/-! ## 2. One constant for the 22 erased laws -/

/-- An arithmetic package with its size constant raised to `c ≥ c₀`: the same templates and
`d₀`; the size bounds and the derivability of the laws by monotonicity. -/
@[blueprint "uni:arith-package-raise"
  (statement := /-- An arithmetic package with its size constant $c_0$ replaced by any
    $c\ge c_0$: the same templates and depth constant; every size bound and every derivability
    statement holds with the larger constant, since $c_0n^{c_0}\le cn^{c}$ for $n\ge1$. -/)]
def _root_.TC0SubExp.ArithPackage.raise (A : ArithPackage) (c : ℕ) (hc : A.c₀ ≤ c) :
    ArithPackage where
  toArithTemplates := A.toArithTemplates
  d₀ := A.d₀
  c₀ := c
  depth_add_le := A.depth_add_le
  size_add_le B hB := (A.size_add_le B hB).trans (ArithParts.bound_mono hc hB)
  depth_mul_le := A.depth_mul_le
  size_mul_le B hB := (A.size_mul_le B hB).trans (ArithParts.bound_mono hc hB)
  depth_sum_le := A.depth_sum_le
  size_sum_le m B hB :=
    (A.size_sum_le m B hB).trans (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))
  depth_prod_le := A.depth_prod_le
  size_prod_le m B hB :=
    (A.size_prod_le m B hB).trans (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))
  val_add := A.val_add
  isCan_add := A.isCan_add
  val_mul := A.val_mul
  isCan_mul := A.isCan_mul
  val_sum := A.val_sum
  isCan_sum := A.isCan_sum
  val_prod := A.val_prod
  isCan_prod := A.isCan_prod
  addCanLaw_derivable B hB :=
    (A.addCanLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  mulCanLaw_derivable B hB :=
    (A.mulCanLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  sumCanLaw_derivable m B hB := (A.sumCanLaw_derivable m B hB).of_le le_rfl
    (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))
  prodCanLaw_derivable m B hB := (A.prodCanLaw_derivable m B hB).of_le le_rfl
    (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))
  addPaddingLaw_derivable B B' h hB := (A.addPaddingLaw_derivable B B' h hB).of_le le_rfl
    (ArithParts.bound_mono hc (hB.trans h))
  mulPaddingLaw_derivable B B' h hB := (A.mulPaddingLaw_derivable B B' h hB).of_le le_rfl
    (ArithParts.bound_mono hc (hB.trans h))
  sumPaddingLaw_derivable m B B' h hB := (A.sumPaddingLaw_derivable m B B' h hB).of_le le_rfl
    (ArithParts.bound_mono hc ((hB.trans h).trans (Nat.le_add_left _ _)))
  prodPaddingLaw_derivable m B B' h hB := (A.prodPaddingLaw_derivable m B B' h hB).of_le le_rfl
    (ArithParts.bound_mono hc ((hB.trans h).trans (Nat.le_add_left _ _)))
  addCommLaw_derivable B hB :=
    (A.addCommLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  addAssocLaw_derivable B hB :=
    (A.addAssocLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  addZeroLaw_derivable B hB :=
    (A.addZeroLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  addNegLaw_derivable B hB :=
    (A.addNegLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  mulCommLaw_derivable B hB :=
    (A.mulCommLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  mulAssocLaw_derivable B hB :=
    (A.mulAssocLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  mulOneLaw_derivable B hB :=
    (A.mulOneLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  mulAddLaw_derivable B hB :=
    (A.mulAddLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  sqNonnegLaw_derivable B hB :=
    (A.sqNonnegLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  addNonnegLaw_derivable B hB :=
    (A.addNonnegLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  addEqZeroLaw_derivable B hB :=
    (A.addEqZeroLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  mulEqZeroLaw_derivable B hB :=
    (A.mulEqZeroLaw_derivable B hB).of_le le_rfl (ArithParts.bound_mono hc hB)
  sumSuccLaw_derivable m B hB := (A.sumSuccLaw_derivable m B hB).of_le le_rfl
    (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))
  prodSuccLaw_derivable m B hB := (A.prodSuccLaw_derivable m B hB).of_le le_rfl
    (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))

/-- One constant `c ≥ c₀` of the constructed package for which the erased generators of the 22
laws realize them with the depth constant `d₀` of the package and the size bounds of the
package at `c` (from the 22 erased laws, by monotonicity). -/
@[blueprint "uni:arith-laws-n-realized"
  (statement := /-- There is a constant $c$, at least the size constant of the constructed
    arithmetic package, such that the erased generators of the 22 laws of the package realize
    the erased laws with the depth constant $d_0$ of the package and the size bounds $cB^c$,
    $c(m+B)^c$, $cB'^c$, $c(m+B')^c$, $c(m+1+B)^c$ of its derivability statements. -/)]
theorem arithLawsN_realized : ∃ c : ℕ, arithPackage.c₀ ≤ c ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.addCanLaw B)).Realized
        (addCanLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.mulCanLaw B)).Realized
        (mulCanLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ m B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.sumCanLaw m B)).Realized
        (sumCanLawN.gen m B) arithPackage.d₀ (c * (m + B) ^ c)) ∧
    (∀ m B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.prodCanLaw m B)).Realized
        (prodCanLawN.gen m B) arithPackage.d₀ (c * (m + B) ^ c)) ∧
    (∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.addPaddingLaw B B' h)).Realized
        (addPaddingLawN.gen B B' h) arithPackage.d₀ (c * B' ^ c)) ∧
    (∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.mulPaddingLaw B B' h)).Realized
        (mulPaddingLawN.gen B B' h) arithPackage.d₀ (c * B' ^ c)) ∧
    (∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.sumPaddingLaw m B B' h)).Realized
        (sumPaddingLawN.gen m B B' h) arithPackage.d₀ (c * (m + B') ^ c)) ∧
    (∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.prodPaddingLaw m B B' h)).Realized
        (prodPaddingLawN.gen m B B' h) arithPackage.d₀ (c * (m + B') ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.addCommLaw B)).Realized
        (addCommLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.addAssocLaw B)).Realized
        (addAssocLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.addZeroLaw B)).Realized
        (addZeroLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.addNegLaw B)).Realized
        (addNegLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.mulCommLaw B)).Realized
        (mulCommLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.mulAssocLaw B)).Realized
        (mulAssocLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.mulOneLaw B)).Realized
        (mulOneLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.mulAddLaw B)).Realized
        (mulAddLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.sqNonnegLaw B)).Realized
        (sqNonnegLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.addNonnegLaw B)).Realized
        (addNonnegLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.addEqZeroLaw B)).Realized
        (addEqZeroLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.mulEqZeroLaw B)).Realized
        (mulEqZeroLawN.gen B) arithPackage.d₀ (c * B ^ c)) ∧
    (∀ m B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.sumSuccLaw m B)).Realized
        (sumSuccLawN.gen m B) arithPackage.d₀ (c * (m + 1 + B) ^ c)) ∧
    (∀ m B : ℕ, 1 ≤ B →
      (Law.erase (arithPackage.toArithTemplates.prodSuccLaw m B)).Realized
        (prodSuccLawN.gen m B) arithPackage.d₀ (c * (m + 1 + B) ^ c)) := by
  obtain ⟨c0, h0⟩ := addCanLawN_realized
  obtain ⟨c1, h1⟩ := mulCanLawN_realized
  obtain ⟨c2, h2⟩ := sumCanLawN_realized
  obtain ⟨c3, h3⟩ := prodCanLawN_realized
  obtain ⟨c4, h4⟩ := addPaddingLawN_realized
  obtain ⟨c5, h5⟩ := mulPaddingLawN_realized
  obtain ⟨c6, h6⟩ := sumPaddingLawN_realized
  obtain ⟨c7, h7⟩ := prodPaddingLawN_realized
  obtain ⟨c8, h8⟩ := addCommLawN_realized
  obtain ⟨c9, h9⟩ := addAssocLawN_realized
  obtain ⟨c10, h10⟩ := addZeroLawN_realized
  obtain ⟨c11, h11⟩ := addNegLawN_realized
  obtain ⟨c12, h12⟩ := mulCommLawN_realized
  obtain ⟨c13, h13⟩ := mulAssocLawN_realized
  obtain ⟨c14, h14⟩ := mulOneLawN_realized
  obtain ⟨c15, h15⟩ := mulAddLawN_realized
  obtain ⟨c16, h16⟩ := sqNonnegLawN_realized
  obtain ⟨c17, h17⟩ := addNonnegLawN_realized
  obtain ⟨c18, h18⟩ := addEqZeroLawN_realized
  obtain ⟨c19, h19⟩ := mulEqZeroLawN_realized
  obtain ⟨c20, h20⟩ := sumSuccLawN_realized
  obtain ⟨c21, h21⟩ := prodSuccLawN_realized
  refine ⟨arithPackage.c₀ + c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13
    + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21, by omega, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun B hB => (h0 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h1 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun m B hB => (h2 m B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun m B hB => (h3 m B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun B B' h hB => (h4 B B' h hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) (hB.trans h))
  · exact fun B B' h hB => (h5 B B' h hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) (hB.trans h))
  · exact fun m B B' h hB => (h6 m B B' h hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) ((hB.trans h).trans (Nat.le_add_left _ _)))
  · exact fun m B B' h hB => (h7 m B B' h hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) ((hB.trans h).trans (Nat.le_add_left _ _)))
  · exact fun B hB => (h8 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h9 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h10 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h11 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h12 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h13 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h14 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h15 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h16 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h17 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h18 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h19 B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) hB)
  · exact fun m B hB => (h20 m B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun m B hB => (h21 m B hB).of_le (by decide)
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))

/-! ## 3. The instance -/

/-- The constructed arithmetic package with its 22 erased law generators: the templates and the
depth constant of `arithPackage`, the size constant of `arithLawsN_realized`. **Rests on the 19
reported holes of Section 1.** -/
@[blueprint "uni:arith-package-gen-instance"
  (statement := /-- The constructed arithmetic package, with its size constant raised to the
    constant of the previous statement, is an arithmetic package with law generators: the
    generator of each law is its erased generator. -/)]
noncomputable def arithPackageGen : ArithPackageGen where
  toArithPackage := arithPackage.raise (Classical.choose arithLawsN_realized)
    (Classical.choose_spec arithLawsN_realized).1
  addCanGen := addCanLawN.gen
  addCanLaw_realized := (Classical.choose_spec arithLawsN_realized).2.1
  mulCanGen := mulCanLawN.gen
  mulCanLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.1
  sumCanGen := sumCanLawN.gen
  sumCanLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.1
  prodCanGen := prodCanLawN.gen
  prodCanLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.1
  addPaddingGen := addPaddingLawN.gen
  addPaddingLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.1
  mulPaddingGen := mulPaddingLawN.gen
  mulPaddingLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.1
  sumPaddingGen := sumPaddingLawN.gen
  sumPaddingLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.1
  prodPaddingGen := prodPaddingLawN.gen
  prodPaddingLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.1
  addCommGen := addCommLawN.gen
  addCommLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.1
  addAssocGen := addAssocLawN.gen
  addAssocLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.1
  addZeroGen := addZeroLawN.gen
  addZeroLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.1
  addNegGen := addNegLawN.gen
  addNegLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.1
  mulCommGen := mulCommLawN.gen
  mulCommLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  mulAssocGen := mulAssocLawN.gen
  mulAssocLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  mulOneGen := mulOneLawN.gen
  mulOneLaw_realized := (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  mulAddGen := mulAddLawN.gen
  mulAddLaw_realized :=
    (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sqNonnegGen := sqNonnegLawN.gen
  sqNonnegLaw_realized :=
    (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  addNonnegGen := addNonnegLawN.gen
  addNonnegLaw_realized :=
    (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  addEqZeroGen := addEqZeroLawN.gen
  addEqZeroLaw_realized :=
    (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  mulEqZeroGen := mulEqZeroLawN.gen
  mulEqZeroLaw_realized :=
    (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sumSuccGen := sumSuccLawN.gen
  sumSuccLaw_realized :=
    (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  prodSuccGen := prodSuccLawN.gen
  prodSuccLaw_realized :=
    (Classical.choose_spec arithLawsN_realized).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The templates, the depth constant and the law generators of `arithPackageGen` are those of
`arithPackage` and the erased generators (by definition; one equation per field). -/
theorem arithPackageGen_templates :
    arithPackageGen.toArithTemplates = arithPackage.toArithTemplates := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_d₀ : arithPackageGen.d₀ = arithPackage.d₀ := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_addCanGen : arithPackageGen.addCanGen = addCanLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_mulCanGen : arithPackageGen.mulCanGen = mulCanLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_sumCanGen : arithPackageGen.sumCanGen = sumCanLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_prodCanGen : arithPackageGen.prodCanGen = prodCanLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_addPaddingGen : arithPackageGen.addPaddingGen = addPaddingLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_mulPaddingGen : arithPackageGen.mulPaddingGen = mulPaddingLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_sumPaddingGen : arithPackageGen.sumPaddingGen = sumPaddingLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_prodPaddingGen : arithPackageGen.prodPaddingGen = prodPaddingLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_addCommGen : arithPackageGen.addCommGen = addCommLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_addAssocGen : arithPackageGen.addAssocGen = addAssocLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_addZeroGen : arithPackageGen.addZeroGen = addZeroLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_addNegGen : arithPackageGen.addNegGen = addNegLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_mulCommGen : arithPackageGen.mulCommGen = mulCommLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_mulAssocGen : arithPackageGen.mulAssocGen = mulAssocLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_mulOneGen : arithPackageGen.mulOneGen = mulOneLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_mulAddGen : arithPackageGen.mulAddGen = mulAddLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_sqNonnegGen : arithPackageGen.sqNonnegGen = sqNonnegLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_addNonnegGen : arithPackageGen.addNonnegGen = addNonnegLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_addEqZeroGen : arithPackageGen.addEqZeroGen = addEqZeroLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_mulEqZeroGen : arithPackageGen.mulEqZeroGen = mulEqZeroLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_sumSuccGen : arithPackageGen.sumSuccGen = sumSuccLawN.gen := by
  unfold arithPackageGen; rfl

@[inherit_doc arithPackageGen_templates]
theorem arithPackageGen_prodSuccGen : arithPackageGen.prodSuccGen = prodSuccLawN.gen := by
  unfold arithPackageGen; rfl

end ArithImpl

end TC0SubExp
