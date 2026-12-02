import TC0SubExp.Uniform.Arith.ProdLawsMulAux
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
import TC0SubExp.Uniform.Arith.MulLawsListCert
import TC0SubExp.Uniform.Arith.MulLawsUnsignedCert
import TC0SubExp.Uniform.Arith.MulLawsRingCert
import TC0SubExp.Uniform.Arith.MulLawsSignedCert
import TC0SubExp.Uniform.Arith.MulLawsCert

/-!
# Certificates of the generators of `Arith/ProdLawsMulAux.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/ProdLawsMulAux.lean`, in its order, with the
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

/-- The evaluation in a decided state of the formula `x₀ ⊕ x₁` over two atoms (`Fin 2`, a type
without a code) is the same evaluation over the atoms `0, 1 : ℕ`. -/
private theorem decSeqSubst_bxor {V : Type} [DecidableEq V] (b0 b1 : Bool) (F0 F1 : Formula V)
    (s0 s1 : Derivation V) :
    decSeqSubst.gen (fun w => (![b0, b1] w) = true) ![F0, F1]
      (bxor (var (0 : Fin 2)) (var 1)) ![s0, s1] =
    decSeqSubst.gen (fun n : ℕ => (if n = 0 then b0 else b1) = true)
      (fun n => if n = 0 then F0 else F1)
      (bxor (var (0 : ℕ)) (var 1)) (fun n => if n = 0 then s0 else s1) := by
  cases b0 <;> cases b1 <;> rfl

section Rename
variable {U W V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- A substitution after a renaming of the variables. -/
private theorem subst_rename_subst' (f : U → W) (θ : W → Formula V) (A : Formula U) :
    (A.subst fun v => var (f v)).subst θ = A.subst fun v => θ (f v) := by
  rw [subst_subst]
  simp

omit [DecidableEq V] in
/-- The subformula occurrences of a renamed formula are the renamed occurrences. -/
private theorem subformulas_rename' (f : U → W) :
    ∀ C : Formula U, (C.subst fun v => var (f v)).subformulas =
      C.subformulas.map (·.subst fun v => var (f v)) := by
  intro C
  induction C with
  | var v => simp
  | neg A ih => simp [ih]
  | thr j As ih =>
    simp only [subst_thr, subformulas, subformulasList_eq_flatMap, List.flatMap_map,
      List.map_cons, List.map_flatMap]
    exact congrArg _ (List.flatMap_congr fun A hA => ih A hA)

/-- The congruence family over a mapped list is the family over the list, composed. -/
private theorem congFam_pack_map {ι κ : Type} (h : κ → ι) {f g : ι → Formula V}
    {σ : ι → Derivation V} (Γ X Y : List (Formula V)) (J : ℕ) (π : Derivation V) :
    ∀ l : List κ, (congFam.pack f g σ Γ X Y J π (l.map h)).1 =
      (congFam.pack (fun x => f (h x)) (fun x => g (h x)) (fun x => σ (h x)) Γ X Y J π l).1
  | [] => rfl
  | x :: l => by
    change (congFam.pack f g σ Γ X Y J π (h x :: l.map h)).1 = _
    simp only [congFam.pack, List.map_map, congFam_pack_map h Γ X Y J π l]
    rfl

/-- The threshold congruence generator over a mapped list, composed. -/
private theorem thrCongrMap_gen_map {ι κ : Type} (h : κ → ι) {f g : ι → Formula V}
    {σ : ι → Derivation V} (l : List κ) (Γ : List (Formula V)) (j : ℕ) :
    thrCongrMap.gen (l.map h) f g σ Γ j =
      thrCongrMap.gen l (fun x => f (h x)) (fun x => g (h x)) (fun x => σ (h x)) Γ j := by
  unfold thrCongrMap.gen
  rw [congFam_pack_map, List.map_map, List.map_map]
  rfl

/-- The node of the flat congruence generator at a renamed formula. -/
private theorem substCongrNode_rename (f : U → W) (θ θ' : W → Formula V) (Γ : List (Formula V))
    (ς₁ ς₂ : W → Derivation V) (B : Formula U) :
    substCongrNode θ θ' Γ ς₁ ς₂ (B.subst fun v => var (f v)) =
      substCongrNode (fun v => θ (f v)) (fun v => θ' (f v)) Γ (fun v => ς₁ (f v))
        (fun v => ς₂ (f v)) B := by
  cases B with
  | var v => simp [substCongrNode]
  | neg A => simp only [subst_neg, substCongrNode, subst_rename_subst']
  | thr j As =>
    simp only [subst_thr, substCongrNode, thrCongrMap_gen_map, subst_rename_subst']

/-- **Renaming of the variables of the flat congruence generator.** The generator depends on its
variables only through the template and the substitutions: on a renamed template it is the
generator over the original variables with the substitutions and the derivations composed with
the renaming. Used to move templates over variables without a code (`BitSeq U × ℕ`) to index
variables, and to read substitutions at positive moduli only. -/
private theorem iffSeqsSubstCongrFlat_gen_rename (f : U → W) (θ θ' : W → Formula V)
    (ς : W → List (Derivation V)) (C : Formula U) :
    iffSeqsSubstCongrFlat.gen θ θ' (C.subst fun v => var (f v)) ς =
      iffSeqsSubstCongrFlat.gen (fun v => θ (f v)) (fun v => θ' (f v)) C (fun v => ς (f v)) := by
  simp only [iffSeqsSubstCongrFlat.gen, substCongrFlat.gen, subformulas_rename',
    subst_rename_subst', ← List.map_reverse, List.flatMap_map, substCongrNode_rename]

omit [DecidableEq V] in
/-- The template of a reconstruction over the variables `(q, r)`, renamed to the successor form
`q - 1 + 1` of the modulus, is the same formula (its moduli are members of the basis). -/
private theorem reconSeq_var_rename (qs : List ℕ) (i : ℕ) :
    (reconSeq qs (fun q r => var (q, r)) i : Formula (ℕ × ℕ)) =
      (reconSeq qs (fun q r => var (q, r)) i).subst fun v => var (v.1 - 1 + 1, v.2) := by
  have h := congrFun (reconSeq_subst (fun v : ℕ × ℕ => var (v.1 - 1 + 1, v.2)) qs
    (fun q r => var (q, r))) i
  simp only [BitSeq.subst, subst_var] at h
  rw [h, reconSeq_pos]

omit [DecidableEq V] in
/-- The template of the residue of a product over the variables `(Y, a)` of the factors, as a
renaming of the template over the indices `(j, a)` of the factors. -/
private theorem prodRes_var_rename (Zs : List (BitSeq V)) (q r : ℕ) :
    prodRes q (Zs.map fun x a => var (x, a)) r =
      (prodRes q ((List.range Zs.length).map fun j a => var (j, a)) r).subst
        fun v => var (Zs.getD v.1 BitSeq.zero, v.2) := by
  rw [prodRes_subst, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 _
  have h : n < Zs.length := by simpa using h1
  funext a
  simp [List.getElem?_eq_getElem h]

end Rename

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-- Certificate of `prodMagNilLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodmagnillaw-gen-poly-time"
  (statement := /-- The generator of `prodMagNilLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagNilLaw.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {qs : α → List ℕ}
    {W : α → ℕ} (_hqs : PolyTime qs) (_hW : PolyTime W) :
    PolyTime (fun ξ => prodMagNilLaw.gen U (qs ξ) (W ξ)) := by
  bitseq_cert2 [prodMagNilLaw.gen, prodMagNilLaw.pack]

omit [DecidableEq U] in
/-- The residue indicators of a list at a modulus, read as rows at a positive modulus. -/
private theorem resIs_rows_polyTime2 [PolyTimeModPrims] [PolyTimeCRTData] {β : Type} [HasCode β]
    {q W : β → ℕ} {Zs : β → List (BitSeq U)} (hq : PolyTime q) (hW : PolyTime W)
    (hZs : PolyTime fun p : β × ℕ => (Zs p.1).map fun X => X p.2) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime fun p : β × ℕ => ((Zs p.1).map fun Y => resIs (q p.1) Y (W p.1)).map
      fun ρ => ρ p.2 := by
  refine (resIs_map_polyTime (q := fun p : β × ℕ => q p.1) (W := fun p => W p.1)
    (r := fun p => p.2) (Zs := fun p => Zs p.1) (fun p => hq1 p.1) (by fun_prop)
    (by fun_prop) (by fun_prop)
    (OpsProdCert.rows_comp (g := fun p : β × ℕ => p.1) hZs (by fun_prop))).congr fun p => ?_
  simp [Function.comp_def]

omit [DecidableEq U] in
/-- The bits of a member of a list of bit sequences given by its rows (the zero sequence past the
end). -/
private theorem bits_getD_polyTime {β : Type} [HasCode β] {L : β → List (BitSeq U)}
    {j : β → ℕ} (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2) (hj : PolyTime j) :
    PolyTime fun s : β × ℕ => (L s.1).getD (j s.1) BitSeq.zero s.2 := by
  have h := PolyTime.getD hL (hj.comp (g := fun s : β × ℕ => s.1) (by fun_prop))
    (PolyTime.const (bot : Formula U))
  refine h.congr fun s => ?_
  have e := List.getD_map (f := fun X : BitSeq U => X s.2) (l := L s.1) (n := j s.1)
    (d := BitSeq.zero)
  exact e

/-- Certificate of `prodMagWidthLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). The inner flat
congruence over the variables `(Y, a)` of the factors (no code) is moved to the indices `(j, a)`
of the factors, and the outer one is read at the positive moduli `q - 1 + 1`, both by
`iffSeqsSubstCongrFlat_gen_rename`. -/
@[fun_prop, blueprint "uni:prodmagwidthlaw-gen-poly-time"
  (statement := /-- The generator of `prodMagWidthLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagWidthLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {W W' : α → ℕ} {Zs : α → List (BitSeq U)} (hqs : PolyTime qs)
    (hW : PolyTime W) (hW' : PolyTime W')
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (_hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q)
    :
    PolyTime (fun ξ => prodMagWidthLaw.gen τ U (qs ξ) (W ξ) (W' ξ) (Zs ξ)) := by
  refine (PolyTime.flatMap (l := fun ξ => List.range (reconBits (qs ξ))) (f := fun ξ i =>
    iffSeqsSubstCongrFlat.gen
      (fun v => prodRes (v.1 - 1 + 1) ((Zs ξ).map fun Z => resIs (v.1 - 1 + 1) Z (W' ξ)) v.2)
      (fun v => prodRes (v.1 - 1 + 1) ((Zs ξ).map fun Z => resIs (v.1 - 1 + 1) Z (W ξ)) v.2)
      (reconSeq (qs ξ) (fun q r => var (q, r)) i) fun v =>
      iffSeqsSubstCongrFlat.gen
        (fun w => resIs (v.1 - 1 + 1) ((Zs ξ).getD w.1 BitSeq.zero) (W' ξ) w.2)
        (fun w => resIs (v.1 - 1 + 1) ((Zs ξ).getD w.1 BitSeq.zero) (W ξ) w.2)
        (prodRes (v.1 - 1 + 1) ((List.range (Zs ξ).length).map fun j a => var (j, a)) v.2)
        fun w => List.take 2 (List.drop (2 * w.2) (List.map (fun x =>
          (List.map (fun i => hypLe.gen ([(Zs ξ).getD w.1 BitSeq.zero i] ⟹ []))
            (List.range' (W ξ) (W' ξ - W ξ))).flatten ++ x)
          (resHighLaw.gen τ U (v.1 - 1 + 1) ((Zs ξ).getD w.1 BitSeq.zero) (W ξ) (W' ξ)))))
    ?_ (by fun_prop)).congr fun ξ => ?_
  · refine iffSeqsSubstCongrFlat.gen_polyTime ?_ ?_ (reconSeq_polyTime (by fun_prop)
      (by fun_prop) (by fun_prop)) ?_
    · exact prodRes_polyTime (by fun_prop) (resIs_rows_polyTime2
        (q := fun t : (α × ℕ) × (ℕ × ℕ) => t.2.1 - 1 + 1) (W := fun t => W' t.1.1)
        (Zs := fun t => Zs t.1.1) (by fun_prop) (by fun_prop)
        (OpsProdCert.rows_comp hZs (g := fun t : (α × ℕ) × (ℕ × ℕ) => t.1.1) (by fun_prop))
        (fun _ => by omega)) (by fun_prop)
    · exact prodRes_polyTime (by fun_prop) (resIs_rows_polyTime2
        (q := fun t : (α × ℕ) × (ℕ × ℕ) => t.2.1 - 1 + 1) (W := fun t => W t.1.1)
        (Zs := fun t => Zs t.1.1) (by fun_prop) (by fun_prop)
        (OpsProdCert.rows_comp hZs (g := fun t : (α × ℕ) × (ℕ × ℕ) => t.1.1) (by fun_prop))
        (fun _ => by omega)) (by fun_prop)
    · have hX := bits_getD_polyTime (L := fun u : ((α × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => Zs u.1.1.1)
        (j := fun u => u.2.1)
        (OpsProdCert.rows_comp hZs (g := fun u : ((α × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => u.1.1.1)
          (by fun_prop)) (by fun_prop)
      have hlen : PolyTime fun u : ((α × ℕ) × (ℕ × ℕ)) => (Zs u.1.1).length :=
        (OpsProdCert.rows_length_polyTime hZs).comp (g := fun u : ((α × ℕ) × (ℕ × ℕ)) => u.1.1)
          (by fun_prop)
      refine iffSeqsSubstCongrFlat.gen_polyTime ?_ ?_ ?_ ?_
      · exact OpsModCert.resIs_polyTime (fun _ => by omega) (by fun_prop) hX (by fun_prop)
          (by fun_prop)
      · exact OpsModCert.resIs_polyTime (fun _ => by omega) (by fun_prop) hX (by fun_prop)
          (by fun_prop)
      · refine prodRes_polyTime (by fun_prop) ?_ (by fun_prop)
        refine (PolyTime.map (f := fun (s : ((α × ℕ) × (ℕ × ℕ)) × ℕ) (j : ℕ) =>
          (var (j, s.2) : Formula (ℕ × ℕ))) (by fun_prop)
          (PolyTime.range (hlen.comp (g := fun s : ((α × ℕ) × (ℕ × ℕ)) × ℕ => s.1)
            (by fun_prop)))).congr fun s => ?_
        simp [Function.comp_def]
      · have hRH := resHighLaw.gen_polyTime τ (U := U)
          (q := fun u : ((α × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => u.1.2.1 - 1 + 1)
          (X := fun u => (Zs u.1.1.1).getD u.2.1 BitSeq.zero) (W := fun u => W u.1.1.1)
          (W' := fun u => W' u.1.1.1) (by fun_prop) hX (by fun_prop) (by fun_prop)
          (fun _ => by omega)
        have hA : PolyTime fun u : ((α × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
            (List.map (fun i => hypLe.gen ([(Zs u.1.1.1).getD u.2.1 BitSeq.zero i] ⟹ []))
              (List.range' (W u.1.1.1) (W' u.1.1.1 - W u.1.1.1))) :=
          PolyTime.map (by fun_prop) (by fun_prop)
        have hA' := hA.comp (g := fun t : (((α × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × Derivation U => t.1)
          (by fun_prop)
        fun_prop
  · simp only [prodMagWidthLaw.gen, prodMagWidthLaw.pack]
    refine List.flatMap_congr fun i _ => ?_
    symm
    conv_lhs => rw [reconSeq_var_rename (qs ξ) i, iffSeqsSubstCongrFlat_gen_rename]
    congr 1
    funext v
    conv_lhs => rw [prodRes_var_rename, iffSeqsSubstCongrFlat_gen_rename]

/-- Certificate of `parityCons_decSeq_bxor.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:paritycons-decseq-bxor-gen-poly-time"
  (statement := /-- The generator of `parityCons\_decSeq\_bxor` is polynomial-time, in every model
    of polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.parityCons_decSeq_bxor.gen_polyTime [PolyTimeModPrims]
    [PolyTimeCRTData] {a b : α → Formula U} {p : α → Prop} [∀ ξ : α, Decidable (p ξ)] {q : α → Prop}
    [∀ ξ : α, Decidable (q ξ)] {π₁ π₂ : α → Derivation U} (ha : PolyTime a) (hb : PolyTime b)
    (hp : PolyTime fun ξ => decide (p ξ)) (hq : PolyTime fun ξ => decide (q ξ)) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) :
    PolyTime
      (fun ξ => _root_.TC0SubExp.PTK.parityCons_decSeq_bxor.gen U (a ξ) (b ξ) (p ξ) (q ξ) (π₁ ξ)
        (π₂ ξ)) := by
  have hg : PolyTime fun t : α × ℕ => t.1 := by fun_prop
  have hD : PolyTime fun ξ => decSeqSubst.gen
      (fun n : ℕ => (if n = 0 then decide (p ξ) else decide (q ξ)) = true)
      (fun n => if n = 0 then a ξ else b ξ) (bxor (var (0 : ℕ)) (var 1))
      (fun n => if n = 0 then π₁ ξ else π₂ ξ) := by
    refine decSeqSubst.gen_polyTime ?_ ?_ (by fun_prop) ?_
    · refine (PolyTime.cond (c := fun t : α × ℕ => decide (t.2 = 0)) (by fun_prop)
        (hp.comp hg) (hq.comp hg)).congr fun t => ?_
      by_cases h : t.2 = 0 <;> simp [h]
    · exact PolyTime.ite (by fun_prop) (ha.comp hg) (hb.comp hg)
    · exact PolyTime.ite (by fun_prop) (hπ₁.comp hg) (hπ₂.comp hg)
  refine hD.congr fun ξ => ?_
  simp only [parityCons_decSeq_bxor.gen, parityCons_decSeq_bxor.pack, decSeqSubst_bxor]

omit [DecidableEq U] in
/-- A decided sequent `decSeq z F`. -/
@[fun_prop] private theorem decSeq_polyTime' {z : α → Prop} [∀ ξ, Decidable (z ξ)]
    {F : α → Formula U} (hz : PolyTime fun ξ => decide (z ξ)) (hF : PolyTime F) :
    PolyTime fun ξ => decSeq (z ξ) (F ξ) := by
  unfold decSeq
  exact PolyTime.ite hz (by fun_prop) (by fun_prop)

/-- Certificate of `parityCons_case.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:paritycons-case-gen-poly-time"
  (statement := /-- The generator of `parityCons\_case` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem parityCons_case.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {A : α → Formula U} {As : α → List (Formula U)} {v : α → ℕ} {p : α → Prop}
    [∀ ξ : α, Decidable (p ξ)] (hA : PolyTime A) (hAs : PolyTime As) (hv : PolyTime v)
    (hp : PolyTime fun ξ => decide (p ξ)) :
    PolyTime (fun ξ => parityCons_case.gen τ U (A ξ) (As ξ) (v ξ) (p ξ)) := by
  have hw : PolyTime fun ξ => v ξ + if p ξ then 1 else 0 := by
    have : PolyTime fun ξ => if p ξ then 1 else 0 := PolyTime.ite hp (by fun_prop) (by fun_prop)
    fun_prop
  have hS : PolyTime fun ξ => hypLe.gen (decSeq (p ξ) (A ξ)) := by fun_prop
  have hE₁ : PolyTime fun ξ => countOfExact.gen₁ (v ξ) (As ξ)
      (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)])) := by fun_prop
  have hE₂ : PolyTime fun ξ => countOfExact.gen₂ (v ξ) (As ξ)
      (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)])) := by fun_prop
  have hG₁ : PolyTime fun ξ => countThrReplicateDecSeq.gen₁ (A ξ) (p ξ) 1 (As ξ) (v ξ)
      (hypLe.gen (decSeq (p ξ) (A ξ))) (countOfExact.gen₁ (v ξ) (As ξ)
        (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)])))
      (countOfExact.gen₂ (v ξ) (As ξ) (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)]))) :=
    countThrReplicateDecSeq.gen₁_polyTime hA hp (by fun_prop) hAs hv hS hE₁ hE₂
  have hG₂ : PolyTime fun ξ => countThrReplicateDecSeq.gen₂ (A ξ) (p ξ) 1 (As ξ) (v ξ)
      (hypLe.gen (decSeq (p ξ) (A ξ))) (countOfExact.gen₁ (v ξ) (As ξ)
        (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)])))
      (countOfExact.gen₂ (v ξ) (As ξ) (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)]))) :=
    countThrReplicateDecSeq.gen₂_polyTime hA hp (by fun_prop) hAs hv hS hE₁ hE₂
  have hg : PolyTime fun t : α × Derivation U => t.1 := by fun_prop
  have hM₁ : PolyTime fun ξ => List.map
      (fun x => [countThrReplicateDecSeq.gen₁ (A ξ) (p ξ) 1 (As ξ) (v ξ)
          (hypLe.gen (decSeq (p ξ) (A ξ))) (countOfExact.gen₁ (v ξ) (As ξ)
            (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)])))
          (countOfExact.gen₂ (v ξ) (As ξ) (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)]))),
        countThrReplicateDecSeq.gen₂ (A ξ) (p ξ) 1 (As ξ) (v ξ)
          (hypLe.gen (decSeq (p ξ) (A ξ))) (countOfExact.gen₁ (v ξ) (As ξ)
            (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)])))
          (countOfExact.gen₂ (v ξ) (As ξ) (hypLe.gen ([] ⟹ [exact (v ξ) (As ξ)])))].flatten ++ x)
      (tallyValLaw.gen τ U (A ξ :: As ξ) (v ξ + if p ξ then 1 else 0) 1) :=
    PolyTime.map (PolyTime.append (PolyTime.flatten (PolyTime.cons (hG₁.comp hg)
      (PolyTime.cons (hG₂.comp hg) (PolyTime.const _)))) (by fun_prop)) (by fun_prop)
  have hB : PolyTime fun ξ => decide ((v ξ + if p ξ then 1 else 0).testBit 0 = true) := by
    fun_prop
  have hB' : PolyTime fun ξ => decide ((v ξ).testBit 0 = true) := by fun_prop
  simp only [parityCons_case.gen, parityCons_case.pack]
  refine iffSeqsOfDecSeq.gen_polyTime hB (by fun_prop) (by fun_prop) (by fun_prop) ?_
  exact parityCons_decSeq_bxor.gen_polyTime hA (by fun_prop) hp hB' hS (by fun_prop)

/-- Certificate of `parityConsLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:parityconslaw-gen-poly-time"
  (statement := /-- The generator of `parityConsLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem parityConsLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {A : α → Formula U} {As : α → List (Formula U)} (_hA : PolyTime A) (_hAs : PolyTime As) :
    PolyTime (fun ξ => parityConsLaw.gen τ U (A ξ) (As ξ)) := by
  bitseq_cert2 [parityConsLaw.gen, parityConsLaw.pack]

/-- Certificate of `mulNzLeftLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulnzleftlaw-gen-poly-time"
  (statement := /-- The generator of `mulNzLeftLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulNzLeftLaw.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) :
    PolyTime (fun ξ => mulNzLeftLaw.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ)) := by
  bitseq_cert2 [mulNzLeftLaw.gen, mulNzLeftLaw.pack]

end

end ArithImpl

end TC0SubExp
