import TC0SubExp.Uniform.Arith.ProdPackage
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
import TC0SubExp.Uniform.Arith.ProdLawsMulCert

/-!
# Certificates of the generators of `Arith/ProdPackage.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/ProdPackage.lean`, in its order, with the
certificate that it is polynomial-time in the model of the context, as a function of its data
(one hypothesis per argument, families
uncurried, no hypothesis about another generator, `@[fun_prop]`, the carry generator at `carryRecGen
τ`). Skeleton written by `script/genpack2.py` (`twin-cert`); a generator without a statement
stands as a `-- NONE:` comment (laws over `Fin b`).

The certificates of generators whose operands read a list of factors under a bound index (the
products over a basis, the callees on the list, the products `prodI`, the padded interfaces) name
each such operand first by an opaque function with its certificate (`obtain ⟨P, hP⟩ : ∃ P, ∀ ξ,
… = P ξ`), rewrite the generator with these equations and then call `bitseq_cert2`: `fun_prop`
reindexes a hypothesis on a free variable, but not one on a list (rows) or on a derived interface.
Certificates that call `prodMagWidthLaw.gen`, `prodMagBasisLaw.gen`, `prodMagHighLaw.gen`,
`prodMagSuccLaw.gen` (`ProdLawsMulAuxCert`, `ProdLawsMulCert`) and `mulPkg_or_mags.gen`
(`MulLawsCert`) use their statements there.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

/-- A `flatMap` whose function ignores its argument depends on the list only through its
length. -/
private theorem flatMap_const_eq_range {β γ : Type} (l : List β) (c : List γ) :
    l.flatMap (fun _ => c) = (List.range l.length).flatMap fun _ => c := by
  simp only [List.flatMap_def, List.map_const', List.length_range]

/-- The values of a function on `Fin (n + 1)` but the last one, from the list of all. -/
private theorem ofFn_take_castSucc {β : Type} {n : ℕ} (f : Fin (n + 1) → β) :
    (List.ofFn f).take n = List.ofFn fun t : Fin n => f t.castSucc := by
  rw [List.ofFn_succ', List.concat_eq_append, List.take_append_of_le_length (by simp)]
  simp

/-- The last value of a function on `Fin (n + 1)`, from the list of all. -/
private theorem ofFn_getD_last {β : Type} {n : ℕ} (f : Fin (n + 1) → β) (d : β) :
    (List.ofFn f).getD n d = f (Fin.last n) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [Fin.last]

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

omit [DecidableEq U] in
/-- Certificate of `prodPkg_fac_cons.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodpkg-fac-cons-gen-poly-time"
  (statement := /-- The generator of `prodPkg\_fac\_cons` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodPkg_fac_cons.gen_polyTime {Z : α → BitSeq U} {B N : α → ℕ}
    {π₁ : α → List (Derivation U)} (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2) (_hB : PolyTime B)
    (_hN : PolyTime N) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => prodPkg_fac_cons.gen (V := U) (Z ξ) (B ξ) (N ξ) (π₁ ξ)) := by
  bitseq_cert2 [prodPkg_fac_cons.gen]

/-- Certificate of `prodPkg_magList_fac.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodpkg-maglist-fac-gen-poly-time"
  (statement := /-- The generator of `prodPkg\_magList\_fac` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodPkg_magList_fac.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {m B : α → ℕ}
    {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)} {N : α → ℕ} (hm : PolyTime m) (hB : PolyTime B)
    (_hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (_hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) (hN : PolyTime N) :
    PolyTime (fun ξ => prodPkg_magList_fac.gen U (m ξ) (B ξ) (xs ξ) (N ξ)) := by
  simp only [prodPkg_magList_fac.gen, prodPkg_magList_fac.pack]
  simp only [flatMap_const_eq_range (magList _), (length_magList _).1]
  fun_prop

/-- Certificate of `prodI_can.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodi-can-gen-poly-time"
  (statement := /-- The generator of `prodI\_can` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodI_can.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {m B : α → ℕ}
    {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)} (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) :
    PolyTime (fun ξ => prodI_can.gen U (m ξ) (B ξ) (xs ξ)) := by
  /- The magnitude bits of the product are named (`fun_prop` cannot reindex the hypotheses on
  the factors under the `flatMap`), and the `flatMap` over `List.finRange` is read as one over
  them. -/
  obtain ⟨M, hM⟩ : ∃ M : α → List (Formula U), ∀ ξ, (prodI (xs ξ)).mags = M ξ :=
    ⟨_, fun _ => rfl⟩
  have hM' : PolyTime M := (prodI_mags_polyTime hm hB hxs_mags).congr hM
  have h : PolyTime fun ξ =>
      cutAppendLe.gen (Formula.or (M ξ)) [(prodI (xs ξ)).sign] [] [] (M ξ)
        (andElimLe.gen (Formula.or (M ξ)) [tallyBit (signList (xs ξ)) 0, Formula.or (M ξ)])
        ((M ξ).flatMap (fun A => weakenLe.gen [A] [A] [A] (M ξ) (ax.gen A)) ++
          [[Formula.or (M ξ)] ⟹ M ξ]) := by
    fun_prop
  refine h.congr fun ξ => ?_
  simp only [prodI_can.gen, prodI_can.pack, ← hM, Interface.mags, List.ofFn_eq_map,
    List.flatMap_map]

-- NONE: prodCanLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `prodPkg_pad_core.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` and of the partial
sums modulo `Q` of the CRT summands of the shifts `x ↦ 2 ^ k % (x - 1 + 1)`, for both bases, come
from the data `PolyTimeCRTData` (fields `mulPredProdBit`, `reconSumBit`), through the callees. -/
@[fun_prop, blueprint "uni:prodpkg-pad-core-gen-poly-time"
  (statement := /-- The generator of `prodPkg\_pad\_core` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodPkg_pad_core.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Zs : α → List (BitSeq U)} {B B' : α → ℕ} {qs qs' : α → List ℕ}
    {π₁ : α → ℕ → List (Derivation U)} (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2)
    (hB : PolyTime B) (hB' : PolyTime B') (hqs : PolyTime qs) (hqs' : PolyTime qs')
    (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q)
    (hq1_qsp : ∀ ξ, ∀ q ∈ qs' ξ, 1 ≤ q) :
    PolyTime
      (fun ξ => prodPkg_pad_core.gen τ (carryRecGen τ) U (Zs ξ) (B ξ) (B' ξ) (qs ξ) (qs' ξ) (π₁ ξ))
      := by
  /- The operands that read the list `Zs` (its length, the three products, the three callees)
  are named by opaque functions with their certificates; `fun_prop` then needs no rows
  hypothesis under a bound index. -/
  have hZs' := OpsProdCert.rows_comp (g := fun p : α × ℕ => p.1) hZs (by fun_prop)
  obtain ⟨n, hn⟩ : ∃ n : α → ℕ, ∀ ξ, (Zs ξ).length = n ξ := ⟨_, fun _ => rfl⟩
  have hn' : PolyTime n := (OpsProdCert.rows_length_polyTime hZs).congr hn
  obtain ⟨P₁, hP₁⟩ : ∃ P : α → BitSeq U, ∀ ξ, prodMagW (qs' ξ) (B' ξ) (Zs ξ) = P ξ :=
    ⟨_, fun _ => rfl⟩
  have hP₁' : PolyTime fun p : α × ℕ => P₁ p.1 p.2 :=
    (prodMagW_polyTime (qs := fun p : α × ℕ => qs' p.1) (W := fun p => B' p.1)
      (Zs := fun p => Zs p.1) (i := fun p => p.2) (by fun_prop) (by fun_prop) hZs'
      (by fun_prop)).congr fun p => by rw [hP₁]
  obtain ⟨P₂, hP₂⟩ : ∃ P : α → BitSeq U, ∀ ξ, prodMagW (qs ξ) (B ξ) (Zs ξ) = P ξ :=
    ⟨_, fun _ => rfl⟩
  have hP₂' : PolyTime fun p : α × ℕ => P₂ p.1 p.2 :=
    (prodMagW_polyTime (qs := fun p : α × ℕ => qs p.1) (W := fun p => B p.1)
      (Zs := fun p => Zs p.1) (i := fun p => p.2) (by fun_prop) (by fun_prop) hZs'
      (by fun_prop)).congr fun p => by rw [hP₂]
  obtain ⟨P₃, hP₃⟩ : ∃ P : α → BitSeq U, ∀ ξ, prodMagW (qs' ξ) (B ξ) (Zs ξ) = P ξ :=
    ⟨_, fun _ => rfl⟩
  have hP₃' : PolyTime fun p : α × ℕ => P₃ p.1 p.2 :=
    (prodMagW_polyTime (qs := fun p : α × ℕ => qs' p.1) (W := fun p => B p.1)
      (Zs := fun p => Zs p.1) (i := fun p => p.2) (by fun_prop) (by fun_prop) hZs'
      (by fun_prop)).congr fun p => by rw [hP₃]
  obtain ⟨G₁, hG₁⟩ : ∃ G : α → List (Derivation U),
      ∀ ξ, prodMagWidthLaw.gen τ U (qs' ξ) (B ξ) (B' ξ) (Zs ξ) = G ξ := ⟨_, fun _ => rfl⟩
  have hG₁' : PolyTime G₁ :=
    (prodMagWidthLaw.gen_polyTime τ hqs' hB hB' hZs hq1_qsp).congr hG₁
  obtain ⟨G₂, hG₂⟩ : ∃ G : α → List (Derivation U),
      ∀ ξ, prodMagBasisLaw.gen τ (carryRecGen τ) U (qs' ξ) (qs ξ) (B ξ) (B ξ) (Zs ξ)
        (max (B ξ) (max (reconBits (qs' ξ)) (reconBits (qs ξ)))) = G ξ := ⟨_, fun _ => rfl⟩
  have hG₂' : PolyTime G₂ :=
    (prodMagBasisLaw.gen_polyTime τ hqs' hqs hB hB hZs (by fun_prop) hq1_qsp hq1_qs).congr hG₂
  obtain ⟨G₃, hG₃⟩ : ∃ G : α → List (Derivation U),
      ∀ ξ, prodMagHighLaw.gen τ (carryRecGen τ) U (qs' ξ) (B ξ) (B ξ) (Zs ξ)
        (max (B ξ) (max (reconBits (qs' ξ)) (reconBits (qs ξ)))) = G ξ := ⟨_, fun _ => rfl⟩
  have hG₃' : PolyTime G₃ :=
    (prodMagHighLaw.gen_polyTime τ hqs' hB hB hZs (by fun_prop) hq1_qsp).congr hG₃
  simp only [prodPkg_pad_core.gen, prodPkg_pad_core.pack, hn, hP₁, hP₂, hP₃, hG₁, hG₂, hG₃]
  clear hP₁ hP₂ hP₃ hG₁ hG₂ hG₃ hn hZs' hZs
  bitseq_cert2

/-- Certificate of `prodPkg_pad_list.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). The digits of the bases `CRT.crtPrimes c` come from
`PolyTimeCRTData`, as in the core. -/
@[fun_prop, blueprint "uni:prodpkg-pad-list-gen-poly-time"
  (statement := /-- The generator of `prodPkg\_pad\_list` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodPkg_pad_list.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Zs : α → List (BitSeq U)} {m B B' : α → ℕ} {π₁ : α → ℕ → List (Derivation U)}
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hm : PolyTime m)
    (hB : PolyTime B) (hB' : PolyTime B') (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime (fun ξ => prodPkg_pad_list.gen τ (carryRecGen τ) U (Zs ξ) (m ξ) (B ξ) (B' ξ) (π₁ ξ)) :=
      by
  have h1 : ∀ (b : α → ℕ) ξ, ∀ q ∈ CRT.crtPrimes (m ξ * b ξ + 1), 1 ≤ q :=
    fun _ _ q hq => ((CRT.isBasis_crtPrimes _).prime q hq).one_lt.le
  simp only [prodPkg_pad_list.gen, prodPkg_pad_list.pack]
  exact prodPkg_pad_core.gen_polyTime τ hZs hB hB' (by fun_prop) (by fun_prop) hπ₁ (h1 B) (h1 B')

/-- Certificate of `prodPad_mag.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). The digits of the bases `CRT.crtPrimes c` come from `PolyTimeCRTData`. -/
@[fun_prop, blueprint "uni:prodpad-mag-gen-poly-time"
  (statement := /-- The generator of `prodPad\_mag` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodPad_mag.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {m B B' : α → ℕ}
    {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)} {h : ∀ ξ : α, (B ξ) ≤ (B' ξ)} (hm : PolyTime m)
    (hB : PolyTime B) (hB' : PolyTime B')
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) :
    PolyTime (fun ξ => prodPad_mag.gen τ (carryRecGen τ) U (m ξ) (B ξ) (B' ξ) (xs ξ) (h ξ)) := by
  have hs : PolyTime fun p : α × ℕ => List.ofFn fun i => (xs p.1 i).sign :=
    PolyTime.comp (f := fun ξ => List.ofFn fun i => (xs ξ i).sign) hxs_sign
      (PolyTime.fst PolyTime.id')
  have hg : PolyTime fun p : α × ℕ => List.ofFn fun i => (xs p.1 i).mags :=
    PolyTime.comp (f := fun ξ => List.ofFn fun i => (xs ξ i).mags) hxs_mags
      (PolyTime.fst PolyTime.id')
  have hZs : PolyTime fun p : α × ℕ => (magList (xs p.1)).map fun X => X p.2 :=
    magList_polyTime (m := fun p : α × ℕ => m p.1) (B := fun p => B p.1) (xs := fun p => xs p.1)
      hg (by fun_prop)
  have hπ : PolyTime fun p : α × ℕ => prodPkg_magList_fac.gen U (m p.1) (B p.1) (xs p.1) p.2 :=
    prodPkg_magList_fac.gen_polyTime (m := fun p : α × ℕ => m p.1) (B := fun p => B p.1)
      (xs := fun p => xs p.1) (N := fun p => p.2) (by fun_prop) (by fun_prop) hs hg (by fun_prop)
  simp only [prodPad_mag.gen, prodPad_mag.pack]
  exact prodPkg_pad_list.gen_polyTime τ hZs hm hB hB' hπ

/-- Certificate of `prodI_pad.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). The digits of the bases `CRT.crtPrimes c` come from `PolyTimeCRTData`. -/
@[fun_prop, blueprint "uni:prodi-pad-gen-poly-time"
  (statement := /-- The generator of `prodI\_pad` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodI_pad.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {m B B' : α → ℕ}
    {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)} {h : ∀ ξ : α, (B ξ) ≤ (B' ξ)} (hm : PolyTime m)
    (hB : PolyTime B) (hB' : PolyTime B')
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) :
    PolyTime (fun ξ => prodI_pad.gen τ (carryRecGen τ) U (m ξ) (B ξ) (B' ξ) (xs ξ) (h ξ)) := by
  /- The two products are named as interface operands with their certificates (the factors
  padded to `B'` from the hypotheses on the factors); the step of the abstract law is
  certified by `stepOfAbstract.gen_polyTime`, one atom at a time. -/
  have hps : PolyTime fun ξ => List.ofFn fun i => ((xs ξ i).pad (h ξ)).sign := hxs_sign
  have hpm : PolyTime fun ξ => List.ofFn fun i => ((xs ξ i).pad (h ξ)).mags := by
    have hf : PolyTime fun p : α × List (Formula U) =>
        (List.range (B' p.1)).map fun k => p.2.getD k bot := by fun_prop
    refine (PolyTime.map (f := fun ξ (l : List (Formula U)) =>
      (List.range (B' ξ)).map fun k => l.getD k bot) hf hxs_mags).congr fun ξ => ?_
    simp only [List.map_ofFn, Function.comp_def, Interface.pad_mags_eq]
    congr 1; funext t; congr 1; funext k; exact (magSeq_eq_getD _ _).symm
  obtain ⟨I₁, hI₁⟩ : ∃ I : (ξ : α) → Interface U (m ξ * B' ξ + 1),
      ∀ ξ, (prodI fun t => (xs ξ t).pad (h ξ)) = I ξ := ⟨_, fun _ => rfl⟩
  have hI₁s : PolyTime fun ξ => (I₁ ξ).sign :=
    (prodI_sign_polyTime (xs := fun ξ t => (xs ξ t).pad (h ξ)) hm hB' hps hpm).congr
      fun ξ => by rw [hI₁]
  have hI₁m : PolyTime fun ξ => (I₁ ξ).mags :=
    (prodI_mags_polyTime (xs := fun ξ t => (xs ξ t).pad (h ξ)) hm hB' hpm).congr
      fun ξ => by rw [hI₁]
  obtain ⟨I₀, hI₀⟩ : ∃ I : (ξ : α) → Interface U (m ξ * B ξ + 1),
      ∀ ξ, prodI (xs ξ) = I ξ := ⟨_, fun _ => rfl⟩
  have hI₀s : PolyTime fun ξ => (I₀ ξ).sign :=
    (prodI_sign_polyTime hm hB hxs_sign hxs_mags).congr fun ξ => by rw [hI₀]
  have hI₀m : PolyTime fun ξ => (I₀ ξ).mags :=
    (prodI_mags_polyTime hm hB hxs_mags).congr fun ξ => by rw [hI₀]
  obtain ⟨G, hGe⟩ : ∃ G : α → List (Derivation U), ∀ ξ,
      prodPad_mag.gen τ (carryRecGen τ) U (m ξ) (B ξ) (B' ξ) (xs ξ) (h ξ) = G ξ :=
    ⟨_, fun _ => rfl⟩
  have hG : PolyTime G :=
    (prodPad_mag.gen_polyTime τ hm hB hB' hxs_sign hxs_mags).congr hGe
  simp only [prodI_pad.gen, prodI_pad.pack, hI₀, hI₁, hGe]
  refine PolyTime.append (stepOfAbstract.gen_polyTime τ _ (fun v => ?_) (by fun_prop)) hG
  fin_cases v <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

-- NONE: prodPaddingLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `prodPkg_succ_core.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` and of the partial
sums modulo `Q` of the CRT summands of the shifts `x ↦ 2 ^ k % (x - 1 + 1)`, for both bases, come
from the data `PolyTimeCRTData` (fields `mulPredProdBit`, `reconSumBit`), through the callees. -/
@[fun_prop, blueprint "uni:prodpkg-succ-core-gen-poly-time"
  (statement := /-- The generator of `prodPkg\_succ\_core` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodPkg_succ_core.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Z : α → BitSeq U} {Zs : α → List (BitSeq U)} {B : α → ℕ} {qs qs₁ : α → List ℕ}
    {π₁ : α → ℕ → List (Derivation U)} (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hB : PolyTime B)
    (hqs : PolyTime qs) (hqs₁ : PolyTime qs₁) (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2)
    (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (hq1_qs₁ : ∀ ξ, ∀ q ∈ qs₁ ξ, 1 ≤ q) :
    PolyTime
      (fun ξ => prodPkg_succ_core.gen τ (carryRecGen τ) U (Z ξ) (Zs ξ) (B ξ) (qs ξ) (qs₁ ξ) (π₁ ξ))
      := by
  /- As `prodPkg_pad_core.gen_polyTime`: the operands that read `Zs` are named first. -/
  have hZs' := OpsProdCert.rows_comp (g := fun p : α × ℕ => p.1) hZs (by fun_prop)
  have hZ' := OpsProdCert.bits_comp (g := fun p : α × ℕ => p.1) hZ (by fun_prop)
  obtain ⟨n, hn⟩ : ∃ n : α → ℕ, ∀ ξ, (Zs ξ).length = n ξ := ⟨_, fun _ => rfl⟩
  have hn' : PolyTime n := (OpsProdCert.rows_length_polyTime hZs).congr hn
  obtain ⟨P₁, hP₁⟩ : ∃ P : α → BitSeq U, ∀ ξ, prodMagW (qs₁ ξ) (B ξ) (Zs ξ) = P ξ :=
    ⟨_, fun _ => rfl⟩
  have hP₁' : PolyTime fun p : α × ℕ => P₁ p.1 p.2 :=
    (prodMagW_polyTime (qs := fun p : α × ℕ => qs₁ p.1) (W := fun p => B p.1)
      (Zs := fun p => Zs p.1) (i := fun p => p.2) (by fun_prop) (by fun_prop) hZs'
      (by fun_prop)).congr fun p => by rw [hP₁]
  obtain ⟨P₂, hP₂⟩ : ∃ P : α → BitSeq U, ∀ ξ, prodMagW (qs ξ) (B ξ) (Zs ξ) = P ξ :=
    ⟨_, fun _ => rfl⟩
  have hP₂' : PolyTime fun p : α × ℕ => P₂ p.1 p.2 :=
    (prodMagW_polyTime (qs := fun p : α × ℕ => qs p.1) (W := fun p => B p.1)
      (Zs := fun p => Zs p.1) (i := fun p => p.2) (by fun_prop) (by fun_prop) hZs'
      (by fun_prop)).congr fun p => by rw [hP₂]
  obtain ⟨P₃, hP₃⟩ : ∃ P : α → BitSeq U, ∀ ξ, prodMagW (qs₁ ξ) (B ξ) (Z ξ :: Zs ξ) = P ξ :=
    ⟨_, fun _ => rfl⟩
  have hP₃' : PolyTime fun p : α × ℕ => P₃ p.1 p.2 :=
    (prodMagW_polyTime (qs := fun p : α × ℕ => qs₁ p.1) (W := fun p => B p.1)
      (Zs := fun p => Z p.1 :: Zs p.1) (i := fun p => p.2) (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_cons (X := fun p : α × ℕ => Z p.1) (L := fun p => Zs p.1)
        hZ' hZs') (by fun_prop)).congr fun p => by rw [hP₃]
  obtain ⟨G₁, hG₁⟩ : ∃ G : α → List (Derivation U),
      ∀ ξ, prodMagSuccLaw.gen τ (carryRecGen τ) U (qs₁ ξ) (B ξ) (sumBlock (n ξ * B ξ + 1))
        (n ξ * B ξ + 1) (B ξ) (Z ξ) (Zs ξ)
        (max (B ξ) (max (reconBits (qs₁ ξ)) (reconBits (qs ξ)))) = G ξ := ⟨_, fun _ => rfl⟩
  have hG₁' : PolyTime G₁ :=
    (prodMagSuccLaw.gen_polyTime τ hqs₁ hB (by fun_prop) (by fun_prop) hB hZ hZs (by fun_prop)
      (by fun_prop) hq1_qs₁).congr hG₁
  obtain ⟨G₂, hG₂⟩ : ∃ G : α → List (Derivation U),
      ∀ ξ, prodMagBasisLaw.gen τ (carryRecGen τ) U (qs₁ ξ) (qs ξ) (B ξ) (B ξ) (Zs ξ)
        (max (B ξ) (max (reconBits (qs₁ ξ)) (reconBits (qs ξ)))) = G ξ := ⟨_, fun _ => rfl⟩
  have hG₂' : PolyTime G₂ :=
    (prodMagBasisLaw.gen_polyTime τ hqs₁ hqs hB hB hZs (by fun_prop) hq1_qs₁ hq1_qs).congr hG₂
  simp only [prodPkg_succ_core.gen, prodPkg_succ_core.pack, hn, hP₁, hP₂, hP₃, hG₁, hG₂]
  clear hP₁ hP₂ hP₃ hG₁ hG₂ hn hZs' hZs
  bitseq_cert2

/-- Certificate of `prodPkg_succ_list.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). The digits of the bases `CRT.crtPrimes c` come from
`PolyTimeCRTData`, as in the core. -/
@[fun_prop, blueprint "uni:prodpkg-succ-list-gen-poly-time"
  (statement := /-- The generator of `prodPkg\_succ\_list` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodPkg_succ_list.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {Z : α → BitSeq U} {Zs : α → List (BitSeq U)} {m B : α → ℕ} {π₁ : α → ℕ → List (Derivation U)}
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hm : PolyTime m)
    (hB : PolyTime B) (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime (fun ξ => prodPkg_succ_list.gen τ (carryRecGen τ) U (Z ξ) (Zs ξ) (m ξ) (B ξ) (π₁ ξ)) :=
      by
  have h1 : ∀ (c : α → ℕ) ξ, ∀ q ∈ CRT.crtPrimes (c ξ * B ξ + 1), 1 ≤ q :=
    fun _ _ q hq => ((CRT.isBasis_crtPrimes _).prime q hq).one_lt.le
  simp only [prodPkg_succ_list.gen, prodPkg_succ_list.pack]
  exact prodPkg_succ_core.gen_polyTime τ (qs := fun ξ => CRT.crtPrimes (m ξ * B ξ + 1))
    (qs₁ := fun ξ => CRT.crtPrimes ((m ξ + 1) * B ξ + 1)) hZ hZs hB (by fun_prop) (by fun_prop)
    hπ₁ (h1 m) (h1 fun ξ => m ξ + 1)

/-- Certificate of `prodSucc_mag.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). The digits of the bases `CRT.crtPrimes c` come from `PolyTimeCRTData`. -/
@[fun_prop, blueprint "uni:prodsucc-mag-gen-poly-time"
  (statement := /-- The generator of `prodSucc\_mag` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodSucc_mag.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {m B : α → ℕ}
    {xs : (ξ : α) → Fin ((m ξ) + 1) → Interface U (B ξ)} (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) :
    PolyTime (fun ξ => prodSucc_mag.gen τ (carryRecGen τ) U (m ξ) (B ξ) (xs ξ)) := by
  /- The operands that read the factors are named with their certificates: the callee
  `prodPkg_succ_list`, the product over the basis, the products `prodI` of all factors and of
  all but the last, the last factor, and the two padded interfaces. -/
  have hcs : PolyTime fun ξ => List.ofFn fun t : Fin (m ξ) => (xs ξ t.castSucc).sign :=
    (PolyTime.take hm hxs_sign).congr fun ξ => ofFn_take_castSucc _
  have hcm : PolyTime fun ξ => List.ofFn fun t : Fin (m ξ) => (xs ξ t.castSucc).mags :=
    (PolyTime.take hm hxs_mags).congr fun ξ => ofFn_take_castSucc _
  have hls : PolyTime fun ξ => (xs ξ (Fin.last (m ξ))).sign :=
    (PolyTime.getD hxs_sign hm (PolyTime.const bot)).congr fun ξ => ofFn_getD_last _ _
  have hlm : PolyTime fun ξ => (xs ξ (Fin.last (m ξ))).mags :=
    (PolyTime.getD hxs_mags hm (PolyTime.const [])).congr fun ξ => ofFn_getD_last _ _
  have hs : PolyTime fun p : α × ℕ => List.ofFn fun i => (xs p.1 i).sign :=
    PolyTime.comp (f := fun ξ => List.ofFn fun i => (xs ξ i).sign) hxs_sign
      (PolyTime.fst PolyTime.id')
  have hg : PolyTime fun p : α × ℕ => List.ofFn fun i => (xs p.1 i).mags :=
    PolyTime.comp (f := fun ξ => List.ofFn fun i => (xs ξ i).mags) hxs_mags
      (PolyTime.fst PolyTime.id')
  obtain ⟨G, hG⟩ : ∃ G : α → List (Derivation U), ∀ ξ,
      prodPkg_succ_list.gen τ (carryRecGen τ) U (magSeq (xs ξ (Fin.last (m ξ))))
        (magList fun t => xs ξ t.castSucc) (m ξ) (B ξ)
        (prodPkg_magList_fac.gen U (m ξ + 1) (B ξ) (xs ξ)) = G ξ := ⟨_, fun _ => rfl⟩
  have hG' : PolyTime G := by
    refine (prodPkg_succ_list.gen_polyTime τ ?_ ?_ hm hB ?_).congr hG
    · exact magSeq_polyTime (x := fun p : α × ℕ => xs p.1 (Fin.last (m p.1)))
        (PolyTime.comp (f := fun ξ => (xs ξ (Fin.last (m ξ))).mags) hlm
          (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
    · exact magList_polyTime (m := fun p : α × ℕ => m p.1) (B := fun p => B p.1)
        (xs := fun p t => xs p.1 t.castSucc)
        (PolyTime.comp (f := fun ξ => List.ofFn fun t : Fin (m ξ) => (xs ξ t.castSucc).mags) hcm
          (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
    · exact prodPkg_magList_fac.gen_polyTime (m := fun p : α × ℕ => m p.1 + 1)
        (B := fun p => B p.1) (xs := fun p => xs p.1) (N := fun p => p.2) (by fun_prop)
        (by fun_prop) hs hg (by fun_prop)
  obtain ⟨P, hP⟩ : ∃ P : α → BitSeq U, ∀ ξ,
      prodMagW (CRT.crtPrimes ((m ξ + 1) * B ξ + 1)) (B ξ) (magList (xs ξ)) = P ξ :=
    ⟨_, fun _ => rfl⟩
  have hP' : PolyTime fun p : α × ℕ => P p.1 p.2 := by
    have hZs : PolyTime fun p : α × ℕ => (magList (xs p.1)).map fun X => X p.2 :=
      magList_polyTime (m := fun p : α × ℕ => m p.1 + 1) (B := fun p => B p.1)
        (xs := fun p => xs p.1) hg (PolyTime.snd PolyTime.id')
    refine (prodMagW_polyTime (qs := fun p : α × ℕ => CRT.crtPrimes ((m p.1 + 1) * B p.1 + 1))
      (W := fun p => B p.1) (Zs := fun p => magList (xs p.1)) (i := fun p => p.2)
      (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp (L := fun ξ => magList (xs ξ))
        (g := fun p : α × ℕ => p.1) hZs
        (by fun_prop)) (by fun_prop)).congr fun p => by rw [hP]
  simp only [prodSucc_mag.gen, prodSucc_mag.pack, hG, hP]
  clear hG hP
  obtain ⟨I₀, hI₀⟩ : ∃ I : (ξ : α) → Interface U ((m ξ + 1) * B ξ + 1),
      ∀ ξ, prodI (xs ξ) = I ξ := ⟨_, fun _ => rfl⟩
  have hI₀m : PolyTime fun ξ => (I₀ ξ).mags :=
    (prodI_mags_polyTime (m := fun ξ => m ξ + 1) (by fun_prop) hB hxs_mags).congr
      fun ξ => by rw [hI₀]
  obtain ⟨I₁, hI₁⟩ : ∃ I : (ξ : α) → Interface U (m ξ * B ξ + 1),
      ∀ ξ, (prodI fun t => xs ξ t.castSucc) = I ξ := ⟨_, fun _ => rfl⟩
  have hI₁s : PolyTime fun ξ => (I₁ ξ).sign :=
    (prodI_sign_polyTime (xs := fun ξ t => xs ξ t.castSucc) hm hB hcs hcm).congr
      fun ξ => by rw [hI₁]
  have hI₁m : PolyTime fun ξ => (I₁ ξ).mags :=
    (prodI_mags_polyTime (xs := fun ξ t => xs ξ t.castSucc) hm hB hcm).congr
      fun ξ => by rw [hI₁]
  obtain ⟨L, hL⟩ : ∃ L : (ξ : α) → Interface U (B ξ), ∀ ξ, xs ξ (Fin.last (m ξ)) = L ξ :=
    ⟨_, fun _ => rfl⟩
  have hLs : PolyTime fun ξ => (L ξ).sign := hls.congr fun ξ => by rw [hL]
  have hLm : PolyTime fun ξ => (L ξ).mags := hlm.congr fun ξ => by rw [hL]
  simp only [hI₀, hI₁, hL]
  clear hI₀ hI₁ hL
  obtain ⟨J₁, hJ₁⟩ : ∃ J : (ξ : α) → Interface U (max (m ξ * B ξ + 1) (B ξ)),
      ∀ ξ (h : m ξ * B ξ + 1 ≤ max (m ξ * B ξ + 1) (B ξ)), (I₁ ξ).pad h = J ξ :=
    ⟨fun ξ => (I₁ ξ).pad (le_max_left _ _), fun _ _ => rfl⟩
  have hJ₁s : PolyTime fun ξ => (J₁ ξ).sign :=
    hI₁s.congr fun ξ => by rw [← hJ₁ ξ (le_max_left _ _)]; rfl
  have hJ₁m : PolyTime fun ξ => (J₁ ξ).mags :=
    (Interface.pad_mags_polyTime (x := I₁) (B' := fun ξ => max (m ξ * B ξ + 1) (B ξ))
      (h := fun ξ => le_max_left _ _) (by fun_prop)
      hI₁m).congr fun ξ => by rw [← hJ₁ ξ (le_max_left _ _)]
  obtain ⟨J₂, hJ₂⟩ : ∃ J : (ξ : α) → Interface U (max (m ξ * B ξ + 1) (B ξ)),
      ∀ ξ (h : B ξ ≤ max (m ξ * B ξ + 1) (B ξ)), (L ξ).pad h = J ξ :=
    ⟨fun ξ => (L ξ).pad (le_max_right _ _), fun _ _ => rfl⟩
  have hJ₂s : PolyTime fun ξ => (J₂ ξ).sign :=
    hLs.congr fun ξ => by rw [← hJ₂ ξ (le_max_right _ _)]; rfl
  have hJ₂m : PolyTime fun ξ => (J₂ ξ).mags :=
    (Interface.pad_mags_polyTime (x := L) (B' := fun ξ => max (m ξ * B ξ + 1) (B ξ))
      (h := fun ξ => le_max_right _ _) (by fun_prop)
      hLm).congr fun ξ => by rw [← hJ₂ ξ (le_max_right _ _)]
  simp only [hJ₁, hJ₂]
  clear hJ₁ hJ₂
  bitseq_cert2

/-- Certificate of `prodI_succ.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). The digits of the bases `CRT.crtPrimes c` come from `PolyTimeCRTData`. -/
@[fun_prop, blueprint "uni:prodi-succ-gen-poly-time"
  (statement := /-- The generator of `prodI\_succ` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodI_succ.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {m B : α → ℕ}
    {xs : (ξ : α) → Fin ((m ξ) + 1) → Interface U (B ξ)} (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) :
    PolyTime (fun ξ => prodI_succ.gen τ (carryRecGen τ) U (m ξ) (B ξ) (xs ξ)) := by
  /- As `prodSucc_mag.gen_polyTime`: the operands that read the factors are named first; the
  step of the abstract law is certified by `stepOfAbstract.gen_polyTime`, one atom at a time. -/
  have hcs : PolyTime fun ξ => List.ofFn fun t : Fin (m ξ) => (xs ξ t.castSucc).sign :=
    (PolyTime.take hm hxs_sign).congr fun ξ => ofFn_take_castSucc _
  have hcm : PolyTime fun ξ => List.ofFn fun t : Fin (m ξ) => (xs ξ t.castSucc).mags :=
    (PolyTime.take hm hxs_mags).congr fun ξ => ofFn_take_castSucc _
  have hls : PolyTime fun ξ => (xs ξ (Fin.last (m ξ))).sign :=
    (PolyTime.getD hxs_sign hm (PolyTime.const bot)).congr fun ξ => ofFn_getD_last _ _
  have hlm : PolyTime fun ξ => (xs ξ (Fin.last (m ξ))).mags :=
    (PolyTime.getD hxs_mags hm (PolyTime.const [])).congr fun ξ => ofFn_getD_last _ _
  have hs : PolyTime fun p : α × ℕ => List.ofFn fun i => (xs p.1 i).sign :=
    PolyTime.comp (f := fun ξ => List.ofFn fun i => (xs ξ i).sign) hxs_sign
      (PolyTime.fst PolyTime.id')
  have hg : PolyTime fun p : α × ℕ => List.ofFn fun i => (xs p.1 i).mags :=
    PolyTime.comp (f := fun ξ => List.ofFn fun i => (xs ξ i).mags) hxs_mags
      (PolyTime.fst PolyTime.id')
  obtain ⟨G, hG⟩ : ∃ G : α → List (Derivation U), ∀ ξ,
      prodSucc_mag.gen τ (carryRecGen τ) U (m ξ) (B ξ) (xs ξ) = G ξ := ⟨_, fun _ => rfl⟩
  have hG' : PolyTime G :=
    (prodSucc_mag.gen_polyTime τ hm hB hxs_sign hxs_mags).congr hG
  obtain ⟨S₀, hS₀⟩ : ∃ S : α → List (Formula U), ∀ ξ, signList (xs ξ) = S ξ :=
    ⟨_, fun _ => rfl⟩
  have hS₀' : PolyTime S₀ := (signList_polyTime hxs_sign).congr hS₀
  obtain ⟨S₁, hS₁⟩ : ∃ S : α → List (Formula U),
      ∀ ξ, signList (fun t => xs ξ t.castSucc) = S ξ :=
    ⟨_, fun _ => rfl⟩
  have hS₁' : PolyTime S₁ := (signList_polyTime (xs := fun ξ t => xs ξ t.castSucc) hcs).congr hS₁
  simp only [prodI_succ.gen, prodI_succ.pack, hG, hS₀, hS₁]
  clear hG hS₀ hS₁
  obtain ⟨I₀, hI₀⟩ : ∃ I : (ξ : α) → Interface U ((m ξ + 1) * B ξ + 1),
      ∀ ξ, prodI (xs ξ) = I ξ := ⟨_, fun _ => rfl⟩
  have hI₀s : PolyTime fun ξ => (I₀ ξ).sign :=
    (prodI_sign_polyTime (m := fun ξ => m ξ + 1) (by fun_prop) hB hxs_sign hxs_mags).congr
      fun ξ => by rw [hI₀]
  have hI₀m : PolyTime fun ξ => (I₀ ξ).mags :=
    (prodI_mags_polyTime (m := fun ξ => m ξ + 1) (by fun_prop) hB hxs_mags).congr
      fun ξ => by rw [hI₀]
  obtain ⟨I₁, hI₁⟩ : ∃ I : (ξ : α) → Interface U (m ξ * B ξ + 1),
      ∀ ξ, (prodI fun t => xs ξ t.castSucc) = I ξ := ⟨_, fun _ => rfl⟩
  have hI₁s : PolyTime fun ξ => (I₁ ξ).sign :=
    (prodI_sign_polyTime (xs := fun ξ t => xs ξ t.castSucc) hm hB hcs hcm).congr
      fun ξ => by rw [hI₁]
  have hI₁m : PolyTime fun ξ => (I₁ ξ).mags :=
    (prodI_mags_polyTime (xs := fun ξ t => xs ξ t.castSucc) hm hB hcm).congr
      fun ξ => by rw [hI₁]
  obtain ⟨L, hL⟩ : ∃ L : (ξ : α) → Interface U (B ξ), ∀ ξ, xs ξ (Fin.last (m ξ)) = L ξ :=
    ⟨_, fun _ => rfl⟩
  have hLs : PolyTime fun ξ => (L ξ).sign := hls.congr fun ξ => by rw [hL]
  have hLm : PolyTime fun ξ => (L ξ).mags := hlm.congr fun ξ => by rw [hL]
  simp only [hI₀, hI₁, hL]
  clear hI₀ hI₁ hL
  obtain ⟨J₁, hJ₁⟩ : ∃ J : (ξ : α) → Interface U (max (m ξ * B ξ + 1) (B ξ)),
      ∀ ξ (h : m ξ * B ξ + 1 ≤ max (m ξ * B ξ + 1) (B ξ)), (I₁ ξ).pad h = J ξ :=
    ⟨fun ξ => (I₁ ξ).pad (le_max_left _ _), fun _ _ => rfl⟩
  have hJ₁s : PolyTime fun ξ => (J₁ ξ).sign :=
    hI₁s.congr fun ξ => by rw [← hJ₁ ξ (le_max_left _ _)]; rfl
  have hJ₁m : PolyTime fun ξ => (J₁ ξ).mags :=
    (Interface.pad_mags_polyTime (x := I₁) (B' := fun ξ => max (m ξ * B ξ + 1) (B ξ))
      (h := fun ξ => le_max_left _ _) (by fun_prop)
      hI₁m).congr fun ξ => by rw [← hJ₁ ξ (le_max_left _ _)]
  obtain ⟨J₂, hJ₂⟩ : ∃ J : (ξ : α) → Interface U (max (m ξ * B ξ + 1) (B ξ)),
      ∀ ξ (h : B ξ ≤ max (m ξ * B ξ + 1) (B ξ)), (L ξ).pad h = J ξ :=
    ⟨fun ξ => (L ξ).pad (le_max_right _ _), fun _ _ => rfl⟩
  have hJ₂s : PolyTime fun ξ => (J₂ ξ).sign :=
    hLs.congr fun ξ => by rw [← hJ₂ ξ (le_max_right _ _)]; rfl
  have hJ₂m : PolyTime fun ξ => (J₂ ξ).mags :=
    (Interface.pad_mags_polyTime (x := L) (B' := fun ξ => max (m ξ * B ξ + 1) (B ξ))
      (h := fun ξ => le_max_right _ _) (by fun_prop)
      hLm).congr fun ξ => by rw [← hJ₂ ξ (le_max_right _ _)]
  simp only [hJ₁, hJ₂]
  clear hJ₁ hJ₂
  refine PolyTime.append (stepOfAbstract.gen_polyTime τ _ (fun v => ?_) ?_) hG'
  · fin_cases v <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  · bitseq_cert2

-- NONE: prodSuccLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

end

end ArithImpl

end TC0SubExp
