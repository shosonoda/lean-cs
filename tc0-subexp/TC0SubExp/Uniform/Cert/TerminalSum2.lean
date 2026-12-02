import TC0SubExp.Uniform.Cert.TerminalSum

/-!
# The terminal expansion on the data of an atlas (stage U5, part MT2)

The semantic twins of the list forms of `Uniform/Cert/TerminalSum.lean`: one leaf
(`LRealizes.leafT_rename`) and the terminal expansion (`LRealizes.terminal_core_rename`), on
explicit enumerations of the orbits, of the global index set, of the records of every orbit and
of every index, of the tuples of length one and of their records, renamed along any `θ`; the
library's `terminal_core` is recovered at `θ = id` and at the instances.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

universe u v w u₁ u₂ u₃

section LeafTSemantic

open Atlas Kernel Lift

variable {U V E : Type*} {d ℓ : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
  [FinEnum E] [DecidableEq E] [DecidableEq U] [DecidableEq V]

omit [FinEnum U] [FinEnum V] [DecidableEq U] [DecidableEq V] in
@[blueprint "uni:mt2-leaf-terms-l-ce"
  (statement := /-- The terms of the terminal representation from the renamed data and the
    positions of the records are the renamed terms of the terminal representation over the
    list of the records. -/)]
theorem leafTermsL_ce {V' : Type w} (θ : E ⊕ E → V') (N : Network U V E)
    (A : Atlas.Atlas N.toBigraph d ℓ) {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    {rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))}
    (hrl : ∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (lam ω)) (rl ω))
    (rhos : List ↥(A.records s lam)) :
    leafTermsL A.globalSign os.length ℓ (ceSgs A π s os rl) (ceKs A s lam os rl rhos)
      (leafTbs θ N A π s lam rhos) =
      (rhos.map (N.terminalRep A π s lam).termExpr).map (Expr.rename θ) := by
  rw [leafTermsL, ceKs, leafTbs, map_range_getD₂ rhos
    (fun ρ => os.map fun ω => (rl ω).idxOf (ρ.1 ω))
    (fun ρ => ((List.finRange ℓ).map ((N.terminalRep A π s lam).tabExpr ρ)).map (Expr.rename θ))
    [] [] (fun r T => mul (const (A.globalSign * signL os.length (ceSgs A π s os rl) r))
      (tabsL ℓ T)), List.map_map]
  refine List.map_congr_left fun ρ _ => ?_
  have hm := mem_rl_of_records A s lam hrl ρ
  rw [signL_ce A π s hos rl ρ.1 hm, tabsL]
  have h := map_range_getD (((List.finRange ℓ).map ((N.terminalRep A π s lam).tabExpr ρ)).map
    (Expr.rename θ)) (const 0) id (n := ℓ) (by simp)
  simp only [id, List.map_id] at h
  rw [h]
  simp only [Function.comp_apply, BlockProduct.termExpr, Expr.rename, Expr.renameList_eq_map]
  rfl

namespace L

/-- The generator of one leaf of the terminal expansion, renamed along `θ`. -/
@[blueprint "uni:mt2-leaf-t-gen-r"
  (statement := /-- The generator of one leaf (the index $\mu_\ast$ of a tuple $\mu$ of length
    one, direction $s$) for enumerations $o$, $\mathbf r_\omega$, $\mathbf r$ of the orbits and
    the records and an enumeration of the records of the tuple, renamed along $\theta$: the list
    form of one leaf at the renamed data of the terminal representation and the renamed terms of
    the representation of the tuple. -/)]
noncomputable def leafT.genR {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V')
    (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) (os : List A.Orbit) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω)))
    (rhos : List ↥(A.records s (μ default))) (trl : List ↥(A.tupleRecords s μ)) :
    List (FStep V') :=
  leafT.gen ((phiPs N).map (Expr.rename θ)) ((phiBs N A s).map (List.map (Expr.rename θ)))
    (((List.finRange ℓ).map fun g => Layout.blockVars (A.physLayout s) g).map (List.map θ))
    A.globalSign ((os.map fun ω => A.orbitCoeffExpr ω (μ default ω)).map (Expr.rename θ))
    ((os.map A.orbitVars).map (List.map θ)) (ceSgs A π s os rl)
    ((ceHs A π s (μ default) os rl).map (List.map (List.map (Expr.rename θ)))) ℓ
    (ceKs A s (μ default) os rl rhos) (leafTbs θ N A π s (μ default) rhos)
    ((trl.map (N.tupleRep A π s [] μ).termExpr).map (Expr.rename θ))

end L

/-- **One leaf of the terminal expansion, renamed, with the list named.** -/
@[blueprint "uni:mt2-leaf-t-rename"
  (statement := /-- \textbf{One leaf of the terminal expansion, renamed, with the list named.}
    For an atlas, a tuple $\mu$ of length one, a direction $s$, enumerations of the orbits, of
    the records of every orbit, of the records of $\mu_\ast$ and of the records of $\mu$, every
    map $\theta$, $c\ge8$ and a bound $K\ge2^{2^{d+1}}$, the numbers of orbits, $|[\![\Phi]\!]|$,
    the sizes of the tables, $|[\![G_{r,\mu_\ast}]\!]|$ and $|[\![\Phi]\!]|+|[\![A_{\mu_\ast}]\!]|
    +16$ (and, if every orbit has a record, $L$ and the number of records): the generator
    realizes $\Rightarrow([\![\Phi]\!]\cdot(\underline\varepsilon\cdot[\![A_{\mu_\ast}]\!]))^\theta
    =[\![R_s(\mu)]\!]^\theta$ with cost $\mathrm{cost}(K)$. -/)]
theorem LRealizes.leafT_rename (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) {rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))}
    (hrl : ∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (μ default ω)) (rl ω))
    {rhos : List ↥(A.records s (μ default))} (hrhos : Uniform.Side.IsEnum rhos)
    {trl : List ↥(A.tupleRecords s μ)} (htrl : Uniform.Side.IsEnum trl) {V' : Type w}
    [DecidableEq V'] (θ : E ⊕ E → V') {H : Set (Judgement V')} {c K : ℕ}
    (hπ : IsAdaptedFamily π) (hc : 8 ≤ c) (hT : 2 ^ 2 ^ (d + 1) ≤ K)
    (hn : Fintype.card A.Orbit ≤ K)
    (hLR : (∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (μ default ω)).Nonempty) →
      ℓ ≤ K ∧ Fintype.card ↥(A.records s (μ default)) ≤ K)
    (hΦ : N.phiExpr.size ≤ K) (hA : ∀ ω, (A.orbitCoeffExpr ω (μ default ω)).size ≤ K)
    (hh : ∀ ω r g, (A.blockTermExpr π s (μ default) ω r g).size ≤ K)
    (htab : ∀ ρ g, ((N.terminalRep A π s (μ default)).tabExpr ρ g).size ≤ K)
    (hsz : (toExprL (N.terminalRep A π s (μ default)) rhos).size ≤ K)
    (hsz2 : N.phiExpr.size + (coeffExprL A os (μ default)).size + 16 ≤ K) :
    LRealizes (L.leafT.genR θ N A π s μ os rl rhos trl) H c (leafTCost K)
      ([] ⟹ᶜ [.eq ((Expr.mul N.phiExpr (.mul (.const A.globalSign)
        (coeffExprL A os (μ default)))).rename θ)
        ((toExprL (N.tupleRep A π s [] μ) trl).rename θ)]) := by
  have hB : 1 ≤ K := le_trans Nat.one_le_two_pow hT
  have hlen := length_ceHs θ A π s (μ default) os rl
  have hAs : ∀ j (hj : j < os.length),
      ((os.map fun ω => A.orbitCoeffExpr ω (μ default ω)).map (Expr.rename θ)).getD j (const 0) =
        (A.orbitCoeffExpr os[j] (μ default os[j])).rename θ := fun j hj => by
    rw [List.map_map, getD_map_of_lt _ hj]
    rfl
  have hXs : ∀ j (hj : j < os.length), ((os.map A.orbitVars).map (List.map θ)).getD j [] =
      (A.orbitVars os[j]).map θ := fun j hj => by
    rw [List.map_map, getD_map_of_lt _ hj]
    rfl
  have hrlen : ∀ j (hj : j < os.length),
      (((ceHs A π s (μ default) os rl).map (List.map (List.map (Expr.rename θ)))).getD j
        []).length = (rl os[j]).length := fun j hj => by
    rw [getD_ceHs θ A π s (μ default) rl hj, List.length_map]
  have hXb : ∀ g (hg : g < ℓ), (((List.finRange ℓ).map fun g =>
      Layout.blockVars (A.physLayout s) g).map (List.map θ)).getD g [] =
      (Layout.blockVars (A.physLayout s) ⟨g, hg⟩).map θ :=
    fun g hg => by rw [List.map_map, getD_finRange_map _ hg]; rfl
  have hks : ∀ i (hi : i < rhos.length), (ceKs A s (μ default) os rl rhos).getD i [] =
      os.map fun ω => (rl ω).idxOf (rhos[i].1 ω) := fun i hi => by
    rw [ceKs, getD_map_of_lt _ hi]
  have hTbs : ∀ i (hi : i < rhos.length) g (hg : g < ℓ),
      ((leafTbs θ N A π s (μ default) rhos).getD i []).getD g (const 0) =
        ((N.terminalRep A π s (μ default)).tabExpr rhos[i] ⟨g, hg⟩).rename θ :=
    fun i hi g hg => by
      rw [leafTbs, getD_map_of_lt _ hi, List.map_map, getD_finRange_map _ hg]
      rfl
  have hmk : (ceKs A s (μ default) os rl rhos).length = rhos.length := by simp [ceKs]
  have hneω : (∀ j < ((ceHs A π s (μ default) os rl).map
      (List.map (List.map (Expr.rename θ)))).length,
      ((ceHs A π s (μ default) os rl).map (List.map (List.map (Expr.rename θ)))).getD j [] ≠ [])
      → ∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (μ default ω)).Nonempty := by
    intro h ω
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hos.2 ω)
    have h1 := h j (by rw [hlen]; exact hj)
    rw [getD_ceHs θ A π s (μ default) rl hj] at h1
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil (rl os[j]) (fun h2 => h1 (by rw [h2]; rfl))
    exact ⟨r, ((hrl _).2 r).1 hr⟩
  have hTL := leafTermsL_ce θ N A hos π s (μ default) hrl rhos
  have key := (L.leafT.pack ((phiPs N).map (Expr.rename θ))
    ((phiBs N A s).map (List.map (Expr.rename θ)))
    (((List.finRange ℓ).map fun g => Layout.blockVars (A.physLayout s) g).map (List.map θ))
    A.globalSign ((os.map fun ω => A.orbitCoeffExpr ω (μ default ω)).map (Expr.rename θ))
    ((os.map A.orbitVars).map (List.map θ)) (ceSgs A π s os rl)
    ((ceHs A π s (μ default) os rl).map (List.map (List.map (Expr.rename θ)))) ℓ
    (ceKs A s (μ default) os rl rhos) (leafTbs θ N A π s (μ default) rhos)
    ((trl.map (N.tupleRep A π s [] μ).termExpr).map (Expr.rename θ))).2 (H := H) (c := c)
    (B := K) hc hB (A.natAbs_globalSign).le ?An ?H ?tA ?val ?ks ?perm ?n ?Lm ?bL ?pp ?dps ?ps
    ?Xh ?Xb ?Tb ?val2 ?re ?sz ?z ?sz2
  case An => simp [ceHs]
  case H =>
    intro j hj k hk
    rw [hlen] at hj
    rw [hrlen j hj] at hk
    rw [hAt_ceHs θ A π s (μ default) rl hj hk, sgAt_ceSgs A π s rl hj hk, hXs j hj]
    refine ⟨by simp, natAbs_orbitRecSign_le _ _ _, fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 he'
    refine ⟨by rw [Expr.opDepth_rename]; rfl, by rw [Expr.size_rename]; exact hh _ _ _, ?_⟩
    rw [Expr.vars_rename]
    exact List.map_subset θ (A.vars_blockTermExpr π s (μ default) _ _ g).1
  case tA =>
    intro j hj
    rw [hlen] at hj
    rw [hAs j hj, hXs j hj]
    refine ⟨by rw [Expr.opDepth_rename]; rfl, by rw [Expr.size_rename]; exact hA _, ?_, ?_⟩
    · rw [Expr.vars_rename]
      refine List.map_subset θ ?_
      simp [Atlas.Atlas.orbitCoeffExpr, tabOf, Expr.vars]
    · rw [List.length_map]
      exact (A.two_pow_length_orbitVars_le _).trans hT
  case val =>
    intro j hj σ
    rw [hlen] at hj
    rw [hAs j hj, facL_ce, getD_map_of_lt _ hj]
    have e : sum (((rl os[j]).map (A.recTermExpr π s (μ default) os[j])).map (Expr.rename θ)) =
        (sum ((rl os[j]).map (A.recTermExpr π s (μ default) os[j]))).rename θ := by
      simp only [Expr.rename, Expr.renameList_eq_map]
    rw [e, Expr.eval_rename, Expr.eval_rename, A.eval_orbitCoeffExpr,
      eval_recSumL A π hπ s (μ default) _ (hrl _)]
  case ks =>
    intro i hi j hj
    rw [hlen] at hj
    rw [hmk] at hi
    rw [hrlen j hj, hks i hi, getD_map_of_lt _ hj]
    exact List.idxOf_lt_length_iff.2 (mem_rl_of_records A s (μ default) hrl _ _)
  case perm =>
    rw [hlen]
    exact perm_choices_ce θ A π s (μ default) hos hrl hrhos
  case n =>
    rw [hlen, isEnum_length_eq hos]
    exact hn
  case Lm =>
    intro h
    obtain ⟨h1, h2⟩ := hLR (hneω h)
    exact ⟨h1, by rw [hmk, isEnum_length_eq hrhos]; exact h2⟩
  case bL => simp [phiBs]
  case pp =>
    have h := flatMap_eq_flatMap_range_getD ((phiBs N A s).map (List.map (Expr.rename θ))) []
      id
    simp only [id] at h
    rw [← h, List.flatMap_map]
    refine ((N.perm_phiBlocks A s).map (Expr.rename θ)).symm.trans (List.Perm.of_eq ?_)
    simp only [phiBs, List.flatMap_map, List.map_flatMap]
    rfl
  case dps =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    rw [Expr.opDepth_rename]
    rcases List.mem_append.1 he' with he' | he'
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 he'
      rfl
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he'
      rfl
  case ps =>
    rw [sizeList_rename_map]
    simpa only [Network.phiExpr, Expr.size, phiPs] using hΦ.trans (by omega)
  case Xh =>
    intro j hj k hk g hg
    rw [hlen] at hj
    rw [hrlen j hj] at hk
    rw [hAt_ceHs θ A π s (μ default) rl hj hk, List.map_map, getD_finRange_map _ hg, hXb g hg]
    simp only [Function.comp_apply, Expr.vars_rename]
    exact List.map_subset θ (A.vars_blockTermExpr π s (μ default) _ _ _).2
  case Xb =>
    intro h g hg
    obtain ⟨ρ₀, hρ₀⟩ : (A.records s (μ default)).Nonempty :=
      Fintype.piFinset_nonempty.2 (hneω h)
    rw [hXb g hg, prod_getD_phiBs θ N A s hg, List.length_map, Expr.vars_rename]
    exact ⟨(two_pow_length_le_size_tabOf _ _).trans (htab ⟨ρ₀, hρ₀⟩ _),
      List.map_subset θ (N.vars_phiBlockExpr_subset A s _)⟩
  case Tb =>
    intro i hi g hg
    rw [hmk] at hi
    rw [hTbs i hi g hg, hXb g hg]
    refine ⟨by rw [Expr.opDepth_rename]; rfl, by rw [Expr.size_rename]; exact htab _ _, ?_⟩
    rw [Expr.vars_rename]
    exact List.map_subset θ fun v hv => hv
  case val2 =>
    intro i hi g hg σ
    rw [hmk] at hi
    rw [hlen, prod_getD_phiBs θ N A s hg, hks i hi,
      getD_hwIL_ce θ A π s (μ default) os rl rhos[i].1 (mem_rl_of_records A s (μ default) hrl _)
        hg, hTbs i hi g hg, ← rename_prod]
    change Expr.eval σ ((Expr.mul (N.phiBlockExpr A s ⟨g, hg⟩) (.prod (os.map fun ω =>
      A.blockTermExpr π s (μ default) ω (rhos[i].1 ω) ⟨g, hg⟩))).rename θ) = _
    rw [Expr.eval_rename, Expr.eval_rename, eval_block_lhsL N A hos π hπ s (μ default),
      N.eval_terminal_tab A π hπ]
  case re =>
    rw [hlen, hTL]
    classical
    let _ : FinEnum ↥(A.records s (μ default)) := FinEnum.ofList rhos fun a => hrhos.2 a
    let _ : FinEnum ↥(A.tupleRecords s μ) := FinEnum.ofList trl fun a => htrl.2 a
    exact (((perm_enum_of_isEnum hrhos).map _).trans
      ((N.perm_terms_tupleRep_nil A π s μ).trans ((perm_enum_of_isEnum htrl).map _).symm)).map
        (Expr.rename θ)
  case sz =>
    rw [hlen, hTL, sizeList_rename_map]
    simp only [toExprL, Expr.size] at hsz
    omega
  case z =>
    intro j hj h0 σ
    rw [hlen] at hj
    rw [getD_ceHs θ A π s (μ default) rl hj, List.map_eq_nil_iff] at h0
    rw [hAs j hj, Expr.eval_rename, A.eval_orbitCoeffExpr]
    refine A.tagCoeff_eq_zero_of_recs_empty π hπ s _ _ ?_ _ _
    refine Finset.eq_empty_of_forall_notMem fun r hr => ?_
    have := ((hrl os[j]).2 r).2 hr
    rw [h0] at this
    exact List.not_mem_nil this
  case sz2 =>
    have e1 : prod ((phiPs N).map (Expr.rename θ)) = N.phiExpr.rename θ :=
      (rename_prod θ (phiPs N)).symm
    have e : prod ((os.map fun ω => A.orbitCoeffExpr ω (μ default ω)).map (Expr.rename θ)) =
        (coeffExprL A os (μ default)).rename θ := by rw [coeffExprL, rename_prod]
    rw [e1, e, Expr.size_rename, Expr.size_rename]
    exact hsz2
  have eL : (Expr.mul N.phiExpr (.mul (.const A.globalSign)
      (coeffExprL A os (μ default)))).rename θ =
      mul (prod ((phiPs N).map (Expr.rename θ))) (mul (const A.globalSign)
        (prod ((os.map fun ω => A.orbitCoeffExpr ω (μ default ω)).map (Expr.rename θ)))) := by
    simp only [Expr.rename, Network.phiExpr, coeffExprL, Expr.renameList_eq_map, phiPs]
  have eR : (toExprL (N.tupleRep A π s [] μ) trl).rename θ =
      sum ((trl.map (N.tupleRep A π s [] μ).termExpr).map (Expr.rename θ)) := by
    rw [toExprL, rename_sum]
  rw [eL, eR]
  exact key

/-- One leaf in the form of the list form's judgement (the renamed sides written as lists). -/
@[blueprint "uni:mt2-leaf-t-data"
  (statement := /-- One leaf of the terminal expansion, with the two sides written as the lists
    of the list form: the judgement of \texttt{leafT\_rename} with the renaming distributed. -/)]
theorem LRealizes.leafT_data (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) {rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))}
    (hrl : ∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (μ default ω)) (rl ω))
    {rhos : List ↥(A.records s (μ default))} (hrhos : Uniform.Side.IsEnum rhos)
    {trl : List ↥(A.tupleRecords s μ)} (htrl : Uniform.Side.IsEnum trl) {V' : Type w}
    [DecidableEq V'] (θ : E ⊕ E → V') {H : Set (Judgement V')} {c K : ℕ}
    (hπ : IsAdaptedFamily π) (hc : 8 ≤ c) (hT : 2 ^ 2 ^ (d + 1) ≤ K)
    (hn : Fintype.card A.Orbit ≤ K)
    (hLR : (∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (μ default ω)).Nonempty) →
      ℓ ≤ K ∧ Fintype.card ↥(A.records s (μ default)) ≤ K)
    (hΦ : N.phiExpr.size ≤ K) (hA : ∀ ω, (A.orbitCoeffExpr ω (μ default ω)).size ≤ K)
    (hh : ∀ ω r g, (A.blockTermExpr π s (μ default) ω r g).size ≤ K)
    (htab : ∀ ρ g, ((N.terminalRep A π s (μ default)).tabExpr ρ g).size ≤ K)
    (hsz : (toExprL (N.terminalRep A π s (μ default)) rhos).size ≤ K)
    (hsz2 : N.phiExpr.size + (coeffExprL A os (μ default)).size + 16 ≤ K) :
    LRealizes (L.leafT.genR θ N A π s μ os rl rhos trl) H c (leafTCost K)
      ([] ⟹ᶜ [.eq (mul (prod ((phiPs N).map (Expr.rename θ))) (mul (const A.globalSign)
        (prod ((os.map fun ω => A.orbitCoeffExpr ω (μ default ω)).map (Expr.rename θ)))))
        (sum ((trl.map (N.tupleRep A π s [] μ).termExpr).map (Expr.rename θ)))]) := by
  have h := LRealizes.leafT_rename N A hos π s μ hrl hrhos htrl θ (H := H) hπ hc hT hn hLR hΦ
    hA hh htab hsz hsz2
  have eL : (Expr.mul N.phiExpr (.mul (.const A.globalSign)
      (coeffExprL A os (μ default)))).rename θ =
      mul (prod ((phiPs N).map (Expr.rename θ))) (mul (const A.globalSign)
        (prod ((os.map fun ω => A.orbitCoeffExpr ω (μ default ω)).map (Expr.rename θ)))) := by
    simp only [Expr.rename, Network.phiExpr, coeffExprL, Expr.renameList_eq_map, phiPs]
  rw [eL, toExprL, rename_sum] at h
  exact h

end LeafTSemantic

/-! ### The terminal expansion on the data of an atlas -/

section TermSemantic

open Atlas Kernel Lift

variable {U V E : Type*} {d ℓ : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
  [FinEnum E] [DecidableEq E] [DecidableEq U] [DecidableEq V]

/-- The flat expression of the last level over explicit lists of the tuples and of their
records. -/
@[blueprint "uni:mt2-flat-expr-l"
  (statement := /-- The flat expression $\sum_{\mu}[\![R_{s(\mu)}(\mu)]\!]$ of the last level
    (no descent block) over an explicit list of the tuples of length one and explicit lists of
    their records. -/)]
noncomputable def flatExprL (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
    (trlF : ∀ lam : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length,
      List ↥(A.tupleRecords (dir lam) fun p => (lam p).1))
    (tus : List (Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)) : Expr (E ⊕ E) :=
  .sum (tus.map fun lam => toExprL (N.tupleRep A π (dir lam) [] fun p => (lam p).1) (trlF lam))

omit [FinEnum U] [FinEnum V] [DecidableEq U] [DecidableEq V] in
@[blueprint "uni:mt2-flat-expr-l-enum"
  (statement := /-- At the enumerations given by the instances it is the library's flat
    expression. -/)]
theorem flatExprL_enum (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    [FinEnum (Tuple ↥(A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)]
    (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] :
    flatExprL N A π w dir (fun _ => enum _) (enum _) = N.flatExpr A π w [] dir := rfl

omit [FinEnum U] [FinEnum V] [DecidableEq U] [DecidableEq V] in
@[blueprint "uni:mt2-size-to-expr-l-le"
  (statement := /-- Over an enumeration of its terms the expression of a representation has
    size at most $4\,\mathrm{size}(F)+1$. -/)]
theorem size_toExprL_le {X ι : Type*} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} [Fintype ι] (F : BlockProduct blk ι) {l : List ι}
    (hl : Uniform.Side.IsEnum l) : (toExprL F l).size ≤ 4 * F.size + 1 := by
  classical
  let _ : FinEnum ι := FinEnum.ofList l fun a => hl.2 a
  have h := Lists.sizeList_perm ((perm_enum_of_isEnum hl).map F.termExpr)
  have h2 := BlockProduct.size_toExpr_le F
  simp only [toExprL, BlockProduct.toExpr, Expr.size] at h2 ⊢
  omega

@[blueprint "uni:mt2-is-enum-of-map-val"
  (statement := /-- The values of an enumeration of the subtype of a finite set enumerate the
    set. -/)]
theorem isEnumOf_map_val {α : Type*} {S : Finset α} {l : List ↥S} (hl : Uniform.Side.IsEnum l) :
    Uniform.Side.IsEnumOf S (l.map Subtype.val) :=
  ⟨hl.1.map Subtype.val_injective, fun a => by
    constructor
    · rintro h
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
      exact x.2
    · intro h
      exact List.mem_map.2 ⟨⟨a, h⟩, hl.2 _, rfl⟩⟩

@[blueprint "uni:mt2-map-range-getd-map"
  (statement := /-- $(f((g(l))_i))_{i<|l|}=(f(g(a)))_{a\in l}$, with any default. -/)]
theorem map_range_getD_map {α β γ : Type*} (l : List α) (g : α → β) (dd : β) (f : β → γ) :
    (List.range l.length).map (fun i => f ((l.map g).getD i dd)) = l.map (f ∘ g) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  rw [getD_map_of_lt _ hi]

namespace L

/-- **The generator of the terminal expansion**, renamed along `θ`. -/
@[blueprint "uni:mt2-term-gen-r"
  (statement := /-- The generator of the terminal expansion for enumerations of the orbits, of
    the global index set, of the records of every orbit and every index, of the tuples of
    length one and of their records, renamed along $\theta$: the list form at the renamed data
    of the orbit-labelled decomposition, of every leaf (in the direction of its tuple) and the
    renamed summands of the flat expression. -/)]
noncomputable def term.genR {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V')
    (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (os : List A.Orbit) (lams : List ↥(A.globalIndex w))
    (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
    (rlF : ∀ (_ : ↥(A.globalIndex w)) (ω : A.Orbit), List (OrbitRec (A.orbitDim ω)))
    (rhosF : ∀ lam : ↥(A.globalIndex w), List ↥(A.records (dir (Tuple.single lam)) lam.1))
    (trlF : ∀ lam : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length,
      List ↥(A.tupleRecords (dir lam) fun p => (lam p).1))
    (tus : List (Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)) :
    List (FStep V') :=
  termList.gen (((enum E).map Network.wireTab).map (Expr.rename θ))
    ((A.orbGs os).map (List.map (Expr.rename θ))) ((os.map A.orbitVars).map (List.map θ))
    (os.map A.orbitSign) A.globalSign ((A.orbLs w os).map (List.map (Expr.rename θ)))
    ((phiPs N).map (Expr.rename θ))
    (lams.map fun lam => (phiBs N A (dir (Tuple.single lam))).map (List.map (Expr.rename θ)))
    (lams.map fun lam => ((List.finRange ℓ).map fun g =>
      Layout.blockVars (A.physLayout (dir (Tuple.single lam))) g).map (List.map θ))
    (lams.map fun lam => (os.map fun ω => A.orbitCoeffExpr ω (lam.1 ω)).map (Expr.rename θ))
    (lams.map fun lam => ceSgs A π (dir (Tuple.single lam)) os (rlF lam))
    (lams.map fun lam => (ceHs A π (dir (Tuple.single lam)) lam.1 os (rlF lam)).map
      (List.map (List.map (Expr.rename θ)))) ℓ
    (lams.map fun lam => ceKs A (dir (Tuple.single lam)) lam.1 os (rlF lam) (rhosF lam))
    (lams.map fun lam => leafTbs θ N A π (dir (Tuple.single lam)) lam.1 (rhosF lam))
    (lams.map fun lam => ((trlF (Tuple.single lam)).map
      (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr).map
        (Expr.rename θ))
    ((tus.map fun lam => toExprL (N.tupleRep A π (dir lam) [] fun p => (lam p).1)
      (trlF lam)).map (Expr.rename θ))

end L

/-- **The terminal expansion, renamed, with the list named.** -/
@[blueprint "uni:mt2-terminal-core-rename"
  (statement := /-- \textbf{The terminal expansion, renamed, with the list named.} For
    enumerations of the orbits, of the global index set, of the records of every orbit and of
    every index (in the direction of its tuple), of the tuples of length one and of their
    records, every map $\theta$ of the endpoint bits and under the hypotheses of the library's
    \texttt{terminal\_core}: the generator renamed along $\theta$ realizes
    $\Rightarrow[\![P]\!]^\theta=\mathrm{Flat}^\theta$ with cost
    $\mathrm{cost}(80B^5)$. -/)]
theorem LRealizes.terminal_core_rename (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    {lams : List ↥(A.globalIndex w)} (hlams : Uniform.Side.IsEnum lams)
    (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
    {rlF : ∀ (_ : ↥(A.globalIndex w)) (ω : A.Orbit), List (OrbitRec (A.orbitDim ω))}
    (hrl : ∀ lam ω, Uniform.Side.IsEnumOf
      (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)) (rlF lam ω))
    {rhosF : ∀ lam : ↥(A.globalIndex w), List ↥(A.records (dir (Tuple.single lam)) lam.1)}
    (hrhos : ∀ lam, Uniform.Side.IsEnum (rhosF lam))
    {trlF : ∀ lam : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length,
      List ↥(A.tupleRecords (dir lam) fun p => (lam p).1)}
    (htrl : ∀ lam, Uniform.Side.IsEnum (trlF lam))
    {tus : List (Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)}
    (htus : Uniform.Side.IsEnum tus) {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V')
    {H : Set (Judgement V')} {Smax c B : ℕ} (hπ : IsAdaptedFamily π)
    (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω)
    (hS : ∀ lam, (N.tupleRep A π (dir lam) [] (fun p => (lam p).1)).size ≤ Smax) (hc : 8 ≤ c)
    (hT : 2 ^ 2 ^ (d + 1) ≤ B) (hΛ : Fintype.card ↥(A.globalIndex w) + 1 ≤ B)
    (hSm : Smax + 2 ≤ B) (hNc : A.numCells + 1 ≤ B) (hP : N.targetExpr.size + 2 ≤ B) :
    LRealizes (L.term.genR θ N A π w os lams dir rlF rhosF trlF tus) H c (termCost (80 * B ^ 5))
      ([] ⟹ᶜ [.eq (N.targetExpr.rename θ) ((flatExprL N A π w dir trlF tus).rename θ)]) := by
  have hB : 1 ≤ B := le_trans Nat.one_le_two_pow hT
  have p0 : 1 ≤ B ^ 5 := Nat.one_le_pow _ _ hB
  have p1 : B ≤ B ^ 5 := Nat.le_self_pow (by norm_num) B
  have p2 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right hB (by norm_num)
  have p3 : B ^ 3 ≤ B ^ 5 := Nat.pow_le_pow_right hB (by norm_num)
  have p4 : B ^ 4 ≤ B ^ 5 := Nat.pow_le_pow_right hB (by norm_num)
  /- sizes -/
  have hsP : N.targetExpr.size = N.phiExpr.size + (Network.wireExpr E).size + 1 := by
    simp only [Network.targetExpr, Expr.size]
  have hΦ0 := N.phiExpr.size_pos
  have hW0 := (Network.wireExpr E).size_pos
  have hn : Fintype.card A.Orbit ≤ B := A.card_orbit_le_numCells.trans (by omega)
  have hn' : os.length ≤ B := by rw [isEnum_length_eq hos]; exact hn
  have hΛ' : lams.length ≤ B := by rw [isEnum_length_eq hlams]; omega
  have hε : (Expr.const A.globalSign : Expr (E ⊕ E)).size ≤ 3 :=
    Atlas.Atlas.size_const_le (by rw [A.natAbs_globalSign])
  have hTT : 2 ^ 2 ^ (d + 1) * ((2 ^ 2 ^ (d + 1)) ^ 2 + 2) ≤ 3 * B ^ 3 := by
    have h1 : 2 ^ 2 ^ (d + 1) * ((2 ^ 2 ^ (d + 1)) ^ 2 + 2) ≤ B * (B ^ 2 + 2) :=
      Nat.mul_le_mul hT (Nat.add_le_add_right (Nat.pow_le_pow_left hT 2) 2)
    have h2 : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
    have h3 : B * (B ^ 2 + 2) = B ^ 3 + 2 * B := by ring
    omega
  have hA : ∀ (lam : A.Index) (ω : A.Orbit), (A.orbitCoeffExpr ω (lam ω)).size ≤ 3 * B ^ 3 :=
    fun lam ω => (A.size_orbitCoeffExpr_le ω _).trans hTT
  have hh : ∀ (s : Fin d) (lam : A.Index) (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω))
      (g : Fin ℓ), (A.blockTermExpr π s lam ω r g).size ≤ 3 * B ^ 3 :=
    fun s lam ω r g => (A.size_blockTermExpr_le π s lam ω r g).trans hTT
  have hco : ∀ lam : A.Index, (coeffExprL A os lam).size ≤ 3 * B ^ 4 + 1 := fun lam => by
    have h1 := sizeList_map_le os (fun ω => A.orbitCoeffExpr ω (lam ω))
      (3 * B ^ 3) (fun ω _ => hA lam ω)
    have h2 := Nat.mul_le_mul_right (3 * B ^ 3) hn'
    have h3 : B * (3 * B ^ 3) = 3 * B ^ 4 := by ring
    simp only [coeffExprL, Expr.size]
    omega
  have hLb : Expr.sizeList (lams.map fun lam => coeffExprL A os lam.1) ≤ 4 * B ^ 5 := by
    have h1 := sizeList_map_le lams (fun lam => coeffExprL A os lam.1)
      (3 * B ^ 4 + 1) (fun lam _ => hco lam.1)
    have h2 := Nat.mul_le_mul_right (3 * B ^ 4 + 1) hΛ'
    have h3 : B * (3 * B ^ 4 + 1) = 3 * B ^ 5 + B := by ring
    omega
  have hLb2 : Expr.sizeList (lams.map fun lam =>
      Expr.mul (.const A.globalSign) (coeffExprL A os lam.1)) ≤ 8 * B ^ 5 := by
    have h1 := sizeList_map_le lams
      (fun lam => Expr.mul (.const A.globalSign) (coeffExprL A os lam.1))
      (3 * B ^ 4 + 5) (fun lam _ => by
        have := hco lam.1
        simp only [Expr.size] at hε ⊢
        omega)
    have h2 := Nat.mul_le_mul_right (3 * B ^ 4 + 5) hΛ'
    have h3 : B * (3 * B ^ 4 + 5) = 3 * B ^ 5 + 5 * B := by ring
    omega
  have hsb : (A.orbSumExprL os (lams.map Subtype.val)).size =
      (Expr.const A.globalSign : Expr (E ⊕ E)).size
        + (Expr.sizeList (lams.map fun lam => coeffExprL A os lam.1) + 1) + 1 := by
    simp only [Atlas.Atlas.orbSumExprL, Expr.size, List.map_map]
    rfl
  /- the leaves: sizes of the representations -/
  have hrep : ∀ lam : ↥(A.globalIndex w), Expr.sizeList ((rhosF lam).map
      (N.terminalRep A π (dir (Tuple.single lam)) lam.1).termExpr) ≤ 4 * Smax := fun lam => by
    classical
    let i1 : FinEnum ↥(A.records (dir (Tuple.single lam)) lam.1) :=
      FinEnum.ofList (rhosF lam) fun a => (hrhos lam).2 a
    let _ : FinEnum ↥(A.records (dir (Tuple.single lam))
        ((Tuple.single lam.1 : Tuple A.Index 0) default)) := i1
    let i2 : FinEnum ↥(A.tupleRecords (dir (Tuple.single lam))
        fun p => ((Tuple.single lam : Tuple _ 0) p).1) :=
      FinEnum.ofList (trlF (Tuple.single lam)) fun a => (htrl _).2 a
    let _ : FinEnum ↥(A.tupleRecords (dir (Tuple.single lam)) (Tuple.single lam.1)) := i2
    have hp : ((rhosF lam).map
        (N.terminalRep A π (dir (Tuple.single lam)) lam.1).termExpr).Perm
        ((trlF (Tuple.single lam)).map
          (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr) :=
      ((perm_enum_of_isEnum (hrhos lam)).map _).trans
        ((N.perm_terms_tupleRep_nil A π (dir (Tuple.single lam)) (Tuple.single lam.1)).trans
          ((perm_enum_of_isEnum (htrl (Tuple.single lam))).map _).symm)
    have h1 := Lists.sizeList_perm hp
    have h2 := size_toExprL_le (N.tupleRep A π (dir (Tuple.single lam)) []
      (Tuple.single lam.1)) (htrl (Tuple.single lam))
    have h3 := hS (Tuple.single lam)
    simp only [toExprL, Expr.size] at h2
    change Expr.sizeList ((trlF (Tuple.single lam)).map
      (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr) + 1 ≤ _ at h2
    have : (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).size ≤ Smax := h3
    omega
  have hterm : ∀ (lam : ↥(A.globalIndex w)) (ρ : ↥(A.records (dir (Tuple.single lam)) lam.1)),
      ((N.terminalRep A π (dir (Tuple.single lam)) lam.1).termExpr ρ).size ≤ 4 * B :=
    fun lam ρ => (Expr.size_le_sizeList (List.mem_map_of_mem
      (f := (N.terminalRep A π (dir (Tuple.single lam)) lam.1).termExpr)
      ((hrhos lam).2 ρ))).trans (by have := hrep lam; omega)
  have htabs : ∀ (lam : ↥(A.globalIndex w)) (ρ : ↥(A.records (dir (Tuple.single lam)) lam.1)),
      Expr.sizeList ((List.finRange ℓ).map fun g =>
        (N.terminalRep A π (dir (Tuple.single lam)) lam.1).tabExpr ρ g) ≤ 4 * B := fun lam ρ => by
    have := hterm lam ρ
    simp only [BlockProduct.termExpr, Expr.size] at this
    omega
  have hlamsV := isEnumOf_map_val hlams
  have hgd : ∀ {β : Type _} (f : ↥(A.globalIndex w) → β) (dd : β) {i : ℕ}
      (hi : i < lams.length), (lams.map f).getD i dd = f lams[i] := by
    intro β f dd i hi
    exact getD_map_of_lt f hi dd
  have hts : (List.range (lams.map fun lam => (os.map fun ω =>
      A.orbitCoeffExpr ω (lam.1 ω)).map (Expr.rename θ)).length).map (fun i =>
        prod ((lams.map fun lam => (os.map fun ω =>
          A.orbitCoeffExpr ω (lam.1 ω)).map (Expr.rename θ)).getD i [])) =
      (A.orbTs os (lams.map Subtype.val)).map (Expr.rename θ) := by
    rw [map_range_getD _ [] prod rfl]
    simp only [Atlas.Atlas.orbTs, List.map_map, Function.comp_def, rename_prod]
  have hlen : ((Atlas.Atlas.orbGs A os).map (List.map (Expr.rename θ))).length = os.length := by
    simp [Atlas.Atlas.orbGs]
  have hG : ∀ j (hj : j < os.length),
      ((Atlas.Atlas.orbGs A os).map (List.map (Expr.rename θ))).getD j [] =
        ((A.orbitWires os[j]).map Network.wireTab).map (Expr.rename θ) := fun j hj => by
    rw [Atlas.Atlas.orbGs, List.map_map, getD_map_of_lt _ hj]
    rfl
  have hXj : ∀ j (hj : j < os.length), ((os.map A.orbitVars).map (List.map θ)).getD j [] =
      (A.orbitVars os[j]).map θ := fun j hj => by
    rw [List.map_map, getD_map_of_lt _ hj]
    rfl
  have hSj : ∀ j (hj : j < os.length), (os.map A.orbitSign).getD j 1 = A.orbitSign os[j] :=
    fun j hj => getD_map_of_lt _ hj _
  have hF : ∀ j (hj : j < os.length),
      ((Atlas.Atlas.orbLs A w os).map (List.map (Expr.rename θ))).getD j [] =
        ((Uniform.Side.tagIndexList (A.orbitDim os[j]) (w os[j])).map
          (A.orbitCoeffExpr os[j])).map (Expr.rename θ) := fun j hj => by
    rw [Atlas.Atlas.orbLs, List.map_map, getD_map_of_lt _ hj]
    rfl
  have e1 : prod (((enum E).map Network.wireTab).map (Expr.rename θ)) =
      (Network.wireExpr E).rename θ := by
    simp only [Network.wireExpr, Expr.rename, Expr.renameList_eq_map]
  have e2 : mul (const A.globalSign) (sum ((Atlas.Atlas.orbTs A os (lams.map Subtype.val)).map
      (Expr.rename θ))) = (A.orbSumExprL os (lams.map Subtype.val)).rename θ := by
    simp only [Atlas.Atlas.orbSumExprL, Atlas.Atlas.orbTs, Expr.rename, Expr.renameList_eq_map]
  have key := (L.termList.pack (((enum E).map Network.wireTab).map (Expr.rename θ))
    ((A.orbGs os).map (List.map (Expr.rename θ))) ((os.map A.orbitVars).map (List.map θ))
    (os.map A.orbitSign) A.globalSign ((A.orbLs w os).map (List.map (Expr.rename θ)))
    ((phiPs N).map (Expr.rename θ))
    (lams.map fun lam => (phiBs N A (dir (Tuple.single lam))).map (List.map (Expr.rename θ)))
    (lams.map fun lam => ((List.finRange ℓ).map fun g =>
      Layout.blockVars (A.physLayout (dir (Tuple.single lam))) g).map (List.map θ))
    (lams.map fun lam => (os.map fun ω => A.orbitCoeffExpr ω (lam.1 ω)).map (Expr.rename θ))
    (lams.map fun lam => ceSgs A π (dir (Tuple.single lam)) os (rlF lam))
    (lams.map fun lam => (ceHs A π (dir (Tuple.single lam)) lam.1 os (rlF lam)).map
      (List.map (List.map (Expr.rename θ)))) ℓ
    (lams.map fun lam => ceKs A (dir (Tuple.single lam)) lam.1 os (rlF lam) (rhosF lam))
    (lams.map fun lam => leafTbs θ N A π (dir (Tuple.single lam)) lam.1 (rhosF lam))
    (lams.map fun lam => ((trlF (Tuple.single lam)).map
      (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr).map
        (Expr.rename θ))
    ((tus.map fun lam => toExprL (N.tupleRep A π (dir lam) [] fun p => (lam p).1)
      (trlF lam)).map (Expr.rename θ))).2 (H := H) (c := c) (K := 80 * B ^ 5) hc
    ?perm ?dw ?dL ?ln ?ne ?X ?va ?vb ?val ?sg ?g ?prod ?ts ?W ?dps ?Φ ?dA ?sT ?nM ?leaf ?dT
    ?perm2 ?sz2
  case perm =>
    have h := flatMap_eq_flatMap_range_getD
      ((Atlas.Atlas.orbGs A os).map (List.map (Expr.rename θ))) [] id
    simp only [id] at h
    rw [← h]
    have hp := perm_flatMap_filter os (enum E) (fun e => (A.place e).orbit) Network.wireTab
      hos.1 (nodup_enum _) (fun _ _ => hos.2 _)
    refine (hp.map (Expr.rename θ)).symm.trans (List.Perm.of_eq ?_)
    simp only [Atlas.Atlas.orbGs, List.flatMap_map, List.map_flatMap]
    rfl
  case dw =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨e'', -, rfl⟩ := List.mem_map.1 he'
    rw [Expr.opDepth_rename]
    rfl
  case dL =>
    intro C hC e he
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hC'
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 he'
    rw [Expr.opDepth_rename]
    rfl
  case ln => simp [Atlas.Atlas.orbLs, Atlas.Atlas.orbGs]
  case ne =>
    intro C hC
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hC'
    simpa using Atlas.Atlas.tagIndexList_ne_nil (A.orbitDim ω) (w ω)
  case X =>
    intro j hj
    rw [hlen] at hj
    rw [hXj j hj, List.length_map]
    exact (A.two_pow_length_orbitVars_le _).trans (hT.trans (p1.trans (by omega)))
  case va =>
    intro j hj e he
    rw [hlen] at hj
    rw [hG j hj] at he
    rw [hXj j hj]
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨e'', he'', rfl⟩ := List.mem_map.1 he'
    rw [Expr.vars_rename]
    exact List.map_subset θ (A.vars_wireTab_subset _ he'')
  case vb =>
    intro j hj e he
    rw [hlen] at hj
    rw [hF j hj] at he
    rw [hXj j hj]
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 he'
    rw [Expr.vars_rename]
    refine List.map_subset θ ?_
    simp [Atlas.Atlas.orbitCoeffExpr, tabOf, Expr.vars]
  case val =>
    intro j hj σ
    rw [hlen] at hj
    rw [hG j hj, hF j hj, hSj j hj]
    have f1 : prod (((A.orbitWires os[j]).map Network.wireTab).map (Expr.rename θ)) =
        (prod ((A.orbitWires os[j]).map Network.wireTab)).rename θ := by
      simp only [Expr.rename, Expr.renameList_eq_map]
    have f2 : mul (const (A.orbitSign os[j]))
        (sum (((Uniform.Side.tagIndexList (A.orbitDim os[j]) (w os[j])).map
          (A.orbitCoeffExpr os[j])).map (Expr.rename θ))) =
        (mul (const (A.orbitSign os[j])) (sum ((Uniform.Side.tagIndexList (A.orbitDim os[j])
          (w os[j])).map (A.orbitCoeffExpr os[j])))).rename θ := by
      simp only [Expr.rename, Expr.renameList_eq_map]
    rw [f1, f2, Expr.eval_rename, Expr.eval_rename, A.eval_prod_orbitWires,
      Atlas.Atlas.eval_orbitSumL, A.orbitWire_eq_sign_mul_sum _ (hw _)]
  case sg =>
    intro j hj
    rw [hlen] at hj
    rw [hSj j hj, (A.orbitSign_mul_self _).2]
  case g => exact (A.natAbs_globalSign).le
  case prod =>
    have h := map_range_getD (os.map A.orbitSign) 1 id (n := os.length) (by simp)
    simp only [id, List.map_id] at h
    rw [hlen, h]
    exact (hos.prod_eq A.orbitSign).symm
  case ts =>
    rw [hts, choices_map, List.map_map]
    have h := (Atlas.Atlas.perm_choices_orbLs A hos w hlamsV).map (Expr.rename θ)
    rw [List.map_map] at h
    refine (List.Perm.of_eq ?_).trans h
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, Expr.rename, Expr.renameList_eq_map]
  case W =>
    rw [hts, e1, e2, Expr.size_rename, Expr.size_rename]
    have := hsb
    have := hLb
    omega
  case dps =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    rw [Expr.opDepth_rename]
    rcases List.mem_append.1 he' with he' | he'
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 he'
      rfl
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he'
      rfl
  case Φ =>
    rw [← rename_prod, Expr.size_rename]
    change N.phiExpr.size ≤ _
    omega
  case dA =>
    intro i hi e he
    have hi' : i < lams.length := by simpa using hi
    rw [hgd _ _ hi'] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he'
    rw [Expr.opDepth_rename]
    rfl
  case sT =>
    rw [map_range_getD _ [] (fun l => mul (const A.globalSign) (prod l)) rfl, List.map_map]
    have e3 : (lams.map ((fun l => mul (const A.globalSign) (prod l)) ∘ fun lam =>
        (os.map fun ω => A.orbitCoeffExpr ω (lam.1 ω)).map (Expr.rename θ))) =
        (lams.map fun lam => Expr.mul (.const A.globalSign) (coeffExprL A os lam.1)).map
          (Expr.rename θ) := by
      simp only [List.map_map, Function.comp_def, Expr.rename, coeffExprL,
        Expr.renameList_eq_map]
    rw [e3, sizeList_rename_map]
    omega
  case nM =>
    rw [List.length_map]
    omega
  case leaf =>
    intro i hi
    have hi' : i < lams.length := by simpa using hi
    simp only [getD_map_of_lt (l := lams) _ hi']
    have hcard : Fintype.card ↥(A.records (dir (Tuple.single lams[i])) lams[i].1) ≤ 4 * B := by
      have h1 := Expr.length_le_sizeList ((rhosF lams[i]).map
        (N.terminalRep A π (dir (Tuple.single lams[i])) lams[i].1).termExpr)
      rw [List.length_map, isEnum_length_eq (hrhos _)] at h1
      have := hrep lams[i]
      omega
    refine LRealizes.leafT_data N A hos π (dir (Tuple.single lams[i])) (Tuple.single lams[i].1)
      (hrl lams[i]) (hrhos lams[i]) (htrl (Tuple.single lams[i])) θ hπ hc (by omega) (by omega)
      (fun hne => ⟨?_, le_trans hcard (by omega)⟩) (by omega) (fun ω => (hA _ ω).trans (by omega))
      (fun ω r g => (hh _ _ ω r g).trans (by omega))
      (fun ρ g => (Expr.size_le_sizeList (List.mem_map_of_mem
        (f := fun g => (N.terminalRep A π (dir (Tuple.single lams[i])) lams[i].1).tabExpr ρ g)
        (List.mem_finRange g))).trans ((htabs lams[i] ρ).trans (by omega))) ?_ ?_
    · obtain ⟨ρ₀, hρ₀⟩ : (A.records (dir (Tuple.single lams[i])) lams[i].1).Nonempty :=
        Fintype.piFinset_nonempty.2 hne
      have h1 := Expr.length_le_sizeList ((List.finRange ℓ).map fun g =>
        (N.terminalRep A π (dir (Tuple.single lams[i])) lams[i].1).tabExpr ⟨ρ₀, hρ₀⟩ g)
      rw [List.length_map, List.length_finRange] at h1
      have := htabs lams[i] ⟨ρ₀, hρ₀⟩
      omega
    · have := hrep lams[i]
      change (toExprL (N.terminalRep A π (dir (Tuple.single lams[i])) lams[i].1)
        (rhosF lams[i])).size ≤ _
      simp only [toExprL, Expr.size]
      omega
    · have := hco lams[i].1
      change N.phiExpr.size + (coeffExprL A os lams[i].1).size + 16 ≤ _
      omega
  case dT =>
    intro i hi
    have hi' : i < lams.length := by simpa using hi
    rw [hgd _ _ hi', opDepthList_rename_map]
    exact opDepthList_map_le _ _ fun ρ _ => BlockProduct.opDepth_termExpr_le _ ρ
  case perm2 =>
    simp only [List.length_map]
    rw [map_range_getD_map]
    have hsing : (lams.map Tuple.single).Perm tus := by
      refine (List.perm_ext_iff_of_nodup (hlams.1.map fun a b h =>
        congrFun h (default : Leaf 0)) htus.1).2 fun lam' => ?_
      refine ⟨fun _ => htus.2 _, fun _ => List.mem_map.2 ⟨lam' (default : Leaf 0), hlams.2 _, ?_⟩⟩
      exact funext fun p => congrArg lam' (Subsingleton.elim (α := Leaf 0) _ _)
    refine (List.Perm.of_eq ?_).trans ((hsing.map (fun lam => toExprL
      (N.tupleRep A π (dir lam) [] fun p => (lam p).1) (trlF lam))).map (Expr.rename θ))
    simp only [List.map_map]
    refine List.map_congr_left fun lam _ => ?_
    simp only [Function.comp_apply, toExprL, rename_sum]
    rfl
  case sz2 =>
    simp only [List.length_map]
    rw [map_range_getD_map]
    have e3 : lams.map (sum ∘ fun lam => ((trlF (Tuple.single lam)).map
        (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr).map
          (Expr.rename θ)) = (lams.map fun lam => toExprL (N.tupleRep A π
            (dir (Tuple.single lam)) [] (Tuple.single lam.1)) (trlF (Tuple.single lam))).map
              (Expr.rename θ) := by
      simp only [List.map_map]
      refine List.map_congr_left fun lam _ => ?_
      simp only [Function.comp_apply, toExprL, rename_sum]
    rw [e3, sizeList_rename_map]
    have h1 := sizeList_map_le lams (fun lam => toExprL (N.tupleRep A π
      (dir (Tuple.single lam)) [] (Tuple.single lam.1)) (trlF (Tuple.single lam))) (4 * B)
      fun lam _ => by
        have h2 := size_toExprL_le (N.tupleRep A π (dir (Tuple.single lam)) []
          (Tuple.single lam.1)) (htrl (Tuple.single lam))
        have h3 : (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).size ≤ Smax :=
          hS (Tuple.single lam)
        omega
    have h2 := Nat.mul_le_mul_right (4 * B) hΛ'
    have h3 : B * (4 * B) = 4 * B ^ 2 := by ring
    omega
  have eT : N.targetExpr.rename θ = mul (prod ((phiPs N).map (Expr.rename θ)))
      (prod (((enum E).map Network.wireTab).map (Expr.rename θ))) := by
    simp only [Network.targetExpr, Expr.rename, Network.phiExpr, Network.wireExpr,
      Expr.renameList_eq_map, phiPs]
  have eF : (flatExprL N A π w dir trlF tus).rename θ = sum ((tus.map fun lam =>
      toExprL (N.tupleRep A π (dir lam) [] fun p => (lam p).1) (trlF lam)).map
        (Expr.rename θ)) := by
    rw [flatExprL, rename_sum]
  rw [eT, eF]
  exact key

/-- **The terminal expansion, with the list named** (`terminal_core` on explicit
enumerations). -/
@[blueprint "uni:mt2-terminal-core"
  (statement := /-- \textbf{The derivation of the terminal expansion, with the list named}
    (\texttt{terminal\_core} on explicit enumerations): there is a polynomially bounded $p$ such
    that the generator at $\theta=\mathrm{id}$ realizes the library's judgement, with the flat
    expression over the given enumerations, with cost $p(B)$. -/)]
theorem LRealizes.terminal_core : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] (N : Network U V E) (d ℓ : ℕ)
    (A : Atlas.Atlas N.toBigraph d ℓ) (os : List A.Orbit), Uniform.Side.IsEnum os →
    ∀ (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (lams : List ↥(A.globalIndex w)), Uniform.Side.IsEnum lams →
    ∀ (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
    (rlF : ∀ (_ : ↥(A.globalIndex w)) (ω : A.Orbit), List (OrbitRec (A.orbitDim ω))),
    (∀ lam ω, Uniform.Side.IsEnumOf
      (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)) (rlF lam ω)) →
    ∀ (rhosF : ∀ lam : ↥(A.globalIndex w), List ↥(A.records (dir (Tuple.single lam)) lam.1)),
    (∀ lam, Uniform.Side.IsEnum (rhosF lam)) →
    ∀ (trlF : ∀ lam : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length,
      List ↥(A.tupleRecords (dir lam) fun p => (lam p).1)),
    (∀ lam, Uniform.Side.IsEnum (trlF lam)) →
    ∀ (tus : List (Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)),
    Uniform.Side.IsEnum tus → ∀ (Smax c B : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) →
    (∀ lam, (N.tupleRep A π (dir lam) [] (fun p => (lam p).1)).size ≤ Smax) → 8 ≤ c →
    2 ^ 2 ^ (d + 1) ≤ B → Fintype.card ↥(A.globalIndex w) + 1 ≤ B → Smax + 2 ≤ B →
    A.numCells + 1 ≤ B → N.targetExpr.size + 2 ≤ B →
    LRealizes (L.term.genR id N A π w os lams dir rlF rhosF trlF tus) H c (p B)
      ([] ⟹ᶜ [.eq N.targetExpr (flatExprL N A π w dir trlF tus)]) := by
  have hp : Order.PolyBdd fun B => termCost (80 * B ^ 5) :=
    polyBdd_comp termCost_polyBdd ((Order.PolyBdd.const 80).mul (Order.PolyBdd.id.pow 5))
  refine ⟨_, hp, fun U V E _ _ _ _ _ _ _ _ _ N d ℓ A os hos π w lams hlams dir rlF hrl rhosF
    hrhos trlF htrl tus htus Smax c B H hπ hw hS hc hT hΛ hSm hNc hP => ?_⟩
  have h := LRealizes.terminal_core_rename N A hos π w hlams dir hrl hrhos htrl htus id (H := H)
    hπ hw hS hc hT hΛ hSm hNc hP
  rwa [rename_id', rename_id'] at h

example : type_of% @terminal_core.{u₁, u₂, u₃} := by
  obtain ⟨p, hp, h⟩ := LRealizes.terminal_core.{u₁, u₂, u₃}
  refine ⟨p, hp, fun U V E _ _ _ _ _ _ _ _ _ N d L A _ π w _ _ dir iR iRec Smax c B H hπ hw hS hc
    hT hΛ hSm hNc hP => ?_⟩
  have h' := h U V E N d L A (enum A.Orbit) (isEnum_enum _) π w (enum _) (isEnum_enum _) dir
    (fun lam ω => (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)).toList)
    (fun lam ω => isEnumOf_toList _) (fun lam => enum _) (fun lam => isEnum_enum _)
    (fun lam => enum _) (fun lam => isEnum_enum _) (enum _) (isEnum_enum _) Smax c B H hπ hw hS
    hc hT hΛ hSm hNc hP
  rw [flatExprL_enum] at h'
  exact h'.derives

end TermSemantic

end Certified

end TC0SubExp
