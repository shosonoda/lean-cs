import TC0SubExp.Uniform.Cert.Terminal
import TC0SubExp.Uniform.Cert.TerminalSumCert

/-!
# The certificate of the terminal expansion on the data of an atlas (stage U5, part MT2)

The generator of `lem:terminal` (`L.term.genR`, `Uniform/Cert/TerminalSum2.lean`), renamed along
a map `θ x` of the endpoint bits to a coded type, is a polynomial-time function of first-order
data, in every `PolyTimeCertFOModel` with bounded folds and integer division. The typed data
enter as first-order functions with equations (the form of `L.orb.genR_polyTime`): the data of
the orbit-labelled decomposition exactly as there, and the images of the data of the leaves and
of the summands of the flat expression. The side conditions of the list form (nonempty factor
lists, the numbers of terms of the expansions) are proved here from the enumerations.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO Atlas Kernel Lift
open _root_.TC0SubExp.Cert.Expr

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-- **Certificate of the generator of `lem:terminal` on the data of an atlas.** -/
@[blueprint "uni:mt2-term-gen-r-poly-time"
  (statement := /-- \textbf{Certificate of the generator of the terminal expansion of an
    atlas.} In a model with bounded folds and integer division, for families of networks with
    atlases, adapted permutations, cutoffs, directions and explicit enumerations (of the orbits,
    the index set, the records of every orbit and index, the tuples of length one and their
    records) and maps $\theta_x$ of the endpoint bits to a coded type: if the data of the
    orbit-labelled decomposition are given as in its certificate and the images of the renamed
    predicate tables, of the data of every leaf and of the summands of the flat expression are
    given by polynomial-time first-order functions (with equations), the generator renamed along
    $\theta_x$ is polynomial-time. -/)]
theorem L.term.genR_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold] {U V E : α → Type}
    [∀ x, Fintype (U x)] [∀ x, FinEnum (U x)] [∀ x, Fintype (V x)] [∀ x, FinEnum (V x)]
    [∀ x, Fintype (E x)] [∀ x, FinEnum (E x)] [∀ x, DecidableEq (E x)]
    [∀ x, DecidableEq (U x)] [∀ x, DecidableEq (V x)] {d ℓ : α → ℕ}
    (N : ∀ x, Network (U x) (V x) (E x)) (A : ∀ x, Atlas.Atlas (N x).toBigraph (d x) (ℓ x))
    (π : α → (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (w : ∀ x, (A x).Orbit → ℕ) (os : ∀ x, List (A x).Orbit)
    (hos : ∀ x, Uniform.Side.IsEnum (os x)) (lams : ∀ x, List ↥((A x).globalIndex (w x)))
    (hlams : ∀ x, Uniform.Side.IsEnum (lams x))
    (dir : ∀ x, Tuple ((A x).globalIndex (w x)) ([] : List (Finset (E x ⊕ E x))).length →
      Fin (d x))
    (rlF : ∀ x (_ : ↥((A x).globalIndex (w x))) (ω : (A x).Orbit),
      List (OrbitRec ((A x).orbitDim ω)))
    (hrl : ∀ x lam ω, Uniform.Side.IsEnumOf
      (orbitRecs (ω.signature.dirIndex (dir x (Tuple.single lam))) (lam.1 ω)) (rlF x lam ω))
    (rhosF : ∀ x (lam : ↥((A x).globalIndex (w x))),
      List ↥((A x).records (dir x (Tuple.single lam)) lam.1))
    (hrhos : ∀ x lam, Uniform.Side.IsEnum (rhosF x lam))
    (trlF : ∀ x (lam : Tuple ((A x).globalIndex (w x)) ([] : List (Finset (E x ⊕ E x))).length),
      List ↥((A x).tupleRecords (dir x lam) fun p => (lam p).1))
    (tus : ∀ x, List (Tuple ((A x).globalIndex (w x)) ([] : List (Finset (E x ⊕ E x))).length))
    (θ : ∀ x, E x ⊕ E x → W)
    {eF : α → List (W × W)}
    (heF : ∀ x, (enum (E x)).map (fun e => (θ x (.inl e), θ x (.inr e))) = eF x)
    {GF : α → List (List (W × W))}
    (hGF : ∀ x, (os x).map (fun ω => ((A x).orbitWires ω).map
      fun e => (θ x (.inl e), θ x (.inr e))) = GF x)
    {XF : α → List (List W)} (hXF : ∀ x, (os x).map (fun ω => ((A x).orbitVars ω).map (θ x)) =
      XF x)
    {SF : α → List ℤ} (hSF : ∀ x, (os x).map (A x).orbitSign = SF x)
    {gF : α → ℤ} (hgF : ∀ x, (A x).globalSign = gF x)
    {TF : α → List (List (List ℤ))}
    (hTF : ∀ x j (hj : j < (os x).length), ((TF x).getD j []).length =
        (Uniform.Side.tagIndexList ((A x).orbitDim (os x)[j]) (w x (os x)[j])).length ∧
      ∀ i (hi : i < (Uniform.Side.tagIndexList ((A x).orbitDim (os x)[j])
          (w x (os x)[j])).length),
        (((TF x).getD j []).getD i []).length = 2 ^ ((A x).orbitVars (os x)[j]).length ∧
        ∀ σ : E x ⊕ E x → Bool, tagCoeff ((A x).orbitDim (os x)[j])
          ((A x).rowLabel (os x)[j] (endU σ)) ((A x).colLabel (os x)[j] (endV σ))
          (Uniform.Side.tagIndexList ((A x).orbitDim (os x)[j]) (w x (os x)[j]))[i]
          = tabFun ((A x).orbitVars (os x)[j]).length (((TF x).getD j []).getD i [])
            (((A x).orbitVars (os x)[j]).map σ))
    {PF : α → List (FExpr W)}
    (hPF : ∀ x, ((phiPs (N x)).map (Expr.rename (θ x))).map ofExpr = PF x)
    {BF : α → List (List (List (FExpr W)))}
    (hBF : ∀ x, ((lams x).map fun lam => (phiBs (N x) (A x) (dir x (Tuple.single lam))).map
      (List.map (Expr.rename (θ x)))).map (List.map (List.map ofExpr)) = BF x)
    {XbF : α → List (List (List W))}
    (hXbF : ∀ x, ((lams x).map fun lam => ((List.finRange (ℓ x)).map fun g =>
      Layout.blockVars ((A x).physLayout (dir x (Tuple.single lam))) g).map (List.map (θ x))) =
        XbF x)
    {AF : α → List (List (FExpr W))}
    (hAF : ∀ x, ((lams x).map fun lam => ((os x).map fun ω =>
      (A x).orbitCoeffExpr ω (lam.1 ω)).map (Expr.rename (θ x))).map (List.map ofExpr) = AF x)
    {SgF : α → List (List (List ℤ))}
    (hSgF : ∀ x, ((lams x).map fun lam =>
      ceSgs (A x) (π x) (dir x (Tuple.single lam)) (os x) (rlF x lam)) = SgF x)
    {HF : α → List (List (List (List (FExpr W))))}
    (hHF : ∀ x, ((lams x).map fun lam => (ceHs (A x) (π x) (dir x (Tuple.single lam)) lam.1 (os x)
      (rlF x lam)).map (List.map (List.map (Expr.rename (θ x))))).map
        (List.map (List.map (List.map ofExpr))) = HF x)
    {KF : α → List (List (List ℕ))}
    (hKF : ∀ x, ((lams x).map fun lam => ceKs (A x) (dir x (Tuple.single lam)) lam.1 (os x)
      (rlF x lam) (rhosF x lam)) = KF x)
    {TbF : α → List (List (List (FExpr W)))}
    (hTbF : ∀ x, ((lams x).map fun lam => leafTbs (θ x) (N x) (A x) (π x)
      (dir x (Tuple.single lam)) lam.1 (rhosF x lam)).map (List.map (List.map ofExpr)) = TbF x)
    {TrF : α → List (List (FExpr W))}
    (hTrF : ∀ x, ((lams x).map fun lam => ((trlF x (Tuple.single lam)).map
      ((N x).tupleRep (A x) (π x) (dir x (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr).map
        (Expr.rename (θ x))).map (List.map ofExpr) = TrF x)
    {TtF : α → List (FExpr W)}
    (hTtF : ∀ x, (((tus x).map fun lam => toExprL ((N x).tupleRep (A x) (π x) (dir x lam) []
      fun p => (lam p).1) (trlF x lam)).map (Expr.rename (θ x))).map ofExpr = TtF x)
    (heP : PolyTime eF) (hGP : PolyTime GF) (hXP : PolyTime XF) (hSP : PolyTime SF)
    (hgP : PolyTime gF) (hTP : PolyTime TF) (hPP : PolyTime PF) (hBP : PolyTime BF)
    (hXbP : PolyTime XbF) (hAP : PolyTime AF) (hSgP : PolyTime SgF) (hHP : PolyTime HF)
    (hℓ : PolyTime ℓ) (hKP : PolyTime KF) (hTbP : PolyTime TbF) (hTrP : PolyTime TrF)
    (hTtP : PolyTime TtF) :
    PolyTime fun x => L.term.genR (θ x) (N x) (A x) (π x) (w x) (os x) (lams x) (dir x)
      (rlF x) (rhosF x) (trlF x) (tus x) := by
  unfold L.term.genR
  refine L.termList.gen_polyTime ?ws ?gs ?Xs (hSP.congr fun x => (hSF x).symm)
    (hgP.congr fun x => (hgF x).symm) ?Ls (hPP.congr fun x => (hPF x).symm)
    (hBP.congr fun x => (hBF x).symm) (hXbP.congr fun x => (hXbF x).symm)
    (hAP.congr fun x => (hAF x).symm) (hSgP.congr fun x => (hSgF x).symm)
    (hHP.congr fun x => (hHF x).symm) hℓ (hKP.congr fun x => (hKF x).symm)
    (hTbP.congr fun x => (hTbF x).symm) (hTrP.congr fun x => (hTrF x).symm)
    (hTtP.congr fun x => (hTtF x).symm) ?ne ?lenO ?len
  case ws =>
    refine (by fun_prop : PolyTime fun x => (eF x).map wirePairF).congr fun x => ?_
    rw [img_wires_rename, heF]
  case gs =>
    refine (by fun_prop : PolyTime fun x => (GF x).map (List.map wirePairF)).congr fun x => ?_
    rw [← hGF, Atlas.Atlas.orbGs]
    simp only [List.map_map]
    exact List.map_congr_left fun ω _ => (img_wires_rename (θ x) _).symm
  case Xs =>
    refine hXP.congr fun x => ?_
    rw [← hXF, List.map_map]
    rfl
  case Ls =>
    refine (by fun_prop : PolyTime fun x => (List.range (XF x).length).map
      fun j => ((TF x).getD j []).map (FExpr.tab ((XF x).getD j []))).congr fun x => ?_
    exact (img_orbLs_rename (A x) (w x) (os x) (θ x) (hXF x) (hTF x)).symm
  case ne =>
    intro x B hB
    obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hB'
    simpa using Atlas.Atlas.tagIndexList_ne_nil ((A x).orbitDim ω) (w x ω)
  case lenO =>
    intro x
    have h := (Atlas.Atlas.perm_choices_orbLs (A x) (hos x) (w x)
      (isEnumOf_map_val (hlams x))).length_eq
    rw [choices_map, List.length_map, List.length_map]
    simp only [List.length_map, Atlas.Atlas.orbTs] at h ⊢
    omega
  case len =>
    intro x i hi
    by_cases hi' : i < (lams x).length
    · rw [getD_map_of_lt _ hi', getD_map_of_lt _ hi', getD_map_of_lt _ hi']
      have h := (perm_choices_ce (θ x) (A x) (π x) (dir x (Tuple.single (lams x)[i]))
        (lams x)[i].1 (hos x) (hrl x (lams x)[i]) (hrhos x (lams x)[i])).length_eq
      simp only [List.length_map, List.length_range] at h
      omega
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      exact absurd rfl hi

end Certified

end TC0SubExp
