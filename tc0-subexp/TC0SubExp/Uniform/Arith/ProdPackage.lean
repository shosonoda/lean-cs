import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.ProdPackage
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.SumLaws
import TC0SubExp.Uniform.Arith.ModLaws
import TC0SubExp.Uniform.Arith.ModLawsOrder
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsRing
import TC0SubExp.Uniform.Arith.MulLawsSigned
import TC0SubExp.Uniform.Arith.MulLaws
import TC0SubExp.Uniform.Arith.ProdLawsRes
import TC0SubExp.Uniform.Arith.ProdLawsRecon
import TC0SubExp.Uniform.Arith.ProdLawsMulAux
import TC0SubExp.Uniform.Arith.ProdLawsMulRes
import TC0SubExp.Uniform.Arith.ProdLawsMul

/-!
# The derivations of `ArithImpl/ProdPackage.lean` named

The twin of `TC0SubExp/ArithImpl/ProdPackage.lean`: for every statement that produces a derivation,
in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it. Skeleton written by
`script/genpack2.py`; every pack is proved (the proof of the library after renaming), with these
changes of form:

* `prodPkg_fac_cons` (a conjunction): one generator into pairs, `prodPkg_fac_cons.gen`.
* `prodPkg_pad_list` and `prodPkg_succ_list`: the library proofs generalize the two standard bases
  after stating their properties; a generator cannot mention generalized variables, so the proofs
  are cores over two arbitrary bases (`prodPkg_pad_core.pack`, `prodPkg_succ_core.pack`), which
  the packs instantiate at the standard bases. The horizon of the hypotheses on the factors is a
  function of the data (`max B (max (reconBits qs') (reconBits qs))`), not of the bound `k`.
* `prodLaws_realized`: the bundle, one constant and one generator per law.

The realized statements are relative to the generators of the earlier twins that they call.
-/

namespace TC0SubExp

universe u v

open Formula PTK

open ArithVar (input)

namespace ArithImpl

/-- The generator of `prodPkg_fac_cons`: the first `N - B` realizers (the sequents of `Z`) and
the rest (the sequents of `Zs`). -/
def prodPkg_fac_cons.gen {V : Type u} (Z : BitSeq V) (B N : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) × List (Derivation V) :=
  (π₁.take (BitSeq.zeroSeqs Z B N).length, π₁.drop (BitSeq.zeroSeqs Z B N).length)

/-- `prodPkg_fac_cons` with the generator named: a conjunction, realized by the two members of a
pair. -/
@[blueprint "uni:prodpkg-fac-cons-realized"
  (statement := /-- The statement `prodPkg\_fac\_cons` of the library with its derivations named:
    the two parts of the given list of realizers realize the two conjuncts. -/)]
theorem prodPkg_fac_cons_realizesEach {V : Type u} {π₁ : List (Derivation V)}
    {hyps : Set (Sequent V)} {Z : BitSeq V} {Zs : List (BitSeq V)} {B N d s : ℕ}
    (h : RealizesEach π₁ hyps d s (prodFacHyps (Z :: Zs) B N)) :
    RealizesEach (prodPkg_fac_cons.gen Z B N π₁).1 hyps d s (BitSeq.zeroSeqs Z B N) ∧
      RealizesEach (prodPkg_fac_cons.gen Z B N π₁).2 hyps d s (prodFacHyps Zs B N) := by
  have h' : RealizesEach π₁ hyps d s (BitSeq.zeroSeqs Z B N ++ prodFacHyps Zs B N) := by
    simpa [prodFacHyps, List.flatMap_cons] using h
  exact ⟨h'.left, h'.right⟩

/-- The statement of the library, `prodPkg_fac_cons`, from the realized form. -/
theorem prodPkg_fac_cons' : type_of% @TC0SubExp.ArithImpl.prodPkg_fac_cons.{u} := by
  intro V hyps Z Zs B N d s h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ⟨(prodPkg_fac_cons_realizesEach h').1.derivesEach,
    (prodPkg_fac_cons_realizesEach h').2.derivesEach⟩

/-- `prodPkg_magList_fac` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack without
a constant: the formula `⊥` from `B` on, one line per sequent. -/
def prodPkg_magList_fac.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (Fin m → Interface V B) → ℕ →
         List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {m B : ℕ} [DecidableEq V] (xs : Fin m → Interface V B)
        (N : ℕ),
          RealizesEach (ρ V m B xs N) hyps 1 2 (prodFacHyps (magList xs) B N)} :=
  ⟨fun V _ m B xs N => (magList xs).flatMap fun _ =>
      (List.range' B (N - B)).map fun _ => rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ []),
    by
      intro V hyps m B _ xs N
      refine realizesEach_flatMap (magList xs) fun Y hY => ?_
      refine RealizesEach.zeroSeqs fun i hi _ => ?_
      obtain ⟨t, rfl⟩ := mem_magList.1 hY
      rw [magSeq_of_le (xs t) hi]
      exact Realizes.bot_nil⟩

/-- The generator of `prodPkg_magList_fac.pack`. -/
def prodPkg_magList_fac.gen (V : Type u) [DecidableEq V] (m B : ℕ) (xs : Fin m → Interface V B)
    (N : ℕ) :
    List (Derivation V) :=
  (prodPkg_magList_fac.pack).1 V m B xs N

/-- `prodPkg_magList_fac` with the generator named. -/
@[blueprint "uni:prodpkg-maglist-fac-realized"
  (statement := /-- The statement `prodPkg\_magList\_fac` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem prodPkg_magList_fac_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {m B : ℕ} [DecidableEq V] (xs : Fin m → Interface V B)
      (N : ℕ),
        RealizesEach (prodPkg_magList_fac.gen V m B xs N) hyps 1 2 (prodFacHyps (magList xs) B N) :=
  (prodPkg_magList_fac.pack).2

/-- The statement of the library, `prodPkg_magList_fac`, from the pack. -/
theorem prodPkg_magList_fac' : type_of% @TC0SubExp.ArithImpl.prodPkg_magList_fac.{u} := by
  classical
  intro V hyps m B xs N
  exact ((prodPkg_magList_fac_realizesEach) xs N).derivesEach

/-- `prodI_can_derives` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming (the disjunction rule over
the indices of the magnitude bits). -/
def prodI_can.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (Fin m → Interface V B) →
         Derivation V //
      ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin m → Interface V B) (k M e : ℕ),
        m + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          Realizes (ρ V m B xs) hyps (e + 38) (c * ((k + 1) * (M + 1)) ^ c) (prodI xs).canSeq} :=
  ⟨_, by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} _ hyps xs k M e hk hx hxd =>
      Realizes.mono_bounds ?core le_rfl (hc k M)⟩
    case core =>
      have hu := prodPkg_size_depth_prodI (k := k) (by omega) (by omega) hx hxd
      have h1 := Cert.size_eq_sign_add_mags (prodI xs)
      have h2 := Cert.depth_eq_max_sign_mags (prodI xs)
      have hpos := Formula.size_pos (prodI xs).sign
      have hss : (prodI xs).sign.size ≤ prodPkgISize k M := by omega
      have hsd : (prodI xs).sign.depth ≤ e + 35 := by omega
      have hmags : (List.finRange (m * B + 1)).map (prodI xs).mag = (prodI xs).mags :=
        List.ofFn_eq_map.symm
      have hor0 := Realizes.orL_uniform (hyps := hyps) (Γ := []) (Δ := (prodI xs).mags)
        (d := e + 35) (List.finRange (m * B + 1)) (g := (prodI xs).mag) (m := k * k + 1)
        (N := 2 * prodPkgISize k M)
        (fun i _ => by
          have hA : (prodI xs).mag i ∈ (prodI xs).mags := List.mem_ofFn.2 ⟨i, rfl⟩
          have hAs := size_le_sizeList hA
          have hAd := depth_le_depthList hA
          have a0 : Realizes _ hyps (e + 35) (2 * prodPkgISize k M + 1)
              ([(prodI xs).mag i] ⟹ [(prodI xs).mag i]) :=
            (Realizes.ax _).mono_bounds (by omega) (by omega)
          exact a0.weaken_le (L := 2 * prodPkgISize k M) (List.Subset.refl _)
            (List.cons_subset.2 ⟨hA, List.nil_subset _⟩) (by seq_arith) (by seq_arith))
        (by
          rw [List.length_finRange]
          exact Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega)))
        (by rw [hmags]; seq_arith) (by rw [hmags]; seq_arith)
      rw [hmags] at hor0
      have hand := Realizes.and_elim_le (hyps := hyps)
        (A := Formula.or (prodI xs).mags)
        (As := [tallyBit (signList xs) 0, Formula.or (prodI xs).mags])
        (N := prodPkgISize k M) (by simp) hsd hss
      have fin : Realizes _ hyps (e + 38) _ (prodI xs).canSeq :=
        (hand.cut_append_le (Γ₁ := [(prodI xs).sign]) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := (prodI xs).mags) hor0).mono_depth
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodI_can.pack`. -/
def prodI_can.gen (V : Type u) [DecidableEq V] (m B : ℕ) (xs : Fin m → Interface V B) :
    Derivation V :=
  (prodI_can.pack).1 V m B xs

/-- `prodI_can_derives` with the generator named. -/
@[blueprint "uni:prodi-can-realized"
  (statement := /-- The statement `prodI\_can\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem prodI_can_realizes :
    ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin m → Interface V B) (k M e : ℕ),
      m + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        Realizes (prodI_can.gen V m B xs) hyps (e + 38) (c * ((k + 1) * (M + 1)) ^ c)
          (prodI xs).canSeq :=
  (prodI_can.pack).2

/-- The statement of the library, `prodI_can_derives`, from the pack. -/
theorem prodI_can' : type_of% @TC0SubExp.ArithImpl.prodI_can_derives.{u} := by
  classical
  obtain ⟨c, hc⟩ := prodI_can_realizes
  refine ⟨c, ?_⟩
  intro V m B hyps xs k M e h1 h2 h3
  exact (hc hyps xs k M e h1 h2 h3).derives

/-- `prodCanLaw_derivable` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def prodCanLaw.pack :
    {ρ : (m : ℕ) → (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodCanLaw
                 m B))) //
      ∃ c : ℕ, ∀ (m B : ℕ),
        1 ≤ B →
          ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
            ArithTemplates).prodCanLaw m B).Realized
            (ρ m B) prodD₀ (c * (m + B) ^ c)} :=
  ⟨_, by
    obtain ⟨c₁, h₁⟩ := prodI_can_realizes.{0}
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
    case main =>
      obtain ⟨k, hk⟩ : ∃ k, k = m + B := ⟨_, rfl⟩
      rw [← hk]
      refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
      have key := h₁
        {H | H ∈ ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
          ArithTemplates).prodCanLaw m B).hyps}
        (fun t : Fin m => (input t : Interface (ArithVar m B) B)) k (k + 1) 0 (by omega)
        (fun t => (depth_size_input t).2.le.trans (by omega)) (fun t => (depth_size_input t).1.le)
      have fin := Law.Realized.of_concl_eq
        ((RealizesEach.single key).mono_depth (d' := prodD₀) (by decide)) (prodCanLaw_concl m B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `prodCanLaw.pack`. -/
def prodCanLaw.gen (m B : ℕ) :
    List (Derivation (lawVarOf ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
      ArithTemplates).prodCanLaw m B))) :=
  (prodCanLaw.pack).1 m B

/-- `prodCanLaw_derivable` with the generator named. -/
@[blueprint "uni:prodcanlaw-realized"
  (statement := /-- The statement `prodCanLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem prodCanLaw_realized :
    ∃ c : ℕ, ∀ (m B : ℕ),
      1 ≤ B →
        ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
          ArithTemplates).prodCanLaw m B).Realized
          (prodCanLaw.gen m B) prodD₀ (c * (m + B) ^ c) :=
  (prodCanLaw.pack).2

/-- The statement of the library, `prodCanLaw_derivable`, from the pack. -/
theorem prodCanLaw' : type_of% @TC0SubExp.ArithImpl.prodCanLaw_derivable := by
  obtain ⟨c, hc⟩ := prodCanLaw_realized
  refine ⟨c, ?_⟩
  intro m B h1
  exact (hc m B h1).derivable

/-- The core of `prodPkg_pad_list_derivesEach` (`ArithImpl/ProdPackage.lean`), for two arbitrary
bases `qs`, `qs'` with the properties of the standard bases that the proof uses: the library proof
generalizes the two bases after stating these properties, and a generator cannot mention the
generalized variables. The horizon of the hypotheses on the factors is
`max B (max (reconBits qs') (reconBits qs))` (a function of the data) instead of the library's
`prodPkgParam k + k` (a function of the bound `k`). -/
def prodPkg_pad_core.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List (BitSeq V) → ℕ → ℕ → List ℕ → List ℕ →
         (ℕ → List (Derivation V)) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (Zs : List (BitSeq V)) (B B' k M e : ℕ) (qs qs' : List ℕ),
        B ≤ B' → Zs.length + B' ≤ k → (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (∀ N, RealizesEach (π₁ N) hyps 1 2 (prodFacHyps Zs B N)) →
        CRT.IsBasis qs → CRT.IsBasis qs' → reconParam qs ≤ prodPkgParam k →
        reconParam qs' ≤ prodPkgParam k → reconBits qs ≤ prodPkgParam k →
        reconBits qs' ≤ prodPkgParam k → Zs.length * B + 1 + 1 < reconBits qs →
        Zs.length * B' + 1 + 1 < reconBits qs' → 2 ^ (Zs.length * B + 1) ≤ qs.prod →
        2 ^ (Zs.length * B + 1) ≤ qs'.prod →
        BitSeq.Bounded (prodMagW qs' B' Zs) (Zs.length * B' + 1) (prodPkgBitSize k M) (e + 32) →
          RealizesEach (ρ V Zs B B' qs qs' π₁) hyps (e + 120) (c * ((k + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (BitSeq.take (Zs.length * B' + 1) (prodMagW qs' B' Zs))
              (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) (Zs.length * B' + 1))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := prodMagWidthLaw_realized.{u} hτ
    obtain ⟨c₂, h₂⟩ := prodMagBasisLaw_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := prodMagHighLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps Zs B B' k M e qs qs' hBB hk
      hbd hfac hqs hqs' hR hR' hn hn' hlt hlt' hQ hQ' bP =>
      RealizesEach.mono_bounds ?core le_rfl (hc k M)⟩
    case core =>
      have hℓ : Zs.length ≤ k := by omega
      have hmB : Zs.length * B ≤ Zs.length * B' := Nat.mul_le_mul_left _ hBB
      have hBk : B ≤ k := by omega
      have hN₀ : max B (max (reconBits qs') (reconBits qs)) ≤ prodPkgParam k + k := by omega
      have fac : RealizesEach _ hyps (e + 120) 2
          (prodFacHyps Zs B (max B (max (reconBits qs') (reconBits qs)))) :=
        (hfac _).mono_depth
      have fac' : RealizesEach _ hyps (e + 120) 2 (prodFacHyps Zs B B') := (hfac B').mono_depth
      have s1 : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs' B' Zs) (prodMagW qs' B Zs) (reconBits qs')) :=
        ((h₁ qs' B B' Zs M e hqs' hBB (fun Y hY i _ => hbd Y hY i)).of_le le_rfl
          (polyBound_mono (n' := prodPkgParam k + 2 * k) (by omega) le_rfl)).apply
          (D := e + 120) (r := k * k) (by omega)
          ((prodPkg_length_prodMagWidthLaw_hyps _ _ _ _ hℓ).trans
            (Nat.mul_le_mul_left _ (by omega))) fac'
      have s2 : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs' B Zs) (prodMagW qs B Zs)
            (max (reconBits qs') (reconBits qs))) :=
        ((h₂ qs' qs B B Zs (max B (max (reconBits qs') (reconBits qs))) M e hqs' hqs hQ' hQ le_rfl
          le_rfl hbd).of_le le_rfl
          (polyBound_mono (n' := 2 * prodPkgParam k + 2 * k) (by omega) le_rfl)).apply
          (D := e + 120) (r := k * (prodPkgParam k + k)) (by omega)
          ((prodPkg_length_prodMagBasisLaw_hyps _ _ _ _ _ _ hℓ).trans
            (Nat.mul_le_mul_left _ hN₀)) fac
      have s3 : RealizesEach _ hyps (e + 120) _
          (BitSeq.zeroSeqs (prodMagW qs' B Zs) (Zs.length * B + 1) (reconBits qs')) :=
        ((h₃ qs' B B Zs (max B (max (reconBits qs') (reconBits qs))) M e hqs' hQ' le_rfl
          (by omega) hbd).of_le le_rfl
          (polyBound_mono (n' := prodPkgParam k + 2 * k) (by omega) le_rfl)).apply
          (D := e + 120) (r := k * (prodPkgParam k + k)) (by omega)
          ((prodPkg_length_prodMagHighLaw_hyps _ _ _ _ _ hℓ).trans
            (Nat.mul_le_mul_left _ hN₀)) fac
      have E1 : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs' B' Zs) (prodMagW qs B Zs) (Zs.length * B + 1)) :=
        (s1.eqSeqs_mono (by omega)).eqSeqs_trans (s2.eqSeqs_mono (by omega))
      have Z1 : RealizesEach _ hyps (e + 120) _
          (BitSeq.zeroSeqs (prodMagW qs' B' Zs) (Zs.length * B + 1) (Zs.length * B' + 1)) :=
        (s1.eqSeqs_mono (n' := Zs.length * B' + 1) (by omega)).zeroSeqs_of_eqSeqs_zeroSeqs
          (s3.zeroSeqs_mono le_rfl (by omega))
      have fin : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs (BitSeq.take (Zs.length * B' + 1) (prodMagW qs' B' Zs))
            (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) (Zs.length * B' + 1)) :=
        RealizesEach.eqSeqs_split (W := Zs.length * B + 1)
          (fun i hi hiW => (E1.eqSeqs_bit hiW).iffSeqs_congr (prodPkg_take_of_lt _ hi).symm
            (prodPkg_take_of_lt _ hiW).symm)
          (fun i hi hWi => RealizesEach.iffSeqs_of_false (M := prodPkgBitSize k M + 1)
            ((Z1.zeroSeqs_bit hWi hi).zero_congr (prodPkg_take_of_lt _ hi).symm)
            ((Realizes.bot_nil.mono_depth (d' := e + 120)).zero_congr
              (prodPkg_take_of_le _ hWi).symm)
            (by rw [prodPkg_take_of_lt _ hi]; exact bdd_mono (bP i hi))
            (by rw [prodPkg_take_of_le _ hWi]; exact ⟨by simp, by simp⟩))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodPkg_pad_core.pack`. -/
def prodPkg_pad_core.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (Zs : List (BitSeq V)) (B B' : ℕ) (qs qs' : List ℕ) (π₁ : ℕ → List (Derivation V)) :
    List (Derivation V) :=
  (prodPkg_pad_core.pack τ κ).1 V Zs B B' qs qs' π₁

/-- `prodPkg_pad_core.pack` with the generator named. -/
theorem prodPkg_pad_core_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (Zs : List (BitSeq V)) (B B' k M e : ℕ) (qs qs' : List ℕ),
      B ≤ B' → Zs.length + B' ≤ k → (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (∀ N, RealizesEach (π₁ N) hyps 1 2 (prodFacHyps Zs B N)) →
      CRT.IsBasis qs → CRT.IsBasis qs' → reconParam qs ≤ prodPkgParam k →
      reconParam qs' ≤ prodPkgParam k → reconBits qs ≤ prodPkgParam k →
      reconBits qs' ≤ prodPkgParam k → Zs.length * B + 1 + 1 < reconBits qs →
      Zs.length * B' + 1 + 1 < reconBits qs' → 2 ^ (Zs.length * B + 1) ≤ qs.prod →
      2 ^ (Zs.length * B + 1) ≤ qs'.prod →
      BitSeq.Bounded (prodMagW qs' B' Zs) (Zs.length * B' + 1) (prodPkgBitSize k M) (e + 32) →
        RealizesEach (prodPkg_pad_core.gen τ κ V Zs B B' qs qs' π₁) hyps (e + 120)
          (c * ((k + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (BitSeq.take (Zs.length * B' + 1) (prodMagW qs' B' Zs))
            (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) (Zs.length * B' + 1)) :=
  (prodPkg_pad_core.pack τ κ).2 hτ hκ

/-- `prodPkg_pad_list_derivesEach` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack
with a constant in front. The proof instantiates `prodPkg_pad_core.pack` at the standard bases. -/
def prodPkg_pad_list.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List (BitSeq V) → ℕ → ℕ → ℕ → (ℕ → List (Derivation V)) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (Zs : List (BitSeq V)) (m B B' k M e : ℕ),
        Zs.length = m → B ≤ B' → m + B' ≤ k → (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (∀ N, RealizesEach (π₁ N) hyps 1 2 (prodFacHyps Zs B N)) →
          RealizesEach (ρ V Zs m B B' π₁) hyps (e + 120) (c * ((k + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (BitSeq.take (m * B' + 1) (prodMagW (CRT.crtPrimes (m * B' + 1)) B' Zs))
              (BitSeq.take (m * B + 1) (prodMagW (CRT.crtPrimes (m * B + 1)) B Zs)) (m * B' + 1))
    } :=
  ⟨fun V _ Zs m B B' π₁ => prodPkg_pad_core.gen τ κ V Zs B B' (CRT.crtPrimes (m * B + 1))
      (CRT.crtPrimes (m * B' + 1)) π₁, fun hτ hκ => by
    obtain ⟨c, hc⟩ := prodPkg_pad_core_realizesEach hτ hκ
    refine ⟨c, fun {V} π₁ _ hyps Zs m B B' k M e hlen hBB hk hbd hfac => ?_⟩
    have hℓ : Zs.length ≤ k := by omega
    have hN' : m * B' + 1 ≤ k * k + 1 :=
      Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega))
    have hN : m * B + 1 ≤ k * k + 1 :=
      hN'.trans' (Nat.succ_le_succ (Nat.mul_le_mul_left _ hBB))
    have hQ : 2 ^ (m * B + 1) ≤ (CRT.crtPrimes (m * B + 1)).prod :=
      (CRT.two_pow_lt_crtMod _).le
    have hQ' : 2 ^ (m * B + 1) ≤ (CRT.crtPrimes (m * B' + 1)).prod :=
      (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (Nat.mul_le_mul_left _ hBB))).trans
        (CRT.two_pow_lt_crtMod _).le
    have bP := prodPkg_bounded_prodMagW (W := B') hN' hℓ (by omega) hbd (m * B' + 1)
    subst hlen
    exact hc hyps Zs B B' k M e _ _ hBB hk hbd hfac (CRT.isBasis_crtPrimes _)
      (CRT.isBasis_crtPrimes _) (prodPkg_reconParam_le hN) (prodPkg_reconParam_le hN')
      (prodPkg_reconBits_le hN) (prodPkg_reconBits_le hN') (lt_reconBits_crtPrimes _)
      (lt_reconBits_crtPrimes _) hQ hQ' bP⟩

/-- The generator of `prodPkg_pad_list.pack`. -/
def prodPkg_pad_list.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (Zs : List (BitSeq V)) (m B B' : ℕ) (π₁ : ℕ → List (Derivation V)) :
    List (Derivation V) :=
  (prodPkg_pad_list.pack τ κ).1 V Zs m B B' π₁

/-- `prodPkg_pad_list_derivesEach` with the generator named. -/
@[blueprint "uni:prodpkg-pad-list-realized"
  (statement := /-- The statement `prodPkg\_pad\_list\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodPkg_pad_list_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (Zs : List (BitSeq V)) (m B B' k M e : ℕ),
      Zs.length = m → B ≤ B' → m + B' ≤ k → (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (∀ N, RealizesEach (π₁ N) hyps 1 2 (prodFacHyps Zs B N)) →
        RealizesEach (prodPkg_pad_list.gen τ κ V Zs m B B' π₁) hyps (e + 120)
          (c * ((k + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (BitSeq.take (m * B' + 1) (prodMagW (CRT.crtPrimes (m * B' + 1)) B' Zs))
            (BitSeq.take (m * B + 1) (prodMagW (CRT.crtPrimes (m * B + 1)) B Zs)) (m * B' + 1)) :=
  (prodPkg_pad_list.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodPkg_pad_list_derivesEach`, from the pack. -/
theorem prodPkg_pad_list' : type_of% @TC0SubExp.ArithImpl.prodPkg_pad_list_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodPkg_pad_list_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps Zs m B B' k M e h1 h2 h3 h4 h5
  choose! π₁' h5' using fun u1 => (h5 u1).exists_realizesEach
  exact (hc hyps Zs m B B' k M e h1 h2 h3 h4 h5').derivesEach

/-- `prodPad_mag_derivesEach` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def prodPad_mag.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (B' : ℕ) → (Fin m → Interface V B) →
         B ≤ B' → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ),
        1 ≤ B → m + B' ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          RealizesEach (ρ V m B B' xs h) hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (magSeq (prodI fun t => (xs t).pad h)) (magSeq (prodI xs))
              (max (m * B' + 1) (m * B + 1)))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := prodPkg_pad_list_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B B'} _ hyps xs h k M e hB hk hx
      hxd => RealizesEach.mono_bounds ?core le_rfl (hc k M)⟩
    case core =>
      /-- The magnitude sequences are the truncations of the unsigned products of the list of
      the magnitude sequences (padding does not change the list); the factors are the formula
      $\bot$ from $B$ on. -/
      have hmax : max (m * B' + 1) (m * B + 1) = m * B' + 1 :=
        max_eq_left (Nat.succ_le_succ (Nat.mul_le_mul_left m h))
      have key := (h₁ hyps (magList xs) m B B' k (M + 1) (e + 1) (length_magList xs).1 h hk
        (prodPkg_magList_bdd hx hxd) (prodPkg_magList_fac_realizesEach xs)).mono_depth
        (d' := e + 124)
      have fin : RealizesEach _ hyps (e + 124) _
          (BitSeq.eqSeqs (magSeq (prodI fun t => (xs t).pad h)) (magSeq (prodI xs))
            (max (m * B' + 1) (m * B + 1))) := (by
        rw [hmax, magSeq_prodI, magSeq_prodI, (magList_pad xs h).1]
        exact key)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodPad_mag.pack`. -/
def prodPad_mag.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B B' : ℕ)
    (xs : Fin m → Interface V B) (h : B ≤ B') :
    List (Derivation V) :=
  (prodPad_mag.pack τ κ).1 V m B B' xs h

/-- `prodPad_mag_derivesEach` with the generator named. -/
@[blueprint "uni:prodpad-mag-realized"
  (statement := /-- The statement `prodPad\_mag\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodPad_mag_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ),
      1 ≤ B → m + B' ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        RealizesEach (prodPad_mag.gen τ κ V m B B' xs h) hyps (e + 124)
          (c * ((k + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (magSeq (prodI fun t => (xs t).pad h)) (magSeq (prodI xs))
            (max (m * B' + 1) (m * B + 1))) :=
  (prodPad_mag.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodPad_mag_derivesEach`, from the pack. -/
theorem prodPad_mag' : type_of% @TC0SubExp.ArithImpl.prodPad_mag_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodPad_mag_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V m B B' hyps xs h k M e h1 h2 h3 h4
  exact (hc hyps xs h k M e h1 h2 h3 h4).derivesEach

/-- `prodI_pad_derivesEach` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def prodI_pad.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (B' : ℕ) → (Fin m → Interface V B) →
         B ≤ B' → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ),
        1 ≤ B → m + B' ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          RealizesEach (ρ V m B B' xs h) hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
            (prodI (fun t => (xs t).pad h) ≐ prodI xs)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := prodPad_mag_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B B'} _ hyps xs h k M e hB hk hx
      hxd => RealizesEach.mono_bounds ?core le_rfl (hc k M)⟩
    case core =>
      /-- Notation: $l=\mathsf{Prod}_m(\mathrm{pad}\,\vec x)$, $r=\mathsf{Prod}_m(\vec x)$. The
      padded interfaces have size $\le M+k$ and depth $\le e+1$; $l$ and $r$ have size
      $\le S=\mathrm{prodPkgISize}(k,M+k)$ and depth $\le e+35$. -/
      have hmag := h₁ hyps xs h k M e hB hk hx hxd
      have hxp : ∀ t, ((xs t).pad h).size ≤ M + k := fun t => by
        have := hx t
        rw [Interface.size_pad]
        omega
      have hxpd : ∀ t, ((xs t).pad h).depth ≤ e + 1 := fun t =>
        (Interface.depth_pad_le (xs t) h).trans (by have := hxd t; omega)
      have hl := prodPkg_size_depth_prodI (k := k) (by omega) (by omega) hxp hxpd
      have hr := prodPkg_size_depth_prodI (k := k) (M := M + k) (e := e + 1) (by omega)
        (by omega) (fun t => (hx t).trans (by omega)) (fun t => (hxd t).trans (by omega))
      have hH : max (m * B' + 1) (m * B + 1) ≤ k * k + 1 :=
        max_le (Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega)))
          (Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega)))
      /-- The disjunctions of the magnitude bits of $l$ and of $r$ are equivalent. -/
      have hor := (mulPkg_or_mags_iff_realizesEach hl.1 hr.1 hl.2 hr.2
        (n := max (m * B' + 1) (m * B + 1))
        (le_max_left _ _) (le_max_right _ _) (D := e + 124) (by omega) hmag).mono_bounds le_rfl
        (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH) _)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH) _))
      /-- The sign bits: the same parity formula $p$, and the congruence of the sign bit. -/
      have hq := prodPkg_parity_bdd (e := e + 34) hr.1 (hr.2.trans (by omega))
      have hsign : RealizesEach _ hyps (e + 124) _
          (Formula.iffSeqs (prodI fun t => (xs t).pad h).sign (prodI xs).sign) :=
        Law.realizes_step_of_abstract (hτ _) _ mulSignedSignCongrLaw_valid (k := 3) (by decide) _
          (mulSignedSignCongrLaw_subst (tallyBit (signList xs) 0)
            (Formula.or (prodI fun t => (xs t).pad h).mags) (Formula.or (prodI xs).mags))
          (mulSignedSignCongr_atoms (S := prodPkgISize k (M + k)) (e := e + 35) (bdd_mono hq)
            hl.1 hr.1 (hl.2.trans (by omega)) (hr.2.trans (by omega)))
          (by omega) hor
      have fin := hsign.interface_eqSeqs hmag
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodI_pad.pack`. -/
def prodI_pad.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B B' : ℕ)
    (xs : Fin m → Interface V B) (h : B ≤ B') :
    List (Derivation V) :=
  (prodI_pad.pack τ κ).1 V m B B' xs h

/-- `prodI_pad_derivesEach` with the generator named. -/
@[blueprint "uni:prodi-pad-realized"
  (statement := /-- The statement `prodI\_pad\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodI_pad_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ),
      1 ≤ B → m + B' ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        RealizesEach (prodI_pad.gen τ κ V m B B' xs h) hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
          (prodI (fun t => (xs t).pad h) ≐ prodI xs) :=
  (prodI_pad.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodI_pad_derivesEach`, from the pack. -/
theorem prodI_pad' : type_of% @TC0SubExp.ArithImpl.prodI_pad_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodI_pad_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V m B B' hyps xs h k M e h1 h2 h3 h4
  exact (hc hyps xs h k M e h1 h2 h3 h4).derivesEach

/-- `prodPaddingLaw_derivable` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def prodPaddingLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (m : ℕ) → (B : ℕ) → (B' : ℕ) → (h : B ≤ B') →
         List
           (Derivation
             (lawVarOf
               ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
                 ArithTemplates).prodPaddingLaw
                 m B B' h))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (m B B' : ℕ) (h : B ≤ B'),
        1 ≤ B →
          ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
            ArithTemplates).prodPaddingLaw m B B' h).Realized
            (ρ m B B' h) prodD₀ (c * (m + B') ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := prodI_pad_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B B' h hB => ?main⟩
    case main =>
      /-- All sizes are expressed in $k=m+B'\ge1$. The formal inputs have size $B+1\le k+1$ and
      depth $0$: depth $124\le d_0$. -/
      obtain ⟨k, hk⟩ : ∃ k, k = m + B' := ⟨_, rfl⟩
      rw [← hk]
      refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
      have key := h₁
        {H | H ∈ ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
          ArithTemplates).prodPaddingLaw m B B' h).hyps}
        (fun t : Fin m => (input t : Interface (ArithVar m B) B)) h k (k + 1) 0 hB (by omega)
        (fun t => (depth_size_input t).2.le.trans (by omega)) (fun t => (depth_size_input t).1.le)
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := prodD₀) (by decide))
        (prodPaddingLaw_concl m B B' h)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `prodPaddingLaw.pack`. -/
def prodPaddingLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (m B B' : ℕ) (h : B ≤ B') :
    List (Derivation (lawVarOf ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
      ArithTemplates).prodPaddingLaw m B B' h))) :=
  (prodPaddingLaw.pack τ κ).1 m B B' h

/-- `prodPaddingLaw_derivable` with the generator named. -/
@[blueprint "uni:prodpaddinglaw-realized"
  (statement := /-- The statement `prodPaddingLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodPaddingLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (m B B' : ℕ) (h : B ≤ B'),
      1 ≤ B →
        ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
          ArithTemplates).prodPaddingLaw m B B' h).Realized
          (prodPaddingLaw.gen τ κ m B B' h) prodD₀ (c * (m + B') ^ c) :=
  (prodPaddingLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodPaddingLaw_derivable`, from the pack. -/
theorem prodPaddingLaw' : type_of% @TC0SubExp.ArithImpl.prodPaddingLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := prodPaddingLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro m B B' h h1
  exact (hc m B B' h h1).derivable

/-- The core of `prodPkg_succ_list_derivesEach` (`ArithImpl/ProdPackage.lean`), for two arbitrary
bases `qs`, `qs₁` with the properties of the standard bases that the proof uses (as
`prodPkg_pad_core.pack`). The horizon of the hypotheses on the factors is
`max B (max (reconBits qs₁) (reconBits qs))` instead of the library's `prodPkgParam k + k`. -/
def prodPkg_succ_core.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → List (BitSeq V) → ℕ → List ℕ → List ℕ →
         (ℕ → List (Derivation V)) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (Z : BitSeq V) (Zs : List (BitSeq V)) (B k M e : ℕ)
        (qs qs₁ : List ℕ),
        Zs.length + 1 + B ≤ k → (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (∀ N, RealizesEach (π₁ N) hyps 1 2 (prodFacHyps (Z :: Zs) B N)) →
        CRT.IsBasis qs → CRT.IsBasis qs₁ → reconParam qs ≤ prodPkgParam k →
        reconParam qs₁ ≤ prodPkgParam k → reconBits qs ≤ prodPkgParam k →
        reconBits qs₁ ≤ prodPkgParam k → Zs.length * B + 1 + 1 < reconBits qs →
        (Zs.length + 1) * B + 1 + 1 < reconBits qs₁ → 2 ^ (Zs.length * B + 1) ≤ qs.prod →
        2 ^ ((Zs.length + 1) * B + 1) ≤ qs₁.prod →
        BitSeq.Bounded (prodMagW qs B Zs) (Zs.length * B + 1) (prodPkgBitSize k M) (e + 32) →
        BitSeq.Bounded (prodMagW qs₁ B Zs) (Zs.length * B + 1) (prodPkgBitSize k M) (e + 32) →
          RealizesEach (ρ V Z Zs B qs qs₁ π₁) hyps (e + 120) (c * ((k + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (prodMagW qs₁ B (Z :: Zs))
              (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1)
                (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) Z)
              ((Zs.length + 1) * B + 1))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := prodMagSuccLaw_realized hτ hκ
    obtain ⟨c₂, h₂⟩ := prodMagBasisLaw_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := umulCongrLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps Z Zs B k M e qs qs₁ hk
      hbd hfac hqs hqs₁ hR hR₁ hn hn₁ hlt hlt₁ hQ hQ₁ bF bG =>
      RealizesEach.mono_bounds ?core le_rfl (hc k M)⟩
    case core =>
      have hℓ : Zs.length ≤ k := by omega
      obtain ⟨hN, hN₁, -, -⟩ := prodPkg_succ_horizon_le hk
      have hh₀ : (Zs.length + 1) * B + 1 = Zs.length * B + 1 + B := by ring
      have hb1 := one_le_sumBlock (Zs.length * B + 1)
      have hb2 := le_two_pow_sumBlock (Zs.length * B + 1)
      have hb3 := two_pow_sumBlock_le (Zs.length * B + 1)
      have hbl := mulPkg_sumBlock_le (Zs.length * B + 1)
      have hQ₁' : 2 ^ (Zs.length * B + 1) ≤ qs₁.prod :=
        (Nat.pow_le_pow_right two_pos (by omega)).trans hQ₁
      have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e := fun Y hY =>
        hbd Y (List.mem_cons_of_mem _ hY)
      have hbdZ : ∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e := hbd Z List.mem_cons_self
      have hBk : B ≤ k := by omega
      have hN₀ : max B (max (reconBits qs₁) (reconBits qs)) ≤ prodPkgParam k + k := by omega
      have fac : RealizesEach _ hyps (e + 120) 2
          (prodFacHyps (Z :: Zs) B (max B (max (reconBits qs₁) (reconBits qs)))) :=
        (hfac _).mono_depth
      have facZs := (prodPkg_fac_cons_realizesEach fac).2
      have bT : BitSeq.Bounded (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs))
          (Zs.length * B + 1) (prodPkgBitSize k M + M + 1) (e + 33) :=
        (umulOne_bounded_take bF le_rfl _).mono_bdd
      have bZ : ∀ n, BitSeq.Bounded Z n (prodPkgBitSize k M + M + 1) (e + 33) := fun n i _ =>
        bdd_mono (hbdZ i)
      have s1 : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs₁ B (Z :: Zs))
            (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1) (prodMagW qs₁ B Zs) Z)
            (reconBits qs₁)) :=
        ((h₁ qs₁ B (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1) B Z Zs
          (max B (max (reconBits qs₁) (reconBits qs))) M e hqs₁ hQ₁ hb1 hb2 le_rfl le_rfl
          (by omega) hbd).of_le le_rfl
            (polyBound_mono (n' := prodPkgParam k + 3 * (k * k + 1) + 2 * k + 2) (by omega)
              le_rfl)).apply
            (D := e + 120) (r := k * (prodPkgParam k + k)) (by omega)
            ((prodPkg_length_prodMagSuccLaw_hyps _ _ _ _ _ _ _ _ (by omega)).trans
              (Nat.mul_le_mul_left _ hN₀)) fac
      have s2 : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs₁ B Zs) (prodMagW qs B Zs)
            (max (reconBits qs₁) (reconBits qs))) :=
        ((h₂ qs₁ qs B B Zs (max B (max (reconBits qs₁) (reconBits qs))) M e hqs₁ hqs hQ₁' hQ
          le_rfl le_rfl hbdZs).of_le le_rfl
            (polyBound_mono (n' := 2 * prodPkgParam k + 2 * k) (by omega) le_rfl)).apply
            (D := e + 120) (r := k * (prodPkgParam k + k)) (by omega)
            ((prodPkg_length_prodMagBasisLaw_hyps _ _ _ _ _ _ hℓ).trans
              (Nat.mul_le_mul_left _ hN₀)) facZs
      have r2 : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs₁ B Zs)
            (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) (Zs.length * B + 1)) :=
        (s2.eqSeqs_mono (by omega)).eqSeqs_congr (fun _ _ => rfl)
          (fun i hi => (prodPkg_take_of_lt _ hi).symm)
      have rZ := (RealizesEach.eqSeqs_refl (hyps := hyps)
        (bZ ((Zs.length + 1) * B + 1))).mono_depth (d' := e + 120)
      have s3 : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs
            (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1) (prodMagW qs₁ B Zs) Z)
            (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1)
              (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) Z)
            ((Zs.length + 1) * B + 1)) :=
        ((h₃ (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1) (prodMagW qs₁ B Zs)
          (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) Z Z ((Zs.length + 1) * B + 1)
          (prodPkgBitSize k M + M + 1) (e + 33) hb1 hb2 bG.mono_bdd bT (bZ _) (bZ _)).of_le
            le_rfl (polyBound_mono (n' := 4 * (k * k + 1) + 2) (by omega) le_rfl)).apply
            (D := e + 120) (r := 4 * (k * k + 1)) (by omega)
            ((mulAssoc_length_umulCongrLaw_hyps _ _ _ _ _ _ _).trans (by omega)) (r2.append rZ)
      have fin : RealizesEach _ hyps (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs₁ B (Z :: Zs))
            (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1)
              (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) Z)
            ((Zs.length + 1) * B + 1)) :=
        (s1.eqSeqs_mono (by omega)).eqSeqs_trans s3
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodPkg_succ_core.pack`. -/
def prodPkg_succ_core.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (Z : BitSeq V) (Zs : List (BitSeq V)) (B : ℕ) (qs qs₁ : List ℕ)
    (π₁ : ℕ → List (Derivation V)) : List (Derivation V) :=
  (prodPkg_succ_core.pack τ κ).1 V Z Zs B qs qs₁ π₁

/-- `prodPkg_succ_core.pack` with the generator named. -/
theorem prodPkg_succ_core_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (Z : BitSeq V) (Zs : List (BitSeq V)) (B k M e : ℕ)
      (qs qs₁ : List ℕ),
      Zs.length + 1 + B ≤ k → (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (∀ N, RealizesEach (π₁ N) hyps 1 2 (prodFacHyps (Z :: Zs) B N)) →
      CRT.IsBasis qs → CRT.IsBasis qs₁ → reconParam qs ≤ prodPkgParam k →
      reconParam qs₁ ≤ prodPkgParam k → reconBits qs ≤ prodPkgParam k →
      reconBits qs₁ ≤ prodPkgParam k → Zs.length * B + 1 + 1 < reconBits qs →
      (Zs.length + 1) * B + 1 + 1 < reconBits qs₁ → 2 ^ (Zs.length * B + 1) ≤ qs.prod →
      2 ^ ((Zs.length + 1) * B + 1) ≤ qs₁.prod →
      BitSeq.Bounded (prodMagW qs B Zs) (Zs.length * B + 1) (prodPkgBitSize k M) (e + 32) →
      BitSeq.Bounded (prodMagW qs₁ B Zs) (Zs.length * B + 1) (prodPkgBitSize k M) (e + 32) →
        RealizesEach (prodPkg_succ_core.gen τ κ V Z Zs B qs qs₁ π₁) hyps (e + 120)
          (c * ((k + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (prodMagW qs₁ B (Z :: Zs))
            (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1)
              (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) Z)
            ((Zs.length + 1) * B + 1)) :=
  (prodPkg_succ_core.pack τ κ).2 hτ hκ

/-- `prodPkg_succ_list_derivesEach` (`ArithImpl/ProdPackage.lean`) with the derivations named: a
pack with a constant in front. The proof instantiates `prodPkg_succ_core.pack` at the standard
bases. -/
def prodPkg_succ_list.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → List (BitSeq V) → ℕ → ℕ →
         (ℕ → List (Derivation V)) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (Z : BitSeq V) (Zs : List (BitSeq V)) (m B k M e : ℕ),
        Zs.length = m → m + 1 + B ≤ k → (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (∀ N, RealizesEach (π₁ N) hyps 1 2 (prodFacHyps (Z :: Zs) B N)) →
          RealizesEach (ρ V Z Zs m B π₁) hyps (e + 120) (c * ((k + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (prodMagW (CRT.crtPrimes ((m + 1) * B + 1)) B (Z :: Zs))
              (umulB (sumBlock (m * B + 1)) (m * B + 1)
                (BitSeq.take (m * B + 1) (prodMagW (CRT.crtPrimes (m * B + 1)) B Zs)) Z)
              ((m + 1) * B + 1))} :=
  ⟨fun V _ Z Zs m B π₁ => prodPkg_succ_core.gen τ κ V Z Zs B (CRT.crtPrimes (m * B + 1))
      (CRT.crtPrimes ((m + 1) * B + 1)) π₁, fun hτ hκ => by
    obtain ⟨c, hc⟩ := prodPkg_succ_core_realizesEach hτ hκ
    refine ⟨c, fun {V} π₁ _ hyps Z Zs m B k M e hlen hk hbd hfac => ?_⟩
    have hℓ : Zs.length ≤ k := by omega
    obtain ⟨hN, hN₁, -, -⟩ := prodPkg_succ_horizon_le hk
    have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e := fun Y hY =>
      hbd Y (List.mem_cons_of_mem _ hY)
    have bF := prodPkg_bounded_prodMagW (W := B) hN hℓ (by omega) hbdZs (m * B + 1)
    have bG := prodPkg_bounded_prodMagW (W := B) hN₁ hℓ (by omega) hbdZs (m * B + 1)
    subst hlen
    exact hc hyps Z Zs B k M e _ _ hk hbd hfac (CRT.isBasis_crtPrimes _)
      (CRT.isBasis_crtPrimes _) (prodPkg_reconParam_le hN) (prodPkg_reconParam_le hN₁)
      (prodPkg_reconBits_le hN) (prodPkg_reconBits_le hN₁) (lt_reconBits_crtPrimes _)
      (lt_reconBits_crtPrimes _) (CRT.two_pow_lt_crtMod _).le (CRT.two_pow_lt_crtMod _).le bF bG⟩

/-- The generator of `prodPkg_succ_list.pack`. -/
def prodPkg_succ_list.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (Z : BitSeq V) (Zs : List (BitSeq V)) (m B : ℕ) (π₁ : ℕ → List (Derivation V)) :
    List (Derivation V) :=
  (prodPkg_succ_list.pack τ κ).1 V Z Zs m B π₁

/-- `prodPkg_succ_list_derivesEach` with the generator named. -/
@[blueprint "uni:prodpkg-succ-list-realized"
  (statement := /-- The statement `prodPkg\_succ\_list\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodPkg_succ_list_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (Z : BitSeq V) (Zs : List (BitSeq V)) (m B k M e : ℕ),
      Zs.length = m → m + 1 + B ≤ k → (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (∀ N, RealizesEach (π₁ N) hyps 1 2 (prodFacHyps (Z :: Zs) B N)) →
        RealizesEach (prodPkg_succ_list.gen τ κ V Z Zs m B π₁) hyps (e + 120)
          (c * ((k + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (prodMagW (CRT.crtPrimes ((m + 1) * B + 1)) B (Z :: Zs))
            (umulB (sumBlock (m * B + 1)) (m * B + 1)
              (BitSeq.take (m * B + 1) (prodMagW (CRT.crtPrimes (m * B + 1)) B Zs)) Z)
            ((m + 1) * B + 1)) :=
  (prodPkg_succ_list.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodPkg_succ_list_derivesEach`, from the pack. -/
theorem prodPkg_succ_list' : type_of% @TC0SubExp.ArithImpl.prodPkg_succ_list_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodPkg_succ_list_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps Z Zs m B k M e h1 h2 h3 h4
  choose! π₁' h4' using fun u1 => (h4 u1).exists_realizesEach
  exact (hc hyps Z Zs m B k M e h1 h2 h3 h4').derivesEach

/-- `prodSucc_mag_derivesEach` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def prodSucc_mag.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (Fin (m + 1) → Interface V B) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin (m + 1) → Interface V B) (k M e : ℕ),
        1 ≤ B → m + 1 + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          RealizesEach (ρ V m B xs) hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (magSeq (prodI xs))
              (magSeq
                (mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
                  ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))))
              (max ((m + 1) * B + 1) (2 * max (m * B + 1) B)))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := prodPkg_succ_list_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := umulWidthLaw_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := umulHighLaw_realized hτ hκ
    obtain ⟨c₄, h₄⟩ := mulSigned_magSeq_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} _ hyps xs k M e hB hk hx hxd =>
      RealizesEach.mono_bounds ?core le_rfl (hc k M)⟩
    case core =>
      obtain ⟨hN, hN₁, hW', hH⟩ := prodPkg_succ_horizon_le hk
      have hh₀ : (m + 1) * B + 1 = m * B + 1 + B := by ring
      have hb1 := one_le_sumBlock (m * B + 1)
      have hb2 := le_two_pow_sumBlock (m * B + 1)
      have hb3 := two_pow_sumBlock_le (m * B + 1)
      have hbl := mulPkg_sumBlock_le (m * B + 1)
      have hb1' := one_le_sumBlock (max (m * B + 1) B)
      have hb2' := le_two_pow_sumBlock (max (m * B + 1) B)
      have hb3' := two_pow_sumBlock_le (max (m * B + 1) B)
      have hbl' := mulPkg_sumBlock_le (max (m * B + 1) B)
      have hu := prodPkg_size_depth_prodI (xs := fun t : Fin m => xs t.castSucc) (k := k)
        (by omega) (by omega) (fun _ => hx _) (fun _ => hxd _)
      have hl := prodPkg_size_depth_prodI (xs := xs) (k := k) (by omega) (by omega) hx hxd
      have hup := mulPkg_size_depth_pad (prodI fun t : Fin m => xs t.castSucc)
        (le_max_left (m * B + 1) B) hu.1 hu.2 (by omega)
      have hxp := mulPkg_size_depth_pad (xs (Fin.last m)) (le_max_right (m * B + 1) B)
        (hx _) ((hxd _).trans (by omega : e ≤ e + 34)) (by omega)
      have hr := mulPkg_size_depth_mulI (k := k * k + 1) hW'
        (hup.1.trans (by omega : _ ≤ prodPkgISize k M + M + (k * k + 1)))
        (hxp.1.trans (by omega : _ ≤ prodPkgISize k M + M + (k * k + 1))) hup.2 hxp.2
      have bX : ∀ n, BitSeq.Bounded (magSeq (prodI fun t : Fin m => xs t.castSucc)) n
          (prodPkgISize k M + M + 1) (e + 35) := fun n => (magSeq_bounded hu.1 hu.2 n).mono_bdd
      have bZ : ∀ n, BitSeq.Bounded (magSeq (xs (Fin.last m))) n
          (prodPkgISize k M + M + 1) (e + 35) := fun n =>
        (magSeq_bounded (hx _) (hxd _) n).mono_bdd
      have hfac : ∀ N, RealizesEach (prodPkg_magList_fac.gen V (m + 1) B xs N) hyps 1 2
          (prodFacHyps (magSeq (xs (Fin.last m)) :: magList fun t : Fin m => xs t.castSucc)
            B N) := fun N => by
        have h := prodPkg_magList_fac_realizesEach (hyps := hyps) xs N
        rw [(magList_succ xs).1] at h
        exact h
      have A0 := (h₁ hyps (magSeq (xs (Fin.last m))) (magList fun t : Fin m => xs t.castSucc) m
        B k (M + 1) (e + 1) (length_magList fun t : Fin m => xs t.castSucc).1 hk
        ((magList_succ xs).1 ▸ prodPkg_magList_bdd hx hxd) hfac).mono_depth (d' := e + 124)
      have A : RealizesEach _ hyps (e + 124) _
          (BitSeq.eqSeqs (prodMagW (CRT.crtPrimes ((m + 1) * B + 1)) B (magList xs))
            (umulB (sumBlock (m * B + 1)) (m * B + 1)
              (magSeq (prodI fun t : Fin m => xs t.castSucc)) (magSeq (xs (Fin.last m))))
            ((m + 1) * B + 1)) := (by
        rw [magSeq_prodI, (magList_succ xs).1]
        exact A0)
      have R1 := ((h₄ hyps
        ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
        ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))
        (max ((m + 1) * B + 1) (2 * max (m * B + 1) B)) (prodPkgISize k M + M + (k * k + 1))
        (e + 34) (hup.1.trans (by omega)) (hxp.1.trans (by omega)) hup.2 hxp.2).mono_bounds
          (by omega : e + 34 + 41 ≤ e + 124)
          (polyBound_mono (n' := 3 * (k * k + 1)) (by omega) le_rfl)).left
      rw [magSeq_pad, magSeq_pad] at R1
      have T4 : RealizesEach _ hyps (e + 124) _
          (BitSeq.eqSeqs
            (umul (max (m * B + 1) B) (magSeq (prodI fun t : Fin m => xs t.castSucc))
              (magSeq (xs (Fin.last m))))
            (umulB (sumBlock (m * B + 1)) (m * B + 1)
              (magSeq (prodI fun t : Fin m => xs t.castSucc)) (magSeq (xs (Fin.last m))))
            (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))) :=
        ((h₂ (sumBlock (m * B + 1)) (sumBlock (max (m * B + 1) B)) (m * B + 1)
          (max (m * B + 1) B) (magSeq (prodI fun t : Fin m => xs t.castSucc))
          (magSeq (xs (Fin.last m))) (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))
          (prodPkgISize k M + M + 1) (e + 35) hb1 hb1' (le_max_left _ _) hb2 hb2' (bX _)
          (bZ _)).of_le le_rfl
            (polyBound_mono (n' := 7 * (k * k + 1) + 4) (by omega) le_rfl)).apply
            (D := e + 124) (r := k * k + 1) (by omega)
            ((mulAssoc_length_umulWidthLaw_hyps _ _ _ _ _ _ _).trans hW')
            ((mulPkg_magSeq_high_realizesEach (prodI fun t : Fin m => xs t.castSucc) le_rfl
              (max (m * B + 1) B)).mono_depth (d' := e + 124))
      have T5 : RealizesEach _ hyps (e + 124) _
          (BitSeq.zeroSeqs
            (umulB (sumBlock (m * B + 1)) (m * B + 1)
              (magSeq (prodI fun t : Fin m => xs t.castSucc)) (magSeq (xs (Fin.last m))))
            (m * B + 1 + B) (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))) :=
        ((h₃ (sumBlock (m * B + 1)) (m * B + 1) (magSeq (prodI fun t : Fin m => xs t.castSucc))
          (magSeq (xs (Fin.last m))) B (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))
          (prodPkgISize k M + M + 1) (e + 35) hb1 hb2 (bX _) (bZ _)).of_le le_rfl
            (polyBound_mono (n' := 5 * (k * k + 1) + 2) (by omega) le_rfl)).apply
            (D := e + 124) (r := 2 * (k * k + 1)) (by omega)
            ((mulAssoc_length_umulHighLaw_hyps _ _ _ _ _ _).trans hH)
            ((mulPkg_magSeq_high_realizesEach (xs (Fin.last m)) le_rfl
              (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))).mono_depth (d' := e + 124))
      have R := R1.eqSeqs_trans T4
      have Zr := R.zeroSeqs_of_eqSeqs_zeroSeqs T5
      have chain := A.eqSeqs_trans (R.eqSeqs_mono (le_max_left _ _)).eqSeqs_symm
      have fin : RealizesEach _ hyps (e + 124) _
          (BitSeq.eqSeqs (magSeq (prodI xs))
            (magSeq (mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
              ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))))
            (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))) :=
        RealizesEach.eqSeqs_split (W := (m + 1) * B + 1)
          (fun i hi hiW => (chain.eqSeqs_bit hiW).iffSeqs_congr
            (by rw [magSeq_prodI, prodPkg_take_of_lt _ hiW]) rfl)
          (fun i hi hWi => RealizesEach.iffSeqs_of_false
            (M := prodPkgISize k M +
              mulPkgISize (k * k + 1) (prodPkgISize k M + M + (k * k + 1)) + 1)
            ((Realizes.bot_nil.mono_depth (d' := e + 124)).zero_congr
              (magSeq_of_le (prodI xs) hWi).symm)
            (Zr.zeroSeqs_bit (by omega) hi)
            (bdd_mono (magSeq_bounded hl.1 hl.2 _ i hi))
            (bdd_mono (magSeq_bounded hr.1 hr.2 _ i hi)))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodSucc_mag.pack`. -/
def prodSucc_mag.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B : ℕ)
    (xs : Fin (m + 1) → Interface V B) :
    List (Derivation V) :=
  (prodSucc_mag.pack τ κ).1 V m B xs

/-- `prodSucc_mag_derivesEach` with the generator named. -/
@[blueprint "uni:prodsucc-mag-realized"
  (statement := /-- The statement `prodSucc\_mag\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodSucc_mag_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin (m + 1) → Interface V B) (k M e : ℕ),
      1 ≤ B → m + 1 + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        RealizesEach (prodSucc_mag.gen τ κ V m B xs) hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (magSeq (prodI xs))
            (magSeq
              (mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
                ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))))
            (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))) :=
  (prodSucc_mag.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodSucc_mag_derivesEach`, from the pack. -/
theorem prodSucc_mag' : type_of% @TC0SubExp.ArithImpl.prodSucc_mag_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodSucc_mag_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V m B hyps xs k M e h1 h2 h3 h4
  exact (hc hyps xs k M e h1 h2 h3 h4).derivesEach

/-- `prodI_succ_derivesEach` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def prodI_succ.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (Fin (m + 1) → Interface V B) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin (m + 1) → Interface V B) (k M e : ℕ),
        1 ≤ B → m + 1 + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          RealizesEach (ρ V m B xs) hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
            (prodI xs ≐ mulI
              ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
              ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B)))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := prodSucc_mag_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := parityConsLaw_realized.{u} hτ
    obtain ⟨c₃, h₃⟩ := mulNzLeftLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} _ hyps xs k M e hB hk hx hxd =>
      RealizesEach.mono_bounds ?core le_rfl (hc k M)⟩
    case core =>
      obtain ⟨hN, hN₁, hW', hH⟩ := prodPkg_succ_horizon_le hk
      have hu := prodPkg_size_depth_prodI (xs := fun t : Fin m => xs t.castSucc) (k := k)
        (by omega) (by omega) (fun _ => hx _) (fun _ => hxd _)
      have hl := prodPkg_size_depth_prodI (xs := xs) (k := k) (by omega) (by omega) hx hxd
      have hup := mulPkg_size_depth_pad (prodI fun t : Fin m => xs t.castSucc)
        (le_max_left (m * B + 1) B) hu.1 hu.2 (by omega)
      have hxp := mulPkg_size_depth_pad (xs (Fin.last m)) (le_max_right (m * B + 1) B)
        (hx _) ((hxd _).trans (by omega : e ≤ e + 34)) (by omega)
      have hr := mulPkg_size_depth_mulI (k := k * k + 1) hW'
        (hup.1.trans (by omega : _ ≤ prodPkgISize k M + M + (k * k + 1)))
        (hxp.1.trans (by omega : _ ≤ prodPkgISize k M + M + (k * k + 1))) hup.2 hxp.2
      obtain ⟨S, hS⟩ : ∃ S, S = prodPkgISize k M + M + (k * k + 1) +
          mulPkgISize (k * k + 1) (prodPkgISize k M + M + (k * k + 1)) := ⟨_, rfl⟩
      have hlenS := (length_magList fun t : Fin m => xs t.castSucc).2
      have hmag := h₁ hyps xs k M e hB hk hx hxd
      have hor := (mulPkg_or_mags_iff_realizesEach (M := S) (e := e + 49) (by omega) (by omega)
        (by omega) hr.2 (n := max ((m + 1) * B + 1) (2 * max (m * B + 1) B)) (le_max_left _ _)
        (le_max_right _ _) (D := e + 124) (by omega) hmag).mono_bounds le_rfl
        (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH) _)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH) _))
      have hs := size_depth_sign_le (hx (Fin.last m)) (hxd (Fin.last m))
      have par0 := ((h₂ (xs (Fin.last m)).sign (signList fun t : Fin m => xs t.castSucc) M e
        hs.1 hs.2 (prodPkg_signList_bdd (fun _ => hx _) (fun _ => hxd _))).of_le le_rfl
          (polyBound_mono (n' := k) (by omega) le_rfl)).apply_nil (hyps := hyps) rfl
      have par : RealizesEach _ hyps (e + 124) _
          (Formula.iffSeqs (tallyBit (signList xs) 0)
            (bxor (xs (Fin.last m)).sign
              (tallyBit (signList fun t : Fin m => xs t.castSucc) 0))) :=
        (par0.mono_depth (d' := e + 124)).iffSeqs_congr (by rw [(magList_succ xs).2]) rfl
      have nz0 := (((h₃ ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
        ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B)) S (e + 34)
        (hup.1.trans (by omega)) (hxp.1.trans (by omega)) hup.2 hxp.2).of_le le_rfl
          (polyBound_mono (n' := k * k + 1) hW' le_rfl)).apply_nil (hyps := hyps)
            rfl).head.mono_depth (d' := e + 124)
      have nz1 := (mulPkg_or_mags_realizes (hyps := hyps)
        (w := (prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
        (w' := prodI fun t : Fin m => xs t.castSucc) (n := max (m * B + 1) B) (M := S)
        (e := e + 34) (hup.1.trans (by omega)) (by omega) hup.2 hu.2 le_rfl (D := e + 124)
        (by omega)
        (((RealizesEach.eqSeqs_refl (hyps := hyps)
          (magSeq_bounded hu.1 hu.2 (max (m * B + 1) B))).mono_depth
            (d' := e + 124)).eqSeqs_congr
          (fun i _ => by rw [magSeq_pad]) (fun _ _ => rfl))).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hW') _)
      have hnz := nz0.cut_append_le
        (Γ₁ := [Formula.or (mulI
          ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
          ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))).mags]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [Formula.or (prodI fun t : Fin m => xs t.castSucc).mags]) nz1
      have atoms := prodPkg_succ_sign_atoms (p' := tallyBit (signList xs) 0)
        (p := tallyBit (signList fun t : Fin m => xs t.castSucc) 0) (x := xs (Fin.last m))
        (u := prodI fun t : Fin m => xs t.castSucc) (l := prodI xs)
        (r := mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
          ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))) (M := S) (e := e + 49)
        (bdd_mono (prodPkg_parity_bdd (e := e + 33) hl.1 hl.2))
        (bdd_mono (prodPkg_parity_bdd (e := e + 33) hu.1 hu.2))
        ((hx _).trans (by omega)) ((hxd _).trans (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega) hr.2
      have hsign : RealizesEach _ hyps (e + 124) _
          (Formula.iffSeqs (prodI xs).sign
            (mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
              ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))).sign) :=
        Law.realizes_step_of_abstract (hτ _) _ prodSignLaw_valid (k := 8) (by decide) _
          (prodSignLaw_subst (tallyBit (signList xs) 0)
            (tallyBit (signList fun t : Fin m => xs t.castSucc) 0)
            (Formula.or (prodI fun t : Fin m => xs t.castSucc).mags) (xs (Fin.last m)).sign
            (Formula.or (prodI xs).mags)
            (Formula.or (mulI
              ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
              ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))).mags))
          atoms (by omega) ((par.append hor).append (RealizesEach.single hnz))
      have fin := hsign.interface_eqSeqs hmag
      subst hS
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodI_succ.pack`. -/
def prodI_succ.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B : ℕ)
    (xs : Fin (m + 1) → Interface V B) :
    List (Derivation V) :=
  (prodI_succ.pack τ κ).1 V m B xs

/-- `prodI_succ_derivesEach` with the generator named. -/
@[blueprint "uni:prodi-succ-realized"
  (statement := /-- The statement `prodI\_succ\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodI_succ_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin (m + 1) → Interface V B) (k M e : ℕ),
      1 ≤ B → m + 1 + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        RealizesEach (prodI_succ.gen τ κ V m B xs) hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
          (prodI xs ≐ mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
            ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))) :=
  (prodI_succ.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodI_succ_derivesEach`, from the pack. -/
theorem prodI_succ' : type_of% @TC0SubExp.ArithImpl.prodI_succ_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodI_succ_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V m B hyps xs k M e h1 h2 h3 h4
  exact (hc hyps xs k M e h1 h2 h3 h4).derivesEach

/-- `prodSuccLaw_derivable` (`ArithImpl/ProdPackage.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def prodSuccLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (m : ℕ) → (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodSuccLaw
                 m B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (m B : ℕ),
        1 ≤ B →
          ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
            ArithTemplates).prodSuccLaw m B).Realized
            (ρ m B) prodD₀ (c * (m + 1 + B) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := prodI_succ_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
    case main =>
      /-- All sizes are expressed in $k=m+1+B\ge1$. The formal inputs have size $B+1\le k+1$
      and depth $0$: depth $124\le d_0$. -/
      obtain ⟨k, hk⟩ : ∃ k, k = m + 1 + B := ⟨_, rfl⟩
      rw [← hk]
      refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
      have key := h₁
        {H | H ∈ ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
          ArithTemplates).prodSuccLaw m B).hyps}
        (fun t : Fin (m + 1) => (input t : Interface (ArithVar (m + 1) B) B)) k (k + 1) 0 hB
        (by omega) (fun t => (depth_size_input t).2.le.trans (by omega))
        (fun t => (depth_size_input t).1.le)
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := prodD₀) (by decide))
        (prodSuccLaw_concl m B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `prodSuccLaw.pack`. -/
def prodSuccLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (m B : ℕ) :
    List (Derivation (lawVarOf ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
      ArithTemplates).prodSuccLaw m B))) :=
  (prodSuccLaw.pack τ κ).1 m B

/-- `prodSuccLaw_derivable` with the generator named. -/
@[blueprint "uni:prodsucclaw-realized"
  (statement := /-- The statement `prodSuccLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodSuccLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (m B : ℕ),
      1 ≤ B →
        ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
          ArithTemplates).prodSuccLaw m B).Realized
          (prodSuccLaw.gen τ κ m B) prodD₀ (c * (m + 1 + B) ^ c) :=
  (prodSuccLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodSuccLaw_derivable`, from the pack. -/
theorem prodSuccLaw' : type_of% @TC0SubExp.ArithImpl.prodSuccLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := prodSuccLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro m B h1
  exact (hc m B h1).derivable

/-- `prodLaws_derivable` (`ArithImpl/ProdPackage.lean`) with the derivations named: one constant
for the size of the template and the three laws of the iterated-multiplication extension, each
realized by its own generator (`prodCanLaw.gen`, `prodPaddingLaw.gen`, `prodSuccLaw.gen`). The
proof is the proof of the library after renaming. -/
@[blueprint "uni:prodlaws-realized"
  (statement := /-- The statement `prodLaws\_derivable` of the library with its derivations
    named: one constant $c$ bounding the size of the template, for which the generators of the
    three laws of the iterated-multiplication extension realize them, relative to the
    generators that are their parameters. -/)]
theorem prodLaws_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ,
      (∀ m B : ℕ, 1 ≤ B → (prodTemplate m B).size ≤ c * (m + B) ^ c) ∧
      (∀ m B : ℕ, 1 ≤ B →
        ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodCanLaw
          m B).Realized (prodCanLaw.gen m B) prodD₀ (c * (m + B) ^ c)) ∧
      (∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
        ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodPaddingLaw
          m B B' h).Realized (prodPaddingLaw.gen τ κ m B B' h) prodD₀ (c * (m + B') ^ c)) ∧
      (∀ m B : ℕ, 1 ≤ B →
        ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodSuccLaw
          m B).Realized (prodSuccLaw.gen τ κ m B) prodD₀ (c * (m + 1 + B) ^ c)) := by
  obtain ⟨c₀, h₀⟩ := size_prodTemplate_le
  obtain ⟨c₁, h₁⟩ := prodCanLaw_realized
  obtain ⟨c₂, h₂⟩ := prodPaddingLaw_realized hτ hκ
  obtain ⟨c₃, h₃⟩ := prodSuccLaw_realized hτ hκ
  refine ⟨c₀ + c₁ + c₂ + c₃, ?_, ?_, ?_, ?_⟩
  · exact fun m B hB => (h₀ m B hB).trans
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun m B hB => (h₁ m B hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun m B B' h hB => (h₂ m B B' h hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) ((hB.trans h).trans (Nat.le_add_left _ _)))
  · exact fun m B hB => (h₃ m B hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))

/-- The statement of the library, `prodLaws_derivable`, from the realized form. -/
theorem prodLaws' : type_of% @TC0SubExp.ArithImpl.prodLaws_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, h0, hc, hp, hs⟩ := prodLaws_realized hτ hκ
  exact ⟨c, h0, fun m B hB => (hc m B hB).derivable,
    fun m B B' h hB => (hp m B B' h hB).derivable, fun m B hB => (hs m B hB).derivable⟩

end ArithImpl

end TC0SubExp
