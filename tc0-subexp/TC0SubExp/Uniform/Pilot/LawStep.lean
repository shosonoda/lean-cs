import TC0SubExp.Uniform.Pilot.CommonCutList
import TC0SubExp.Uniform.Pilot.LawTools

/-!
# Laws with realizers: `Law.Realized`, substitution, use, steps from abstract laws (pilot U0, P2)

The second half of the tool layer of the arithmetic package (`ArithImpl/LawTools.lean`,
`ArithImpl/LawCalc.lean`, `Cert/Compile/Can.lean`), with the derivations named:

* `Law.Realized L πs d s`: the list `πs` is aligned with the conclusions of the law `L`, and
  its members realize them from the hypotheses of `L` (`Law.Derivable` is `∃ πs, …`).
* Primitives by hand: `Realizes.subst_map` (generator `π.map (Sequent.subst θ)`),
  `Law.Realized.subst`, `Law.Realized.apply` (the derivations of the hypotheses, concatenated,
  in front of each member), `Law.Realized.of_le`, `Law.Realized.apply_nil`.
* Packs (the proofs of the library, the generators found by unification): `cutList.pack` and
  `cutListUniform.pack` (`Proof/Branch.lean`; a recursion over a list of indices),
  `negRList.pack` and `toFormulaOfHyp.pack` (`ArithImpl/LawTools.lean`),
  `derivableOfValid.pack` (`Law.derivable_of_valid`), `derivableOfAbstract.pack`,
  `stepOfAbstract.pack` (`Law.derivable_of_abstract`, `Law.step_of_abstract`).

## The small-tautology lemma is a parameter

`Law.derivable_of_valid` calls the small-tautology lemma `PTK.Derives.of_valid`
(`Proof/Tautology.lean`, on top of the evaluation lemmas of `Proof/Threshold.lean` and the case
split of `Proof/CaseSplit.lean`: about 1,000 lines that are not part of this pilot). Its
generator is therefore a **parameter** `τ` of the packs of this file, and the hypothesis
`IsTautGen τ` ("`τ xs Γ Δ` realizes the statement of the small-tautology lemma") stands inside
the subtype. `exists_isTautGen` gives such a `τ` from the library theorem (by choice), so every
statement of the library is recovered; a computable `τ` with a proof of `IsTautGen` is what a
port of `Proof/Tautology.lean` will provide.
-/

namespace TC0SubExp

universe u v

open Formula ArithImpl

namespace PTK

variable {V : Type u} {W : Type v} {hyps : Set (Sequent V)} {π π₁ π₂ : Derivation V}
  {S : Sequent V} {d s : ℕ} {Γ Δ : List (Formula V)}

/-! ### Substitution -/

/-- The substitution theorem (`PTK.Derives.subst`): the generator applies the substitution to
every line. -/
@[blueprint "uni:realizes-subst-map"
  (statement := /-- If $\pi$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ and
    $|\theta(v)|\le M$, $\mathrm{dp}(\theta(v))\le e$ for every variable $v$ ($M\ge1$), then
    $\pi\theta$ (the substitution applied to every line) realizes
    $\mathsf{PTK}[d+e,\ sM]\vdash_{\mathcal H\theta}S\theta$. -/)]
theorem Realizes.subst_map {θ : V → Formula W} {M e : ℕ} (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ v, (θ v).depth ≤ e) (h : Realizes π hyps d s S) :
    Realizes (π.map (Sequent.subst θ)) (Sequent.subst θ '' hyps) (d + e) (s * M)
      (S.subst θ) := by
  obtain ⟨hπ, hlast, hd, hs⟩ := h
  refine ⟨hπ.subst θ, ?_, ?_, ?_⟩
  · rw [List.getLast?_map, hlast]
    rfl
  · exact (Derivation.depth_map_subst_le he π).trans (Nat.add_le_add_right hd e)
  · exact (Derivation.size_map_subst_le hM h1 π).trans (Nat.mul_le_mul_right M hs)

/-- `PTK.Derives.subst_of_forall_mem`: the same generator. -/
theorem Realizes.subst_of_forall_mem {hyps' : Set (Sequent W)} {θ : V → Formula W} {M e : ℕ}
    (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M) (he : ∀ v, (θ v).depth ≤ e)
    (hh : ∀ H ∈ hyps, H.subst θ ∈ hyps') (h : Realizes π hyps d s S) :
    Realizes (π.map (Sequent.subst θ)) hyps' (d + e) (s * M) (S.subst θ) := by
  refine (h.subst_map hM h1 he).mono le_rfl le_rfl ?_
  rintro _ ⟨H, hH, rfl⟩
  exact hh H hH

example : type_of% @Derives.subst.{u, v} := fun hM h1 he h =>
  let ⟨_, h⟩ := h.exists_realizes
  (h.subst_map hM h1 he).derives

/-! ### Cutting a list of formulas (`Proof/Branch.lean`) -/

/-- `PTK.Derives.cut_list_uniform` from the pack: the index list is the list of formulas, the
realizers of the family are chosen in a proposition. -/
example (As : List (Formula V)) {t : ℕ} (hAs : ∀ A ∈ As, Derives hyps d t (Γ ⟹ A :: Δ))
    (h : Derives hyps d s (As ++ Γ ⟹ Δ)) :
    Derives hyps d (s + As.length * (t + 3 * Sequent.size (As ++ Γ ⟹ Δ))) (Γ ⟹ Δ) := by
  classical
  obtain ⟨π, hπ⟩ := h.exists_realizes
  have hex : ∀ A, ∃ π, A ∈ As → Realizes π hyps d t (Γ ⟹ id A :: Δ) := fun A => by
    by_cases hA : A ∈ As
    · exact (hAs A hA).imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hA⟩
  choose σ hσ using hex
  rw [← List.map_id As] at hπ
  simpa using (Realizes.cut_list_uniform As hσ hπ).derives

/-! ### Negation right for a list; the formula of a hypothesis (`ArithImpl/LawTools.lean`) -/

/-- Negation right for a list (`PTK.Derives.negR_list`): a recursion on the list. -/
def negRList.pack : (As Γ Δ : List (Formula V)) → (π : Derivation V) →
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s D K : ℕ},
      Realizes π hyps d s (As ++ Γ ⟹ Δ) → d ≤ D → depthList As + 1 ≤ D →
      sizeList As + sizeList Γ + sizeList Δ + As.length + 1 ≤ K →
      Realizes ρ hyps D (s + As.length * K) (Γ ⟹ As.reverse.map neg ++ Δ)}
  | [], Γ, Δ, π => ⟨_, fun {hyps d s D K} h hd _ _ => by simpa using h.mono_bounds hd le_rfl⟩
  | A :: As, Γ, Δ, π => ⟨_, fun {hyps d s D K} h hd hAs hK => by
    simp only [depthList_cons, sizeList_cons, List.length_cons] at hAs hK
    have h1 := Realizes.negR (A := A) (Γ := As ++ Γ) (Δ := Δ) h
    have h2 := (negRList.pack As Γ (neg A :: Δ) _).2 h1 (D := D) (K := K) (by omega) (by omega)
      (by simp only [sizeList_cons, size_neg]; omega)
    have e : As.reverse.map neg ++ neg A :: Δ = (A :: As).reverse.map neg ++ Δ := by simp
    simp only [e] at h2
    refine h2.mono_bounds le_rfl ?_
    have h3 : (As ++ Γ ⟹ neg A :: Δ).size ≤ K := by
      simp only [Sequent.size_mk, sizeList_append, sizeList_cons, size_neg]
      omega
    have h4 : (As.length + 1) * K = As.length * K + K := Nat.succ_mul _ _
    simp only [List.length_cons]
    omega⟩

/-- The generator of `negRList.pack`. -/
def negRList.gen (As Γ Δ : List (Formula V)) (π : Derivation V) : Derivation V :=
  (negRList.pack As Γ Δ π).1

theorem Realizes.negR_list (As : List (Formula V)) {D K : ℕ}
    (h : Realizes π hyps d s (As ++ Γ ⟹ Δ)) (hd : d ≤ D) (hAs : depthList As + 1 ≤ D)
    (hK : sizeList As + sizeList Γ + sizeList Δ + As.length + 1 ≤ K) :
    Realizes (negRList.gen As Γ Δ π) hyps D (s + As.length * K)
      (Γ ⟹ As.reverse.map neg ++ Δ) :=
  (negRList.pack As Γ Δ π).2 h hd hAs hK

example : type_of% @Derives.negR_list.{u} := fun As _ _ _ _ _ _ h hd hAs hK =>
  let ⟨_, h⟩ := h.exists_realizes
  (h.negR_list As hd hAs hK).derives

/-- The unfolding equations of the recursive generator hold by `rfl`. -/
theorem negRList.gen_nil (Γ Δ : List (Formula V)) (π : Derivation V) :
    negRList.gen [] Γ Δ π = π := rfl

theorem negRList.gen_cons (A : Formula V) (As Γ Δ : List (Formula V)) (π : Derivation V) :
    negRList.gen (A :: As) Γ Δ π =
      negRList.gen As Γ (neg A :: Δ) (negR.gen A (As ++ Γ) Δ π) := rfl

/-- The formula of a hypothesis (`PTK.Derives.toFormula_of_hyp`). -/
def toFormulaOfHyp.pack (H : Sequent V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, H ∈ hyps →
      Realizes ρ hyps (H.depth + 2) (H.size + H.ante.length * (2 * H.size) + (2 * H.size + 1))
        ([] ⟹ [H.toFormula])} :=
  ⟨_, fun {hyps} hH => by
    have h0 : Realizes (genHyp H) hyps H.depth H.size (H.ante ++ [] ⟹ H.succ) := by
      rw [List.append_nil]
      exact Realizes.of_hyp hH
    have hlen := Formula.length_le_sizeList H.ante
    have h1 := Realizes.negR_list H.ante h0 (D := H.depth + 2) (K := 2 * H.size) (by omega)
      (by simp only [Sequent.depth]; omega) (by simp only [Sequent.size, sizeList_nil]; omega)
    have hsd := H.size_depth_toFormula_le
    refine Realizes.rule₁_le (.orR (H.ante.reverse.map neg ++ H.succ) [] [])
      (by simp [Rule.premises]) rfl h1 ?_ ?_
    · simpa [Sequent.depth, Sequent.toFormula] using hsd.2
    · have := hsd.1
      simp only [Sequent.toFormula] at this
      simp only [Sequent.size_mk, sizeList_nil, sizeList_cons]
      omega⟩

/-- The generator of `toFormulaOfHyp.pack`. -/
def toFormulaOfHyp.gen (H : Sequent V) : Derivation V := (toFormulaOfHyp.pack H).1

theorem Realizes.toFormula_of_hyp {H : Sequent V} (hH : H ∈ hyps) :
    Realizes (toFormulaOfHyp.gen H) hyps (H.depth + 2)
      (H.size + H.ante.length * (2 * H.size) + (2 * H.size + 1)) ([] ⟹ [H.toFormula]) :=
  (toFormulaOfHyp.pack H).2 hH

example : type_of% @Derives.toFormula_of_hyp.{u} := fun hH =>
  (Realizes.toFormula_of_hyp hH).derives

/-! ### The small-tautology lemma as a parameter -/

/-- `τ` is a generator of the small-tautology lemma `PTK.Derives.of_valid`: for a valid sequent
`Γ ⟹ Δ` with variables in `xs`, the list of lines `τ xs Γ Δ` realizes the statement of the
lemma, from every set of hypotheses. -/
@[blueprint "uni:is-taut-gen"
  (statement := /-- A function $\tau$ from a list of variables $x_1,\dots,x_q$ and two lists of
    formulas $\Gamma,\Delta$ to lists of lines is a \emph{generator of the small-tautology
    lemma} if, whenever $\Gamma\Rightarrow\Delta$ is valid and its variables are among the
    $x_i$, the list $\tau(x,\Gamma,\Delta)$ realizes
    $\mathsf{PTK}[\mathrm{dp}(\Gamma\Rightarrow\Delta),\ 2^q\cdot89N^5(q+1)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$ for every $\mathcal H$, where $N=|\Gamma\Rightarrow\Delta|$. -/)]
def IsTautGen (τ : List V → List (Formula V) → List (Formula V) → Derivation V) : Prop :=
  ∀ (hyps : Set (Sequent V)) (xs : List V) (Γ Δ : List (Formula V)), varsList Γ ⊆ xs →
    varsList Δ ⊆ xs → Sequent.Valid (Γ ⟹ Δ) →
    Realizes (τ xs Γ Δ) hyps (Sequent.depth (Γ ⟹ Δ))
      (2 ^ xs.length * (89 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1))) (Γ ⟹ Δ)

/-- The small-tautology lemma of the library gives a generator (by choice; a computable one is
what a port of `Proof/Tautology.lean` provides). -/
@[blueprint "uni:exists-is-taut-gen"
  (statement := /-- There is a generator of the small-tautology lemma (the small-tautology
    lemma, with the derivations chosen). -/)]
theorem exists_isTautGen :
    ∃ τ : List V → List (Formula V) → List (Formula V) → Derivation V, IsTautGen τ := by
  classical
  have hex : ∀ (xs : List V) (Γ Δ : List (Formula V)), ∃ π : Derivation V,
      varsList Γ ⊆ xs → varsList Δ ⊆ xs → Sequent.Valid (Γ ⟹ Δ) →
      Realizes π (∅ : Set (Sequent V)) (Sequent.depth (Γ ⟹ Δ))
        (2 ^ xs.length * (89 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1))) (Γ ⟹ Δ) := by
    intro xs Γ Δ
    by_cases h : varsList Γ ⊆ xs ∧ varsList Δ ⊆ xs ∧ Sequent.Valid (Γ ⟹ Δ)
    · obtain ⟨π, hπ⟩ := (Derives.of_valid (hyps := ∅) xs h.1 h.2.1 h.2.2).exists_realizes
      exact ⟨π, fun _ _ _ => hπ⟩
    · exact ⟨[], fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose τ hτ using hex
  exact ⟨τ, fun hyps xs Γ Δ h1 h2 h3 => (hτ xs Γ Δ h1 h2 h3).mono_hyps (Set.empty_subset _)⟩

end PTK

/-! ### Laws with realizers -/

namespace Law

open PTK

variable {V : Type u} {W : Type v} {L : Law V} {πs : List (Derivation V)} {d d' s s' : ℕ}

/-- The list of derivations `πs` witnesses `L.Derivable d s`: it is aligned with the
conclusions of `L`, and its members realize them from the hypotheses of `L`. -/
@[blueprint "uni:law-realized"
  (statement := /-- A list of lists of lines \emph{realizes} the derivability of a law
    $H_1,\dots,H_r\vdash S_1,\dots,S_t$ with depth $d$ and size $s$ if it realizes
    $\mathsf{PTK}[d,s]\vdash^{\mathrm{each}}_{\{H_1,\dots,H_r\}}(S_1,\dots,S_t)$. -/)]
def Realized (L : Law V) (πs : List (Derivation V)) (d s : ℕ) : Prop :=
  RealizesEach πs {H | H ∈ L.hyps} d s L.concl

theorem Realized.derivable (h : L.Realized πs d s) : L.Derivable d s :=
  RealizesEach.derivesEach h

theorem Derivable.exists_realized (h : L.Derivable d s) : ∃ πs, L.Realized πs d s :=
  DerivesEach.exists_realizesEach h

theorem derivable_iff_exists_realized : L.Derivable d s ↔ ∃ πs, L.Realized πs d s :=
  ⟨Derivable.exists_realized, fun ⟨_, h⟩ => h.derivable⟩

/-- `Law.Derivable.of_le`: the same list. -/
theorem Realized.of_le (h : L.Realized πs d s) (hd : d ≤ d') (hs : s ≤ s') :
    L.Realized πs d' s' :=
  RealizesEach.mono_bounds h hd hs

/-- `Law.Derivable.apply_nil`: the same list. -/
theorem Realized.apply_nil {hyps : Set (Sequent V)} (h : L.Realized πs d s) (hL : L.hyps = []) :
    RealizesEach πs hyps d s L.concl :=
  RealizesEach.mono_hyps h fun H hH => by
    have hH' : H ∈ L.hyps := hH
    rw [hL] at hH'
    exact absurd hH' List.not_mem_nil

/-- `Law.Derivable.subst`: the substitution is applied to every line of every member. -/
@[blueprint "uni:law-realized-subst"
  (statement := /-- If $(\pi_1,\dots,\pi_t)$ realizes the derivability of a law $L$ with depth
    $d$ and size $s$, then $(\pi_1\theta,\dots,\pi_t\theta)$ realizes the derivability of the
    instance $L\theta$ with depth $d+e$ and size $sM$, for a substitution $\theta$ by formulas
    of size $\le M$ and depth $\le e$ ($M\ge1$). -/)]
theorem Realized.subst (h : L.Realized πs d s) {θ : V → Formula W} {M e : ℕ}
    (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M) (he : ∀ v, (θ v).depth ≤ e) :
    (L.subst θ).Realized (πs.map (List.map (Sequent.subst θ))) (d + e) (s * M) := by
  change List.Forall₂ _ _ (L.concl.map (Sequent.subst θ))
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.Forall₂.imp (fun _ _ hP => hP.subst_of_forall_mem hM h1 he
    fun H hH => List.mem_map_of_mem hH) h

/-- `Law.Derivable.apply`: the derivations of the hypotheses of the law, concatenated, are put
in front of each member. -/
@[blueprint "uni:law-realized-apply"
  (statement := /-- \emph{Use of a law, with realizers.} Let $(\pi_1,\dots,\pi_t)$ realize the
    derivability of a law $L$ with at most $r$ hypotheses, with depth $d\le D$ and size $s$,
    and let $(\eta_1,\dots,\eta_r)$ realize
    $\mathsf{PTK}[D,t]\vdash^{\mathrm{each}}_{\mathcal H}$ of the hypotheses of $L$. Then
    $(\eta\pi_1,\dots,\eta\pi_t)$, $\eta=\eta_1\cdots\eta_r$, realizes
    $\mathsf{PTK}[D,\ rt+s]\vdash^{\mathrm{each}}_{\mathcal H}$ of the conclusions of $L$. -/)]
theorem Realized.apply {D t r : ℕ} {hyps : Set (Sequent V)} {πsH : List (Derivation V)}
    (h : L.Realized πs d s) (hD : d ≤ D) (hr : L.hyps.length ≤ r)
    (hH : RealizesEach πsH hyps D t L.hyps) :
    RealizesEach (πs.map (πsH.flatten ++ ·)) hyps D (r * t + s) L.concl := by
  have key := RealizesEach.chain_all hH.realizesAll
    (RealizesEach.mono h hD le_rfl Set.subset_union_right)
  exact key.mono_bounds le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right t hr) s)

example : type_of% @Law.Derivable.of_le.{u} := fun h hd hs =>
  let ⟨_, h⟩ := h.exists_realized
  (h.of_le hd hs).derivable

example : type_of% @Law.Derivable.subst.{u, v} := fun h _ _ _ hM h1 he =>
  let ⟨_, h⟩ := h.exists_realized
  (h.subst hM h1 he).derivable

example : type_of% @Law.Derivable.apply.{u} := fun h hD hr hH =>
  let ⟨_, h⟩ := h.exists_realized
  let ⟨_, hH⟩ := hH.exists_realizesEach
  (h.apply hD hr hH).derivesEach

end Law

/-! ### Small semantic consequences (`Law.derivable_of_valid`) relative to `τ` -/

namespace PTK

variable {V : Type u} {W : Type v}

/-- Step 2 of `Law.derivable_of_valid`, for one hypothesis `H` of the law: the sequent
`Γ ⟹ F_H, Δ` from the hypothesis `H`. (In the library this is a `have` inside the proof, for
all members of `L.hyps.map Sequent.toFormula`; a family member is lifted to its own pack.) -/
def derivableOfValidCut.pack (L : Law V) (Γ Δ : List (Formula V)) (H : Sequent V) :
    {ρ : Derivation V // H ∈ L.hyps → (Γ ⟹ Δ) ∈ L.concl →
      Realizes ρ {H | H ∈ L.hyps} (L.depth + 2) (2 * L.size ^ 2 + 9 * L.size + 1)
        (Γ ⟹ H.toFormula :: Δ)} :=
  ⟨_, fun hH hS => by
    have hSmem : (Γ ⟹ Δ) ∈ L.hyps ++ L.concl := List.mem_append_right _ hS
    have hSsize : (Γ ⟹ Δ).size ≤ (L.concl.map Sequent.size).sum :=
      List.single_le_sum (by simp) _ (List.mem_map_of_mem hS)
    have hLsize : L.size = (L.hyps.map Sequent.size).sum + (L.concl.map Sequent.size).sum := by
      simp [Law.size]
    have hdepth : ∀ T ∈ L.hyps ++ L.concl, T.depth ≤ L.depth := fun T hT =>
      PTK.Derivation.depth_le_of_mem (π := L.hyps ++ L.concl) hT
    have hHsize : ∀ H ∈ L.hyps, H.size ≤ (L.hyps.map Sequent.size).sum := fun H hH =>
      List.single_le_sum (by simp) _ (List.mem_map_of_mem hH)
    have hSd := hdepth _ hSmem
    rw [Sequent.depth_le_iff] at hSd
    have hFdepth : H.toFormula.depth ≤ L.depth + 2 :=
      H.size_depth_toFormula_le.2.trans
        (Nat.add_le_add_right (hdepth H (List.mem_append_left _ hH)) 2)
    have h1 := Realizes.toFormula_of_hyp (hyps := {H | H ∈ L.hyps}) hH
    have hHs := hHsize H hH
    have hHd := hdepth H (List.mem_append_left _ hH)
    have hlen : H.ante.length ≤ H.size := by
      have := Formula.length_le_sizeList H.ante
      simp only [Sequent.size]
      omega
    have h2 := (h1.mono_bounds (Nat.add_le_add_right hHd 2) le_rfl).weaken_le
      (Γ' := Γ) (Δ' := H.toFormula :: Δ) (L := 3 * L.size) (List.nil_subset _)
      (List.cons_subset_cons _ (List.nil_subset _))
      (by
        rw [Sequent.depth_le_iff]
        refine ⟨fun B hB => (hSd.1 B hB).trans (Nat.le_add_right _ _), fun B hB => ?_⟩
        rcases List.mem_cons.1 hB with rfl | hB
        · exact hFdepth
        · exact (hSd.2 B hB).trans (Nat.le_add_right _ _))
      (by
        have := H.size_depth_toFormula_le.1
        simp only [Sequent.size_mk, sizeList_cons] at hSsize ⊢
        omega)
    refine h2.mono_bounds le_rfl ?_
    have h3 : H.ante.length * (2 * H.size) ≤ L.size * (2 * L.size) :=
      Nat.mul_le_mul (hlen.trans (by omega)) (Nat.mul_le_mul_left _ (by omega))
    have h4 : L.size * (2 * L.size) = 2 * L.size ^ 2 := by ring
    omega⟩

/-- The generator of `derivableOfValidCut.pack`. -/
def derivableOfValidCut.gen (L : Law V) (Γ Δ : List (Formula V)) (H : Sequent V) :
    Derivation V :=
  (derivableOfValidCut.pack L Γ Δ H).1

/-- Small semantic consequences (`Law.derivable_of_valid`), for one conclusion `Γ ⟹ Δ` of the
law, relative to a generator `τ` of the small-tautology lemma. -/
def derivableOfValid.pack (τ : List V → List (Formula V) → List (Formula V) → Derivation V)
    (L : Law V) (xs : List V) (Γ Δ : List (Formula V)) :
    {ρ : Derivation V // IsTautGen τ → Formula.varsList L.formulas ⊆ xs → L.Valid →
      (Γ ⟹ Δ) ∈ L.concl →
      Realizes ρ {H | H ∈ L.hyps} (L.depth + 2)
        (2 ^ xs.length * (2866 * (L.size + xs.length + 1) ^ 6)) (Γ ⟹ Δ)} :=
  ⟨_, fun hτ hvars hval hS => by
    have hF : ∀ A ∈ L.formulas, A.vars ⊆ xs := Formula.varsList_subset_iff.1 hvars
    have hmemF : ∀ T ∈ L.hyps ++ L.concl, ∀ A ∈ T.ante ++ T.succ, A ∈ L.formulas :=
      fun T hT A hA => List.mem_flatMap.2 ⟨T, hT, hA⟩
    have hSmem : (Γ ⟹ Δ) ∈ L.hyps ++ L.concl := List.mem_append_right _ hS
    have hSsize : (Γ ⟹ Δ).size ≤ (L.concl.map Sequent.size).sum :=
      List.single_le_sum (by simp) _ (List.mem_map_of_mem hS)
    have hLsize : L.size = (L.hyps.map Sequent.size).sum + (L.concl.map Sequent.size).sum := by
      simp [Law.size]
    have hdepth : ∀ T ∈ L.hyps ++ L.concl, T.depth ≤ L.depth := fun T hT =>
      PTK.Derivation.depth_le_of_mem (π := L.hyps ++ L.concl) hT
    obtain ⟨hFs, hr⟩ := Sequent.sizeList_map_toFormula_le L.hyps
    have hSd := hdepth _ hSmem
    rw [Sequent.depth_le_iff] at hSd
    have hvalid : Sequent.Valid (L.hyps.map Sequent.toFormula ++ Γ ⟹ Δ) := by
      intro σ
      rw [Sequent.eval_eq_true_iff]
      intro hall
      have hH : ∀ H ∈ L.hyps, H.eval σ = true := fun H hH => by
        rw [← Sequent.eval_toFormula]
        exact hall _ (List.mem_append_left _ (List.mem_map_of_mem hH))
      have := hval σ hH _ hS
      rw [Sequent.eval_eq_true_iff] at this
      exact this fun A hA => hall A (List.mem_append_right _ hA)
    have hvΓ : Formula.varsList (L.hyps.map Sequent.toFormula ++ Γ) ⊆ xs := by
      rw [Formula.varsList_subset_iff]
      intro A hA
      rcases List.mem_append.1 hA with hA | hA
      · obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hA
        exact Sequent.vars_toFormula_subset
          (fun B hB => hF B (hmemF H (List.mem_append_left _ hH) B (List.mem_append_left _ hB)))
          (fun B hB => hF B (hmemF H (List.mem_append_left _ hH) B (List.mem_append_right _ hB)))
      · exact hF A (hmemF _ hSmem A (List.mem_append_left _ hA))
    have hvΔ : Formula.varsList Δ ⊆ xs := by
      rw [Formula.varsList_subset_iff]
      exact fun A hA => hF A (hmemF _ hSmem A (List.mem_append_right _ hA))
    have key := hτ {H | H ∈ L.hyps} xs _ _ hvΓ hvΔ hvalid
    have hFdepth : ∀ A ∈ L.hyps.map Sequent.toFormula, A.depth ≤ L.depth + 2 := by
      intro A hA
      obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hA
      exact H.size_depth_toFormula_le.2.trans
        (Nat.add_le_add_right (hdepth H (List.mem_append_left _ hH)) 2)
    have hkd : (L.hyps.map Sequent.toFormula ++ Γ ⟹ Δ).depth ≤ L.depth + 2 := by
      rw [Sequent.depth_le_iff]
      refine ⟨fun A hA => ?_, fun A hA => (hSd.2 A hA).trans (Nat.le_add_right _ _)⟩
      rcases List.mem_append.1 hA with hA | hA
      · exact hFdepth A hA
      · exact (hSd.1 A hA).trans (Nat.le_add_right _ _)
    have hN : (L.hyps.map Sequent.toFormula ++ Γ ⟹ Δ).size ≤ 2 * L.size := by
      simp only [Sequent.size_mk, sizeList_append] at hSsize ⊢
      omega
    have hcut : ∀ H ∈ L.hyps, Realizes (derivableOfValidCut.gen L Γ Δ H) {H | H ∈ L.hyps}
        (L.depth + 2) (2 * L.size ^ 2 + 9 * L.size + 1) (Γ ⟹ H.toFormula :: Δ) :=
      fun H hH => (derivableOfValidCut.pack L Γ Δ H).2 hH hS
    have hfin := Realizes.cut_list_uniform L.hyps hcut (key.mono_bounds hkd le_rfl)
    refine hfin.mono_bounds le_rfl ?_
    have hx1 : L.size ≤ L.size + xs.length + 1 := by omega
    refine le_trans ?_ (consequence_arith (q := xs.length) (x := L.size + xs.length + 1)
      (N := (L.hyps.map Sequent.toFormula ++ Γ ⟹ Δ).size) (r := L.hyps.length)
      (t := 2 * L.size ^ 2 + 9 * L.size + 1) (by omega) (by omega) (by omega) ?_)
    · exact le_rfl
    · have : L.size ^ 2 ≤ (L.size + xs.length + 1) ^ 2 := Nat.pow_le_pow_left hx1 2
      omega⟩

/-- The generator of `derivableOfValid.pack`. -/
def derivableOfValid.gen (τ : List V → List (Formula V) → List (Formula V) → Derivation V)
    (L : Law V) (xs : List V) (Γ Δ : List (Formula V)) : Derivation V :=
  (derivableOfValid.pack τ L xs Γ Δ).1

/-- The generator of `Law.derivable_of_valid`: one derivation per conclusion of the law. -/
@[blueprint "uni:law-valid-gen"
  (statement := /-- The generator of the small-consequence lemma for a law $L$ and a list $x$
    of variables, relative to a generator $\tau$ of the small-tautology lemma: for each
    conclusion $\Gamma\Rightarrow\Delta$ of $L$, the derivation
    $\tau(x;\ F_{H_1},\dots,F_{H_r},\Gamma;\ \Delta)$ followed by the cuts of the formulas
    $F_{H_i}$ of the hypotheses, each $\Gamma\Rightarrow F_{H_i},\Delta$ being derived from the
    hypothesis $H_i$ by negation rules, one disjunction rule and a weakening. -/)]
def _root_.TC0SubExp.Law.validGen
    (τ : List V → List (Formula V) → List (Formula V) → Derivation V) (L : Law V)
    (xs : List V) : List (Derivation V) :=
  L.concl.map fun S => derivableOfValid.gen τ L xs S.ante S.succ

/-- Small semantic consequences with realizers (`Law.derivable_of_valid`), relative to a
generator `τ` of the small-tautology lemma. -/
@[blueprint "uni:law-realized-of-valid"
  (statement := /-- \emph{Small semantic consequences, with realizers.} Let $\tau$ be a
    generator of the small-tautology lemma. For every valid law $L$ whose formulas have their
    variables in a list $x_1,\dots,x_q$, the generator of the small-consequence lemma realizes
    the derivability of $L$ with depth $\mathrm{dp}(L)+2$ and size
    $2^q\cdot2866\,(|L|+q+1)^6$. -/)]
theorem _root_.TC0SubExp.Law.realized_of_valid
    {τ : List V → List (Formula V) → List (Formula V) → Derivation V} (hτ : IsTautGen τ)
    (L : Law V) (xs : List V) (hvars : Formula.varsList L.formulas ⊆ xs) (hval : L.Valid) :
    L.Realized (L.validGen τ xs) (L.depth + 2)
      (2 ^ xs.length * (2866 * (L.size + xs.length + 1) ^ 6)) := by
  have := realizesEach_map (hyps := {H | H ∈ L.hyps}) L.concl (f := id)
    (σ := fun S => derivableOfValid.gen τ L xs S.ante S.succ)
    fun S hS => (derivableOfValid.pack τ L xs S.ante S.succ).2 hτ hvars hval hS
  rwa [List.map_id] at this

example : type_of% @Law.derivable_of_valid.{u} := fun L xs hvars hval =>
  let ⟨_, hτ⟩ := exists_isTautGen
  (Law.realized_of_valid hτ L xs hvars hval).derivable

/-! ### Steps from abstract laws (`Law.derivable_of_abstract`, `Law.step_of_abstract`) -/

/-- A family of tautology generators, one for each number of atoms. -/
abbrev TautFam : Type :=
  (q : ℕ) → List (Fin q) → List (Formula (Fin q)) → List (Formula (Fin q)) → Derivation (Fin q)

/-- The small-tautology lemma of the library gives a family of generators (by choice). -/
theorem exists_tautFam : ∃ τ : TautFam, ∀ q, IsTautGen (τ q) :=
  ⟨fun q => (exists_isTautGen (V := Fin q)).choose,
    fun q => (exists_isTautGen (V := Fin q)).choose_spec⟩

/-- Instance of a valid abstract law (`Law.derivable_of_abstract`). -/
def derivableOfAbstract.pack (τ : TautFam) {q : ℕ} (La : Law (Fin q)) (θ : Fin q → Formula W) :
    {ρ : List (Derivation W) // IsTautGen (τ q) → La.Valid → ∀ {k : ℕ}, La.depth + 2 ≤ k →
      ∀ {L : Law W}, La.subst θ = L → ∀ {M e : ℕ}, (∀ v, (θ v).size ≤ M ∧ (θ v).depth ≤ e) →
      L.Realized ρ (e + k) (La.stepConst * (M + 1))} :=
  ⟨_, fun hτ hval {k} hk {L} hL {M e} hθ => by
    subst hL
    have key := Law.realized_of_valid hτ La (List.finRange q) (fun v _ => List.mem_finRange v)
      hval
    rw [List.length_finRange] at key
    exact (key.subst (M := M + 1) (e := e) (fun v => (hθ v).1.trans (Nat.le_succ M))
      (Nat.succ_pos M) (fun v => (hθ v).2)).of_le (by omega)
      (by unfold Law.stepConst; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

/-- The generator of `derivableOfAbstract.pack`: the derivations of the abstract law (a
constant), with the substitution applied to every line. -/
def derivableOfAbstract.gen (τ : TautFam) {q : ℕ} (La : Law (Fin q)) (θ : Fin q → Formula W) :
    List (Derivation W) :=
  (derivableOfAbstract.pack τ La θ).1

/-- One step from an abstract law (`Law.step_of_abstract`). -/
def stepOfAbstract.pack (τ : TautFam) {q : ℕ} (La : Law (Fin q)) (θ : Fin q → Formula W)
    (πsH : List (Derivation W)) :
    {ρ : List (Derivation W) // IsTautGen (τ q) → La.Valid → ∀ {k : ℕ}, La.depth + 2 ≤ k →
      ∀ {L : Law W}, La.subst θ = L → ∀ {M e D t : ℕ} {hyps : Set (Sequent W)},
      (∀ v, (θ v).size ≤ M ∧ (θ v).depth ≤ e) → e + k ≤ D → RealizesEach πsH hyps D t L.hyps →
      RealizesEach ρ hyps D (La.stepConst * (t + M + 1)) L.concl} :=
  ⟨_, fun hτ hval {k} hk {L} hL {M e D t hyps} hθ hD hH => by
    subst hL
    have key := Law.realized_of_valid hτ La (List.finRange q) (fun v _ => List.mem_finRange v)
      hval
    rw [List.length_finRange] at key
    have h0 := (key.subst (M := M + 1) (e := e) (fun v => (hθ v).1.trans (Nat.le_succ M))
      (Nat.succ_pos M) (fun v => (hθ v).2)).of_le (d' := e + k) (by omega) le_rfl
    have hr : (La.subst θ).hyps.length ≤ La.hyps.length := by
      simp [Law.subst]
    refine (h0.apply hD hr hH).mono_bounds le_rfl ?_
    unfold Law.stepConst
    generalize La.hyps.length = r
    generalize 2 ^ q * (2866 * (La.size + q + 1) ^ 6) = C
    nlinarith [Nat.zero_le (r * M), Nat.zero_le (C * t), Nat.zero_le r]⟩

/-- The generator of `stepOfAbstract.pack`. -/
def stepOfAbstract.gen (τ : TautFam) {q : ℕ} (La : Law (Fin q)) (θ : Fin q → Formula W)
    (πsH : List (Derivation W)) : List (Derivation W) :=
  (stepOfAbstract.pack τ La θ πsH).1

/-- `Law.step_of_abstract` with realizers: the statement in the form of the library, relative to
a family `τ` of generators of the small-tautology lemma. -/
@[blueprint "uni:law-step-of-abstract"
  (statement := /-- \emph{One step from an abstract law, with realizers.} Let $\tau$ be a
    generator of the small-tautology lemma, $L_a$ a valid law over the atoms $0,\dots,q-1$ with
    $\mathrm{dp}(L_a)+2\le k$, and $\theta$ a substitution by formulas of size $\le M$ and
    depth $\le e$. If $(\eta_1,\dots,\eta_r)$ realizes
    $\mathsf{PTK}[D,t]\vdash^{\mathrm{each}}_{\mathcal H}$ of the hypotheses of $L_a\theta$
    ($D\ge e+k$), then the list $(\eta\,\pi_j\theta)_j$, where $\eta=\eta_1\cdots\eta_r$ and
    $(\pi_j)_j$ is the generator of the small-consequence lemma for $L_a$, realizes
    $\mathsf{PTK}[D,\ \mathrm{stepConst}(L_a)(t+M+1)]\vdash^{\mathrm{each}}_{\mathcal H}$ of the
    conclusions of $L_a\theta$. -/)]
theorem _root_.TC0SubExp.Law.realizes_step_of_abstract {τ : TautFam} {q : ℕ}
    (hτ : IsTautGen (τ q)) (La : Law (Fin q)) (hval : La.Valid) {k : ℕ} (hk : La.depth + 2 ≤ k)
    (θ : Fin q → Formula W) {L : Law W} (hL : La.subst θ = L) {M e D t : ℕ}
    {hyps : Set (Sequent W)} {πsH : List (Derivation W)}
    (hθ : ∀ v, (θ v).size ≤ M ∧ (θ v).depth ≤ e) (hD : e + k ≤ D)
    (hH : RealizesEach πsH hyps D t L.hyps) :
    RealizesEach (stepOfAbstract.gen τ La θ πsH) hyps D (La.stepConst * (t + M + 1)) L.concl :=
  (stepOfAbstract.pack τ La θ πsH).2 hτ hval hk hL hθ hD hH

/-- The generator of a step from an abstract law, unfolded (by `rfl`): the derivations of the
abstract law by the small-consequence lemma (a constant: they do not depend on the instance),
with the substitution applied to every line, each after the concatenated derivations of the
hypotheses. -/
theorem stepOfAbstract.gen_eq (τ : TautFam) {q : ℕ} (La : Law (Fin q)) (θ : Fin q → Formula W)
    (πsH : List (Derivation W)) :
    stepOfAbstract.gen τ La θ πsH =
      (((La.validGen (τ q) (List.finRange q)).map (List.map (Sequent.subst θ))).map
        (πsH.flatten ++ ·)) := rfl

example : type_of% @Law.derivable_of_abstract.{v} := fun La hval _ hk θ _ hL _ _ hθ =>
  let ⟨τ, hτ⟩ := exists_tautFam
  ((derivableOfAbstract.pack τ La θ).2 (hτ _) hval hk hL hθ).derivable

example : type_of% @Law.step_of_abstract.{v} := fun La hval _ hk θ _ hL _ _ _ _ _ hθ hD hH =>
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hH⟩ := hH.exists_realizesEach
  (Law.realizes_step_of_abstract (hτ _) La hval hk θ hL hθ hD hH).derivesEach

end PTK

end TC0SubExp
