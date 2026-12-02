import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.ModLaws
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsUnsigned

/-!
# The derivations of `ArithImpl/ModLaws.lean` named

The twin of `TC0SubExp/ArithImpl/ModLaws.lean`: for every statement that produces a derivation, in
the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`, the packs that it could not write ported by hand (part F of stage U3); every
pack is the proof of the library after renaming, with the changes that the realized form forces
(named in the docstring of the pack). Two generators take more data than the frozen form:
`resStep_decSeq_mux.gen` takes the decidable propositions `p pa pb` with their instances, and
`resStep_case.gen` takes the count `v` and the decided proposition `p` of the state.
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `modIsValLaw_derivable` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def modIsValLaw.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → List (Formula V) → ℕ → List (Derivation V) //
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q r : ℕ) (As : List (Formula V)) (v M e : ℕ),
        (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
          (modIsValLaw q r As v).Realized (ρ V q r As v) (e + 8)
            (c * ((As.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q r As v M e hAs => ?main⟩
    case main =>
      /-- The horizon is the length $n=\ell$ of the list; all budgets are expressions in $n$
      and $M$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = As.length := ⟨_, rfl⟩
      rw [← hn]
      refine Law.Realized.of_le ?core le_rfl (hc n M)
      have hℓ : As.length ≤ n := hn.ge
      let H : Set (Sequent V) := {H | H ∈ (modIsValLaw q r As v).hyps}
      have bL := exactCover_list_bdd hAs hℓ
      have bT := fun j => exactCover_thr_bdd hAs hℓ j
      have bmod := modIsVal_modIs_bdd q r hAs hℓ
      /-- The two hypotheses of the law: at least $v$ and not at least $v+1$ formulas are
      true. -/
      have h₁ : Realizes _ H (e + 8) (n * M + 2) ([] ⟹ [thr v As]) :=
        Realizes.hyp_le (by simp [H, modIsValLaw])
          (by
            have := bT v
            seq_arith)
          (by
            have := bT v
            seq_arith)
      have h₂ : Realizes _ H (e + 8) (n * M + 2) ([thr (v + 1) As] ⟹ []) :=
        Realizes.hyp_le (by simp [H, modIsValLaw])
          (by
            have := bT (v + 1)
            seq_arith)
          (by
            have := bT (v + 1)
            seq_arith)
      /-- Evaluation in the counting state: the residue formula is the instance of the formal
      formula at the thresholds, and it is decided by its truth value under
      $t_u\mapsto[u\le v]$, which is "$v\le\ell$ and $v\bmod q=r$". -/
      have key := Realizes.decSeq_subst_count As (modIsAtom q r As.length) h₁ h₂ bL.1
        (e := e + 1) (by omega) (N := 4 * (n + 1) + 1) (k := 3) (modIsAtom_bdd q r hℓ) (by omega)
      rw [modIsAtom_subst] at key
      have key' := key.decSeq_congr (modIsAtom_eval q r As.length v)
      /-- If $v>\ell$ the hypotheses are contradictory: the empty sequent. -/
      have hE : As.length < v → Realizes _ H (e + 8) _ ([] ⟹ []) := fun hv =>
        h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
          ((Realizes.thr_of_length_lt hv).mono_bounds (d' := e + 8) (s' := n * M + 2) (by omega)
            (by omega))
      /-- The two cases $v\le\ell$ (the evaluation) and $v>\ell$ (weakening of the empty
      sequent) are joined; the sizes add up. -/
      have hfin : Realizes _ H (e + 8) _ (decSeq (v % q = r) (modIs q r As)) :=
        Realizes.count_dichotomy (v ≤ As.length)
          (fun hv => key'.decSeq_congr (and_iff_right hv))
          (fun hv => Realizes.decSeq_intro
            (fun _ => (hE (not_le.1 hv)).weaken_le (Γ' := []) (Δ' := [modIs q r As])
              (List.Subset.refl _) (List.nil_subset _)
              (by
                have := bmod.2
                seq_arith)
              (L := (n + 1) * (2 * (n * M) + 5) + 2)
              (by
                have := bmod.1
                seq_arith))
            (fun _ => (hE (not_le.1 hv)).weaken_le (Γ' := [modIs q r As]) (Δ' := [])
              (List.nil_subset _) (List.Subset.refl _)
              (by
                have := bmod.2
                seq_arith)
              (L := (n + 1) * (2 * (n * M) + 5) + 2)
              (by
                have := bmod.1
                seq_arith)))
      have fin := RealizesEach.single hfin
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `modIsValLaw.pack`. -/
def modIsValLaw.gen (V : Type u) [DecidableEq V] (q r : ℕ) (As : List (Formula V)) (v : ℕ) :
    List (Derivation V) :=
  (modIsValLaw.pack).1 V q r As v

/-- `modIsValLaw_derivable` with the generator named. -/
@[blueprint "uni:modisvallaw-realized"
  (statement := /-- The statement `modIsValLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem modIsValLaw_realized :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q r : ℕ) (As : List (Formula V)) (v M e : ℕ),
      (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
        (modIsValLaw q r As v).Realized (modIsValLaw.gen V q r As v) (e + 8)
          (c * ((As.length + 1) * (M + 1)) ^ c) :=
  (modIsValLaw.pack).2

/-- The statement of the library, `modIsValLaw_derivable`, from the pack. -/
theorem modIsValLaw' : type_of% @TC0SubExp.ArithImpl.modIsValLaw_derivable.{u} := by
  classical
  obtain ⟨c, hc⟩ := modIsValLaw_realized
  refine ⟨c, ?_⟩
  intro V q r As v M e h1
  exact (hc q r As v M e h1).derivable

/-- `modIsVal_decSeq` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a constant
in front. The proof is the proof of the library after renaming. -/
def modIsVal_decSeq.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → List (Formula V) → ℕ → Derivation V →
         Derivation V → Derivation V //
      ∃ c : ℕ, ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ π₂ : Derivation V} [DecidableEq V]
        (q r : ℕ) (As : List (Formula V)) {v n M e D t : ℕ},
        (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) → As.length ≤ n → e + 8 ≤ D →
        Realizes π₁ hyps D t ([] ⟹ [thr v As]) → Realizes π₂ hyps D t ([thr (v + 1) As] ⟹ []) →
          Realizes (ρ V q r As v π₁ π₂) hyps D (2 * (t + t) + c * ((n + 1) * (M + 1)) ^ c)
            (decSeq (v % q = r) (modIs q r As))} :=
  ⟨_, by
    obtain ⟨c, hc⟩ := modIsValLaw_realized
    exact ⟨c, fun {V hyps} _ _ _ q r As {v n M e D t} hAs hn hD h₁ h₂ =>
      ((Law.Realized.of_le (hc q r As v M e hAs) le_rfl (polyBound_mono hn le_rfl)).apply (r := 2)
        hD (by simp [modIsValLaw]) (RealizesEach.cons h₁ (RealizesEach.single h₂))).head⟩⟩

/-- The generator of `modIsVal_decSeq.pack`. -/
def modIsVal_decSeq.gen (V : Type u) [DecidableEq V] (q r : ℕ) (As : List (Formula V)) (v : ℕ)
    (π₁ π₂ : Derivation V) :
    Derivation V :=
  (modIsVal_decSeq.pack).1 V q r As v π₁ π₂

/-- `modIsVal_decSeq` with the generator named. -/
@[blueprint "uni:modisval-decseq-realized"
  (statement := /-- The statement `modIsVal\_decSeq` of the library with its derivations named: the
    generator of this pack, a function of the data of the statement and not of its bounds, realizes
    it, relative to the generators that are its parameters. -/)]
theorem modIsVal_decSeq_realizes :
    ∃ c : ℕ, ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ π₂ : Derivation V} [DecidableEq V]
      (q r : ℕ) (As : List (Formula V)) {v n M e D t : ℕ},
      (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) → As.length ≤ n → e + 8 ≤ D →
      Realizes π₁ hyps D t ([] ⟹ [thr v As]) → Realizes π₂ hyps D t ([thr (v + 1) As] ⟹ []) →
        Realizes (modIsVal_decSeq.gen V q r As v π₁ π₂) hyps D
          (2 * (t + t) + c * ((n + 1) * (M + 1)) ^ c) (decSeq (v % q = r) (modIs q r As)) :=
  (modIsVal_decSeq.pack).2

/-- The statement of the library, `modIsVal_decSeq`, from the pack. -/
theorem modIsVal_decSeq' : type_of% @TC0SubExp.ArithImpl.modIsVal_decSeq.{u} := by
  classical
  obtain ⟨c, hc⟩ := modIsVal_decSeq_realizes
  refine ⟨c, ?_⟩
  intro V hyps q r As v n M e D t h1 h2 h3 h4 h5
  obtain ⟨_, h4'⟩ := h4.exists_realizes
  obtain ⟨_, h5'⟩ := h5.exists_realizes
  exact (hc q r As h1 h2 h3 h4' h5').derives

/-- `modOneHotLaw_derivable` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def modOneHotLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → List (Formula V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (As : List (Formula V)) (M e : ℕ),
        1 ≤ q → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
          (modOneHotLaw q As).Realized (ρ V q As) (e + 8) (c * ((As.length + q + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := exactCoverLaw_realized hτ
    obtain ⟨c₂, h₂⟩ := modIsVal_decSeq_realizes
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q As M e hq hAs => ?main⟩
    case main =>
      /-- The horizon is $n=\ell+q$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = As.length + q := ⟨_, rfl⟩
      rw [← hn]
      refine Law.Realized.of_le ?core le_rfl (hc n M)
      have hℓ : As.length ≤ n := by omega
      have hqn : q ≤ n := by omega
      let H : Set (Sequent V) := {H | H ∈ (modOneHotLaw q As).hyps}
      have bL := exactCover_list_bdd hAs hℓ
      have bE := fun j => exactCover_exact_bdd hAs hℓ j
      have bmod : ∀ r < q, (modIs q r As).size ≤ (n + 1) * (2 * (n * M) + 5) + 1 ∧
          (modIs q r As).depth ≤ e + 8 := fun r _ => bdd_mono (modIsVal_modIs_bdd q r hAs hℓ)
      /-- The cover: some count is exact. -/
      have cover : Realizes _ H (e + 8) (c₁ * ((n + 1) * (M + 1)) ^ c₁)
          ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As) :=
        ((h₁ As M e hAs).apply_nil rfl).head.mono_bounds (by omega) (polyBound_mono hℓ le_rfl)
      /-- The case of the exact count $v$: the two thresholds, and the family is decided as the
      indicator family of $v\bmod q$, hence one-hot. -/
      have fin := RealizesEach.by_cases_range (fun v => Formula.exact v As) cover
        (fun v _ =>
          have hex : Realizes _ (insert ([] ⟹ [Formula.exact v As]) H) (e + 8) (2 * (n * M) + 5)
              ([] ⟹ [Formula.exact v As]) :=
            Realizes.hyp_le (Set.mem_insert _ _)
              (by
                have := bE v
                seq_arith)
              (by
                have := bE v
                seq_arith)
          have hc := Realizes.count_of_exact hex bL.1
          RealizesEach.oneHotSeqs_of_decSeq (b := v % q)
            (fun r _ => (h₂ q r As hAs hℓ le_rfl hc.1 hc.2).decSeq_congr eq_comm)
            (Nat.mod_lt _ hq) bmod hqn)
        (Nat.succ_pos _) (m := n + 1) (by omega) (fun j _ => (bE j).1)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `modOneHotLaw.pack`. -/
def modOneHotLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ) (As : List (Formula V)) :
    List (Derivation V) :=
  (modOneHotLaw.pack τ).1 V q As

/-- `modOneHotLaw_derivable` with the generator named. -/
@[blueprint "uni:modonehotlaw-realized"
  (statement := /-- The statement `modOneHotLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem modOneHotLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (As : List (Formula V)) (M e : ℕ),
      1 ≤ q → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
        (modOneHotLaw q As).Realized (modOneHotLaw.gen τ V q As) (e + 8)
          (c * ((As.length + q + 1) * (M + 1)) ^ c) :=
  (modOneHotLaw.pack τ).2 hτ

/-- The statement of the library, `modOneHotLaw_derivable`, from the pack. -/
theorem modOneHotLaw' : type_of% @TC0SubExp.ArithImpl.modOneHotLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := modOneHotLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V q As M e h1 h2
  exact (hc q As M e h1 h2).derivable

/-- `_root_.TC0SubExp.PTK.Derives.resStep_decSeq_mux` (`ArithImpl/ModLaws.lean`) with the
derivations named: a pack without a constant. The generator is the evaluation of the formal
`mux` over three atoms in the decided state (`decSeqSubst.gen`); it takes the three truth values
as decidable propositions (the frozen form had the propositions without their instances). -/
def _root_.TC0SubExp.PTK.resStep_decSeq_mux.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → Formula V →
         (p pa pb : Prop) → [Decidable p] → [Decidable pa] → [Decidable pb] →
         Derivation V → Derivation V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {c a b : Formula V} {p pa pb : Prop}
        {π₁ π₂ π₃ : Derivation V} [DecidableEq V] [Decidable p] [Decidable pa] [Decidable pb]
        {M e d t₁ t₂ t₃ : ℕ}, Realizes π₁ hyps d t₁ (decSeq p c) →
        Realizes π₂ hyps d t₂ (decSeq pa a) → Realizes π₃ hyps d t₃ (decSeq pb b) →
        c.size ≤ M ∧ c.depth ≤ e → a.size ≤ M ∧ a.depth ≤ e →
        b.size ≤ M ∧ b.depth ≤ e → e + 3 ≤ d →
          Realizes (ρ V c a b p pa pb π₁ π₂ π₃) hyps d
            (8 * (t₁ + t₂ + t₃) + 200 * 8 ^ 6 * (M + 1))
            (decSeq (if p then pa else pb) (mux c a b))} :=
  ⟨fun _ _ c a b p pa pb _ _ _ π₁ π₂ π₃ =>
    decSeqSubst.gen (fun v => ![decide p, decide pa, decide pb] v = true) ![c, a, b]
      (mux (var 0) (var 1) (var 2)) ![π₁, π₂, π₃],
   fun {V hyps c a b p pa pb π₁ π₂ π₃} _ _ _ _ {M e d t₁ t₂ t₃} hc ha hb bc ba bb hd => by
    have table : ∀ x y z : Bool,
        (mux (var 0) (var 1) (var 2) : Formula (Fin 3)).eval ![x, y, z] = (if x then y else z) := by
      decide
    have atoms : ∀ v, (![c, a, b] v).size ≤ M ∧ (![c, a, b] v).depth ≤ e :=
      bdd_vecCons bc <| bdd_vecCons ba <| bdd_vecCons bb bdd_vecEmpty
    have key := Realizes.decSeq_subst_bool (ς := ![π₁, π₂, π₃]) ![decide p, decide pa, decide pb]
      ![c, a, b] (mux (var 0) (var 1) (var 2)) (t := t₁ + t₂ + t₃) (N := 8) (k := 3)
      (fun v _ => by
        fin_cases v
        · exact (hc.mono_bounds le_rfl (by omega)).decSeq_congr (by simp)
        · exact (ha.mono_bounds le_rfl (by omega)).decSeq_congr (by simp)
        · exact (hb.mono_bounds le_rfl (by omega)).decSeq_congr (by simp))
      (fun v _ => atoms v) (by decide) (by omega)
    exact key.decSeq_congr (by
      rw [table]
      by_cases hp : p <;> simp [hp])⟩

/-- The generator of `_root_.TC0SubExp.PTK.resStep_decSeq_mux.pack`. -/
def _root_.TC0SubExp.PTK.resStep_decSeq_mux.gen (V : Type u) [DecidableEq V] (c a b : Formula V)
    (p pa pb : Prop) [Decidable p] [Decidable pa] [Decidable pb] (π₁ π₂ π₃ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.resStep_decSeq_mux.pack).1 V c a b p pa pb π₁ π₂ π₃

/-- `_root_.TC0SubExp.PTK.Derives.resStep_decSeq_mux` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-resstep-decseq-mux-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.resStep\_decSeq\_mux` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.resStep_decSeq_mux :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {c a b : Formula V} {p pa pb : Prop}
      {π₁ π₂ π₃ : Derivation V} [DecidableEq V] [Decidable p] [Decidable pa] [Decidable pb]
      {M e d t₁ t₂ t₃ : ℕ}, Realizes π₁ hyps d t₁ (decSeq p c) →
      Realizes π₂ hyps d t₂ (decSeq pa a) → Realizes π₃ hyps d t₃ (decSeq pb b) →
      c.size ≤ M ∧ c.depth ≤ e → a.size ≤ M ∧ a.depth ≤ e →
      b.size ≤ M ∧ b.depth ≤ e → e + 3 ≤ d →
        Realizes (_root_.TC0SubExp.PTK.resStep_decSeq_mux.gen V c a b p pa pb π₁ π₂ π₃) hyps d
          (8 * (t₁ + t₂ + t₃) + 200 * 8 ^ 6 * (M + 1))
          (decSeq (if p then pa else pb) (mux c a b)) :=
  (_root_.TC0SubExp.PTK.resStep_decSeq_mux.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.resStep_decSeq_mux`, from the
pack. -/
theorem _root_.TC0SubExp.PTK.resStep_decSeq_mux' :
    type_of% @TC0SubExp.PTK.Derives.resStep_decSeq_mux.{u} := by
  classical
  intro V hyps c a b p pa pb _ _ _ M e d t₁ t₂ t₃ hc ha hb bc ba bb hd
  obtain ⟨_, hc'⟩ := hc.exists_realizes
  obtain ⟨_, ha'⟩ := ha.exists_realizes
  obtain ⟨_, hb'⟩ := hb.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.resStep_decSeq_mux) hc' ha' hb' bc ba bb hd).derives

/-- `resStep_case_derivesEach` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming; the generator takes the
state, the count `v` and the decided proposition `p` (the frozen form had `V q X W r` only). -/
def resStep_case.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → ℕ → ℕ → ℕ → (p : Prop) →
         [Decidable p] → List (Derivation V) //
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q : ℕ) (X : BitSeq V)
        (W r v m M e : ℕ) (p : Prop) [Decidable p],
        1 ≤ q → BitSeq.Bounded X (W + 1) M e → W + q ≤ m → r < q →
        ([] ⟹ [Formula.exact v (modList q X W)]) ∈ hyps → decSeq p (X W) ∈ hyps →
          RealizesEach (ρ V q X W r v p) hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs (resIs q X (W + 1) r)
              (mux (X W) (resIs q X W ((r + q - 2 ^ W % q) % q)) (resIs q X W r)))} :=
  ⟨_, by
    obtain ⟨c₂, h₂⟩ := modIsVal_decSeq_realizes
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ H q X W r v m M e p _ hq hX hm hr hE hP =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      have hW : W + 1 ≤ m := by omega
      have hqm : q ≤ m := by omega
      have hX₀ : BitSeq.Bounded X W M e := hX.mono (Nat.le_succ W) le_rfl le_rfl
      have bA := resStep_modList_bdd q hX₀
      have bA' := resStep_modList_bdd q hX
      have hℓ := resStep_length_modList_le hq X (Nat.le_of_succ_le hW) hqm
      have hℓ' := resStep_length_modList_le hq X hW hqm
      have bL := exactCover_list_bdd bA hℓ
      have bL' := exactCover_list_bdd bA' hℓ'
      have bE := exactCover_exact_bdd bA hℓ v
      have bXW := hX W (Nat.lt_succ_self W)
      have hcq : 2 ^ W % q < q := Nat.mod_lt _ hq
      have bR := fun r' => size_depth_resIs_le hq hX₀ (Nat.le_of_succ_le hW) hqm r'
      have bR' := size_depth_resIs_le hq hX hW hqm r
      have hEx : Realizes _ H (e + 10) (2 * (m * m * M) + 4 + 1)
          ([] ⟹ [Formula.exact v (modList q X W)]) :=
        Realizes.hyp_le hE (by seq_arith) (by seq_arith)
      have hF : Realizes _ H (e + 10) (M + 1) (decSeq p (X W)) :=
        Realizes.hyp_le hP
          (by
            rw [(size_depth_decSeq p (X W)).2]
            omega)
          (by
            rw [(size_depth_decSeq p (X W)).1]
            omega)
      have hcnt := Realizes.count_of_exact hEx bL.1
      have hcnt' := Realizes.count_thr_replicate_decSeq (X W) (2 ^ W % q) (modList q X W) hF
        hcnt.1 hcnt.2 (S := m * m * M) (le_trans (Nat.succ_le_succ bL'.2) (by omega)) bL'.1
      have hT₁ := hcnt'.1.mono_bounds le_rfl
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hcq.le.trans hqm)) _)
      have hT₂ := hcnt'.2.mono_bounds le_rfl
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hcq.le.trans hqm)) _)
      have hA' := h₂ q r (modList q X (W + 1)) bA' hℓ' (by omega) hT₁ hT₂
      have hA₁ := h₂ q ((r + q - 2 ^ W % q) % q) (modList q X W) bA hℓ (by omega) hcnt.1 hcnt.2
      have hA₀ := h₂ q r (modList q X W) bA hℓ (by omega) hcnt.1 hcnt.2
      have hmux := Realizes.resStep_decSeq_mux hF hA₁ hA₀ (M := M + indResIsSize m M)
        (e := e + 4) (bdd_mono bXW) (bdd_mono (bR _)) (bdd_mono (bR _)) (by omega)
      have fin := RealizesEach.iffSeqs_of_decSeq hA' hmux (resStep_index_iff p hcq hr)
        (M := 2 * M + 2 * indResIsSize m M + 4) (bdd_mono bR')
        (bdd_mono (resStep_mux_bdd bXW (bR _) (bR _)))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resStep_case.pack`. -/
def resStep_case.gen (V : Type u) [DecidableEq V] (q : ℕ) (X : BitSeq V) (W r v : ℕ) (p : Prop)
    [Decidable p] : List (Derivation V) :=
  (resStep_case.pack).1 V q X W r v p

/-- `resStep_case_derivesEach` with the generator named. -/
@[blueprint "uni:resstep-case-realized"
  (statement := /-- The statement `resStep\_case\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem resStep_case_realizesEach :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q : ℕ) (X : BitSeq V)
      (W r v m M e : ℕ) (p : Prop) [Decidable p],
      1 ≤ q → BitSeq.Bounded X (W + 1) M e → W + q ≤ m → r < q →
      ([] ⟹ [Formula.exact v (modList q X W)]) ∈ hyps → decSeq p (X W) ∈ hyps →
        RealizesEach (resStep_case.gen V q X W r v p) hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs (resIs q X (W + 1) r)
            (mux (X W) (resIs q X W ((r + q - 2 ^ W % q) % q)) (resIs q X W r))) :=
  (resStep_case.pack).2

/-- The statement of the library, `resStep_case_derivesEach`, from the pack. -/
theorem resStep_case' : type_of% @TC0SubExp.ArithImpl.resStep_case_derivesEach.{u} := by
  classical
  obtain ⟨c, hc⟩ := resStep_case_realizesEach
  refine ⟨c, ?_⟩
  intro V hyps q X W r v m M e p _ h1 h2 h3 h4 h5 h6
  exact (hc hyps q X W r v m M e p h1 h2 h3 h4 h5 h6).derivesEach

/-- `resStepLaw_derivable` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def resStepLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (X : BitSeq V) (W M e : ℕ),
        1 ≤ q → BitSeq.Bounded X (W + 1) M e →
          (resStepLaw q X W).Realized (ρ V q X W) (e + 10) (c * ((W + q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := exactCoverLaw_realized hτ
    obtain ⟨c₂, h₂⟩ := resStep_case_realizesEach
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q X W M e hq hX => ?main⟩
    case main =>
      /-- The horizon is $m=W+q$; the weighted list $L=\mathrm{ml}_q(X;W)$ has at most $m^2$
      formulas. -/
      obtain ⟨m, hm⟩ : ∃ m, m = W + q := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hW : W ≤ m := by omega
      have hqm : q ≤ m := by omega
      let H : Set (Sequent V) := {H | H ∈ (resStepLaw q X W).hyps}
      have bA := resStep_modList_bdd q (hX.mono (Nat.le_succ W) le_rfl le_rfl)
      have hℓ := resStep_length_modList_le hq X hW hqm
      have bE := fun j => exactCover_exact_bdd bA hℓ j
      have bXW := hX W (Nat.lt_succ_self W)
      /-- The cover: some count of $L$ is exact. -/
      have cover : Realizes _ H (e + 10) (c₁ * ((m * m + 1) * (M + 1)) ^ c₁)
          ([] ⟹ (List.range ((modList q X W).length + 1)).map fun v =>
            Formula.exact v (modList q X W)) :=
        ((h₁ (modList q X W) M e bA).apply_nil rfl).head.mono_bounds (by omega)
          (polyBound_mono hℓ le_rfl)
      /-- For every residue $r<q$: the flat case distinction over the exact count $v$ of $L$,
      and the two cases of the bit $X_W$; each state is the lemma above. -/
      have fin : RealizesEach _ H (e + 10) _
          (BitSeq.eqSeqs (resIs q X (W + 1))
            (fun r => mux (X W) (resIs q X W ((r + q - 2 ^ W % q) % q)) (resIs q X W r)) q) :=
        RealizesEach.eqSeqs fun r hr =>
          RealizesEach.by_cases_range (fun v => Formula.exact v (modList q X W)) cover
            (fun v _ => RealizesEach.by_cases_hyp_le (X W) (M := M)
              (h₂ _ q X W r v m M e True hq hX hm.ge hr
                (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
              (h₂ _ q X W r v m M e False hq hX hm.ge hr
                (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
              (bdd_mono bXW))
            (Nat.succ_pos _) (m := m * m + 1) (by omega) (fun j _ => (bE j).1)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resStepLaw.pack`. -/
def resStepLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ) (X : BitSeq V) (W : ℕ) :
    List (Derivation V) :=
  (resStepLaw.pack τ).1 V q X W

/-- `resStepLaw_derivable` with the generator named. -/
@[blueprint "uni:ressteplaw-realized"
  (statement := /-- The statement `resStepLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resStepLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (X : BitSeq V) (W M e : ℕ),
      1 ≤ q → BitSeq.Bounded X (W + 1) M e →
        (resStepLaw q X W).Realized (resStepLaw.gen τ V q X W) (e + 10)
          (c * ((W + q + 1) * (M + 1)) ^ c) :=
  (resStepLaw.pack τ).2 hτ

/-- The statement of the library, `resStepLaw_derivable`, from the pack. -/
theorem resStepLaw' : type_of% @TC0SubExp.ArithImpl.resStepLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := resStepLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V q X W M e h1 h2
  exact (hc q X W M e h1 h2).derivable

/-- `resStep_derivesEach` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def resStep.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q : ℕ) (X : BitSeq V)
        (i m M e r : ℕ),
        1 ≤ q → BitSeq.Bounded X (i + 1) M e → i + q ≤ m → r < q →
          RealizesEach (ρ V q X i r) hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs (resIs q X (i + 1) r)
              (mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r)))} :=
  ⟨_, fun hτ => by
    obtain ⟨c, hc⟩ := resStepLaw_realized hτ
    exact ⟨c, fun hyps q X i m M e r hq hX hm hr =>
      (RealizesEach.eqSeqs_bit (X := resIs q X (i + 1))
        (Y := fun r => mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r))
        ((hc q X i M e hq hX).apply_nil rfl) hr).mono_bounds le_rfl (polyBound_mono hm le_rfl)⟩⟩

/-- The generator of `resStep.pack`. -/
def resStep.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ) (X : BitSeq V) (i r : ℕ) :
    List (Derivation V) :=
  (resStep.pack τ).1 V q X i r

/-- `resStep_derivesEach` with the generator named. -/
@[blueprint "uni:resstep-realized"
  (statement := /-- The statement `resStep\_derivesEach` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resStep_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q : ℕ) (X : BitSeq V)
      (i m M e r : ℕ),
      1 ≤ q → BitSeq.Bounded X (i + 1) M e → i + q ≤ m → r < q →
        RealizesEach (resStep.gen τ V q X i r) hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs (resIs q X (i + 1) r)
            (mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r))) :=
  (resStep.pack τ).2 hτ

/-- The statement of the library, `resStep_derivesEach`, from the pack. -/
theorem resStep' : type_of% @TC0SubExp.ArithImpl.resStep_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := resStep_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps q X i m M e r h1 h2 h3 h4
  exact (hc hyps q X i m M e r h1 h2 h3 h4).derivesEach

/-- `resHighLaw_derivable` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming, with `W' - W` in the
data positions in place of the `n` of `W' = W + n`. -/
def resHighLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (X : BitSeq V) (W W' M e : ℕ),
        1 ≤ q → W ≤ W' → BitSeq.Bounded X W' M e →
          (resHighLaw q X W W').Realized (ρ V q X W W') (e + 10)
            (c * ((W' + q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨cS, hS⟩ := resStep_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q X W W' M e hq hWW' hX => ?main⟩
    case main =>
      /-- $W'=W+n$ with $n=W'-W$ (the generator sees $W'-W$, the bounds $n$); the horizon is
      $m=W'+q$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = W' - W := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, m = W' + q := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hqm : q ≤ m := by omega
      let H : Set (Sequent V) := {H | H ∈ (resHighLaw q X W W').hyps}
      let Inv : ℕ → List (Sequent V) := fun i =>
        BitSeq.eqSeqs (resIs q X (W + i)) (resIs q X W) q
      have bR : ∀ k, k ≤ W' → BitSeq.Bounded (resIs q X k) q (indResIsSize m M) (e + 4) :=
        fun k hk r _ => size_depth_resIs_le hq (hX.mono hk le_rfl le_rfl) (by omega) hqm r
      /-- The hypotheses of the law: the bits $W\le k<W'$ are false. -/
      have hz : ∀ k : ℕ, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 10) _
          (BitSeq.zeroSeqs X W W') := fun k =>
        (RealizesEach.zeroSeqs_of_hyps (fun P hP => Or.inl hP)
          (fun k _ hk => hX k hk)).mono_depth
      have hline : ∀ i k, i ≤ k → k ≤ W' - W →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 10) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.eqSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
          (bR (W + i) (by omega)) (bR W (by omega))).mono_depth
      /-- Base: the two families are the same. -/
      have h0 : RealizesEach _ H (e + 10) _ (Inv 0) :=
        (RealizesEach.eqSeqs_refl (bR W (by omega))).mono_depth
      /-- Step ($i<n$, $k=W+i$), for every $r<q$: the step law at $x=X_k$,
      $a=([X]^k_q=(r-c_k)\bmod q)$, $b=([X]^k_q=r)$, $u=([X]^{k+1}_q=r)$, $w=([X]^W_q=r)$. -/
      have hstep : ∀ i < W' - W,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 10) _ (Inv (i + 1)) := fun i hi =>
        RealizesEach.eqSeqs fun r hr =>
          Law.realizes_step_of_abstract (hτ _) _ resHighStepLaw_valid (k := 5) (by decide) _
            (resHighStepLaw_subst (X (W + i))
              (resIs q X (W + i) ((r + q - 2 ^ (W + i) % q) % q)) (resIs q X (W + i) r)
              (resIs q X (W + i + 1) r) (resIs q X W r))
            (resHighStep_atoms (hX (W + i) (by omega))
              (bR (W + i) (by omega) _ (Nat.mod_lt _ hq)) (bR (W + i) (by omega) r hr)
              (bR (W + i + 1) (by omega) r hr) (bR W (by omega) r hr))
            (by omega)
            (((RealizesEach.single ((hz i).zeroSeqs_bit (i := W + i) (by omega)
                (by omega))).append
              (hS _ q X (W + i) m M e r hq (hX.mono (by omega) le_rfl le_rfl) (by omega)
                hr).mono_depth).append ((hline i i le_rfl hi.le).eqSeqs_bit hr))
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ ($n\le m$ steps) with $2q$
      sequents per invariant. -/
      have fin := (RealizesEach.of_invariant Inv (W' - W) (ℓ := 2 * m)
        (fun _ _ => by
          rw [BitSeq.length_eqSeqs]
          omega) h0 hstep (hline _ _ le_rfl le_rfl)).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (show W' - W ≤ m by omega)) _) _)
      have hInv : Inv (W' - W) = BitSeq.eqSeqs (resIs q X W') (resIs q X W) q := by
        simp only [Inv]
        rw [show W + (W' - W) = W' by omega]
      rw [hInv] at fin
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resHighLaw.pack`. -/
def resHighLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ) (X : BitSeq V) (W W' : ℕ) :
    List (Derivation V) :=
  (resHighLaw.pack τ).1 V q X W W'

/-- `resHighLaw_derivable` with the generator named. -/
@[blueprint "uni:reshighlaw-realized"
  (statement := /-- The statement `resHighLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resHighLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (X : BitSeq V) (W W' M e : ℕ),
      1 ≤ q → W ≤ W' → BitSeq.Bounded X W' M e →
        (resHighLaw q X W W').Realized (resHighLaw.gen τ V q X W W') (e + 10)
          (c * ((W' + q + 1) * (M + 1)) ^ c) :=
  (resHighLaw.pack τ).2 hτ

/-- The statement of the library, `resHighLaw_derivable`, from the pack. -/
theorem resHighLaw' : type_of% @TC0SubExp.ArithImpl.resHighLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := resHighLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V q X W W' M e h1 h2 h3
  exact (hc q X W W' M e h1 h2 h3).derivable

/-- `resCongrLaw_derivable` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def resCongrLaw.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (X X' : BitSeq V) (W M e : ℕ),
        1 ≤ q → BitSeq.Bounded X W M e → BitSeq.Bounded X' W M e →
          (resCongrLaw q X X' W).Realized (ρ V q X X' W) (e + 8) (c * ((W + q + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q X X' W M e hq hX hX' => ?main⟩
    case main =>
      /-- The horizon is $m=W+q$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = W + q := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hyp : RealizesEach _ {H | H ∈ (resCongrLaw q X X' W).hyps} (e + 8) _
          (BitSeq.eqSeqs X X' W) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ h => h) hX hX').mono_depth
      have fin : RealizesEach _ {H | H ∈ (resCongrLaw q X X' W).hyps} (e + 8) _
          (BitSeq.eqSeqs (resIs q X W) (resIs q X' W) q) :=
        RealizesEach.eqSeqs fun r _ =>
          RealizesEach.resIs_congr (m := m) hq r hyp hX hX' (by omega) (by omega) (by omega)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resCongrLaw.pack`. -/
def resCongrLaw.gen (V : Type u) [DecidableEq V] (q : ℕ) (X X' : BitSeq V) (W : ℕ) :
    List (Derivation V) :=
  (resCongrLaw.pack).1 V q X X' W

/-- `resCongrLaw_derivable` with the generator named. -/
@[blueprint "uni:rescongrlaw-realized"
  (statement := /-- The statement `resCongrLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem resCongrLaw_realized :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (X X' : BitSeq V) (W M e : ℕ),
      1 ≤ q → BitSeq.Bounded X W M e → BitSeq.Bounded X' W M e →
        (resCongrLaw q X X' W).Realized (resCongrLaw.gen V q X X' W) (e + 8)
          (c * ((W + q + 1) * (M + 1)) ^ c) :=
  (resCongrLaw.pack).2

/-- The statement of the library, `resCongrLaw_derivable`, from the pack. -/
theorem resCongrLaw' : type_of% @TC0SubExp.ArithImpl.resCongrLaw_derivable.{u} := by
  classical
  obtain ⟨c, hc⟩ := resCongrLaw_realized
  refine ⟨c, ?_⟩
  intro V q X X' W M e h1 h2 h3
  exact (hc q X X' W M e h1 h2 h3).derivable

/-- `resOfNatLaw_derivable` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def resOfNatLaw.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → List (Derivation V) //
      ∃ c : ℕ, ∀ (V : Type u) [DecidableEq V] (q k W : ℕ),
        1 ≤ q →
          (resOfNatLaw V q k W).Realized (ρ V q k W) 8 (c * (W + q + 1) ^ c)} :=
  ⟨_, by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun V _ q k W hq => ?main⟩
    case main =>
      /-- The horizon is $m=W+q$; the size is a function of $m$ alone (the second argument of
      the size function is a dummy variable $M=0$). -/
      obtain ⟨m, hm⟩ : ∃ m, m = W + q := ⟨_, rfl⟩
      obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 0 := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl
        ((hc m M).trans (le_of_eq (by rw [hM, Nat.zero_add, Nat.mul_one])))
      let H : Set (Sequent V) := {H | H ∈ (resOfNatLaw V q k W).hyps}
      have bR := size_depth_resIs_le (X := (BitSeq.ofNat k : BitSeq V)) hq (bounded_ofNat k W)
        (show W ≤ m by omega) (show q ≤ m by omega) (k % 2 ^ W % q)
      /-- The formula is closed and true: evaluation. -/
      have key : Realizes _ H 8 _
          (decSeq True (resIs q (BitSeq.ofNat k : BitSeq V) W (k % 2 ^ W % q))) :=
        Realizes.count_of_closed (resOfNat_vars q k W _) (fun _ => false)
          (by
            rw [eval_resIs, BitSeq.val_ofNat]
            simp)
          bR.1 (bR.2.trans (by omega)) (by omega)
      have fin := RealizesEach.single (key.of_decSeq_pos trivial)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resOfNatLaw.pack`. -/
def resOfNatLaw.gen (V : Type u) [DecidableEq V] (q k W : ℕ) : List (Derivation V) :=
  (resOfNatLaw.pack).1 V q k W

/-- `resOfNatLaw_derivable` with the generator named. -/
@[blueprint "uni:resofnatlaw-realized"
  (statement := /-- The statement `resOfNatLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem resOfNatLaw_realized :
    ∃ c : ℕ, ∀ (V : Type u) [DecidableEq V] (q k W : ℕ),
      1 ≤ q →
        (resOfNatLaw V q k W).Realized (resOfNatLaw.gen V q k W) 8 (c * (W + q + 1) ^ c) :=
  (resOfNatLaw.pack).2

/-- The statement of the library, `resOfNatLaw_derivable`, from the pack. -/
theorem resOfNatLaw' : type_of% @TC0SubExp.ArithImpl.resOfNatLaw_derivable.{u} := by
  classical
  obtain ⟨c, hc⟩ := resOfNatLaw_realized
  refine ⟨c, ?_⟩
  intro V q k W h1
  exact (hc V q k W h1).derivable

/-- `resIsZero_decSeq` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a constant
in front. The proof is the proof of the library after renaming. -/
def resIsZero_decSeq.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → Derivation V //
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q r : ℕ) (X : BitSeq V),
          Realizes (ρ V q r X) hyps 8 c (decSeq (r = 0) (resIs q X 0 r))} :=
  ⟨_, by
    obtain ⟨c, hc⟩ := modIsVal_decSeq_realizes
    refine ⟨2 * (2 + 2) + c * ((0 + 1) * (0 + 1)) ^ c, fun {V} _ hyps q r X => ?_⟩
    have h := hc (hyps := hyps) q r ([] : List (Formula V)) (v := 0) (n := 0) (M := 0) (e := 0)
      (D := 8) (t := 2) (by simp) (by simp) (by omega)
      ((Realizes.thr_zero []).mono_bounds (by simp) (by simp))
      ((Realizes.thr_succ_nil 0).mono_bounds (by omega) le_rfl)
    exact h.decSeq_congr (by
      rw [Nat.zero_mod]
      exact eq_comm)⟩

/-- The generator of `resIsZero_decSeq.pack`. -/
def resIsZero_decSeq.gen (V : Type u) [DecidableEq V] (q r : ℕ) (X : BitSeq V) : Derivation V :=
  (resIsZero_decSeq.pack).1 V q r X

/-- `resIsZero_decSeq` with the generator named. -/
@[blueprint "uni:resiszero-decseq-realized"
  (statement := /-- The statement `resIsZero\_decSeq` of the library with its derivations named: the
    generator of this pack, a function of the data of the statement and not of its bounds, realizes
    it, relative to the generators that are its parameters. -/)]
theorem resIsZero_decSeq_realizes :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q r : ℕ) (X : BitSeq V),
        Realizes (resIsZero_decSeq.gen V q r X) hyps 8 c (decSeq (r = 0) (resIs q X 0 r)) :=
  (resIsZero_decSeq.pack).2

/-- The statement of the library, `resIsZero_decSeq`, from the pack. -/
theorem resIsZero_decSeq' : type_of% @TC0SubExp.ArithImpl.resIsZero_decSeq.{u} := by
  classical
  obtain ⟨c, hc⟩ := resIsZero_decSeq_realizes
  refine ⟨c, ?_⟩
  intro V hyps q r X
  exact (hc hyps q r X).derives

/-- `resAdd_concl_intro` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack without a
constant. The generator lists the two given derivations for every pair `a, b < q`, in the order
of the conclusions of the law. -/
def resAdd_concl_intro.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → ℕ → (ℕ → ℕ → Derivation V) →
         (ℕ → ℕ → Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {q : ℕ} {X Y : BitSeq V} {i d t₀ t₁ : ℕ}
        {π₁ π₂ : ℕ → ℕ → Derivation V} [DecidableEq V],
        (∀ a < q, ∀ b < q, Realizes (π₁ a b) hyps d t₀
          ([resIs q X i a, resIs q Y i b] ⟹ [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)])) →
        (∀ a < q, ∀ b < q, Realizes (π₂ a b) hyps d t₁
          ([resIs q X i a, resIs q Y i b, carry X Y i] ⟹
            [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)])) →
          RealizesEach (ρ V q X Y i π₁ π₂) hyps d (t₀ + t₁) (resAddLaw q X Y i).concl} :=
  ⟨fun _ _ q _ _ _ π₁ π₂ =>
    (List.range q).flatMap fun a => (List.range q).flatMap fun b => [π₁ a b, π₂ a b],
   fun h₀ h₁ =>
    realizesEach_flatMap _ fun a ha => realizesEach_flatMap _ fun b hb =>
      RealizesEach.cons (h₀ a (List.mem_range.1 ha) b (List.mem_range.1 hb))
        (RealizesEach.single (h₁ a (List.mem_range.1 ha) b (List.mem_range.1 hb)))⟩

/-- The generator of `resAdd_concl_intro.pack`. -/
def resAdd_concl_intro.gen (V : Type u) [DecidableEq V] (q : ℕ) (X Y : BitSeq V) (i : ℕ)
    (π₁ π₂ : ℕ → ℕ → Derivation V) :
    List (Derivation V) :=
  (resAdd_concl_intro.pack).1 V q X Y i π₁ π₂

/-- `resAdd_concl_intro` with the generator named. -/
@[blueprint "uni:resadd-concl-intro-realized"
  (statement := /-- The statement `resAdd\_concl\_intro` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resAdd_concl_intro_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {q : ℕ} {X Y : BitSeq V} {i d t₀ t₁ : ℕ}
      {π₁ π₂ : ℕ → ℕ → Derivation V} [DecidableEq V],
      (∀ a < q, ∀ b < q, Realizes (π₁ a b) hyps d t₀
        ([resIs q X i a, resIs q Y i b] ⟹ [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)])) →
      (∀ a < q, ∀ b < q, Realizes (π₂ a b) hyps d t₁
        ([resIs q X i a, resIs q Y i b, carry X Y i] ⟹
          [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)])) →
        RealizesEach (resAdd_concl_intro.gen V q X Y i π₁ π₂) hyps d (t₀ + t₁)
          (resAddLaw q X Y i).concl :=
  (resAdd_concl_intro.pack).2

/-- The statement of the library, `resAdd_concl_intro`, from the pack. -/
theorem resAdd_concl_intro' : type_of% @TC0SubExp.ArithImpl.resAdd_concl_intro.{u} := by
  classical
  intro V hyps q X Y i d t₀ t₁ h₀ h₁
  choose! π₁' h₀' using fun u1 u2 u3 u4 => (h₀ u1 u2 u3 u4).exists_realizes
  choose! π₂' h₁' using fun u1 u2 u3 u4 => (h₁ u1 u2 u3 u4).exists_realizes
  exact ((resAdd_concl_intro_realizesEach) h₀' h₁').derivesEach

/-- `_root_.TC0SubExp.PTK.DerivesEach.resShift_range_map` (`ArithImpl/ModLaws.lean`) with the
derivations named: a pack without a constant. The generator is the map of the family over the
range. -/
def _root_.TC0SubExp.PTK.resShift_range_map_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → (ℕ → Sequent V) → (ℕ → Derivation V) →
         List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t k : ℕ} {f : ℕ → Sequent V}
        {π₁ : ℕ → Derivation V} [DecidableEq V], (∀ s < k, Realizes (π₁ s) hyps d t (f s)) →
          RealizesEach (ρ V k f π₁) hyps d t ((List.range k).map f)} :=
  ⟨fun _ _ k _ π₁ => (List.range k).map π₁,
   fun h => realizesEach_map _ fun s hs => h s (List.mem_range.1 hs)⟩

/-- The generator of `_root_.TC0SubExp.PTK.resShift_range_map_each.pack`. -/
def _root_.TC0SubExp.PTK.resShift_range_map_each.gen (V : Type u) [DecidableEq V] (k : ℕ)
    (f : ℕ → Sequent V) (π₁ : ℕ → Derivation V) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.resShift_range_map_each.pack).1 V k f π₁

/-- `_root_.TC0SubExp.PTK.DerivesEach.resShift_range_map` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-resshift-range-map-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.resShift\_range\_map` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.resShift_range_map :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t k : ℕ} {f : ℕ → Sequent V}
      {π₁ : ℕ → Derivation V} [DecidableEq V], (∀ s < k, Realizes (π₁ s) hyps d t (f s)) →
        RealizesEach (_root_.TC0SubExp.PTK.resShift_range_map_each.gen V k f π₁) hyps d t
          ((List.range k).map f) :=
  (_root_.TC0SubExp.PTK.resShift_range_map_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.resShift_range_map`, from the
pack. -/
theorem _root_.TC0SubExp.PTK.resShift_range_map_each' :
    type_of% @TC0SubExp.PTK.DerivesEach.resShift_range_map.{u} := by
  classical
  intro V hyps d t k f h
  choose! π₁' h' using fun u1 u2 => (h u1 u2).exists_realizes
  exact ((_root_.TC0SubExp.PTK.RealizesEach.resShift_range_map) h').derivesEach

/-- `resAddLaw_derivable` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming; a line of an invariant
is taken by `Realizes.hyp_le` at its membership (the realizer is the line itself). -/
def resAddLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (X Y : BitSeq V) (n M e : ℕ),
        1 ≤ q → BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
          (resAddLaw q X Y n).Realized (ρ V q X Y n) (e + 20)
            (c * ((n + q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    obtain ⟨cS, hS⟩ := resStep_realizesEach hτ
    obtain ⟨cZ, hZ⟩ := resIsZero_decSeq_realizes
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q X Y n M e hq hX hY => ?main⟩
    case main =>
      /-- The horizon is $m=n+q$; the sum $S=X+Y$ is $(n,M_S,e+7)$-bounded with
      $M_S=12(M+1)m^2$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + q := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hnm : n ≤ m := by omega
      have hqm : q ≤ m := by omega
      have hq0 : 0 < q := hq
      have bS : BitSeq.Bounded (uadd X Y) n (12 * (M + 1) * m ^ 2) (e + 7) :=
        (bounded_uadd hX hY).mono_bdd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm 2)) le_rfl
      obtain ⟨MS, hMS⟩ : ∃ MS, MS = 12 * (M + 1) * m ^ 2 := ⟨_, rfl⟩
      rw [← hMS] at bS
      let H : Set (Sequent V) := {H | H ∈ (resAddLaw q X Y n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i => (resAddLaw q X Y i).concl
      /-- Bounds of the atoms: the residue indicators of $X$, $Y$ and $S$, the carries. -/
      have bRX : ∀ k, k ≤ n → ∀ r, (resIs q X k r).size ≤ indResIsSize m M ∧
          (resIs q X k r).depth ≤ e + 4 := fun k hk r =>
        size_depth_resIs_le hq (hX.mono hk le_rfl le_rfl) (by omega) hqm r
      have bRY : ∀ k, k ≤ n → ∀ r, (resIs q Y k r).size ≤ indResIsSize m M ∧
          (resIs q Y k r).depth ≤ e + 4 := fun k hk r =>
        size_depth_resIs_le hq (hY.mono hk le_rfl le_rfl) (by omega) hqm r
      have bRS : ∀ k, k ≤ n → ∀ r, (resIs q (uadd X Y) k r).size ≤ indResIsSize m MS ∧
          (resIs q (uadd X Y) k r).depth ≤ e + 11 := fun k hk r =>
        bdd_mono (size_depth_resIs_le hq (bS.mono hk le_rfl le_rfl) (by omega) hqm r)
      have bC : ∀ k, k ≤ n → (carry X Y k).size ≤ carrySize m M ∧
          (carry X Y k).depth ≤ e + 3 := fun k hk =>
        bdd_mono (size_depth_carry_le hX hY hk) (carrySize_mono_left hnm M)
      have bInv : ∀ i, i ≤ n → ∀ S ∈ (resAddLaw q X Y i).concl, S.depth ≤ e + 11 ∧
          S.size ≤ 2 * indResIsSize m M + carrySize m M + indResIsSize m MS + 1 := fun i hi =>
        resAddInv_bdd hq0 (hX.mono hi le_rfl le_rfl) (hY.mono hi le_rfl le_rfl)
          (bS.mono hi le_rfl le_rfl) (by omega) hqm
      /-- The lines of the invariants are hypotheses of the later steps. -/
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 11)
          (s := 2 * indResIsSize m M + carrySize m M + indResIsSize m MS + 1) hik
          (fun S hS => (bInv i (hik.trans hk) S hS).1)
          (fun S hS => (bInv i (hik.trans hk) S hS).2)).mono_depth
      have hln₀ : ∀ i k, i ≤ k → k ≤ n → ∀ a < q, ∀ b < q,
          Realizes _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
            ([resIs q X i a, resIs q Y i b] ⟹
              [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)]) :=
        fun i k hik hk a ha b hb =>
          Realizes.hyp_le (Or.inr ⟨i, hik, mem_resAdd_concl₀ X Y i ha hb⟩)
            ((bInv i (hik.trans hk) _ (mem_resAdd_concl₀ X Y i ha hb)).1.trans (by omega))
            (bInv i (hik.trans hk) _ (mem_resAdd_concl₀ X Y i ha hb)).2
      have hln₁ : ∀ i k, i ≤ k → k ≤ n → ∀ a < q, ∀ b < q,
          Realizes _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
            ([resIs q X i a, resIs q Y i b, carry X Y i] ⟹
              [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)]) :=
        fun i k hik hk a ha b hb =>
          Realizes.hyp_le (Or.inr ⟨i, hik, mem_resAdd_concl₁ X Y i ha hb⟩)
            ((bInv i (hik.trans hk) _ (mem_resAdd_concl₁ X Y i ha hb)).1.trans (by omega))
            (bInv i (hik.trans hk) _ (mem_resAdd_concl₁ X Y i ha hb)).2
      /-- Base: the residue of the empty prefix is $0$, and there is no carry into position
      $0$; every sequent of $\mathrm{Inv}_0$ is a weakening. -/
      have h0 : RealizesEach _ H (e + 20) _ (Inv 0) :=
        resAdd_concl_intro_realizesEach
          (fun a ha b hb => Realizes.count_dichotomy (a = 0)
            (fun ha0 => Realizes.count_dichotomy (b = 0)
              (fun hb0 => (((hZ H q ((a + b) % q) (uadd X Y)).mono_bounds (by omega)
                  le_rfl).of_decSeq_pos (by
                    rw [ha0, hb0]
                    exact Nat.zero_mod q)).weaken_le
                (Γ' := [resIs q X 0 a, resIs q Y 0 b])
                (Δ' := [carry X Y 0, resIs q (uadd X Y) 0 ((a + b) % q)])
                (List.nil_subset _) (by simp)
                ((bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).1.trans (by omega))
                (bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).2)
              (fun hb0 => (((hZ H q b Y).mono_bounds (by omega) le_rfl).of_decSeq_neg
                  hb0).weaken_le
                (Γ' := [resIs q X 0 a, resIs q Y 0 b])
                (Δ' := [carry X Y 0, resIs q (uadd X Y) 0 ((a + b) % q)])
                (by simp) (List.nil_subset _)
                ((bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).1.trans (by omega))
                (bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).2))
            (fun ha0 => (((hZ H q a X).mono_bounds (by omega) le_rfl).of_decSeq_neg
                ha0).weaken_le
              (Γ' := [resIs q X 0 a, resIs q Y 0 b])
              (Δ' := [carry X Y 0, resIs q (uadd X Y) 0 ((a + b) % q)])
              (by simp) (List.nil_subset _)
              ((bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).1.trans (by omega))
              (bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).2))
          (fun a ha b hb => ((carry_zero_realizes X Y).mono_bounds (by omega) le_rfl).weaken_le
            (Γ' := [resIs q X 0 a, resIs q Y 0 b, carry X Y 0])
            (Δ' := [resIs q (uadd X Y) 0 ((a + b + q - 2 ^ 0 % q) % q)])
            (by simp) (List.nil_subset _)
            ((bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₁ X Y 0 ha hb)).1.trans (by omega))
            (bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₁ X Y 0 ha hb)).2)
      /-- The ingredients of a step ($i<n$): the three prefix recurrences, the carry
      recurrence, and the sum bit $S_i=X_i\oplus Y_i\oplus C_i$ (the same formula). -/
      have hSX : ∀ i < n, ∀ k : ℕ, ∀ a < q,
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
            (Formula.iffSeqs (resIs q X (i + 1) a)
              (mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a))) :=
        fun i hi k a ha =>
          (hS _ q X i m M e a hq (hX.mono hi le_rfl le_rfl) (by omega) ha).mono_depth
      have hSY : ∀ i < n, ∀ k : ℕ, ∀ b < q,
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
            (Formula.iffSeqs (resIs q Y (i + 1) b)
              (mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b))) :=
        fun i hi k b hb =>
          (hS _ q Y i m M e b hq (hY.mono hi le_rfl le_rfl) (by omega) hb).mono_depth
      have hSS : ∀ i < n, ∀ k : ℕ, ∀ t < q,
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
            (Formula.iffSeqs (resIs q (uadd X Y) (i + 1) t)
              (mux (uadd X Y i) (resIs q (uadd X Y) i ((t + q - 2 ^ i % q) % q))
                (resIs q (uadd X Y) i t))) :=
        fun i hi k t ht =>
          (hS _ q (uadd X Y) i m MS (e + 7) t hq (bS.mono hi le_rfl le_rfl) (by omega)
            ht).mono_depth
      have hC : ∀ i < n, ∀ k : ℕ,
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
            (Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i))) :=
        fun i hi k =>
          (hR _ X Y n M e i hX hY hi).mono_bounds (by omega) (polyBound_mono hnm le_rfl)
      have hxor : ∀ i < n, ∀ k : ℕ,
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
            (Formula.iffSeqs (uadd X Y i) (xor3 (X i) (Y i) (carry X Y i))) :=
        fun i hi k => (RealizesEach.iffSeqs_refl_le (bS i hi)).mono_depth
      /-- Stage 1 of a step, without a carry out of position $i$: the step law at the target
      residues $a,b$ and $t=(a+b)\bmod q$; its four lines are the lines of $\mathrm{Inv}_i$
      at $(a,b)$ (without and with the carry), $(a,b-c_i)$ and $(a-c_i,b)$. -/
      have st₀ : ∀ i < n, ∀ a < q, ∀ b < q,
          Realizes _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 20) _
            ([mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a),
              mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b)] ⟹
              [carry X Y (i + 1),
                mux (uadd X Y i) (resIs q (uadd X Y) i (((a + b) % q + q - 2 ^ i % q) % q))
                  (resIs q (uadd X Y) i ((a + b) % q))]) := fun i hi a ha b hb =>
        (Law.realizes_step_of_abstract (hτ _) _ resAddStepLaw₀_valid (k := 6) (by decide) _
          (resAddStepLaw₀_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)) (uadd X Y i)
            (resIs q X i a) (resIs q X i ((a + q - 2 ^ i % q) % q))
            (resIs q Y i b) (resIs q Y i ((b + q - 2 ^ i % q) % q))
            (resIs q (uadd X Y) i ((a + b) % q))
            (resIs q (uadd X Y) i (((a + b) % q + q - 2 ^ i % q) % q)))
          (resAddStep_atoms (hX i hi) (hY i hi) (bC i hi.le) (bC (i + 1) hi) (bS i hi)
            (bRX i hi.le _) (bRX i hi.le _) (bRY i hi.le _) (bRY i hi.le _) (bRS i hi.le _)
            (bRS i hi.le _))
          (by omega)
          (((hC i hi i).append (hxor i hi i)).append
            (RealizesEach.cons (hln₀ i i le_rfl hi.le a ha b hb)
              (RealizesEach.cons ((hln₁ i i le_rfl hi.le a ha b hb).of_eq
                  (by rw [resAdd_index_sub (a + b) (Nat.mod_lt (2 ^ i) hq0)]))
                (RealizesEach.cons ((hln₀ i i le_rfl hi.le a ha ((b + q - 2 ^ i % q) % q)
                    (Nat.mod_lt _ hq0)).of_eq
                    (by rw [resAdd_index_right a b (Nat.mod_lt (2 ^ i) hq0)]))
                  (RealizesEach.single ((hln₀ i i le_rfl hi.le ((a + q - 2 ^ i % q) % q)
                    (Nat.mod_lt _ hq0) b hb).of_eq
                    (by rw [resAdd_index_left a b (Nat.mod_lt (2 ^ i) hq0)])))))))).head
      /-- Stage 1 with a carry out of position $i$: the target residue of the sum is
      $t=(a+b-2^{i+1})\bmod q$; the four lines are those at $(a-c_i,b-c_i)$ (without and with
      the carry), $(a-c_i,b)$ and $(a,b-c_i)$ (with the carry). -/
      have st₁ : ∀ i < n, ∀ a < q, ∀ b < q,
          Realizes _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 20) _
            ([mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a),
              mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b),
              carry X Y (i + 1)] ⟹
              [mux (uadd X Y i)
                (resIs q (uadd X Y) i
                  (((a + b + q - 2 ^ (i + 1) % q) % q + q - 2 ^ i % q) % q))
                (resIs q (uadd X Y) i ((a + b + q - 2 ^ (i + 1) % q) % q))]) :=
        fun i hi a ha b hb =>
        (Law.realizes_step_of_abstract (hτ _) _ resAddStepLaw₁_valid (k := 6) (by decide) _
          (resAddStepLaw₁_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)) (uadd X Y i)
            (resIs q X i a) (resIs q X i ((a + q - 2 ^ i % q) % q))
            (resIs q Y i b) (resIs q Y i ((b + q - 2 ^ i % q) % q))
            (resIs q (uadd X Y) i ((a + b + q - 2 ^ (i + 1) % q) % q))
            (resIs q (uadd X Y) i (((a + b + q - 2 ^ (i + 1) % q) % q + q - 2 ^ i % q) % q)))
          (resAddStep_atoms (hX i hi) (hY i hi) (bC i hi.le) (bC (i + 1) hi) (bS i hi)
            (bRX i hi.le _) (bRX i hi.le _) (bRY i hi.le _) (bRY i hi.le _) (bRS i hi.le _)
            (bRS i hi.le _))
          (by omega)
          (((hC i hi i).append (hxor i hi i)).append
            (RealizesEach.cons ((hln₀ i i le_rfl hi.le ((a + q - 2 ^ i % q) % q)
                  (Nat.mod_lt _ hq0) ((b + q - 2 ^ i % q) % q) (Nat.mod_lt _ hq0)).of_eq
                  (by rw [resAdd_index_both hq0 a b i]))
              (RealizesEach.cons ((hln₁ i i le_rfl hi.le ((a + q - 2 ^ i % q) % q)
                  (Nat.mod_lt _ hq0) ((b + q - 2 ^ i % q) % q) (Nat.mod_lt _ hq0)).of_eq
                  (by rw [resAdd_index_both_sub hq0 a b i]))
                (RealizesEach.cons ((hln₁ i i le_rfl hi.le ((a + q - 2 ^ i % q) % q)
                    (Nat.mod_lt _ hq0) b hb).of_eq
                    (by rw [resAdd_index_left_sub hq0 a b i]))
                  (RealizesEach.single ((hln₁ i i le_rfl hi.le a ha ((b + q - 2 ^ i % q) % q)
                    (Nat.mod_lt _ hq0)).of_eq
                    (by rw [resAdd_index_right_sub hq0 a b i])))))))).head
      /-- Step ($i<n$), stage 2: the selections are replaced by the residue indicators at
      $i+1$ (three cuts with the prefix recurrences of $X$, $Y$ and $S$). -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 20) _ (Inv (i + 1)) := fun i hi =>
        resAdd_concl_intro_realizesEach
          (fun a ha b hb =>
            (Law.realizes_step_of_abstract (hτ _) _ resAddCutLaw₀_valid (k := 2) (by decide) _
              (resAddCutLaw₀_subst (resIs q X (i + 1) a)
                (mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a))
                (resIs q Y (i + 1) b)
                (mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b))
                (resIs q (uadd X Y) (i + 1) ((a + b) % q))
                (mux (uadd X Y i) (resIs q (uadd X Y) i (((a + b) % q + q - 2 ^ i % q) % q))
                  (resIs q (uadd X Y) i ((a + b) % q)))
                (carry X Y (i + 1)))
              (resAddCut_atoms
                (K := 2 * M + 2 * indResIsSize m M + 4 + (2 * MS + 2 * indResIsSize m MS + 4))
                (bRX (i + 1) hi _)
                (bdd_mono (resStep_mux_bdd (hX i hi) (bRX i hi.le _) (bRX i hi.le _)))
                (bRY (i + 1) hi _)
                (bdd_mono (resStep_mux_bdd (hY i hi) (bRY i hi.le _) (bRY i hi.le _)))
                (bRS (i + 1) hi _)
                (bdd_mono (resStep_mux_bdd (R := indResIsSize m MS) (e := e + 7) (bS i hi)
                  (bdd_mono (bRS i hi.le _)) (bdd_mono (bRS i hi.le _))))
                (bC (i + 1) hi))
              (by omega)
              (RealizesEach.cons (hSX i hi i a ha).iff_mp
                (RealizesEach.cons (hSY i hi i b hb).iff_mp
                  (RealizesEach.cons (hSS i hi i _ (Nat.mod_lt _ hq0)).iff_mpr
                    (RealizesEach.single (st₀ i hi a ha b hb)))))).head)
          (fun a ha b hb =>
            (Law.realizes_step_of_abstract (hτ _) _ resAddCutLaw₁_valid (k := 2) (by decide) _
              (resAddCutLaw₁_subst (resIs q X (i + 1) a)
                (mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a))
                (resIs q Y (i + 1) b)
                (mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b))
                (resIs q (uadd X Y) (i + 1) ((a + b + q - 2 ^ (i + 1) % q) % q))
                (mux (uadd X Y i)
                  (resIs q (uadd X Y) i
                    (((a + b + q - 2 ^ (i + 1) % q) % q + q - 2 ^ i % q) % q))
                  (resIs q (uadd X Y) i ((a + b + q - 2 ^ (i + 1) % q) % q)))
                (carry X Y (i + 1)))
              (resAddCut_atoms
                (K := 2 * M + 2 * indResIsSize m M + 4 + (2 * MS + 2 * indResIsSize m MS + 4))
                (bRX (i + 1) hi _)
                (bdd_mono (resStep_mux_bdd (hX i hi) (bRX i hi.le _) (bRX i hi.le _)))
                (bRY (i + 1) hi _)
                (bdd_mono (resStep_mux_bdd (hY i hi) (bRY i hi.le _) (bRY i hi.le _)))
                (bRS (i + 1) hi _)
                (bdd_mono (resStep_mux_bdd (R := indResIsSize m MS) (e := e + 7) (bS i hi)
                  (bdd_mono (bRS i hi.le _)) (bdd_mono (bRS i hi.le _))))
                (bC (i + 1) hi))
              (by omega)
              (RealizesEach.cons (hSX i hi i a ha).iff_mp
                (RealizesEach.cons (hSY i hi i b hb).iff_mp
                  (RealizesEach.cons (hSS i hi i _ (Nat.mod_lt _ hq0)).iff_mpr
                    (RealizesEach.single (st₁ i hi a ha b hb)))))).head)
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ ($n\le m$ steps) with $2q^2$
      sequents per invariant. -/
      have fin := (RealizesEach.of_invariant Inv n (ℓ := 2 * (m * m))
        (fun i _ => length_resAdd_concl_le q X Y i hqm) h0 hstep
        (hline n n le_rfl le_rfl)).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hnm) _) _)
      subst hMS
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resAddLaw.pack`. -/
def resAddLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (q : ℕ)
    (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (resAddLaw.pack τ κ).1 V q X Y n

/-- `resAddLaw_derivable` with the generator named. -/
@[blueprint "uni:resaddlaw-realized"
  (statement := /-- The statement `resAddLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resAddLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (X Y : BitSeq V) (n M e : ℕ),
      1 ≤ q → BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        (resAddLaw q X Y n).Realized (resAddLaw.gen τ κ V q X Y n) (e + 20)
          (c * ((n + q + 1) * (M + 1)) ^ c) :=
  (resAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `resAddLaw_derivable`, from the pack. -/
theorem resAddLaw' : type_of% @TC0SubExp.ArithImpl.resAddLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := resAddLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V q X Y n M e h1 h2 h3
  exact (hc q X Y n M e h1 h2 h3).derivable

/-- `resShiftLaw_derivable` (`ArithImpl/ModLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming; a line of an invariant
is taken by `Realizes.hyp_le` at its membership (the realizer is the line itself). -/
def resShiftLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (Y P : BitSeq V) (j n M e : ℕ),
        1 ≤ q → BitSeq.Bounded Y n M e → BitSeq.Bounded P (j + n) M e →
          (resShiftLaw q Y P j n).Realized (ρ V q Y P j n) (e + 12)
            (c * ((j + n + q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨cS, hS⟩ := resStep_realizesEach hτ
    obtain ⟨cH, hH⟩ := resHighLaw_realized hτ
    obtain ⟨cZ, hZ⟩ := resIsZero_decSeq_realizes
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q Y P j n M e hq hY hP => ?main⟩
    case main =>
      /-- The horizon is $m=j+n+q$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = j + n + q := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hqm : q ≤ m := by omega
      have hq0 : 0 < q := hq
      let H : Set (Sequent V) := {H | H ∈ (resShiftLaw q Y P j n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i =>
        (List.range q).map fun s => [resIs q Y i s] ⟹ [resIs q P (j + i) (2 ^ j * s % q)]
      have bY : ∀ k, k ≤ n → ∀ r, (resIs q Y k r).size ≤ indResIsSize m M ∧
          (resIs q Y k r).depth ≤ e + 4 := fun k hk r =>
        size_depth_resIs_le hq (hY.mono hk le_rfl le_rfl) (by omega) hqm r
      have bP : ∀ k, k ≤ j + n → ∀ r, (resIs q P k r).size ≤ indResIsSize m M ∧
          (resIs q P k r).depth ≤ e + 4 := fun k hk r =>
        size_depth_resIs_le hq (hP.mono hk le_rfl le_rfl) (by omega) hqm r
      /-- The hypotheses of the law: the first $j$ bits of $P$ are false, and
      $P_{j+i}\Leftrightarrow Y_i$ for $i<n$. -/
      have hzP : RealizesEach _ H (e + 12) _ (BitSeq.zeroSeqs P 0 j) :=
        (RealizesEach.zeroSeqs_of_hyps (fun S hS => List.mem_append_left _ hS)
          (fun k _ hk => hP k (by omega))).mono_depth
      have heq : ∀ k : ℕ, RealizesEach _ (H ∪ {S | ∃ i ≤ k, S ∈ Inv i}) (e + 12) _
          (BitSeq.eqSeqs (BitSeq.shift j P) Y n) := fun k =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inl (List.mem_append_right _ hS))
          (bounded_shift hP le_rfl) hY).mono_depth
      /-- The first $j$ bits of $P$ have the residue $0$: the law of the false high bits from
      $W=0$, and the residue of the empty prefix. -/
      have hhigh : RealizesEach _ H (e + 12) _ (BitSeq.eqSeqs (resIs q P j) (resIs q P 0) q) :=
        ((hH q P 0 j M e hq (Nat.zero_le j) (hP.mono (Nat.le_add_right j n) le_rfl le_rfl)).of_le
          le_rfl (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m) (by omega)
          (by
            simp only [resHighLaw, BitSeq.length_zeroSeqs]
            omega) hzP
      have hP0 : Realizes _ H (e + 12) _ ([] ⟹ [resIs q P j 0]) :=
        (((hZ H q 0 P).mono_bounds (by omega) le_rfl).of_decSeq_pos rfl).cut_append_le
          (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [resIs q P j 0])
          (hhigh.eqSeqs_bit hq0).iff_mpr
      /-- The lines of the invariants are hypotheses of the later steps. -/
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {S | ∃ i' ≤ k, S ∈ Inv i'}) (e + 12) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 4)
          (s := 2 * indResIsSize m M + 1) hik
          (fun S hS => (resShiftInv_bdd hq0 (hY.mono (hik.trans hk) le_rfl le_rfl)
            (hP.mono (by omega) le_rfl le_rfl) (by omega) hqm S hS).1)
          (fun S hS => (resShiftInv_bdd hq0 (hY.mono (hik.trans hk) le_rfl le_rfl)
            (hP.mono (by omega) le_rfl le_rfl) (by omega) hqm S hS).2)).mono_depth
      have hln : ∀ i k, i ≤ k → k ≤ n → ∀ s < q,
          Realizes _ (H ∪ {S | ∃ i' ≤ k, S ∈ Inv i'}) (e + 12) _
            ([resIs q Y i s] ⟹ [resIs q P (j + i) (2 ^ j * s % q)]) :=
        fun i k hik hk s hs =>
          have hmem : ([resIs q Y i s] ⟹ [resIs q P (j + i) (2 ^ j * s % q)]) ∈ Inv i :=
            List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩
          have hb := resShiftInv_bdd hq0 (hY.mono (hik.trans hk) le_rfl le_rfl)
            (hP.mono (by omega) le_rfl le_rfl) (by omega) hqm _ hmem
          Realizes.hyp_le (Or.inr ⟨i, hik, hmem⟩) (hb.1.trans (by omega)) hb.2
      /-- Base: the empty prefix of $Y$ has the residue $0$ only, and $2^j\cdot0\bmod q=0$. -/
      have h0 : RealizesEach _ H (e + 12) _ (Inv 0) :=
        RealizesEach.resShift_range_map fun s hs =>
          Realizes.count_dichotomy (s = 0)
            (fun h => (hP0.weaken_le (Γ' := [resIs q Y 0 s]) (Δ' := [resIs q P j 0])
              (List.nil_subset _) (List.Subset.refl _)
              (by
                have h1 := bY 0 (Nat.zero_le n) s
                have h2 := bP j (Nat.le_add_right j n) 0
                seq_arith)
              (L := 2 * indResIsSize m M + 1)
              (by
                have h1 := bY 0 (Nat.zero_le n) s
                have h2 := bP j (Nat.le_add_right j n) 0
                seq_arith)).of_eq
              (by simp only [h, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]))
            (fun h => (((hZ H q s Y).mono_bounds (by omega) le_rfl).of_decSeq_neg h).weaken_le
              (Γ' := [resIs q Y 0 s]) (Δ' := [resIs q P (j + 0) (2 ^ j * s % q)])
              (List.Subset.refl _) (List.nil_subset _)
              (by
                have h1 := bY 0 (Nat.zero_le n) s
                have h2 := bP (j + 0) (by omega) (2 ^ j * s % q)
                seq_arith)
              (L := 2 * indResIsSize m M + 1)
              (by
                have h1 := bY 0 (Nat.zero_le n) s
                have h2 := bP (j + 0) (by omega) (2 ^ j * s % q)
                seq_arith))
      /-- Step ($i<n$), for every $s<q$: the step law at $y=Y_i$, $p=P_{j+i}$ and the residue
      indicators of $Y$ at $s-c_i$, $s$ and of $P$ at $2^js-c_{j+i}$, $2^js$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {S | ∃ i' ≤ i, S ∈ Inv i'}) (e + 12) _ (Inv (i + 1)) := fun i hi =>
        RealizesEach.resShift_range_map fun s hs =>
          (Law.realizes_step_of_abstract (hτ _) _ resShiftStepLaw_valid (k := 5) (by decide) _
            (resShiftStepLaw_subst (Y i) (P (j + i))
              (resIs q Y i ((s + q - 2 ^ i % q) % q)) (resIs q Y i s)
              (resIs q P (j + i) ((2 ^ j * s % q + q - 2 ^ (j + i) % q) % q))
              (resIs q P (j + i) (2 ^ j * s % q))
              (resIs q Y (i + 1) s) (resIs q P (j + i + 1) (2 ^ j * s % q)))
            (resShiftStep_atoms (hY i hi) (hP (j + i) (by omega)) (bY i hi.le _) (bY i hi.le _)
              (bP (j + i) (by omega) _) (bP (j + i) (by omega) _) (bY (i + 1) hi _)
              (bP (j + i + 1) (by omega) _))
            (by omega)
            ((((hS _ q Y i m M e s hq (hY.mono hi le_rfl le_rfl) (by omega) hs).mono_depth.append
              (hS _ q P (j + i) m M e (2 ^ j * s % q) hq (hP.mono (by omega) le_rfl le_rfl)
                (by omega) (Nat.mod_lt _ hq0)).mono_depth).append
              ((heq i).eqSeqs_bit hi)).append
              (RealizesEach.cons
                ((hln i i le_rfl hi.le ((s + q - 2 ^ i % q) % q) (Nat.mod_lt _ hq0)).of_eq
                  (by rw [resShift_index_eq hq0 j i s]))
                (RealizesEach.single (hln i i le_rfl hi.le s hs))))).head
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ ($n\le m$ steps) with $q$
      sequents per invariant. -/
      have fin := (RealizesEach.of_invariant Inv n (ℓ := m)
        (fun i _ => by
          change ((List.range q).map _).length ≤ m
          rw [List.length_map, List.length_range]
          exact hqm) h0 hstep (hline n n le_rfl le_rfl)).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (show n ≤ m by omega)) _) _)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resShiftLaw.pack`. -/
def resShiftLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ) (Y P : BitSeq V) (j n : ℕ) :
    List (Derivation V) :=
  (resShiftLaw.pack τ).1 V q Y P j n

/-- `resShiftLaw_derivable` with the generator named. -/
@[blueprint "uni:resshiftlaw-realized"
  (statement := /-- The statement `resShiftLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem resShiftLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (Y P : BitSeq V) (j n M e : ℕ),
      1 ≤ q → BitSeq.Bounded Y n M e → BitSeq.Bounded P (j + n) M e →
        (resShiftLaw q Y P j n).Realized (resShiftLaw.gen τ V q Y P j n) (e + 12)
          (c * ((j + n + q + 1) * (M + 1)) ^ c) :=
  (resShiftLaw.pack τ).2 hτ

/-- The statement of the library, `resShiftLaw_derivable`, from the pack. -/
theorem resShiftLaw' : type_of% @TC0SubExp.ArithImpl.resShiftLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := resShiftLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V q Y P j n M e h1 h2 h3
  exact (hc q Y P j n M e h1 h2 h3).derivable

end ArithImpl

end TC0SubExp
