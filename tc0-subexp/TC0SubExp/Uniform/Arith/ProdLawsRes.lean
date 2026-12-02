import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.ProdLawsRes
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.ModLaws

/-!
# The derivations of `ArithImpl/ProdLawsRes.lean` named

The twin of `TC0SubExp/ArithImpl/ProdLawsRes.lean`: for every statement that produces a derivation,
in the order of the library file, its generator, the statement with the generator named, and the
statement of the library recovered from it. Skeleton written by `script/genpack2.py`; every proof
is the proof of the library after renaming. No statement is open. Forms that differ from the
script's:

* the two case distinctions `RealizesEach.pres_by_cases_decSeq` and
  `RealizesEach.pres_by_cases_count` take the hypotheses as a list (`[ListHyps hyps hs]`, as the
  case distinctions of `Pilot/ByCases.lean`), and the antecedents of their case premises name
  the realizers that the lemma supplies (`hypLe.gen`, `countOfExact.gen₁`, `countOfExact.gen₂`);
  the cases of `pres_by_cases_decSeq` are a family `σ : (z : Prop) → [Decidable z] → …`;
* `prodRes_decSeq_realizes` (a family conclusion `∀ r < q`) has an explicit generator
  `prodRes_decSeq.gen`, an `if` on `r = 0`;
* the generator of `prodResCons_decSeq.pack` takes the state `z`, `b`, `v`.
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-! ### Case distinctions that hand over a decided state -/

/-- The generator of `DerivesEach.pres_by_cases_decSeq`: the case distinction on `A`
(`byCasesHypEach.gen`) between the case `z = True` and the case `z = False`. -/
def _root_.TC0SubExp.PTK.presByCasesDecSeq.gen {V : Type u} [DecidableEq V] (A : Formula V)
    (hs : List (Sequent V)) (σ : (z : Prop) → [Decidable z] → List (Derivation V)) :
    List (Derivation V) :=
  byCasesHypEach.gen A hs (σ True) (σ False)

/-- `DerivesEach.pres_by_cases_decSeq` with the derivations named. The premise is an
implication whose antecedent is the judgement that the lemma supplies: it names its realizer
(`hypLe.gen`), and the cases are realized by a family `σ` indexed by the truth value `z`. The
hypotheses are given by a list (`ListHyps`, for `RealizesEach.by_cases_hyp_le`). -/
@[blueprint "uni:pres-by-cases-decseq-realized"
  (statement := /-- The statement `DerivesEach.pres\_by\_cases\_decSeq` of the library with its
    derivations named: if for every truth value $z$ the family $\sigma(z)$ realizes the
    sequents $P$ from $\mathcal H\cup\{\mathrm{dec}_z(A)\}$, given the one-line realizer of
    $\mathrm{dec}_z(A)$, then the case distinction on $A$ of $\sigma(\top)$ and $\sigma(\bot)$
    realizes them from $\mathcal H$ (a set given by a list). -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.pres_by_cases_decSeq {V : Type u}
    {hyps : Set (Sequent V)} {hs : List (Sequent V)} [ListHyps hyps hs]
    {σ : (z : Prop) → [Decidable z] → List (Derivation V)} [DecidableEq V]
    {d t : ℕ} {Ps : List (Sequent V)} (A : Formula V) {M : ℕ}
    (hcase : ∀ (z : Prop) [Decidable z],
      Realizes (hypLe.gen (decSeq z A)) (insert (decSeq z A) hyps) d (M + 1) (decSeq z A) →
        RealizesEach (σ z) (insert (decSeq z A) hyps) d t Ps)
    (hA : A.size ≤ M ∧ A.depth ≤ d) :
    RealizesEach (presByCasesDecSeq.gen A hs σ) hyps d
      ((t + t) * (3 * M + 3) + 5 * (t + M)) Ps := by
  have hst : ∀ (z : Prop) [Decidable z],
      Realizes (hypLe.gen (decSeq z A)) (insert (decSeq z A) hyps) d (M + 1) (decSeq z A) :=
    fun z _ =>
    Realizes.hyp_le (Set.mem_insert _ _)
      (by
        rw [(size_depth_decSeq z A).2]
        exact hA.2)
      (by
        rw [(size_depth_decSeq z A).1]
        omega)
  have h₁ := hcase True (hst True)
  have h₂ := hcase False (hst False)
  rw [decSeq_pos trivial] at h₁
  rw [decSeq_neg not_false] at h₂
  exact RealizesEach.by_cases_hyp_le A h₁ h₂ hA

/-- The statement of the library, `DerivesEach.pres_by_cases_decSeq`, recovered (for a set of
hypotheses given by a list). -/
example {V : Type u} {hs : List (Sequent V)} {d t : ℕ} {Ps : List (Sequent V)} (A : Formula V)
    {M : ℕ}
    (hcase : ∀ (z : Prop) [Decidable z],
      Derives (insert (decSeq z A) {H | H ∈ hs}) d (M + 1) (decSeq z A) →
        DerivesEach (insert (decSeq z A) {H | H ∈ hs}) d t Ps)
    (hA : A.size ≤ M ∧ A.depth ≤ d) :
    DerivesEach {H | H ∈ hs} d ((t + t) * (3 * M + 3) + 5 * (t + M)) Ps := by
  classical
  have hex : ∀ (z : Prop) [Decidable z], ∃ πs : List (Derivation V),
      Realizes (hypLe.gen (decSeq z A)) (insert (decSeq z A) {H | H ∈ hs}) d (M + 1)
        (decSeq z A) →
      RealizesEach πs (insert (decSeq z A) {H | H ∈ hs}) d t Ps := fun z _ => by
    by_cases h : Realizes (hypLe.gen (decSeq z A)) (insert (decSeq z A) {H | H ∈ hs}) d (M + 1)
        (decSeq z A)
    · obtain ⟨πs, h'⟩ := (hcase z h.derives).exists_realizesEach
      exact ⟨πs, fun _ => h'⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose σ hσ using hex
  exact (RealizesEach.pres_by_cases_decSeq (σ := fun z _ => σ z) A (fun z _ h => hσ z h)
    hA).derivesEach

/-- The generator of `DerivesEach.pres_by_cases_count`: the flat case distinction
(`byCasesIdxEach.gen`) over the exact counts `v ≤ |As|`. -/
def _root_.TC0SubExp.PTK.presByCasesCount.gen {V : Type u} [DecidableEq V]
    (As : List (Formula V)) (hs : List (Sequent V)) (σ : ℕ → List (Derivation V))
    (π₀ : Derivation V) : List (Derivation V) :=
  byCasesIdxEach.gen (List.range (As.length + 1)) (fun v => Formula.exact v As) hs σ π₀

/-- `DerivesEach.pres_by_cases_count` with the derivations named. The case `v` receives the
realizers `countOfExact.gen₁`, `countOfExact.gen₂` of the two thresholds (from the one-line
realizer of the case hypothesis). The hypotheses are given by a list (`ListHyps`). -/
@[blueprint "uni:pres-by-cases-count-realized"
  (statement := /-- The statement `DerivesEach.pres\_by\_cases\_count` of the library with its
    derivations named: the flat case distinction over the exact counts of a list, each case
    receiving the realizers of its two thresholds, realizes the sequents $P$ from
    $\mathcal H$ (a set given by a list). -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.pres_by_cases_count {V : Type u}
    {hyps : Set (Sequent V)} {hs : List (Sequent V)} [ListHyps hyps hs] {π₀ : Derivation V}
    {σ : ℕ → List (Derivation V)} [DecidableEq V] {d t : ℕ} {Ps : List (Sequent V)}
    (As : List (Formula V)) {m L s₀ : ℕ}
    (hcover : Realizes π₀ hyps d s₀
      ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As))
    (hL : sizeList As ≤ L) (hm : As.length + 1 ≤ m)
    (hcase : ∀ v ≤ As.length,
      Realizes (countOfExact.gen₁ v As (hypLe.gen ([] ⟹ [Formula.exact v As])))
        (insert ([] ⟹ [Formula.exact v As]) hyps) d
        (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([] ⟹ [thr v As]) →
      Realizes (countOfExact.gen₂ v As (hypLe.gen ([] ⟹ [Formula.exact v As])))
        (insert ([] ⟹ [Formula.exact v As]) hyps) d
        (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([thr (v + 1) As] ⟹ []) →
      RealizesEach (σ v) (insert ([] ⟹ [Formula.exact v As]) hyps) d t Ps) :
    RealizesEach (presByCasesCount.gen As hs σ π₀) hyps d
      (s₀ + (m + 1) * (t * (3 * (2 * L + 4) + 9) + 6 * (m * (2 * L + 4)))) Ps :=
  RealizesEach.by_cases_range (fun v => Formula.exact v As) hcover
    (fun v hv => by
      /-- The case $v$: the hypothesis $\Rightarrow C_v(\mathbf A)$ gives the two
      thresholds. -/
      have hdp : (Formula.exact v As).depth ≤ d := by
        have h1 := hcover.depth_le
        have h2 := depth_le_depthList
          (List.mem_map_of_mem (f := fun v => Formula.exact v As) (List.mem_range.2 hv))
        seq_arith
      have hex : Realizes (hypLe.gen ([] ⟹ [Formula.exact v As]))
          (insert ([] ⟹ [Formula.exact v As]) hyps) d (2 * L + 5)
          ([] ⟹ [Formula.exact v As]) :=
        Realizes.hyp_le (Set.mem_insert _ _) (by seq_arith) (by unfold Formula.exact; seq_arith)
      have hc := Realizes.count_of_exact hex hL
      exact hcase v (by omega) hc.1 hc.2)
    (Nat.succ_pos _) hm (fun j _ => by unfold Formula.exact; seq_arith)

/-- The statement of the library, `DerivesEach.pres_by_cases_count`, recovered (for a set of
hypotheses given by a list). -/
example {V : Type u} {hs : List (Sequent V)} {d t : ℕ} {Ps : List (Sequent V)}
    (As : List (Formula V)) {m L s₀ : ℕ}
    (hcover : Derives {H | H ∈ hs} d s₀
      ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As))
    (hL : sizeList As ≤ L) (hm : As.length + 1 ≤ m)
    (hcase : ∀ v ≤ As.length,
      Derives (insert ([] ⟹ [Formula.exact v As]) {H | H ∈ hs}) d
        (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([] ⟹ [thr v As]) →
      Derives (insert ([] ⟹ [Formula.exact v As]) {H | H ∈ hs}) d
        (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([thr (v + 1) As] ⟹ []) →
      DerivesEach (insert ([] ⟹ [Formula.exact v As]) {H | H ∈ hs}) d t Ps) :
    DerivesEach {H | H ∈ hs} d
      (s₀ + (m + 1) * (t * (3 * (2 * L + 4) + 9) + 6 * (m * (2 * L + 4)))) Ps := by
  classical
  obtain ⟨_, hcover'⟩ := hcover.exists_realizes
  have hex : ∀ v, ∃ πs : List (Derivation V), v ≤ As.length →
      Realizes (countOfExact.gen₁ v As (hypLe.gen ([] ⟹ [Formula.exact v As])))
        (insert ([] ⟹ [Formula.exact v As]) {H | H ∈ hs}) d
        (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([] ⟹ [thr v As]) →
      Realizes (countOfExact.gen₂ v As (hypLe.gen ([] ⟹ [Formula.exact v As])))
        (insert ([] ⟹ [Formula.exact v As]) {H | H ∈ hs}) d
        (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([thr (v + 1) As] ⟹ []) →
      RealizesEach πs (insert ([] ⟹ [Formula.exact v As]) {H | H ∈ hs}) d t Ps := fun v => by
    by_cases h : v ≤ As.length ∧
        Derives (insert ([] ⟹ [Formula.exact v As]) {H | H ∈ hs}) d
          (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([] ⟹ [thr v As]) ∧
        Derives (insert ([] ⟹ [Formula.exact v As]) {H | H ∈ hs}) d
          (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([thr (v + 1) As] ⟹ [])
    · obtain ⟨πs, h'⟩ := (hcase v h.1 h.2.1 h.2.2).exists_realizesEach
      exact ⟨πs, fun _ _ _ => h'⟩
    · exact ⟨[], fun hv h₁ h₂ => absurd ⟨hv, h₁.derives, h₂.derives⟩ h⟩
  choose σ hσ using hex
  exact (RealizesEach.pres_by_cases_count (σ := σ) As hcover' hL hm
    fun v hv h₁ h₂ => hσ v hv h₁ h₂).derivesEach

/-! ### The family `prodRes q ρs` in a state -/

/-- The generator of `prodRes_decSeq_derives`, at the residue `r`: the realizer `π₁` of the
decided zero flag if `r = 0`; otherwise the evaluation of `¬x₀ ∧ x₁` at the decided zero flag
and the decided residue formula (the latter from `modIsValLaw.gen` with the two thresholds
`π₂`, `π₃` in front). -/
def prodRes_decSeq.gen (V : Type u) [DecidableEq V] (q : ℕ) (ρs : List (ℕ → Formula V))
    (z : Prop) [Decidable z] (v : ℕ) (π₁ π₂ π₃ : Derivation V) (r : ℕ) : Derivation V :=
  if r = 0 then π₁ else
    decSeqSubst.gen (fun w => (![decide z, decide (v % (q - 1) = CRT.dlog q r)] w) = true)
      ![zeroFlag ρs, modIs (q - 1) (CRT.dlog q r) (logList q ρs)]
      (Formula.and [neg (var 0), var 1])
      ![π₁, ((modIsValLaw.gen V (q - 1) (CRT.dlog q r) (logList q ρs) v).map
        ([π₂, π₃].flatten ++ ·)).headD []]

/-- `prodRes_decSeq_derives` with the generator named. -/
@[blueprint "uni:prodres-decseq-realized"
  (statement := /-- The statement `prodRes\_decSeq\_derives` of the library with its
    derivations named: the generator, a function of the data of the statement and of the
    realizers of its premises, realizes it. -/)]
theorem prodRes_decSeq_realizes : ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ π₃ : Derivation V}
    [DecidableEq V] (q : ℕ) (ρs : List (ℕ → Formula V))
    (z : Prop) [Decidable z] (v n M e d t₁ t₂ t₃ : ℕ) (hyps : Set (Sequent V)), q.Prime →
    (∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) → q ≤ n → ρs.length ≤ n →
    e + 9 ≤ d →
    Realizes π₁ hyps d t₁ (decSeq z (zeroFlag ρs)) →
    Realizes π₂ hyps d t₂ ([] ⟹ [thr v (logList q ρs)]) →
    Realizes π₃ hyps d t₃ ([thr (v + 1) (logList q ρs)] ⟹ []) →
    ∀ r < q, Realizes (prodRes_decSeq.gen V q ρs z v π₁ π₂ π₃ r) hyps d
      (c * ((n + 1) * (M + (t₁ + t₂ + t₃) + 1)) ^ c)
      (decSeq (r = prodResVal q z v) (prodRes q ρs r)) := by
  obtain ⟨c₂, h₂⟩ := modIsValLaw_realized.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} {π₁ π₂ π₃} _ q ρs z _ v n M e d
    t₁ t₂ t₃ hyps hq hρ hqn hl hd hz hv₁ hv₂ r hr => ?main⟩
  case main =>
    /-- The sizes of the given derivations are put into the size parameter:
    $M_1=M+t_1+t_2+t_3$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (t₁ + t₂ + t₃) := ⟨_, rfl⟩
    rw [← hM₁]
    refine Realizes.mono_bounds ?core le_rfl (hc n M₁)
    have hρ₁ : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M₁ ∧ (ρ r).depth ≤ e :=
      fun ρ hρs r hr => bdd_mono (hρ ρ hρs r hr)
    have hz₁ : Realizes π₁ hyps d M₁ (decSeq z (zeroFlag ρs)) := hz.mono_bounds le_rfl (by omega)
    have hv₁' : Realizes π₂ hyps d M₁ ([] ⟹ [thr v (logList q ρs)]) :=
      hv₁.mono_bounds le_rfl (by omega)
    have hv₂' : Realizes π₃ hyps d M₁ ([thr (v + 1) (logList q ρs)] ⟹ []) :=
      hv₂.mono_bounds le_rfl (by omega)
    have bmem := prodResLog_mem_bdd hρ₁ hqn
    have blen := prodResLog_length_le ρs hqn hl
    /-- The residue $0$: $\pi_0$ is the zero flag. -/
    have h0 : r = 0 → Realizes π₁ hyps d M₁ (decSeq (r = prodResVal q z v) (prodRes q ρs r)) :=
      fun h0 => by
        subst h0
        exact hz₁.decSeq_congr (prodResVal_zero_iff hq z v)
    /-- A residue $r\ne0$: $\pi_r=\neg Z\wedge\mathrm{Mod}_{q-1,\log_q(r)}(\Lambda)$; the
    second conjunct is decided by the residue of a known count. -/
    have hmod₀ := ((Law.Realized.of_le
      (h₂ (q - 1) (CRT.dlog q r) (logList q ρs) v (n * M₁ + 1) (e + 1) bmem) le_rfl
      (polyBound_mono blen le_rfl)).apply (r := 2) (by omega) (by simp [modIsValLaw])
        (RealizesEach.cons hv₁' (RealizesEach.single hv₂'))).head
    /-- The two conjuncts are decided, with a common size $M_1+T$. -/
    obtain ⟨T, hT, hmod⟩ : ∃ T, T = _ ∧ Realizes _ hyps d (M₁ + T)
        (decSeq (v % (q - 1) = CRT.dlog q r) (modIs (q - 1) (CRT.dlog q r) (logList q ρs))) :=
      ⟨_, rfl, hmod₀.mono_bounds le_rfl (Nat.le_add_left _ _)⟩
    have hz₂ : Realizes π₁ hyps d (M₁ + T) (decSeq z (zeroFlag ρs)) :=
      hz₁.mono_bounds le_rfl (Nat.le_add_right _ _)
    have atoms := prodResAnd_atoms hq.pos hρ₁ hqn hl (CRT.dlog q r)
    have key := Realizes.decSeq_subst_bool
      (ς := ![π₁, ((modIsValLaw.gen V (q - 1) (CRT.dlog q r) (logList q ρs) v).map
        ([π₂, π₃].flatten ++ ·)).headD []])
      ![decide z, decide (v % (q - 1) = CRT.dlog q r)]
      ![zeroFlag ρs, modIs (q - 1) (CRT.dlog q r) (logList q ρs)]
      (Formula.and [neg (var 0), var 1]) (N := 4) (k := 2)
      (fun w _ => by
        fin_cases w
        · exact hz₂.decSeq_congr (by simp)
        · exact hmod.decSeq_congr (by simp))
      (fun w _ => atoms w) (by decide) (by omega)
    have h1 : ¬r = 0 → Realizes _ hyps d _ (decSeq (r = prodResVal q z v) (prodRes q ρs r)) :=
      fun h0 => by
        have e1 : prodRes q ρs r = Formula.and [neg (zeroFlag ρs),
            modIs (q - 1) (CRT.dlog q r) (logList q ρs)] := ite_eq_right h0
        rw [e1]
        exact key.decSeq_congr (by
          rw [prodResAnd_table]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq]
          exact prodResVal_iff hq z v hr h0)
    have fin := Realizes.count_dichotomy (r = 0) h0 h1
    subst hT
    exact fin
  case hf => poly_bdd

/-- The statement of the library, `prodRes_decSeq_derives`, from the realized one. -/
theorem prodRes_decSeq' : type_of% @TC0SubExp.ArithImpl.prodRes_decSeq_derives.{u} := by
  classical
  obtain ⟨c, hc⟩ := prodRes_decSeq_realizes.{u}
  refine ⟨c, ?_⟩
  intro V q ρs z _ v n M e d t₁ t₂ t₃ hyps h1 h2 h3 h4 h5 h6 h7 h8 r hr
  obtain ⟨_, h6'⟩ := h6.exists_realizes
  obtain ⟨_, h7'⟩ := h7.exists_realizes
  obtain ⟨_, h8'⟩ := h8.exists_realizes
  exact (hc q ρs z v n M e d t₁ t₂ t₃ hyps h1 h2 h3 h4 h5 h6' h7' h8' r hr).derives

/-- `prodResNilLaw_derivable` (`ArithImpl/ProdLawsRes.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming; the generator decides
every residue in the state `(⊥, 0)` (`prodRes_decSeq.gen`). -/
def prodResNilLaw.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → List (Derivation V) //
      ∃ c : ℕ, ∀ (V : Type u) [DecidableEq V] (q : ℕ),
        q.Prime →
          (prodResNilLaw V q).Realized (ρ V q) 12 (c * (q + 1) ^ c)} :=
  ⟨fun V _ q => (List.range q).map fun r => prodRes_decSeq.gen V q [] False 0
      (rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ [])) (thrZero.gen [])
      (rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ [])) r, by
    obtain ⟨c₃, h₃⟩ := prodRes_decSeq_realizes.{u}
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun V _ q hq => ?main⟩
    case main =>
      /-- The size is a function of $q$ alone (the second argument of the size function is a
      dummy variable $M=0$). -/
      obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 0 := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl
        ((hc q M).trans (le_of_eq (by rw [hM, Nat.zero_add, Nat.mul_one])))
      let H : Set (Sequent V) := {H | H ∈ (prodResNilLaw V q).hyps}
      /-- The state of the empty product: the zero flag $\bot$ is refuted and the empty
      logarithm list has the exact count $0$. -/
      have hz : Realizes (rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ [])) H 12 2
          (decSeq False (zeroFlag ([] : List (ℕ → Formula V)))) :=
        Realizes.decSeq_of_neg not_false (Realizes.bot_nil.mono_bounds (by omega) le_rfl)
      have hv₁ : Realizes (thrZero.gen []) H 12 2
          ([] ⟹ [thr 0 (logList q ([] : List (ℕ → Formula V)))]) :=
        (Realizes.thr_zero []).mono_bounds (by simp) (by simp)
      have hv₂ : Realizes (rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ [])) H 12 2
          ([thr (0 + 1) (logList q ([] : List (ℕ → Formula V)))] ⟹ []) :=
        Realizes.bot_nil.mono_bounds (by omega) le_rfl
      /-- In this state $\pi$ is decided as the indicator family of $a_q(\bot,0)=1$. -/
      have fin : RealizesEach _ H 12 _ ((List.range q).map fun r =>
          decSeq (r = 1) (prodRes q ([] : List (ℕ → Formula V)) r)) :=
        realizesEach_map (List.range q) fun r hr =>
          (h₃ q [] False 0 q M 0 12 2 2 2 H hq (by simp) le_rfl (Nat.zero_le _) (by omega)
            hz hv₁ hv₂ r (List.mem_range.1 hr)).decSeq_congr (by rw [prodResVal_nil hq.two_le])
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodResNilLaw.pack`. -/
def prodResNilLaw.gen (V : Type u) [DecidableEq V] (q : ℕ) : List (Derivation V) :=
  (prodResNilLaw.pack).1 V q

/-- `prodResNilLaw_derivable` with the generator named. -/
@[blueprint "uni:prodresnillaw-realized"
  (statement := /-- The statement `prodResNilLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodResNilLaw_realized :
    ∃ c : ℕ, ∀ (V : Type u) [DecidableEq V] (q : ℕ),
      q.Prime →
        (prodResNilLaw V q).Realized (prodResNilLaw.gen V q) 12 (c * (q + 1) ^ c) :=
  (prodResNilLaw.pack).2

/-- The statement of the library, `prodResNilLaw_derivable`, from the pack. -/
theorem prodResNilLaw' : type_of% @TC0SubExp.ArithImpl.prodResNilLaw_derivable.{u} := by
  classical
  obtain ⟨c, hc⟩ := prodResNilLaw_realized
  refine ⟨c, ?_⟩
  intro V q h1
  exact (hc V q h1).derivable

/-- `prodResOneHotLaw_derivable` (`ArithImpl/ProdLawsRes.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def prodResOneHotLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → List (ℕ → Formula V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (ρs : List (ℕ → Formula V)) (M e : ℕ),
        q.Prime → (∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
          (prodResOneHotLaw q ρs).Realized (ρ V q ρs) (e + 12)
            (c * ((q + ρs.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := exactCoverLaw_realized.{u} hτ
    obtain ⟨c₃, h₃⟩ := prodRes_decSeq_realizes.{u}
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q ρs M e hq hρ => ?main⟩
    case main =>
      /-- The horizon is $n=q+m$; all budgets are expressions in $n$ and $M$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = q + ρs.length := ⟨_, rfl⟩
      rw [← hn]
      refine Law.Realized.of_le ?core le_rfl (hc n M)
      have hqn : q ≤ n := by omega
      have hl : ρs.length ≤ n := by omega
      let H : Set (Sequent V) := {H | H ∈ (prodResOneHotLaw q ρs).hyps}
      have bmem := prodResLog_mem_bdd hρ hqn
      have blen := prodResLog_length_le ρs hqn hl
      have bL := exactCover_list_bdd bmem blen
      have bZ := prodResZero_bdd hq.pos hρ hl
      have bπ : ∀ r < q, (prodRes q ρs r).size ≤ indProdResSize n M ∧
          (prodRes q ρs r).depth ≤ e + 12 := fun r _ =>
        bdd_mono (size_depth_prodRes_le hq.pos hρ hl hqn r)
      /-- Some count of the logarithm list is exact. -/
      have cover : Realizes _ H (e + 12) (c₁ * ((n * n + 1) * (n * M + 1 + 1)) ^ c₁)
          ([] ⟹ (List.range ((logList q ρs).length + 1)).map fun v =>
            Formula.exact v (logList q ρs)) :=
        ((h₁ (logList q ρs) (n * M + 1) (e + 1) bmem).apply_nil rfl).head.mono_bounds
          (by omega) (polyBound_mono blen le_rfl)
      /-- The states $(z,v)$: in each of them $\pi$ is decided as the indicator family of
      $a_q(z,v)<q$, hence one-hot. -/
      have fin := RealizesEach.pres_by_cases_count (logList q ρs) cover bL.1 (m := n * n + 1)
        (by omega) fun v _ hv₁ hv₂ =>
          RealizesEach.pres_by_cases_decSeq (zeroFlag ρs)
            (fun z _ hz => RealizesEach.oneHotSeqs_of_decSeq (b := prodResVal q z v)
              (fun r hr => h₃ q ρs z v n M e (e + 12) _ _ _ _ hq hρ hqn hl (by omega) hz
                (hv₁.mono_hyps (Set.subset_insert _ _)) (hv₂.mono_hyps (Set.subset_insert _ _))
                r hr)
              (prodResVal_lt hq.pos z v) bπ hqn)
            ⟨bZ.1, bZ.2.trans (by omega)⟩
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodResOneHotLaw.pack`. -/
def prodResOneHotLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ)
    (ρs : List (ℕ → Formula V)) :
    List (Derivation V) :=
  (prodResOneHotLaw.pack τ).1 V q ρs

/-- `prodResOneHotLaw_derivable` with the generator named. -/
@[blueprint "uni:prodresonehotlaw-realized"
  (statement := /-- The statement `prodResOneHotLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodResOneHotLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (ρs : List (ℕ → Formula V)) (M e : ℕ),
      q.Prime → (∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
        (prodResOneHotLaw q ρs).Realized (prodResOneHotLaw.gen τ V q ρs) (e + 12)
          (c * ((q + ρs.length + 1) * (M + 1)) ^ c) :=
  (prodResOneHotLaw.pack τ).2 hτ

/-- The statement of the library, `prodResOneHotLaw_derivable`, from the pack. -/
theorem prodResOneHotLaw' : type_of% @TC0SubExp.ArithImpl.prodResOneHotLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := prodResOneHotLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V q ρs M e h1 h2
  exact (hc q ρs M e h1 h2).derivable

/-- `prodResCons_decSeq_derivesEach` (`ArithImpl/ProdLawsRes.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. The
generator takes the state `z`, `b`, `v` besides the families (the decided formulas depend on
it). -/
def prodResCons_decSeq.pack :
    {ρ' : (V : Type u) → [DecidableEq V] → ℕ → (ℕ → Formula V) → List (ℕ → Formula V) →
         (z : Prop) → [Decidable z] → ℕ → ℕ →
         (ℕ → Derivation V) → Derivation V → Derivation V → Derivation V → List (Derivation V) //
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → Derivation V} {π₂ π₃ π₄ : Derivation V} [DecidableEq V]
        (q : ℕ) (ρ : ℕ → Formula V) (ρs : List (ℕ → Formula V)) (z : Prop) [Decidable z]
        (b v n M e d t₁ t₂ t₃ t₄ : ℕ) (hyps : Set (Sequent V)),
        q.Prime → (∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
        (∀ ρ' ∈ ρs, ∀ r < q, (ρ' r).size ≤ M ∧ (ρ' r).depth ≤ e) → q ≤ n → ρs.length + 1 ≤ n →
        e + 9 ≤ d → b < q → (∀ r < q, Realizes (π₁ r) hyps d t₁ (decSeq (r = b) (ρ r))) →
        Realizes π₂ hyps d t₂ (decSeq z (zeroFlag ρs)) →
        Realizes π₃ hyps d t₃ ([] ⟹ [thr v (logList q ρs)]) →
        Realizes π₄ hyps d t₄ ([thr (v + 1) (logList q ρs)] ⟹ []) →
          RealizesEach (ρ' V q ρ ρs z b v π₁ π₂ π₃ π₄) hyps d
            (c * ((n + 1) * (M + (t₁ + t₂ + t₃ + t₄) + 1)) ^ c)
            (BitSeq.eqSeqs (prodRes q (ρ :: ρs)) (mulInd q (prodRes q ρs) ρ) q)} :=
  ⟨_, by
    obtain ⟨c₃, h₃⟩ := prodRes_decSeq_realizes.{u}
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} {π₁ π₂ π₃ π₄} _ q ρ ρs z _ b v n M
      e d t₁ t₂ t₃ t₄ hyps hq hρ hρs hqn hl hd hb hst hz hv₁ hv₂ => ?main⟩
    case main =>
      /-- The sizes of the given derivations are put into the size parameter:
      $M_1=M+t_1+t_2+t_3+t_4$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (t₁ + t₂ + t₃ + t₄) := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc n M₁)
      have hq2 := hq.two_le
      have hl' : ρs.length ≤ n := by omega
      have hlc : (ρ :: ρs).length ≤ n := hl
      have hρ₁ : ∀ r < q, (ρ r).size ≤ M₁ ∧ (ρ r).depth ≤ e := fun r hr => bdd_mono (hρ r hr)
      have hρs₁ : ∀ ρ' ∈ ρs, ∀ r < q, (ρ' r).size ≤ M₁ ∧ (ρ' r).depth ≤ e :=
        fun ρ' hρ' r hr => bdd_mono (hρs ρ' hρ' r hr)
      have hρc : ∀ ρ' ∈ ρ :: ρs, ∀ r < q, (ρ' r).size ≤ M₁ ∧ (ρ' r).depth ≤ e :=
        List.forall_mem_cons.2 ⟨hρ₁, hρs₁⟩
      have hst₁ : ∀ r < q, Realizes (π₁ r) hyps d M₁ (decSeq (r = b) (ρ r)) := fun r hr =>
        (hst r hr).mono_bounds le_rfl (by omega)
      have hz₁ : Realizes π₂ hyps d M₁ (decSeq z (zeroFlag ρs)) :=
        hz.mono_bounds le_rfl (by omega)
      have hv₁' : Realizes π₃ hyps d M₁ ([] ⟹ [thr v (logList q ρs)]) :=
        hv₁.mono_bounds le_rfl (by omega)
      have hv₂' : Realizes π₄ hyps d M₁ ([thr (v + 1) (logList q ρs)] ⟹ []) :=
        hv₂.mono_bounds le_rfl (by omega)
      /-- Step 1: the residue $\pi$ of the shorter product is decided as the indicator family
      of $a_0=a_q(z,v)$. -/
      have hold : ∀ a < q, Realizes (prodRes_decSeq.gen V q ρs z v π₂ π₃ π₄ a) hyps d _
          (decSeq (a = prodResVal q z v) (prodRes q ρs a)) := fun a ha =>
        h₃ q ρs z v n M₁ e d M₁ M₁ M₁ hyps hq hρs₁ hqn hl' hd hz₁ hv₁' hv₂' a ha
      /-- Step 2: the logarithm block of the new factor is decided, and the longer logarithm
      list has the exact count $v+\log_q(b)$. -/
      have bLc := exactCover_list_bdd (prodResLog_mem_bdd hρc hqn)
        (prodResLog_length_le (ρ :: ρs) hqn hlc)
      have key := Realizes.count_thr_range_decSeq (fun a => geInd q (CRT.dlog q) ρ (a + 1))
        (fun a => a + 1 ≤ CRT.dlog q b) (q - 2) (logList q ρs)
        (fun a _ => Realizes.decSeq_geInd (CRT.dlog q) (a + 1) hst₁ hb hρ₁ hqn (by omega))
        hv₁' hv₂' ((Nat.add_le_add_right bLc.2 1).trans (by omega)) bLc.1
      rw [prodResCons_countP hq2 b] at key
      have hq2n : q - 2 ≤ n := by omega
      have key₁ := key.1.mono_bounds le_rfl
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq2n) _)
      have key₂ := key.2.mono_bounds le_rfl
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq2n) _)
      /-- Step 3: the zero flag of the longer list is decided as $b=0\vee z$. -/
      have bZc := prodResZero_list_bdd hq.pos hρc hlc
      have hz' := Realizes.decSeq_or_cons (hst₁ 0 hq.pos) hz₁
        ((Nat.add_le_add_right bZc.2 1).trans (by omega)) bZc.1
      /-- Step 4: the residue $\pi'$ of the longer product is decided as the indicator family
      of $a_q(b=0\vee z,\ v+\log_q(b))$. -/
      have hnew := fun r (hr : r < q) => h₃ q (ρ :: ρs) (0 = b ∨ z) (v + CRT.dlog q b) n M₁ e d
        _ _ _ hyps hq hρc hqn hlc hd hz' key₁ key₂ r hr
      /-- Step 5: the product $\pi\cdot_q\rho$ is decided as the indicator family of
      $a_0b\bmod q$. -/
      have bπ : ∀ a < q, (prodRes q ρs a).size ≤ M₁ + indProdResSize n M₁ ∧
          (prodRes q ρs a).depth ≤ e + 6 := fun a _ =>
        bdd_mono (size_depth_prodRes_le hq.pos hρs₁ hl' hqn a)
      have bπc : ∀ r < q, (prodRes q (ρ :: ρs) r).size ≤ indProdResSize n M₁ ∧
          (prodRes q (ρ :: ρs) r).depth ≤ e + 6 := fun r _ =>
        size_depth_prodRes_le hq.pos hρc hlc hqn r
      have bρ : ∀ r < q, (ρ r).size ≤ M₁ + indProdResSize n M₁ ∧ (ρ r).depth ≤ e + 6 :=
        fun r hr => bdd_mono (hρ₁ r hr)
      have hmul := fun r (_ : r < q) =>
        Realizes.decSeq_mulInd r hold hst₁ (prodResVal_lt hq.pos z v) hb bπ bρ hqn (by omega)
      have bmul : ∀ r < q, (mulInd q (prodRes q ρs) ρ r).size ≤
          n * (n * (2 * (M₁ + indProdResSize n M₁) + 1)) + 1 ∧
            (mulInd q (prodRes q ρs) ρ r).depth ≤ d := fun r _ =>
        bdd_mono (size_depth_mulInd_le bπ bρ r)
          (Nat.add_le_add_right (Nat.mul_le_mul hqn (Nat.mul_le_mul_right _ hqn)) 1) (by omega)
      /-- Step 6: the two families are decided in the same way, because
      $a_q(b=0\vee z,\ v+\log_q(b))=a_0b\bmod q$. -/
      have fin := RealizesEach.eqSeqs (X := prodRes q (ρ :: ρs))
        (Y := mulInd q (prodRes q ρs) ρ) (n := q) fun r hr =>
          RealizesEach.iffSeqs_of_decSeq (hnew r hr) (hmul r hr)
            (by rw [prodResVal_cons hq z v hb]; exact eq_comm)
            (bdd_mono (bπc r hr) (Nat.le_add_right _ _) (by omega))
            (bdd_mono (bmul r hr) (Nat.le_add_left _ _) le_rfl)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodResCons_decSeq.pack`. -/
def prodResCons_decSeq.gen (V : Type u) [DecidableEq V] (q : ℕ) (ρ : ℕ → Formula V)
    (ρs : List (ℕ → Formula V)) (z : Prop) [Decidable z] (b v : ℕ) (π₁ : ℕ → Derivation V)
    (π₂ π₃ π₄ : Derivation V) :
    List (Derivation V) :=
  (prodResCons_decSeq.pack).1 V q ρ ρs z b v π₁ π₂ π₃ π₄

/-- `prodResCons_decSeq_derivesEach` with the generator named. -/
@[blueprint "uni:prodrescons-decseq-realized"
  (statement := /-- The statement `prodResCons\_decSeq\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodResCons_decSeq_realizesEach :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → Derivation V} {π₂ π₃ π₄ : Derivation V} [DecidableEq V]
      (q : ℕ) (ρ : ℕ → Formula V) (ρs : List (ℕ → Formula V)) (z : Prop) [Decidable z]
      (b v n M e d t₁ t₂ t₃ t₄ : ℕ) (hyps : Set (Sequent V)),
      q.Prime → (∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
      (∀ ρ' ∈ ρs, ∀ r < q, (ρ' r).size ≤ M ∧ (ρ' r).depth ≤ e) → q ≤ n → ρs.length + 1 ≤ n →
      e + 9 ≤ d → b < q → (∀ r < q, Realizes (π₁ r) hyps d t₁ (decSeq (r = b) (ρ r))) →
      Realizes π₂ hyps d t₂ (decSeq z (zeroFlag ρs)) →
      Realizes π₃ hyps d t₃ ([] ⟹ [thr v (logList q ρs)]) →
      Realizes π₄ hyps d t₄ ([thr (v + 1) (logList q ρs)] ⟹ []) →
        RealizesEach (prodResCons_decSeq.gen V q ρ ρs z b v π₁ π₂ π₃ π₄) hyps d
          (c * ((n + 1) * (M + (t₁ + t₂ + t₃ + t₄) + 1)) ^ c)
          (BitSeq.eqSeqs (prodRes q (ρ :: ρs)) (mulInd q (prodRes q ρs) ρ) q) :=
  (prodResCons_decSeq.pack).2

/-- The statement of the library, `prodResCons_decSeq_derivesEach`, from the pack. -/
theorem prodResCons_decSeq' : type_of% @TC0SubExp.ArithImpl.prodResCons_decSeq_derivesEach.{u} := by
  classical
  obtain ⟨c, hc⟩ := prodResCons_decSeq_realizesEach
  refine ⟨c, ?_⟩
  intro V q ρ ρs z _ b v n M e d t₁ t₂ t₃ t₄ hyps h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  choose! π₁' h8' using fun u1 u2 => (h8 u1 u2).exists_realizes
  obtain ⟨_, h9'⟩ := h9.exists_realizes
  obtain ⟨_, h10'⟩ := h10.exists_realizes
  obtain ⟨_, h11'⟩ := h11.exists_realizes
  exact
    (hc q ρ ρs z b v n M e d t₁ t₂ t₃ t₄ hyps h1 h2 h3 h4 h5 h6 h7 h8' h9' h10' h11').derivesEach

/-- `prodResConsLaw_derivable` (`ArithImpl/ProdLawsRes.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def prodResConsLaw.pack (τ : TautFam) :
    {ρ' : (V : Type u) → [DecidableEq V] → ℕ → (ℕ → Formula V) → List (ℕ → Formula V) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (ρ : ℕ → Formula V)
        (ρs : List (ℕ → Formula V)) (M e : ℕ),
        q.Prime → (∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
        (∀ ρ' ∈ ρs, ∀ r < q, (ρ' r).size ≤ M ∧ (ρ' r).depth ≤ e) →
          (prodResConsLaw q ρ ρs).Realized (ρ' V q ρ ρs) (e + 12)
            (c * ((q + ρs.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := exactCoverLaw_realized.{u} hτ
    obtain ⟨c₄, h₄⟩ := prodResCons_decSeq_realizesEach.{u}
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q ρ ρs M e hq hρ hρs => ?main⟩
    case main =>
      /-- The horizon is $n=q+m$; all budgets are expressions in $n$ and $M$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = q + ρs.length := ⟨_, rfl⟩
      rw [← hn]
      refine Law.Realized.of_le ?core le_rfl (hc n M)
      have hq2 := hq.two_le
      have hqn : q ≤ n := by omega
      have hl : ρs.length ≤ n := by omega
      have hl1 : ρs.length + 1 ≤ n := by omega
      let H : Set (Sequent V) := {H | H ∈ (prodResConsLaw q ρ ρs).hyps}
      have hone : RealizesEach _ H (e + 12) _ (oneHotSeqs ρ q) :=
        (RealizesEach.oneHotSeqs_of_hyps (fun _ h => h) hρ hqn).mono_depth
      have bmem := prodResLog_mem_bdd hρs hqn
      have blen := prodResLog_length_le ρs hqn hl
      have bL := exactCover_list_bdd bmem blen
      have bZ := prodResZero_bdd hq.pos hρs hl
      /-- Some count of the logarithm list of the old families is exact. -/
      have cover : Realizes _ H (e + 12) (c₁ * ((n * n + 1) * (n * M + 1 + 1)) ^ c₁)
          ([] ⟹ (List.range ((logList q ρs).length + 1)).map fun v =>
            Formula.exact v (logList q ρs)) :=
        ((h₁ (logList q ρs) (n * M + 1) (e + 1) bmem).apply_nil rfl).head.mono_bounds
          (by omega) (polyBound_mono blen le_rfl)
      /-- The cases $(b,v,z)$: the residue of the new factor, the exact count of the logarithm
      list, the zero flag. -/
      have fin := RealizesEach.by_cases_oneHot_decSeq ρ hone (fun r hr => (hρ r hr).1) hq.pos
        hqn fun b hb hst =>
          RealizesEach.pres_by_cases_count (logList q ρs)
            (cover.mono_hyps (Set.subset_insert _ _)) bL.1 (m := n * n + 1) (by omega)
            fun v _ hv₁ hv₂ =>
              RealizesEach.pres_by_cases_decSeq (zeroFlag ρs)
                (fun z _ hz => h₄ q ρ ρs z b v n M e (e + 12) _ _ _ _ _ hq hρ hρs hqn hl1
                  (by omega) hb
                  (fun r hr => (hst r hr).mono_hyps
                    ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
                  hz (hv₁.mono_hyps (Set.subset_insert _ _))
                  (hv₂.mono_hyps (Set.subset_insert _ _)))
                ⟨bZ.1, bZ.2.trans (by omega)⟩
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodResConsLaw.pack`. -/
def prodResConsLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ) (ρ : ℕ → Formula V)
    (ρs : List (ℕ → Formula V)) :
    List (Derivation V) :=
  (prodResConsLaw.pack τ).1 V q ρ ρs

/-- `prodResConsLaw_derivable` with the generator named. -/
@[blueprint "uni:prodresconslaw-realized"
  (statement := /-- The statement `prodResConsLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodResConsLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q : ℕ) (ρ : ℕ → Formula V) (ρs : List (ℕ → Formula V))
      (M e : ℕ),
      q.Prime → (∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
      (∀ ρ' ∈ ρs, ∀ r < q, (ρ' r).size ≤ M ∧ (ρ' r).depth ≤ e) →
        (prodResConsLaw q ρ ρs).Realized (prodResConsLaw.gen τ V q ρ ρs) (e + 12)
          (c * ((q + ρs.length + 1) * (M + 1)) ^ c) :=
  (prodResConsLaw.pack τ).2 hτ

/-- The statement of the library, `prodResConsLaw_derivable`, from the pack. -/
theorem prodResConsLaw' : type_of% @TC0SubExp.ArithImpl.prodResConsLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := prodResConsLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V q ρ ρs M e h1 h2 h3
  exact (hc q ρ ρs M e h1 h2 h3).derivable

end ArithImpl

end TC0SubExp
