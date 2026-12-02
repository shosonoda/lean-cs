import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.MulLaws
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.SumLaws
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsRing
import TC0SubExp.Uniform.Arith.MulLawsSigned

/-!
# The derivations of `ArithImpl/MulLaws.lean` named

The twin of `TC0SubExp/ArithImpl/MulLaws.lean`: for every statement that produces a derivation, in
the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it; at the end the bundle
`mulLaws_realized` (one constant for the eight laws of the multiplication template, one
generator per law). Every pack is the proof of the library after renaming.

Differences from the form of the library statements:
* `mulAssoc_sign`, `mulI_assoc`, `mulAdd_rep`, `mulI_add` take the hypotheses as a list
  (`{hs : List (Sequent V)} [ListHyps hyps hs]` after `hyps`; the generator takes `hs`): their
  proofs contain case distinctions (`RealizesEach.by_cases_hyp_le`), whose generator keeps the
  lines that are hypotheses. The library statements (any set of hypotheses) are recovered with
  `PTK.RealizesEach.exists_listHyps` (the hypotheses that the realizers of the premise use form
  a list) or from the empty list.
* The generator of `mulAdd_core` takes `B X Wp Wn Yp Yn Zp Zn` beside the data of its
  conclusion (the proof passes through the products `umul B X _`).
-/

namespace TC0SubExp

universe u v

open Formula ArithVar PTK

namespace ArithImpl

/-- A list of realized judgements from a set of hypotheses is realized from the finite list of
the lines of its realizers that are hypotheses (the recovery of a library statement over an
arbitrary set of hypotheses from a realized statement over a list of hypotheses). -/
theorem _root_.TC0SubExp.PTK.RealizesEach.exists_listHyps {V : Type u}
    {πs : List (Derivation V)} {hyps : Set (Sequent V)} {d s : ℕ} {Ps : List (Sequent V)}
    (h : RealizesEach πs hyps d s Ps) :
    ∃ hs : List (Sequent V), {H | H ∈ hs} ⊆ hyps ∧ RealizesEach πs {H | H ∈ hs} d s Ps := by
  classical
  refine ⟨πs.flatten.filter (· ∈ hyps), fun H hH => by
    simpa using (List.mem_filter.1 hH).2, ?_⟩
  have key : ∀ π ∈ πs, ∀ {P : Sequent V}, Realizes π hyps d s P →
      Realizes π {H | H ∈ πs.flatten.filter (· ∈ hyps)} d s P := by
    intro π hπ P hP
    obtain ⟨hd, hl, hdd, hss⟩ := hP
    refine ⟨fun i hi => ?_, hl, hdd, hss⟩
    rcases hd i hi with h1 | h1
    · exact Or.inl (List.mem_filter.2
        ⟨List.mem_flatten.2 ⟨π, hπ, List.getElem_mem hi⟩, by simpa using h1⟩)
    · exact Or.inr h1
  have gen : ∀ {πs' : List (Derivation V)} {Ps' : List (Sequent V)}, (∀ π ∈ πs', π ∈ πs) →
      RealizesEach πs' hyps d s Ps' →
        RealizesEach πs' {H | H ∈ πs.flatten.filter (· ∈ hyps)} d s Ps' := by
    intro πs' Ps' hsub h'
    induction h' with
    | nil => exact List.Forall₂.nil
    | cons hP _ ih =>
      exact List.Forall₂.cons (key _ (hsub _ List.mem_cons_self) hP)
        (ih fun π hπ => hsub π (List.mem_cons_of_mem _ hπ))
  exact gen (fun _ hπ => hπ) h

/-- `mulPkg_interface_eqSeqs_symm` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack
without a constant. The proof is the proof of the library after renaming. -/
def mulPkg_interface_eqSeqs_symm.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s B B' : ℕ} {w : Interface V B}
        {w' : Interface V B'} {π₁ : List (Derivation V)} [DecidableEq V]
        (_h : RealizesEach π₁ hyps d s (w ≐ w')),
          RealizesEach (ρ V B B' w w' π₁) hyps d s (w' ≐ w)} :=
  ⟨_, by
    intro V hyps d s B B' w w' π₁ _ h
    obtain ⟨hs, hm⟩ := h.of_interface_eqSeqs
    rw [max_comm] at hm
    rw [interface_eqSeqs_eq]
    exact List.rel_append hs.iffSeqs_symm hm.eqSeqs_symm⟩

/-- The generator of `mulPkg_interface_eqSeqs_symm.pack`. -/
def mulPkg_interface_eqSeqs_symm.gen (V : Type u) [DecidableEq V] (B B' : ℕ) (w : Interface V B)
    (w' : Interface V B') (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (mulPkg_interface_eqSeqs_symm.pack).1 V B B' w w' π₁

/-- `mulPkg_interface_eqSeqs_symm` with the generator named. -/
@[blueprint "uni:mulpkg-interface-eqseqs-symm-realized"
  (statement := /-- The statement `mulPkg\_interface\_eqSeqs\_symm` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulPkg_interface_eqSeqs_symm_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s B B' : ℕ} {w : Interface V B} {w' : Interface V B'}
      {π₁ : List (Derivation V)} [DecidableEq V] (_h : RealizesEach π₁ hyps d s (w ≐ w')),
        RealizesEach (mulPkg_interface_eqSeqs_symm.gen V B B' w w' π₁) hyps d s (w' ≐ w) :=
  (mulPkg_interface_eqSeqs_symm.pack).2

/-- The statement of the library, `mulPkg_interface_eqSeqs_symm`, from the pack. -/
theorem mulPkg_interface_eqSeqs_symm' :
    type_of% @TC0SubExp.ArithImpl.mulPkg_interface_eqSeqs_symm.{u} := by
  classical
  intro V hyps d s B B' w w' h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((mulPkg_interface_eqSeqs_symm_realizesEach) h').derivesEach

/-- `mulPkg_magSeq_high_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack
without a constant. The proof is the proof of the library after renaming. -/
def mulPkg_magSeq_high.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → ℕ → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} [DecidableEq V] (x : Interface V B) {a : ℕ}
        (_ha : B ≤ a) (n : ℕ),
          RealizesEach (ρ V B x a n) hyps 1 2 (BitSeq.zeroSeqs (magSeq x) a n)} :=
  ⟨_, by
    intro V hyps B _ x a ha n
    exact (RealizesEach.zeroSeqs fun i hi _ => by
      rw [magSeq_of_le x (ha.trans hi)]
      exact Realizes.bot_nil)⟩

/-- The generator of `mulPkg_magSeq_high.pack`. -/
def mulPkg_magSeq_high.gen (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B) (a n : ℕ) :
    List (Derivation V) :=
  (mulPkg_magSeq_high.pack).1 V B x a n

/-- `mulPkg_magSeq_high_derivesEach` with the generator named. -/
@[blueprint "uni:mulpkg-magseq-high-realized"
  (statement := /-- The statement `mulPkg\_magSeq\_high\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulPkg_magSeq_high_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} [DecidableEq V] (x : Interface V B) {a : ℕ}
      (_ha : B ≤ a) (n : ℕ),
        RealizesEach (mulPkg_magSeq_high.gen V B x a n) hyps 1 2 (BitSeq.zeroSeqs (magSeq x) a n) :=
  (mulPkg_magSeq_high.pack).2

/-- The statement of the library, `mulPkg_magSeq_high_derivesEach`, from the pack. -/
theorem mulPkg_magSeq_high' : type_of% @TC0SubExp.ArithImpl.mulPkg_magSeq_high_derivesEach.{u} := by
  classical
  intro V hyps B x a ha n
  exact ((mulPkg_magSeq_high_realizesEach) x ha n).derivesEach

/-- `mulPkg_or_mags_derives` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack without a
constant. The proof is the proof of the library after renaming. -/
def mulPkg_or_mags.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' → ℕ →
         List (Derivation V) → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {B B' : ℕ} {w : Interface V B} {w' : Interface V B'}
        {n M e D s : ℕ} {π₁ : List (Derivation V)} [DecidableEq V] (_hw : w.size ≤ M)
        (_hw' : w'.size ≤ M) (_hwd : w.depth ≤ e) (_hwd' : w'.depth ≤ e) (_hB : B ≤ n)
        (_hD : e + 1 ≤ D)
        (_h : RealizesEach π₁ hyps D s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)),
          Realizes (ρ V B B' w w' n π₁) hyps D (n * (4 * (s + (6 * M + 4))) + (2 * M + 1))
            ([Formula.or w.mags] ⟹ [Formula.or w'.mags])} :=
  ⟨_, by
    intro V hyps B B' w w' n M e D s π₁ _ hw hw' hwd hwd' hB hD h
    have ho := size_depth_or_mags w
    have ho' := size_depth_or_mags w'
    have hmags : (List.finRange B).map w.mag = w.mags := List.ofFn_eq_map.symm
    have hd : ([Formula.or w.mags] ⟹ [Formula.or w'.mags]).depth ≤ D := by seq_arith
    have hN : ([Formula.or w.mags] ⟹ [Formula.or w'.mags]).size ≤ 2 * M + 1 := by seq_arith
    have key := Realizes.orL_uniform (hyps := hyps) (Γ := []) (Δ := [Formula.or w'.mags])
      (List.finRange B) (g := w.mag) (m := n) (N := 2 * M + 1) (fun i _ => by
        have h1 := (h.eqSeqs_bit (lt_of_lt_of_le i.isLt hB)).iff_mp
        rw [magSeq_of_lt w i.isLt] at h1
        exact h1.cut_append_le (Γ₁ := [w.mag i]) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := [Formula.or w'.mags]) (magSeq_or_realizes hw' hwd' i).mono_depth)
      (by simpa using hB) (by rw [hmags]; exact hd) (by rw [hmags]; exact hN)
    rw [hmags] at key
    exact key⟩

/-- The generator of `mulPkg_or_mags.pack`. -/
def mulPkg_or_mags.gen (V : Type u) [DecidableEq V] (B B' : ℕ) (w : Interface V B)
    (w' : Interface V B') (n : ℕ) (π₁ : List (Derivation V)) :
    Derivation V :=
  (mulPkg_or_mags.pack).1 V B B' w w' n π₁

/-- `mulPkg_or_mags_derives` with the generator named. -/
@[blueprint "uni:mulpkg-or-mags-realized"
  (statement := /-- The statement `mulPkg\_or\_mags\_derives` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulPkg_or_mags_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {B B' : ℕ} {w : Interface V B} {w' : Interface V B'}
      {n M e D s : ℕ} {π₁ : List (Derivation V)} [DecidableEq V] (_hw : w.size ≤ M)
      (_hw' : w'.size ≤ M) (_hwd : w.depth ≤ e) (_hwd' : w'.depth ≤ e) (_hB : B ≤ n)
      (_hD : e + 1 ≤ D)
      (_h : RealizesEach π₁ hyps D s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)),
        Realizes (mulPkg_or_mags.gen V B B' w w' n π₁) hyps D
          (n * (4 * (s + (6 * M + 4))) + (2 * M + 1))
          ([Formula.or w.mags] ⟹ [Formula.or w'.mags]) :=
  (mulPkg_or_mags.pack).2

/-- The statement of the library, `mulPkg_or_mags_derives`, from the pack. -/
theorem mulPkg_or_mags' : type_of% @TC0SubExp.ArithImpl.mulPkg_or_mags_derives.{u} := by
  classical
  intro V hyps B B' w w' n M e D s hw hw' hwd hwd' hB hD h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((mulPkg_or_mags_realizes) hw hw' hwd hwd' hB hD h').derives

/-- `mulPkg_or_mags_iff` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack without a
constant. The proof is the proof of the library after renaming. -/
def mulPkg_or_mags_iff.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' → ℕ →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {B B' : ℕ} {w : Interface V B} {w' : Interface V B'}
        {n M e D s : ℕ} {π₁ : List (Derivation V)} [DecidableEq V] (_hw : w.size ≤ M)
        (_hw' : w'.size ≤ M) (_hwd : w.depth ≤ e) (_hwd' : w'.depth ≤ e) (_hB : B ≤ n)
        (_hB' : B' ≤ n)
        (_hD : e + 1 ≤ D) (_h : RealizesEach π₁ hyps D s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)),
          RealizesEach (ρ V B B' w w' n π₁) hyps D
            ((n * (4 * (s + (6 * M + 4))) + (2 * M + 1)) +
              (n * (4 * (s + (6 * M + 4))) + (2 * M + 1)))
            (Formula.iffSeqs (Formula.or w.mags) (Formula.or w'.mags))} :=
  ⟨_, by
    intro V hyps B B' w w' n M e D s π₁ _ hw hw' hwd hwd' hB hB' hD h
    exact (RealizesEach.iffSeqs (mulPkg_or_mags_realizes hw hw' hwd hwd' hB hD h)
      (mulPkg_or_mags_realizes hw' hw hwd' hwd hB' hD h.eqSeqs_symm))⟩

/-- The generator of `mulPkg_or_mags_iff.pack`. -/
def mulPkg_or_mags_iff.gen (V : Type u) [DecidableEq V] (B B' : ℕ) (w : Interface V B)
    (w' : Interface V B') (n : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (mulPkg_or_mags_iff.pack).1 V B B' w w' n π₁

/-- `mulPkg_or_mags_iff` with the generator named. -/
@[blueprint "uni:mulpkg-or-mags-iff-realized"
  (statement := /-- The statement `mulPkg\_or\_mags\_iff` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem mulPkg_or_mags_iff_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {B B' : ℕ} {w : Interface V B} {w' : Interface V B'}
      {n M e D s : ℕ} {π₁ : List (Derivation V)} [DecidableEq V] (_hw : w.size ≤ M)
      (_hw' : w'.size ≤ M) (_hwd : w.depth ≤ e) (_hwd' : w'.depth ≤ e) (_hB : B ≤ n) (_hB' : B' ≤ n)
      (_hD : e + 1 ≤ D) (_h : RealizesEach π₁ hyps D s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)),
        RealizesEach (mulPkg_or_mags_iff.gen V B B' w w' n π₁) hyps D
          ((n * (4 * (s + (6 * M + 4))) + (2 * M + 1)) +
            (n * (4 * (s + (6 * M + 4))) + (2 * M + 1)))
          (Formula.iffSeqs (Formula.or w.mags) (Formula.or w'.mags)) :=
  (mulPkg_or_mags_iff.pack).2

/-- The statement of the library, `mulPkg_or_mags_iff`, from the pack. -/
theorem mulPkg_or_mags_iff' : type_of% @TC0SubExp.ArithImpl.mulPkg_or_mags_iff.{u} := by
  classical
  intro V hyps B B' w w' n M e D s hw hw' hwd hwd' hB hB' hD h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((mulPkg_or_mags_iff_realizesEach) hw hw' hwd hwd' hB hB' hD h').derivesEach

/-- `mulPkg_magSeq_zero_of_or` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack without
a constant. The proof is the proof of the library after renaming. -/
def mulPkg_magSeq_zero_of_or.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → ℕ → Derivation V →
         List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} {w : Interface V B} {M e D s : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_hw : w.size ≤ M) (_hwd : w.depth ≤ e)
        (_hD : e + 1 ≤ D)
        (_h : Realizes π₁ hyps D s ([Formula.or w.mags] ⟹ [])) (a n : ℕ),
          RealizesEach (ρ V B w a n π₁) hyps D (4 * (6 * M + 4 + s))
            (BitSeq.zeroSeqs (magSeq w) a n)} :=
  ⟨_, by
    intro V hyps B w M e D s π₁ _ hw hwd hD h a n
    exact (RealizesEach.zeroSeqs fun i _ _ =>
      (magSeq_or_realizes hw hwd i).mono_depth.cut_append_le (Γ₁ := [magSeq w i]) (Δ₁ := [])
        (Γ₂ := []) (Δ₂ := []) h)⟩

/-- The generator of `mulPkg_magSeq_zero_of_or.pack`. -/
def mulPkg_magSeq_zero_of_or.gen (V : Type u) [DecidableEq V] (B : ℕ) (w : Interface V B) (a n : ℕ)
    (π₁ : Derivation V) :
    List (Derivation V) :=
  (mulPkg_magSeq_zero_of_or.pack).1 V B w a n π₁

/-- `mulPkg_magSeq_zero_of_or` with the generator named. -/
@[blueprint "uni:mulpkg-magseq-zero-of-or-realized"
  (statement := /-- The statement `mulPkg\_magSeq\_zero\_of\_or` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulPkg_magSeq_zero_of_or_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} {w : Interface V B} {M e D s : ℕ}
      {π₁ : Derivation V} [DecidableEq V] (_hw : w.size ≤ M) (_hwd : w.depth ≤ e) (_hD : e + 1 ≤ D)
      (_h : Realizes π₁ hyps D s ([Formula.or w.mags] ⟹ [])) (a n : ℕ),
        RealizesEach (mulPkg_magSeq_zero_of_or.gen V B w a n π₁) hyps D (4 * (6 * M + 4 + s))
          (BitSeq.zeroSeqs (magSeq w) a n) :=
  (mulPkg_magSeq_zero_of_or.pack).2

/-- The statement of the library, `mulPkg_magSeq_zero_of_or`, from the pack. -/
theorem mulPkg_magSeq_zero_of_or' : type_of% @TC0SubExp.ArithImpl.mulPkg_magSeq_zero_of_or.{u} := by
  classical
  intro V hyps B w M e D s hw hwd hD h a n
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((mulPkg_magSeq_zero_of_or_realizesEach) hw hwd hD h' a n).derivesEach

/-- `mulPkg_or_mags_zero` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack without a
constant. The proof is the proof of the library after renaming. -/
def mulPkg_or_mags_zero.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → List (Derivation V) →
         Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} {w : Interface V B} {n M e D s : ℕ}
        {π₁ : List (Derivation V)} [DecidableEq V] (_hw : w.size ≤ M) (_hwd : w.depth ≤ e)
        (_hB : B ≤ n) (_hD : e + 1 ≤ D)
        (_h : RealizesEach π₁ hyps D s (BitSeq.zeroSeqs (magSeq w) 0 n)),
          Realizes (ρ V B w n π₁) hyps D (n * s + (M + 1)) ([Formula.or w.mags] ⟹ [])} :=
  ⟨_, by
    intro V hyps B w n M e D s π₁ _ hw hwd hB hD h
    have ho := size_depth_or_mags w
    have hmags : (List.finRange B).map w.mag = w.mags := List.ofFn_eq_map.symm
    have hd : ([Formula.or w.mags] ⟹ []).depth ≤ D := by seq_arith
    have hN : ([Formula.or w.mags] ⟹ []).size ≤ M + 1 := by seq_arith
    have key := Realizes.orL_uniform (hyps := hyps) (Γ := []) (Δ := [])
      (List.finRange B) (g := w.mag) (m := n) (N := M + 1) (fun i _ => by
        have h1 := h.zeroSeqs_bit (Nat.zero_le _) (lt_of_lt_of_le i.isLt hB)
        rwa [magSeq_of_lt w i.isLt] at h1)
      (by simpa using hB) (by rw [hmags]; exact hd) (by rw [hmags]; exact hN)
    rw [hmags] at key
    exact key⟩

/-- The generator of `mulPkg_or_mags_zero.pack`. -/
def mulPkg_or_mags_zero.gen (V : Type u) [DecidableEq V] (B : ℕ) (w : Interface V B) (n : ℕ)
    (π₁ : List (Derivation V)) :
    Derivation V :=
  (mulPkg_or_mags_zero.pack).1 V B w n π₁

/-- `mulPkg_or_mags_zero` with the generator named. -/
@[blueprint "uni:mulpkg-or-mags-zero-realized"
  (statement := /-- The statement `mulPkg\_or\_mags\_zero` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulPkg_or_mags_zero_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} {w : Interface V B} {n M e D s : ℕ}
      {π₁ : List (Derivation V)} [DecidableEq V] (_hw : w.size ≤ M) (_hwd : w.depth ≤ e)
      (_hB : B ≤ n)
      (_hD : e + 1 ≤ D) (_h : RealizesEach π₁ hyps D s (BitSeq.zeroSeqs (magSeq w) 0 n)),
        Realizes (mulPkg_or_mags_zero.gen V B w n π₁) hyps D (n * s + (M + 1))
          ([Formula.or w.mags] ⟹ []) :=
  (mulPkg_or_mags_zero.pack).2

/-- The statement of the library, `mulPkg_or_mags_zero`, from the pack. -/
theorem mulPkg_or_mags_zero' : type_of% @TC0SubExp.ArithImpl.mulPkg_or_mags_zero.{u} := by
  classical
  intro V hyps B w n M e D s hw hwd hB hD h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((mulPkg_or_mags_zero_realizes) hw hwd hB hD h').derives

/-- `mulI_comm_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulI_comm.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
        (M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          RealizesEach (ρ V B x y) hyps (e + 74) (c * ((B + 1) * (M + 1)) ^ c) (mulI x y ≐ mulI y x)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := umulCommLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x y M e hx hy hxd hyd =>
      RealizesEach.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- Notation: $u=\mathsf{Mul}(x,y)$, $v=\mathsf{Mul}(y,x)$; the magnitude sequences
      $|x|,|y|$ are bounded at every position. -/
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hX := magSeq_bounded hx hxd (B + B + 2 * B + 2 * sumBlock B + 2 * sumBlock B)
      have hY := magSeq_bounded hy hyd (B + B + 2 * B + 2 * sumBlock B + 2 * sumBlock B)
      have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
      have hv := mulPkg_size_depth_mulI (k := B) le_rfl hy hx hyd hxd
      /-- Step 1: unsigned commutativity at $(|x|,|y|)$ and the horizon $2B$; its hypotheses
      $|x|_i\Rightarrow$, $|y|_i\Rightarrow$ ($B\le i<2B$) are initial sequents. -/
      have key : RealizesEach _ hyps (e + 74) _
          (BitSeq.eqSeqs (umul B (magSeq x) (magSeq y)) (umul B (magSeq y) (magSeq x))
            (2 * B)) :=
        ((h₁ (sumBlock B) (sumBlock B) B B (magSeq x) (magSeq y) (2 * B) (M + 1) (e + 1) hb1 hb1
          hb2 hb2 hX hY).of_le le_rfl
            (polyBound_mono (n' := 8 * B + 4) (mulComm_horizon_le B) le_rfl)).apply
          (r := 2 * (2 * B)) (by omega) (mulComm_length_umulCommLaw_hyps _ _ _ _ _ _ _)
          (((mulPkg_magSeq_high_realizesEach x le_rfl (2 * B)).append
            (mulPkg_magSeq_high_realizesEach y le_rfl (2 * B))).mono_depth (d' := e + 74))
      /-- The magnitude sequents of $u\doteq v$. -/
      have hmag : RealizesEach _ hyps (e + 74) _
          (BitSeq.eqSeqs (magSeq (mulI x y)) (magSeq (mulI y x)) (2 * B)) :=
        key.eqSeqs_congr (fun i hi => (mulPkg_magSeq_mulI_of_lt x y hi).symm)
          (fun i hi => (mulPkg_magSeq_mulI_of_lt y x hi).symm)
      /-- Step 2, the sign sequents. -/
      have hor := mulPkg_or_mags_iff_realizesEach hu.1 hv.1 hu.2 hv.2 le_rfl le_rfl (by omega)
        hmag
      have hsign : RealizesEach _ hyps (e + 74) _
          (Formula.iffSeqs (mulI x y).sign (mulI y x).sign) :=
        Law.realizes_step_of_abstract (hτ _) _ mulCommSignLaw_valid (k := 6) (by decide) _
          (mulCommSignLaw_subst x.sign y.sign (Formula.or (mulI x y).mags)
            (Formula.or (mulI y x).mags))
          (mulComm_sign_atoms (M := M + mulPkgISize B M) (e := e + 15) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hu.2 hv.2)
          (by omega) hor
      have fin : RealizesEach _ hyps (e + 74) _ (mulI x y ≐ mulI y x) :=
        RealizesEach.interface_eqSeqs hsign (hmag.eqSeqs_mono (by omega))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulI_comm.pack`. -/
def mulI_comm.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) :
    List (Derivation V) :=
  (mulI_comm.pack τ κ).1 V B x y

/-- `mulI_comm_derivesEach` with the generator named. -/
@[blueprint "uni:muli-comm-realized"
  (statement := /-- The statement `mulI\_comm\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulI_comm_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
      (M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        RealizesEach (mulI_comm.gen τ κ V B x y) hyps (e + 74) (c * ((B + 1) * (M + 1)) ^ c)
          (mulI x y ≐ mulI y x) :=
  (mulI_comm.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulI_comm_derivesEach`, from the pack. -/
theorem mulI_comm' : type_of% @TC0SubExp.ArithImpl.mulI_comm_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulI_comm_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y M e h1 h2 h3 h4
  exact (hc hyps x y M e h1 h2 h3 h4).derivesEach

/-- `mulCommLaw_derivable` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulCommLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B).Realized
            (ρ B) mulD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulI_comm_realizesEach.{0} hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The formal inputs have size $B+1$ and depth $0$: depth $74\le d_0$. -/
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw
          B).hyps}
        (input 0) (input 1) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 1).2.le
        (depth_size_input 0).1.le (depth_size_input 1).1.le
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
        (mulCommLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `mulCommLaw.pack`. -/
def mulCommLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B))) :=
  (mulCommLaw.pack τ κ).1 B

/-- `mulCommLaw_derivable` with the generator named. -/
@[blueprint "uni:mulcommlaw-realized"
  (statement := /-- The statement `mulCommLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem mulCommLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B).Realized
          (mulCommLaw.gen τ κ B) mulD₀ (c * B ^ c) :=
  (mulCommLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulCommLaw_derivable`, from the pack. -/
theorem mulCommLaw' : type_of% @TC0SubExp.ArithImpl.mulCommLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := mulCommLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `mulAssoc_mag_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulAssoc_mag.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → Interface V B →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (x y z : Interface V B) (M e : ℕ),
        x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
          RealizesEach (ρ V B x y z) hyps (e + 85) (c * ((B + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs
              (magSeq
                (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))))
              (magSeq
                (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))))
              (4 * B))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := umulAssocLaw_realized hτ hκ
    obtain ⟨c₂, h₂⟩ := umulCongrLaw_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := umulHighLaw_realized hτ hκ
    obtain ⟨c₄, h₄⟩ := umulWidthLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x y z M e hx hy hz hxd hyd
      hzd => RealizesEach.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- Notation: $u=\mathsf{Mul}(x,y)$, $v=\mathsf{Mul}(y,z)$ (width $2B$, depth $\le e+15$);
      $b=b(B)$, $b'=b(B+B)$; the horizon is $n=4B$. All operands of the unsigned laws except
      those of associativity have size $\le K$ and depth $\le e+16$. -/
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have hb1' := one_le_sumBlock (B + B)
      have hb2' := le_two_pow_sumBlock (B + B)
      have hb3' := two_pow_sumBlock_le (B + B)
      have hbl := mulPkg_sumBlock_le B
      have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
      have hv := mulPkg_size_depth_mulI (k := B) le_rfl hy hz hyd hzd
      obtain ⟨K, hK⟩ : ∃ K, K = M + 1 + (mulPkgISize B M + 1) +
          mulPkgBitSize (8 * B + 2) (M + 1) := ⟨_, rfl⟩
      have bX : ∀ k, BitSeq.Bounded (magSeq x) k K (e + 16) := fun k =>
        (magSeq_bounded hx hxd k).mono_bdd
      have bZ : ∀ k, BitSeq.Bounded (magSeq z) k K (e + 16) := fun k =>
        (magSeq_bounded hz hzd k).mono_bdd
      have bmu : ∀ k, BitSeq.Bounded (magSeq (mulI x y)) k K (e + 16) := fun k =>
        (magSeq_bounded hu.1 hu.2 k).mono_bdd
      have bmv : ∀ k, BitSeq.Bounded (magSeq (mulI y z)) k K (e + 16) := fun k =>
        (magSeq_bounded hv.1 hv.2 k).mono_bdd
      have bUy : BitSeq.Bounded (umul B (magSeq x) (magSeq y)) (B + B) K (e + 16) :=
        (mulPkg_bounded_umul (k := 8 * B + 2) (by omega) (by omega) (magSeq_bounded hx hxd B)
          (magSeq_bounded hy hyd _)).mono_bdd
      have bVz : BitSeq.Bounded (umul B (magSeq y) (magSeq z)) (4 * B + 2 * sumBlock B) K
          (e + 16) :=
        (mulPkg_bounded_umul (k := 8 * B + 2) (by omega) (by omega) (magSeq_bounded hy hyd B)
          (magSeq_bounded hz hzd _)).mono_bdd
      /-- Step 1: $\mathrm{umul}_{B+B}(|u|,|z|)\equiv_n\mathrm{umul}_{B+B}(|x|\cdot|y|,|z|)$, by
      congruence in the first argument: $|u|$ and $\mathrm{umul}_B(|x|,|y|)$ have the same first
      $2B$ bits. -/
      have r1 : RealizesEach _ hyps (e + 85) _ (BitSeq.eqSeqs (magSeq (mulI x y))
          (umul B (magSeq x) (magSeq y)) (B + B)) :=
        ((RealizesEach.eqSeqs_refl (hyps := hyps) bUy).eqSeqs_congr
          (fun i hi => (mulPkg_magSeq_mulI_of_lt x y (by omega)).symm) (fun _ _ => rfl)).mono_depth
      have rZ := (RealizesEach.eqSeqs_refl (hyps := hyps) (bZ (4 * B))).mono_depth (d' := e + 85)
      have s1 := ((h₂ (sumBlock (B + B)) (B + B) (magSeq (mulI x y))
        (umul B (magSeq x) (magSeq y)) (magSeq z) (magSeq z) (4 * B) K (e + 16) hb1' hb2' (bmu _)
        bUy (bZ _) (bZ _)).of_le le_rfl (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
          (D := e + 85) (r := 2 * (B + B) + 2 * (4 * B)) (by omega)
          (mulAssoc_length_umulCongrLaw_hyps _ _ _ _ _ _ _) (r1.append rZ)
      /-- Step 2: unsigned associativity at $(|x|,|y|,|z|)$ with $B_1=B_2=B$; its hypotheses
      $|y|_i\Rightarrow$, $B\le i<n$, are initial sequents. -/
      have s2 := ((h₁ (sumBlock B) (sumBlock B) (sumBlock (B + B)) B B (magSeq x) (magSeq y)
        (magSeq z) (4 * B) (M + 1) (e + 1) hb1 hb1 hb1' hb2 hb2 hb2' (magSeq_bounded hx hxd B)
        (magSeq_bounded hy hyd _) (magSeq_bounded hz hzd _)).of_le le_rfl
          (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
          (hyps := hyps) (D := e + 85) (r := 4 * B) (by omega)
          (mulAssoc_length_umulAssocLaw_hyps _ _ _ _ _ _ _ _ _)
          ((mulPkg_magSeq_high_realizesEach y le_rfl (4 * B)).mono_depth (d' := e + 85))
      /-- Step 3: $\mathrm{umul}_B(|x|,|y|\cdot|z|)\equiv_n\mathrm{umul}_B(|x|,|v|)$, by congruence
      in the second argument: $|v|$ and $\mathrm{umul}_B(|y|,|z|)$ have the same bits below
      $2B$, and both are false from $2B$ on (the exact width of the product). -/
      have hVhigh := ((h₃ (sumBlock B) B (magSeq y) (magSeq z) B (4 * B) (M + 1) (e + 1) hb1 hb2
        (magSeq_bounded hy hyd B) (magSeq_bounded hz hzd _)).of_le le_rfl
          (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
          (hyps := hyps) (D := e + 85) (r := 4 * B) (by omega)
          (mulAssoc_length_umulHighLaw_hyps _ _ _ _ _ _)
          ((mulPkg_magSeq_high_realizesEach z le_rfl (4 * B)).mono_depth (d' := e + 85))
      have r3 : RealizesEach _ hyps (e + 85) _ (BitSeq.eqSeqs (umul B (magSeq y) (magSeq z))
          (magSeq (mulI y z)) (4 * B)) :=
        RealizesEach.eqSeqs_split (W := 2 * B)
          (fun i hi hiW => ((RealizesEach.iffSeqs_refl_le (hyps := hyps)
            (bVz i (by omega))).iffSeqs_congr rfl
              (mulPkg_magSeq_mulI_of_lt y z hiW).symm).mono_depth)
          (fun i hi hiW => RealizesEach.iffSeqs_of_false (M := K)
            (hVhigh.zeroSeqs_bit (by omega) hi)
            ((Realizes.bot_nil.mono_depth (d' := e + 85)).zero_congr (magSeq_of_le _ hiW).symm)
            (bdd_mono (bVz i (by omega))) (bdd_mono (bmv (4 * B) i hi)))
      have rX := (RealizesEach.eqSeqs_refl (hyps := hyps) (bX B)).mono_depth (d' := e + 85)
      have s3 := ((h₂ (sumBlock B) B (magSeq x) (magSeq x) (umul B (magSeq y) (magSeq z))
        (magSeq (mulI y z)) (4 * B) K (e + 16) hb1 hb2 (bX _) (bX _) bVz (bmv _)).of_le le_rfl
          (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
          (D := e + 85) (r := 2 * B + 2 * (4 * B)) (by omega)
          (mulAssoc_length_umulCongrLaw_hyps _ _ _ _ _ _ _) (rX.append r3)
      /-- Step 4: the number of partial products of the outer product on the right is lowered
      from $B+B$ to $B$ ($|x|_i$ is $\bot$ for $B\le i<B+B$). -/
      have s4 := ((h₄ (sumBlock B) (sumBlock (B + B)) B (B + B) (magSeq x) (magSeq (mulI y z))
        (4 * B) K (e + 16) hb1 hb1' (Nat.le_add_right B B) hb2 hb2' (bX _) (bmv _)).of_le le_rfl
          (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
          (hyps := hyps) (D := e + 85) (r := B + B) (by omega)
          (mulAssoc_length_umulWidthLaw_hyps _ _ _ _ _ _ _)
          ((mulPkg_magSeq_high_realizesEach x le_rfl (B + B)).mono_depth (d' := e + 85))
      /-- The chain of the four steps; below $4B$ the magnitude bits of the two sides are the
      bits of the two outer unsigned products. -/
      have chain : RealizesEach _ hyps (e + 85) _
          (BitSeq.eqSeqs (umul (B + B) (magSeq (mulI x y)) (magSeq z))
            (umul (B + B) (magSeq x) (magSeq (mulI y z))) (4 * B)) :=
        ((s1.eqSeqs_trans s2).eqSeqs_trans s3).eqSeqs_trans s4.eqSeqs_symm
      have fin : RealizesEach _ hyps (e + 85) _ (BitSeq.eqSeqs
          (magSeq (mulI ((mulI x y).pad (le_max_left (2 * B) B))
            (z.pad (le_max_right (2 * B) B))))
          (magSeq (mulI (x.pad (le_max_left B (2 * B)))
            ((mulI y z).pad (le_max_right B (2 * B))))) (4 * B)) :=
        chain.eqSeqs_congr (fun i hi => (mulAssoc_magSeq_left x y z hi).symm)
          (fun i hi => (mulAssoc_magSeq_right x y z hi).symm)
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulAssoc_mag.pack`. -/
def mulAssoc_mag.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y z : Interface V B) :
    List (Derivation V) :=
  (mulAssoc_mag.pack τ κ).1 V B x y z

/-- `mulAssoc_mag_derivesEach` with the generator named. -/
@[blueprint "uni:mulassoc-mag-realized"
  (statement := /-- The statement `mulAssoc\_mag\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulAssoc_mag_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y z : Interface V B)
      (M e : ℕ),
      x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
        RealizesEach (mulAssoc_mag.gen τ κ V B x y z) hyps (e + 85) (c * ((B + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs
            (magSeq
              (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))))
            (magSeq
              (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))))
            (4 * B)) :=
  (mulAssoc_mag.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulAssoc_mag_derivesEach`, from the pack. -/
theorem mulAssoc_mag' : type_of% @TC0SubExp.ArithImpl.mulAssoc_mag_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulAssoc_mag_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y z M e h1 h2 h3 h4 h5 h6
  exact (hc hyps x y z M e h1 h2 h3 h4 h5 h6).derivesEach

/-- `mulAssoc_sign_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming; the hypotheses are
given by a list (`[ListHyps hyps hs]`, the generator takes `hs`), as the two nested case
distinctions need it. -/
def mulAssoc_sign.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → List (Sequent V) → Interface V B →
         Interface V B → Interface V B → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) {hs : List (Sequent V)} [ListHyps hyps hs]
        (x y z : Interface V B) (M e D t : ℕ),
        x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
        e + 58 ≤ D →
        RealizesEach π₁ hyps D t
          (BitSeq.eqSeqs
            (magSeq
              (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))))
            (magSeq
              (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))))
            (4 * B)) →
          RealizesEach (ρ V B hs x y z π₁) hyps D (c * ((B + 1) * (M + t + 1)) ^ c)
            (Formula.iffSeqs
              (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
              (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))).sign)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₅, h₅⟩ := umulZeroLeftLaw_realized hτ hκ
    obtain ⟨c₆, h₆⟩ := umulZeroRightLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B π₁} _ hyps {hs} _ x y z M e D t hx'
      hy' hz' hxd hyd hzd hD hmag' => ?main⟩
    case main =>
      /-- All sizes are expressed in $B$ and in $M_1=M+t$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc B M₁)
      have hx : x.size ≤ M₁ := by omega
      have hy : y.size ≤ M₁ := by omega
      have hz : z.size ≤ M₁ := by omega
      have hmag := hmag'.mono_bounds le_rfl (by omega : t ≤ M₁)
      have hb1' := one_le_sumBlock (B + B)
      have hb2' := le_two_pow_sumBlock (B + B)
      have hb3' := two_pow_sumBlock_le (B + B)
      have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
      have hv := mulPkg_size_depth_mulI (k := B) le_rfl hy hz hyd hzd
      have hL := mulAssoc_size_depth_left hx hy hz hxd hyd hzd
      have hR := mulAssoc_size_depth_right hx hy hz hxd hyd hzd
      obtain ⟨K, hK⟩ : ∃ K, K = M₁ + 1 + (mulPkgISize B M₁ + 1) := ⟨_, rfl⟩
      obtain ⟨S, hS⟩ : ∃ S, S = M₁ + mulPkgISize B M₁ +
          mulPkgISize (2 * B) (mulPkgISize B M₁ + M₁ + B) := ⟨_, rfl⟩
      have bX : ∀ k, BitSeq.Bounded (magSeq x) k K (e + 16) := fun k =>
        (magSeq_bounded hx hxd k).mono_bdd
      have bZ : ∀ k, BitSeq.Bounded (magSeq z) k K (e + 16) := fun k =>
        (magSeq_bounded hz hzd k).mono_bdd
      have bmu : ∀ k, BitSeq.Bounded (magSeq (mulI x y)) k K (e + 16) := fun k =>
        (magSeq_bounded hu.1 hu.2 k).mono_bdd
      have bmv : ∀ k, BitSeq.Bounded (magSeq (mulI y z)) k K (e + 16) := fun k =>
        (magSeq_bounded hv.1 hv.2 k).mono_bdd
      /-- $N_L\Leftrightarrow N_R$, from the magnitudes. -/
      have hor := mulPkg_or_mags_iff_realizesEach hL.1 hR.1 hL.2 hR.2 (n := 4 * B) (by omega)
        (by omega) (D := D) (by omega) hmag
      have atoms := mulAssoc_sign_atoms (x := x) (y := y) (z := z) (u := mulI x y)
        (v := mulI y z)
        (l := mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B)))
        (r := mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B))))
        (M := S) (e := e + 30) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hL.2 hR.2
      have bNu : (Formula.or (mulI x y).mags).size ≤ S ∧
          (Formula.or (mulI x y).mags).depth ≤ D := bdd_mono (atoms 3)
      have bNv : (Formula.or (mulI y z).mags).size ≤ S ∧
          (Formula.or (mulI y z).mags).depth ≤ D := bdd_mono (atoms 4)
      /-- Case $N_u\Rightarrow$: the left side vanishes; both sign bits are false. -/
      have caseA : RealizesEach _ (insert ([Formula.or (mulI x y).mags] ⟹ []) hyps) D _
          (Formula.iffSeqs
            (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
            (mulI (x.pad (le_max_left B (2 * B)))
              ((mulI y z).pad (le_max_right B (2 * B)))).sign) :=
        have nu := realizes_zero_of_hyp
          (hyps := insert ([Formula.or (mulI x y).mags] ⟹ []) hyps) (Set.mem_insert _ _) bNu
        have muz := mulPkg_magSeq_zero_of_or_realizesEach hu.1 hu.2 (D := D) (by omega) nu 0
          (B + B)
        have Lz0 := ((h₅ (sumBlock (B + B)) (B + B) (magSeq (mulI x y)) (magSeq z) (4 * B) K
          (e + 16) hb1' hb2' (bmu _) (bZ _)).of_le le_rfl
            (polyBound_mono (n' := 10 * B + 2) (by omega) le_rfl)).apply
            (D := D) (r := B + B) (by omega) (mulAssoc_length_umulZeroLaw_hyps _ _ _ _ _).1 muz
        have NL0 := mulPkg_or_mags_zero_realizes hL.1 hL.2 (n := 4 * B) (by omega) (D := D)
          (by omega)
          (RealizesEach.zeroSeqs fun i _ hi => (Lz0.zeroSeqs_bit (Nat.zero_le i) hi).zero_congr
            (mulAssoc_magSeq_left x y z hi).symm)
        have NR0 := (hor.mono_hyps (Set.subset_insert _ _)).iff_mpr.cut_append_le
          (Γ₁ := [Formula.or (mulI (x.pad (le_max_left B (2 * B)))
            ((mulI y z).pad (le_max_right B (2 * B)))).mags]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
          NL0
        Law.realizes_step_of_abstract (hτ _) _ mulAssocZeroLaw_valid (k := 10) (by decide) _
          (mulAssocZeroLaw_subst x.sign y.sign z.sign (Formula.or (mulI x y).mags)
            (Formula.or (mulI y z).mags) _ _) atoms (by omega)
          (RealizesEach.cons NL0 (RealizesEach.single NR0))
      /-- Case $\Rightarrow N_u$, $N_v\Rightarrow$: the right side vanishes. -/
      have caseB1 : RealizesEach _ (insert ([Formula.or (mulI y z).mags] ⟹ [])
          (insert ([] ⟹ [Formula.or (mulI x y).mags]) hyps)) D _
          (Formula.iffSeqs
            (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
            (mulI (x.pad (le_max_left B (2 * B)))
              ((mulI y z).pad (le_max_right B (2 * B)))).sign) :=
        have nv := realizes_zero_of_hyp (hyps := insert ([Formula.or (mulI y z).mags] ⟹ [])
          (insert ([] ⟹ [Formula.or (mulI x y).mags]) hyps)) (Set.mem_insert _ _) bNv
        have mvz := mulPkg_magSeq_zero_of_or_realizesEach hv.1 hv.2 (D := D) (by omega) nv 0
          (4 * B)
        have Rz0 := ((h₆ (sumBlock (B + B)) (B + B) (magSeq x) (magSeq (mulI y z)) (4 * B) K
          (e + 16) hb1' hb2' (bX _) (bmv _)).of_le le_rfl
            (polyBound_mono (n' := 10 * B + 2) (by omega) le_rfl)).apply
            (D := D) (r := 4 * B) (by omega) (mulAssoc_length_umulZeroLaw_hyps _ _ _ _ _).2 mvz
        have NR0 := mulPkg_or_mags_zero_realizes hR.1 hR.2 (n := 4 * B) (by omega) (D := D)
          (by omega)
          (RealizesEach.zeroSeqs fun i _ hi => (Rz0.zeroSeqs_bit (Nat.zero_le i) hi).zero_congr
            (mulAssoc_magSeq_right x y z hi).symm)
        have NL0 := (hor.mono_hyps ((Set.subset_insert _ _).trans
          (Set.subset_insert _ _))).iff_mp.cut_append_le
          (Γ₁ := [Formula.or (mulI ((mulI x y).pad (le_max_left (2 * B) B))
            (z.pad (le_max_right (2 * B) B))).mags]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) NR0
        Law.realizes_step_of_abstract (hτ _) _ mulAssocZeroLaw_valid (k := 10) (by decide) _
          (mulAssocZeroLaw_subst x.sign y.sign z.sign (Formula.or (mulI x y).mags)
            (Formula.or (mulI y z).mags) _ _) atoms (by omega)
          (RealizesEach.cons NL0 (RealizesEach.single NR0))
      /-- Case $\Rightarrow N_u$, $\Rightarrow N_v$: the valid law over seven atoms. -/
      have caseB2 : RealizesEach _ (insert ([] ⟹ [Formula.or (mulI y z).mags])
          (insert ([] ⟹ [Formula.or (mulI x y).mags]) hyps)) D _
          (Formula.iffSeqs
            (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
            (mulI (x.pad (le_max_left B (2 * B)))
              ((mulI y z).pad (le_max_right B (2 * B)))).sign) :=
        Law.realizes_step_of_abstract (hτ _) _ mulAssocSignLaw_valid (k := 10) (by decide) _
          (mulAssocSignLaw_subst x.sign y.sign z.sign (Formula.or (mulI x y).mags)
            (Formula.or (mulI y z).mags) _ _) atoms (by omega)
          ((RealizesEach.cons
            (Realizes.hyp_le (S := [] ⟹ [Formula.or (mulI x y).mags]) (L := S + 1)
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by seq_arith) (by seq_arith))
            (RealizesEach.single
              (Realizes.hyp_le (S := [] ⟹ [Formula.or (mulI y z).mags]) (L := S + 1)
                (Set.mem_insert _ _) (by seq_arith) (by seq_arith)))).append
            (hor.mono_hyps ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))
      /-- The two nested case distinctions. -/
      have fin := RealizesEach.by_cases_hyp_le (M := S) (Formula.or (mulI x y).mags)
        (RealizesEach.by_cases_hyp_le (M := S) (Formula.or (mulI y z).mags) caseB2 caseB1 bNv)
        caseA bNu
      subst hK
      subst hS
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulAssoc_sign.pack`. -/
def mulAssoc_sign.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (hs : List (Sequent V)) (x y z : Interface V B) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (mulAssoc_sign.pack τ κ).1 V B hs x y z π₁

/-- `mulAssoc_sign_derivesEach` with the generator named. -/
@[blueprint "uni:mulassoc-sign-realized"
  (statement := /-- The statement `mulAssoc\_sign\_derivesEach` of the library with its derivations
    named, for a set of hypotheses given by a list: the generator of this pack, a function of the
    data of the statement and not of its bounds, realizes it, relative to the generators that
    are its parameters. -/)]
theorem mulAssoc_sign_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) {hs : List (Sequent V)} [ListHyps hyps hs]
      (x y z : Interface V B) (M e D t : ℕ),
      x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e → e + 58 ≤ D →
      RealizesEach π₁ hyps D t
        (BitSeq.eqSeqs
          (magSeq
            (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))))
          (magSeq
            (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))))
          (4 * B)) →
        RealizesEach (mulAssoc_sign.gen τ κ V B hs x y z π₁) hyps D
          (c * ((B + 1) * (M + t + 1)) ^ c)
          (Formula.iffSeqs
            (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
            (mulI (x.pad (le_max_left B (2 * B)))
              ((mulI y z).pad (le_max_right B (2 * B)))).sign) :=
  (mulAssoc_sign.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulAssoc_sign_derivesEach`, from the pack: the hypotheses
that the realizers of the premise use form a list. -/
theorem mulAssoc_sign' : type_of% @TC0SubExp.ArithImpl.mulAssoc_sign_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulAssoc_sign_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y z M e D t h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨_, h8'⟩ := h8.exists_realizesEach
  obtain ⟨hs, hsub, h8''⟩ := h8'.exists_listHyps
  exact ((hc {H | H ∈ hs} x y z M e D t h1 h2 h3 h4 h5 h6 h7 h8'').derivesEach).mono_hyps hsub

/-- `mulI_assoc_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming; the hypotheses are
given by a list, as for `mulAssoc_sign.pack`. -/
def mulI_assoc.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → List (Sequent V) → Interface V B →
         Interface V B → Interface V B → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        {hs : List (Sequent V)} [ListHyps hyps hs] (x y z : Interface V B) (M e : ℕ),
        x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
          RealizesEach (ρ V B hs x y z) hyps (e + 90) (c * ((B + 1) * (M + 1)) ^ c)
            (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B)) ≐ mulI
              (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B))))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulAssoc_mag_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := mulAssoc_sign_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps {hs} _ x y z M e hx hy hz
      hxd hyd hzd => RealizesEach.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- The magnitude sequents at the horizon $4B$ (the two widths are equal to $4B$), then
      the sign sequents from them. -/
      have hmag := (h₁ hyps x y z M e hx hy hz hxd hyd hzd).mono_depth (d' := e + 90)
      have hsign := h₂ hyps x y z M e (e + 90) _ hx hy hz hxd hyd hzd (by omega) hmag
      have fin : RealizesEach _ hyps (e + 90) _
          (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B)) ≐
            mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))) :=
        RealizesEach.interface_eqSeqs hsign (hmag.eqSeqs_mono (by omega))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulI_assoc.pack`. -/
def mulI_assoc.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (hs : List (Sequent V)) (x y z : Interface V B) :
    List (Derivation V) :=
  (mulI_assoc.pack τ κ).1 V B hs x y z

/-- `mulI_assoc_derivesEach` with the generator named. -/
@[blueprint "uni:muli-assoc-realized"
  (statement := /-- The statement `mulI\_assoc\_derivesEach` of the library with its derivations
    named, for a set of hypotheses given by a list: the generator of this pack, a function of the
    data of the statement and not of its bounds, realizes it, relative to the generators that
    are its parameters. -/)]
theorem mulI_assoc_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      {hs : List (Sequent V)} [ListHyps hyps hs] (x y z : Interface V B) (M e : ℕ),
      x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
        RealizesEach (mulI_assoc.gen τ κ V B hs x y z) hyps (e + 90) (c * ((B + 1) * (M + 1)) ^ c)
          (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B)) ≐ mulI
            (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))) :=
  (mulI_assoc.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulI_assoc_derivesEach`, from the pack: over the empty list
of hypotheses, then weakened to any set. -/
theorem mulI_assoc' : type_of% @TC0SubExp.ArithImpl.mulI_assoc_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulI_assoc_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y z M e h1 h2 h3 h4 h5 h6
  exact ((hc {H | H ∈ ([] : List (Sequent V))} x y z M e h1 h2 h3 h4 h5 h6).derivesEach).mono_hyps
    fun _ hH => absurd hH List.not_mem_nil

/-- `mulAssocLaw_derivable` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulAssocLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B).Realized
            (ρ B) mulD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulI_assoc_realizesEach.{0} hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The formal inputs have size $B+1$ and depth $0$: depth $90\le d_0$. -/
      have hin₀ := depth_size_input (m := 3) (B := B) 0
      have hin₁ := depth_size_input (m := 3) (B := B) 1
      have hin₂ := depth_size_input (m := 3) (B := B) 2
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw
          B).hyps}
        (input 0) (input 1) (input 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le hin₁.1.le
        hin₂.1.le
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
        (mulAssocLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `mulAssocLaw.pack`. -/
def mulAssocLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B))) :=
  (mulAssocLaw.pack τ κ).1 B

/-- `mulAssocLaw_derivable` with the generator named. -/
@[blueprint "uni:mulassoclaw-realized"
  (statement := /-- The statement `mulAssocLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulAssocLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B).Realized
          (mulAssocLaw.gen τ κ B) mulD₀ (c * B ^ c) :=
  (mulAssocLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulAssocLaw_derivable`, from the pack. -/
theorem mulAssocLaw' : type_of% @TC0SubExp.ArithImpl.mulAssocLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := mulAssocLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `mulAdd_half_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulAdd_half.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → BitSeq V → BitSeq V → BitSeq V →
         BitSeq V → BitSeq V → ℕ → List (Derivation V) → List (Derivation V) → List (Derivation V) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ π₃ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (B : ℕ) (X L U T W Y Z : BitSeq V) (m M a D s₁ s₂ s₃ : ℕ),
        B ≤ m → a + 50 ≤ D → BitSeq.Bounded X B M a → BitSeq.Bounded W (5 * m + 2) M a →
        BitSeq.Bounded Y (5 * m + 2) M a → BitSeq.Bounded Z (5 * m + 2) M a →
        BitSeq.Bounded (uadd Y Z) (5 * m + 2) M a → BitSeq.Bounded L m M (a + 15) →
        BitSeq.Bounded U m M (a + 15) → BitSeq.Bounded T m M (a + 15) →
        RealizesEach π₁ hyps D s₁ (BitSeq.eqSeqs L (umul B X W) m) →
        RealizesEach π₂ hyps D s₂ (BitSeq.eqSeqs U (umul B X Y) m) →
        RealizesEach π₃ hyps D s₃ (BitSeq.eqSeqs T (umul B X Z) m) →
          RealizesEach (ρ V B X L U T W Y Z m π₁ π₂ π₃) hyps D
            (c * ((m + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
            (BitSeq.eqSeqs (uadd L (uadd U T)) (umul B X (uadd W (uadd Y Z))) m)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := umulAddLaw_realized hτ hκ
    obtain ⟨c₂, h₂⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ _ hyps B X L U T W Y Z m M a D
      s₁ s₂ s₃ hB hD hX hW hY hZ hYZ hL hU hT eL' eU' eT' => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $m$ and in $M_1=M+s_1+s_2+s_3$; $b=b(B)$,
      $m+2b\le5m+2$. The products are $(m,\mathrm{mulBitSize}(m,M_1),a+12)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + s₃ := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have hbl := mulPkg_sumBlock_le B
      have eL := eL'.mono_bounds le_rfl (by omega : s₁ ≤ M₁)
      have eU := eU'.mono_bounds le_rfl (by omega : s₂ ≤ M₁)
      have eT := eT'.mono_bounds le_rfl (by omega : s₃ ≤ M₁)
      have hX₁ : BitSeq.Bounded X B M₁ a := hX.mono_bdd
      have hW₁ : BitSeq.Bounded W (m + 2 * sumBlock B) M₁ a := hW.mono (by omega) (by omega) le_rfl
      have hY₁ : BitSeq.Bounded Y (m + 2 * sumBlock B) M₁ a := hY.mono (by omega) (by omega) le_rfl
      have hZ₁ : BitSeq.Bounded Z (m + 2 * sumBlock B) M₁ a := hZ.mono (by omega) (by omega) le_rfl
      have hYZ₁ : BitSeq.Bounded (uadd Y Z) (m + 2 * sumBlock B) M₁ a :=
        hYZ.mono (by omega) (by omega) le_rfl
      have pW := mulPkg_bounded_umul (k := m) hB le_rfl hX₁ (hW₁.mono (by omega) le_rfl le_rfl)
      have pY := mulPkg_bounded_umul (k := m) hB le_rfl hX₁ (hY₁.mono (by omega) le_rfl le_rfl)
      have pZ := mulPkg_bounded_umul (k := m) hB le_rfl hX₁ (hZ₁.mono (by omega) le_rfl le_rfl)
      have pYZ := mulPkg_bounded_umul (k := m) hB le_rfl hX₁ (hYZ₁.mono (by omega) le_rfl le_rfl)
      obtain ⟨K, hK⟩ : ∃ K, K = M₁ + mulPkgBitSize m M₁ := ⟨_, rfl⟩
      obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = K + 12 * (K + 1) * m ^ 2 := ⟨_, rfl⟩
      have bU : BitSeq.Bounded U m K (a + 15) := hU.mono_bdd
      have bT : BitSeq.Bounded T m K (a + 15) := hT.mono_bdd
      have bpY : BitSeq.Bounded (umul B X Y) m K (a + 15) := pY.mono_bdd
      have bpZ : BitSeq.Bounded (umul B X Z) m K (a + 15) := pZ.mono_bdd
      have bUT : BitSeq.Bounded (uadd U T) m K₂ (a + 22) := (bounded_uadd bU bT).mono_bdd
      have bPP : BitSeq.Bounded (uadd (umul B X Y) (umul B X Z)) m K₂ (a + 22) :=
        (bounded_uadd bpY bpZ).mono_bdd
      have bL : BitSeq.Bounded L m K₂ (a + 22) := hL.mono_bdd
      have bpW : BitSeq.Bounded (umul B X W) m K₂ (a + 22) := pW.mono_bdd
      have bpYZ : BitSeq.Bounded (umul B X (uadd Y Z)) m K₂ (a + 22) := pYZ.mono_bdd
      /-- $U+T\equiv_mXY+XZ$ and $L+(U+T)\equiv_mXW+(XY+XZ)$: congruence of addition. -/
      have inner := h₂ hyps U (umul B X Y) T (umul B X Z) m K (a + 15) D _ _ bU bpY bT bpZ
        (by omega) eU eT
      have outer := h₂ hyps L (umul B X W) (uadd U T) (uadd (umul B X Y) (umul B X Z)) m K₂
        (a + 22) D _ _ bL bpW bUT bPP (by omega) eL inner
      /-- $X(Y+Z)\equiv_mXY+XZ$ and $X(W+(Y+Z))\equiv_mXW+X(Y+Z)$: unsigned distributivity. -/
      have d1 : RealizesEach _ hyps D _ (BitSeq.eqSeqs (umul B X (uadd Y Z))
          (uadd (umul B X Y) (umul B X Z)) m) :=
        (((h₁ (sumBlock B) B X Y Z m M₁ a hb1 hb2 hX₁ hY₁ hZ₁).of_le le_rfl
          (polyBound_mono (n' := 4 * m + 2) (by omega) le_rfl)).apply_nil rfl).mono_depth
      have d2 : RealizesEach _ hyps D _ (BitSeq.eqSeqs (umul B X (uadd W (uadd Y Z)))
          (uadd (umul B X W) (umul B X (uadd Y Z))) m) :=
        (((h₁ (sumBlock B) B X W (uadd Y Z) m M₁ a hb1 hb2 hX₁ hW₁ hYZ₁).of_le le_rfl
          (polyBound_mono (n' := 4 * m + 2) (by omega) le_rfl)).apply_nil rfl).mono_depth
      have rW := (RealizesEach.eqSeqs_refl (hyps := hyps) bpW).mono_depth (d' := D)
      have d3 := h₂ hyps (umul B X W) (umul B X W) (umul B X (uadd Y Z))
        (uadd (umul B X Y) (umul B X Z)) m K₂ (a + 22) D _ _ bpW bpW bpYZ bPP (by omega) rW d1
      have fin : RealizesEach _ hyps D _
          (BitSeq.eqSeqs (uadd L (uadd U T)) (umul B X (uadd W (uadd Y Z))) m) :=
        outer.eqSeqs_trans (d2.eqSeqs_trans d3).eqSeqs_symm
      subst hK₂
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulAdd_half.pack`. -/
def mulAdd_half.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (X L U T W Y Z : BitSeq V) (m : ℕ) (π₁ π₂ π₃ : List (Derivation V)) :
    List (Derivation V) :=
  (mulAdd_half.pack τ κ).1 V B X L U T W Y Z m π₁ π₂ π₃

/-- `mulAdd_half_derivesEach` with the generator named. -/
@[blueprint "uni:muladd-half-realized"
  (statement := /-- The statement `mulAdd\_half\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulAdd_half_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ π₃ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (B : ℕ) (X L U T W Y Z : BitSeq V) (m M a D s₁ s₂ s₃ : ℕ),
      B ≤ m → a + 50 ≤ D → BitSeq.Bounded X B M a → BitSeq.Bounded W (5 * m + 2) M a →
      BitSeq.Bounded Y (5 * m + 2) M a → BitSeq.Bounded Z (5 * m + 2) M a →
      BitSeq.Bounded (uadd Y Z) (5 * m + 2) M a → BitSeq.Bounded L m M (a + 15) →
      BitSeq.Bounded U m M (a + 15) → BitSeq.Bounded T m M (a + 15) →
      RealizesEach π₁ hyps D s₁ (BitSeq.eqSeqs L (umul B X W) m) →
      RealizesEach π₂ hyps D s₂ (BitSeq.eqSeqs U (umul B X Y) m) →
      RealizesEach π₃ hyps D s₃ (BitSeq.eqSeqs T (umul B X Z) m) →
        RealizesEach (mulAdd_half.gen τ κ V B X L U T W Y Z m π₁ π₂ π₃) hyps D
          (c * ((m + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
          (BitSeq.eqSeqs (uadd L (uadd U T)) (umul B X (uadd W (uadd Y Z))) m) :=
  (mulAdd_half.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulAdd_half_derivesEach`, from the pack. -/
theorem mulAdd_half' : type_of% @TC0SubExp.ArithImpl.mulAdd_half_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulAdd_half_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps B X L U T W Y Z m M a D s₁ s₂ s₃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨_, h11'⟩ := h11.exists_realizesEach
  obtain ⟨_, h12'⟩ := h12.exists_realizesEach
  obtain ⟨_, h13'⟩ := h13.exists_realizesEach
  exact
    (hc hyps B X L U T W Y Z m M a D s₁ s₂ s₃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11' h12'
      h13').derivesEach

/-- `mulAdd_core_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulAdd_core.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → BitSeq V → BitSeq V →
         BitSeq V → BitSeq V → BitSeq V → BitSeq V → BitSeq V → BitSeq V → BitSeq V → BitSeq V →
         BitSeq V → ℕ → List (Derivation V) → List (Derivation V) → List (Derivation V) →
         List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ π₃ π₄ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (B : ℕ) (X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn : BitSeq V)
        (m M a D s₁ s₂ s₃ s₄ : ℕ),
        B ≤ m → a + 50 ≤ D → BitSeq.Bounded X B M a → BitSeq.Bounded Wp (5 * m + 2) M a →
        BitSeq.Bounded Wn (5 * m + 2) M a → BitSeq.Bounded Yp (5 * m + 2) M a →
        BitSeq.Bounded Yn (5 * m + 2) M a → BitSeq.Bounded Zp (5 * m + 2) M a →
        BitSeq.Bounded Zn (5 * m + 2) M a → BitSeq.Bounded (uadd Yp Zp) (5 * m + 2) M a →
        BitSeq.Bounded (uadd Yn Zn) (5 * m + 2) M a → BitSeq.Bounded Lp m M (a + 15) →
        BitSeq.Bounded Ln m M (a + 15) → BitSeq.Bounded Up m M (a + 15) →
        BitSeq.Bounded Un m M (a + 15) → BitSeq.Bounded Tp m M (a + 15) →
        BitSeq.Bounded Tn m M (a + 15) →
        RealizesEach π₁ hyps D s₁
          (BitSeq.eqSeqs Lp (umul B X Wp) m ++ BitSeq.eqSeqs Ln (umul B X Wn) m) →
        RealizesEach π₂ hyps D s₂
          (BitSeq.eqSeqs Up (umul B X Yp) m ++ BitSeq.eqSeqs Un (umul B X Yn) m) →
        RealizesEach π₃ hyps D s₃
          (BitSeq.eqSeqs Tp (umul B X Zp) m ++ BitSeq.eqSeqs Tn (umul B X Zn) m) →
        RealizesEach π₄ hyps D s₄ (BitSeq.eqSeqs (uadd Wp (uadd Yn Zn)) (uadd Wn (uadd Yp Zp)) m) →
          RealizesEach (ρ V B X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn m π₁ π₂ π₃ π₄) hyps D
            (c * ((m + 1) * (M + s₁ + s₂ + s₃ + s₄ + 1)) ^ c)
            (BitSeq.eqSeqs (uadd Lp (uadd Un Tn)) (uadd Ln (uadd Up Tp)) m)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulAdd_half_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := umulCongrLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V π₁ π₂ π₃ π₄} _ hyps B X Lp Ln Up Un
      Tp Tn Wp Wn Yp Yn Zp Zn m M a D s₁ s₂ s₃ s₄ hB hD hX hWp hWn hYp hYn hZp hZn hSp hSn hLp
      hLn hUp hUn hTp hTn eL' eU' eT' eW' => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $m$ and in $M_1=M+s_1+s_2+s_3+s_4$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + s₃ + s₄ := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have hbl := mulPkg_sumBlock_le B
      have eL := eL'.mono_bounds le_rfl (by omega : s₁ ≤ M₁)
      have eU := eU'.mono_bounds le_rfl (by omega : s₂ ≤ M₁)
      have eT := eT'.mono_bounds le_rfl (by omega : s₃ ≤ M₁)
      have eW := eW'.mono_bounds le_rfl (by omega : s₄ ≤ M₁)
      /-- The two sides: $L^++(U^-+T^-)\equiv_mX\,(W^++(Y^-+Z^-))$ and
      $L^-+(U^++T^+)\equiv_mX\,(W^-+(Y^++Z^+))$. -/
      have left := h₁ hyps B X Lp Un Tn Wp Yn Zn m M₁ a D _ _ _ hB hD hX.mono_bdd hWp.mono_bdd
        hYn.mono_bdd hZn.mono_bdd hSn.mono_bdd hLp.mono_bdd hUn.mono_bdd hTn.mono_bdd eL.left
        eU.right eT.right
      have right := h₁ hyps B X Ln Up Tp Wn Yp Zp m M₁ a D _ _ _ hB hD hX.mono_bdd hWn.mono_bdd
        hYp.mono_bdd hZp.mono_bdd hSp.mono_bdd hLn.mono_bdd hUp.mono_bdd hTp.mono_bdd eL.right
        eU.left eT.left
      /-- The middle: congruence of the product in the second argument. -/
      have bl : BitSeq.Bounded (uadd Wp (uadd Yn Zn)) (m + 2 * sumBlock B)
          (12 * (M₁ + 1) * (5 * m + 2) ^ 2) (a + 7) :=
        (bounded_uadd (hWp.mono_bdd (M' := M₁) (e' := a))
          (hSn.mono_bdd (M' := M₁) (e' := a))).mono (by omega) le_rfl le_rfl
      have br : BitSeq.Bounded (uadd Wn (uadd Yp Zp)) (m + 2 * sumBlock B)
          (12 * (M₁ + 1) * (5 * m + 2) ^ 2) (a + 7) :=
        (bounded_uadd (hWn.mono_bdd (M' := M₁) (e' := a))
          (hSp.mono_bdd (M' := M₁) (e' := a))).mono (by omega) le_rfl le_rfl
      have bX : BitSeq.Bounded X B (12 * (M₁ + 1) * (5 * m + 2) ^ 2 + M₁) (a + 7) := hX.mono_bdd
      have rX := (RealizesEach.eqSeqs_refl (hyps := hyps) bX).mono_depth (d' := D)
      have mid := ((h₂ (sumBlock B) B X X (uadd Wp (uadd Yn Zn)) (uadd Wn (uadd Yp Zp)) m
        (12 * (M₁ + 1) * (5 * m + 2) ^ 2 + M₁) (a + 7) hb1 hb2 bX bX bl.mono_bdd
        br.mono_bdd).of_le le_rfl (polyBound_mono (n' := 4 * m + 2) (by omega) le_rfl)).apply
          (D := D) (r := 4 * m) (by omega)
          ((mulAssoc_length_umulCongrLaw_hyps _ _ _ _ _ _ _).trans (by omega)) (rX.append eW)
      have fin : RealizesEach _ hyps D _
          (BitSeq.eqSeqs (uadd Lp (uadd Un Tn)) (uadd Ln (uadd Up Tp)) m) :=
        left.eqSeqs_trans (mid.eqSeqs_trans right.eqSeqs_symm)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulAdd_core.pack`. -/
def mulAdd_core.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn : BitSeq V) (m : ℕ)
    (π₁ π₂ π₃ π₄ : List (Derivation V)) :
    List (Derivation V) :=
  (mulAdd_core.pack τ κ).1 V B X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn m π₁ π₂ π₃ π₄

/-- `mulAdd_core_derivesEach` with the generator named. -/
@[blueprint "uni:muladd-core-realized"
  (statement := /-- The statement `mulAdd\_core\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulAdd_core_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ π₃ π₄ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (B : ℕ) (X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn : BitSeq V)
      (m M a D s₁ s₂ s₃ s₄ : ℕ),
      B ≤ m → a + 50 ≤ D → BitSeq.Bounded X B M a → BitSeq.Bounded Wp (5 * m + 2) M a →
      BitSeq.Bounded Wn (5 * m + 2) M a → BitSeq.Bounded Yp (5 * m + 2) M a →
      BitSeq.Bounded Yn (5 * m + 2) M a → BitSeq.Bounded Zp (5 * m + 2) M a →
      BitSeq.Bounded Zn (5 * m + 2) M a → BitSeq.Bounded (uadd Yp Zp) (5 * m + 2) M a →
      BitSeq.Bounded (uadd Yn Zn) (5 * m + 2) M a → BitSeq.Bounded Lp m M (a + 15) →
      BitSeq.Bounded Ln m M (a + 15) → BitSeq.Bounded Up m M (a + 15) →
      BitSeq.Bounded Un m M (a + 15) → BitSeq.Bounded Tp m M (a + 15) →
      BitSeq.Bounded Tn m M (a + 15) →
      RealizesEach π₁ hyps D s₁
        (BitSeq.eqSeqs Lp (umul B X Wp) m ++ BitSeq.eqSeqs Ln (umul B X Wn) m) →
      RealizesEach π₂ hyps D s₂
        (BitSeq.eqSeqs Up (umul B X Yp) m ++ BitSeq.eqSeqs Un (umul B X Yn) m) →
      RealizesEach π₃ hyps D s₃
        (BitSeq.eqSeqs Tp (umul B X Zp) m ++ BitSeq.eqSeqs Tn (umul B X Zn) m) →
      RealizesEach π₄ hyps D s₄ (BitSeq.eqSeqs (uadd Wp (uadd Yn Zn)) (uadd Wn (uadd Yp Zp)) m) →
        RealizesEach
          (mulAdd_core.gen τ κ V B X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn m π₁ π₂ π₃ π₄) hyps D
          (c * ((m + 1) * (M + s₁ + s₂ + s₃ + s₄ + 1)) ^ c)
          (BitSeq.eqSeqs (uadd Lp (uadd Un Tn)) (uadd Ln (uadd Up Tp)) m) :=
  (mulAdd_core.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulAdd_core_derivesEach`, from the pack. -/
theorem mulAdd_core' : type_of% @TC0SubExp.ArithImpl.mulAdd_core_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulAdd_core_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps B X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn m M a D s₁ s₂ s₃ s₄ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  obtain ⟨_, h18'⟩ := h18.exists_realizesEach
  obtain ⟨_, h19'⟩ := h19.exists_realizesEach
  obtain ⟨_, h20'⟩ := h20.exists_realizesEach
  obtain ⟨_, h21'⟩ := h21.exists_realizesEach
  exact
    (hc hyps B X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn m M a D s₁ s₂ s₃ s₄ h1 h2 h3 h4 h5 h6 h7 h8
      h9 h10 h11 h12 h13 h14 h15 h16 h17 h18' h19' h20' h21').derivesEach

/-- `mulAdd_rep_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulAdd_rep.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → List (Sequent V) → Interface V B →
         Interface V B → Interface V B → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        {hs : List (Sequent V)} [ListHyps hyps hs] (x y z : Interface V B) (m M e : ℕ),
        B + 1 ≤ m → x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
          RealizesEach (ρ V B hs x y z m) hyps (e + 71) (c * ((m + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs
              (uadd
                (posPart
                  (mulI (x.pad (le_max_left B (B + 1)))
                    ((addI y z).pad (le_max_right B (B + 1)))))
                (uadd (negPart (mulI x y)) (negPart (mulI x z))))
              (uadd
                (negPart
                  (mulI (x.pad (le_max_left B (B + 1)))
                    ((addI y z).pad (le_max_right B (B + 1)))))
                (uadd (posPart (mulI x y)) (posPart (mulI x z)))) m)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulPartsLaw_realized hτ hκ
    obtain ⟨c₂, h₂⟩ := mulPartsNegLaw_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := umulWidthLaw_realized hτ hκ
    obtain ⟨c₄, h₄⟩ := normRepLaw_derivable_of_le_realized hτ hκ
    obtain ⟨c₅, h₅⟩ := sumParts_high_realizesEach hτ hκ
    obtain ⟨c₆, h₆⟩ := mulAdd_core_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps {hs} _ x y z m M e hm hx
      hy hz hxd hyd hzd => RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      /-- Notation: $w=\mathsf{Add}(y,z)$, $l$ the left side, $u=\mathsf{Mul}(x,y)$,
      $v=\mathsf{Mul}(x,z)$, $X=|x|$; $b=b(B)$, $b'=b(B+1)$. -/
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have hb1' := one_le_sumBlock (B + 1)
      have hb2' := le_two_pow_sumBlock (B + 1)
      have hb3' := two_pow_sumBlock_le (B + 1)
      have hpad := mulAdd_size_depth_pad (k := m) hm hx hy hz hxd hyd hzd
      have bX := mulAdd_bounded_magSeq hx hxd m
      have bw := mulAdd_bounded_parts_addI (k := m) hm hy hz hyd hzd
      have by' := mulAdd_bounded_parts hy hyd m
      have bz := mulAdd_bounded_parts hz hzd m
      have bs := mulAdd_bounded_sumParts hy hz hyd hzd m
      have bl := mulAdd_bounded_parts_left (k := m) hm hx hy hz hxd hyd hzd m
      have bu := mulAdd_bounded_parts_mulI (k := m) (by omega) hx hy hxd hyd m
      have bv := mulAdd_bounded_parts_mulI (k := m) (by omega) hx hz hxd hzd m
      /-- The number of partial products of the left side is lowered from $B+1$ to $B$. -/
      have wd : ∀ Q : BitSeq V, (∀ n, BitSeq.Bounded Q n (mulAddSize m M) (e + 21)) →
          RealizesEach
            ((umulWidthLaw.gen τ κ V (sumBlock B) (sumBlock (B + 1)) B (B + 1) (magSeq x) Q
              m).map ((mulPkg_magSeq_high.gen V B x B (B + 1)).flatten ++ ·)) hyps (e + 71)
            (m * 2 + c₃ * ((6 * m + 2 + 1) * (mulAddSize m M + 1)) ^ c₃)
            (BitSeq.eqSeqs (umul (B + 1) (magSeq x) Q) (umul B (magSeq x) Q) m) := fun Q hQ =>
        ((h₃ (sumBlock B) (sumBlock (B + 1)) B (B + 1) (magSeq x) Q m (mulAddSize m M) (e + 21)
          hb1 hb1' (Nat.le_succ B) hb2 hb2' (bX _) (hQ _)).of_le le_rfl
            (polyBound_mono (n' := 6 * m + 2) (by omega) le_rfl)).apply
          (hyps := hyps) (D := e + 71) (r := m) (by omega)
          ((mulAssoc_length_umulWidthLaw_hyps _ _ _ _ _ _ _).trans hm)
          ((mulPkg_magSeq_high_realizesEach x le_rfl (B + 1)).mono_depth (d' := e + 71))
      have wdp := wd (posPart (addI y z)) fun n => (bw n).1
      have wdn := wd (negPart (addI y z)) fun n => (bw n).2
      /-- The sum $w$ represents the pair $(y^++z^+,y^-+z^-)$. -/
      have hzyz := (h₅ hyps y z B m M e le_rfl le_rfl hy hz hyd hzd).mono_depth (d' := e + 71)
      have repw : RealizesEach _ hyps (e + 71) _
          (BitSeq.eqSeqs (uadd (posPart (addI y z)) (uadd (negPart y) (negPart z)))
            (uadd (negPart (addI y z)) (uadd (posPart y) (posPart z))) m) :=
        (h₄ (uadd (posPart y) (posPart z)) (uadd (negPart y) (negPart z)) (B + 1) m m
          (mulAddSize m M) (e + 21) hm le_rfl (bs.1.mono (by omega) le_rfl le_rfl)
          (bs.2.mono (by omega) le_rfl le_rfl)).apply (r := 2 * m) (by omega)
          (length_normRepLaw_hyps _ _ _ _) hzyz
      /-- Case $x^\pm\Rightarrow$: the parts of the three products are the products of $X$
      with the parts of the second factors. -/
      have caseP : RealizesEach _ (insert ([x.sign] ⟹ []) hyps) (e + 71) _
          (BitSeq.eqSeqs
            (uadd (posPart (mulI (x.pad (le_max_left B (B + 1)))
                ((addI y z).pad (le_max_right B (B + 1)))))
              (uadd (negPart (mulI x y)) (negPart (mulI x z))))
            (uadd (negPart (mulI (x.pad (le_max_left B (B + 1)))
                ((addI y z).pad (le_max_right B (B + 1)))))
              (uadd (posPart (mulI x y)) (posPart (mulI x z)))) m) :=
        have hsg : RealizesEach _ (insert ([x.sign] ⟹ []) hyps) (e + 71) (M + 1)
            [[x.sign] ⟹ []] :=
          RealizesEach.single (realizes_zero_of_hyp (Set.mem_insert _ _)
            (bdd_mono (size_depth_sign_le hx hxd)))
        have pl := ((h₁ (x.pad (le_max_left B (B + 1)))
          ((addI y z).pad (le_max_right B (B + 1))) m (mulAddSumSize m M + M + 1) (e + 19)
          hpad.1.1 hpad.2.1 hpad.1.2 hpad.2.2).of_le le_rfl
            (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
            (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).1 hsg
        have pu := ((h₁ x y m M e hx hy hxd hyd).of_le le_rfl
            (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
            (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).1 hsg
        have pv := ((h₁ x z m M e hx hz hxd hzd).of_le le_rfl
            (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
            (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).1 hsg
        h₆ _ B (magSeq x) _ _ _ _ _ _ (posPart (addI y z)) (negPart (addI y z)) (posPart y)
          (negPart y) (posPart z) (negPart z) m (mulAddSize m M) (e + 21) (e + 71) _ _ _ _
          (by omega) (by omega) (bX _) (bw _).1 (bw _).2 (by' _).1 (by' _).2 (bz _).1 (bz _).2
          bs.1 bs.2 bl.1 bl.2 bu.1 bu.2 bv.1 bv.2
          (((pl.left.eqSeqs_congr (fun _ _ => rfl)
              (fun i _ => congrFun (mulAdd_umul_pad x (addI y z)).1 i)).eqSeqs_trans
                (wdp.mono_hyps (Set.subset_insert _ _))).append
            ((pl.right.eqSeqs_congr (fun _ _ => rfl)
              (fun i _ => congrFun (mulAdd_umul_pad x (addI y z)).2 i)).eqSeqs_trans
                (wdn.mono_hyps (Set.subset_insert _ _))))
          pu pv (repw.mono_hyps (Set.subset_insert _ _))
      /-- Case $\Rightarrow x^\pm$: the two parts are exchanged in each of the three products,
      and the identity of $w$ is read from right to left. -/
      have caseN : RealizesEach _ (insert ([] ⟹ [x.sign]) hyps) (e + 71) _
          (BitSeq.eqSeqs
            (uadd (posPart (mulI (x.pad (le_max_left B (B + 1)))
                ((addI y z).pad (le_max_right B (B + 1)))))
              (uadd (negPart (mulI x y)) (negPart (mulI x z))))
            (uadd (negPart (mulI (x.pad (le_max_left B (B + 1)))
                ((addI y z).pad (le_max_right B (B + 1)))))
              (uadd (posPart (mulI x y)) (posPart (mulI x z)))) m) :=
        have hsg : RealizesEach _ (insert ([] ⟹ [x.sign]) hyps) (e + 71) (M + 1)
            [[] ⟹ [x.sign]] :=
          RealizesEach.single (Realizes.hyp_le (S := [] ⟹ [x.sign]) (L := M + 1)
            (Set.mem_insert _ _)
            (by have := size_depth_sign_le hx hxd; seq_arith)
            (by have := size_depth_sign_le hx hxd; seq_arith))
        have pl := ((h₂ (x.pad (le_max_left B (B + 1)))
          ((addI y z).pad (le_max_right B (B + 1))) m (mulAddSumSize m M + M + 1) (e + 19)
          hpad.1.1 hpad.2.1 hpad.1.2 hpad.2.2).of_le le_rfl
            (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
            (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).2 hsg
        have pu := ((h₂ x y m M e hx hy hxd hyd).of_le le_rfl
            (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
            (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).2 hsg
        have pv := ((h₂ x z m M e hx hz hxd hzd).of_le le_rfl
            (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
            (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).2 hsg
        h₆ _ B (magSeq x) _ _ _ _ _ _ (negPart (addI y z)) (posPart (addI y z)) (negPart y)
          (posPart y) (negPart z) (posPart z) m (mulAddSize m M) (e + 21) (e + 71) _ _ _ _
          (by omega) (by omega) (bX _) (bw _).2 (bw _).1 (by' _).2 (by' _).1 (bz _).2 (bz _).1
          bs.2 bs.1 bl.1 bl.2 bu.1 bu.2 bv.1 bv.2
          (((pl.left.eqSeqs_congr (fun _ _ => rfl)
              (fun i _ => congrFun (mulAdd_umul_pad x (addI y z)).2 i)).eqSeqs_trans
                (wdn.mono_hyps (Set.subset_insert _ _))).append
            ((pl.right.eqSeqs_congr (fun _ _ => rfl)
              (fun i _ => congrFun (mulAdd_umul_pad x (addI y z)).1 i)).eqSeqs_trans
                (wdp.mono_hyps (Set.subset_insert _ _))))
          pu pv ((repw.mono_hyps (Set.subset_insert _ _)).eqSeqs_symm)
      /-- The case distinction on the sign bit of $x$. -/
      have fin := RealizesEach.by_cases_hyp_le (M := M) x.sign caseN caseP
        (bdd_mono (size_depth_sign_le hx hxd))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulAdd_rep.pack`. -/
def mulAdd_rep.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (hs : List (Sequent V)) (x y z : Interface V B) (m : ℕ) :
    List (Derivation V) :=
  (mulAdd_rep.pack τ κ).1 V B hs x y z m

/-- `mulAdd_rep_derivesEach` with the generator named. -/
@[blueprint "uni:muladd-rep-realized"
  (statement := /-- The statement `mulAdd\_rep\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulAdd_rep_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      {hs : List (Sequent V)} [ListHyps hyps hs] (x y z : Interface V B) (m M e : ℕ),
      B + 1 ≤ m → x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
        RealizesEach (mulAdd_rep.gen τ κ V B hs x y z m) hyps (e + 71) (c * ((m + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs
            (uadd
              (posPart
                (mulI (x.pad (le_max_left B (B + 1)))
                  ((addI y z).pad (le_max_right B (B + 1)))))
              (uadd (negPart (mulI x y)) (negPart (mulI x z))))
            (uadd
              (negPart
                (mulI (x.pad (le_max_left B (B + 1)))
                  ((addI y z).pad (le_max_right B (B + 1)))))
              (uadd (posPart (mulI x y)) (posPart (mulI x z)))) m) :=
  (mulAdd_rep.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulAdd_rep_derivesEach`, from the pack. -/
theorem mulAdd_rep' : type_of% @TC0SubExp.ArithImpl.mulAdd_rep_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulAdd_rep_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y z m M e h1 h2 h3 h4 h5 h6 h7
  exact ((hc {H | H ∈ ([] : List (Sequent V))} x y z m M e h1 h2 h3 h4 h5 h6
    h7).derivesEach).mono_hyps fun _ hH => absurd hH List.not_mem_nil

/-- `mulI_add_derivesEach` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulI_add.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → List (Sequent V) → Interface V B →
         Interface V B → Interface V B → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        {hs : List (Sequent V)} [ListHyps hyps hs] (x y z : Interface V B) (M e : ℕ),
        x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
          RealizesEach (ρ V B hs x y z) hyps (e + 78) (c * ((B + 1) * (M + 1)) ^ c)
            (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1))) ≐ addI
              (mulI x y) (mulI x z))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulAdd_rep_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := normI_eq_realizesEach hτ hκ
    obtain ⟨c₃, h₃⟩ := sumParts_high_realizesEach hτ hκ
    obtain ⟨c₄, h₄⟩ := mulI_can_realizes.{u}
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps {hs} _ x y z M e hx hy hz
      hxd hyd hzd => RealizesEach.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- Notation: $l$ the left side, $u=\mathsf{Mul}(x,y)$, $v=\mathsf{Mul}(x,z)$,
      $P=u^++v^+$, $N=u^-+v^-$; the right side is $\mathrm{norm}_{2B+1}(P,N)$; the horizon is
      $m=2B+3$. -/
      have hu := mulPkg_size_depth_mulI (k := 2 * B + 3) (by omega) hx hy hxd hyd
      have hv := mulPkg_size_depth_mulI (k := 2 * B + 3) (by omega) hx hz hxd hzd
      have hl := mulAdd_size_depth_left (k := 2 * B + 3) (by omega) hx hy hz hxd hyd hzd
      have hpad := mulAdd_size_depth_pad (k := 2 * B + 3) (by omega) hx hy hz hxd hyd hzd
      have hb := bounded_sumParts hu.1 hv.1 hu.2 hv.2 (2 * B + 3)
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (2 * mulPkgISize (2 * B + 3) M + 3) * (2 * B + 3) ^ 2 +
          mulPkgISize (2 * B + 3) (mulAddSumSize (2 * B + 3) M + M + 1) := ⟨_, rfl⟩
      have bP : BitSeq.Bounded (uadd (posPart (mulI x y)) (posPart (mulI x z))) (2 * B + 3) K
          (e + 24) := hb.1.mono_bdd
      have bN : BitSeq.Bounded (uadd (negPart (mulI x y)) (negPart (mulI x z))) (2 * B + 3) K
          (e + 24) := hb.2.mono_bdd
      /-- (a) $P$ and $N$ vanish from $2B+1$ on. -/
      have hzero := (h₃ hyps (mulI x y) (mulI x z) (2 * B) (2 * B + 3)
        (mulPkgISize (2 * B + 3) M) (e + 15) le_rfl le_rfl hu.1 hv.1 hu.2 hv.2).mono_depth
          (d' := e + 24 + 48)
      /-- (b) The left side is canonical. -/
      have hcan := (h₄ hyps (x.pad (le_max_left B (B + 1)))
        ((addI y z).pad (le_max_right B (B + 1))) (mulAddSumSize (2 * B + 3) M + M + 1) (e + 19)
        hpad.1.1 hpad.2.1 hpad.1.2 hpad.2.2).mono_bounds (by omega : e + 19 + 18 ≤ e + 24 + 48)
        (polyBound_mono (n' := 2 * B + 3) (by omega) le_rfl)
      /-- (c) The pair $(P,N)$ is equivalent to itself, and (d) the left side represents it. -/
      have hrefl := (RealizesEach.eqSeqs_refl (hyps := hyps) (bounded_uadd bP bN)).mono_depth
        (d' := e + 24 + 48)
      have hrep := (h₁ hyps x y z (2 * B + 3) M e (by omega) hx hy hz hxd hyd hzd).mono_depth
        (d' := e + 24 + 48)
      /-- The engine, then the symmetry of the equality judgement. -/
      have key := h₂ hyps _ _
        (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))) _ _
        (2 * B + 3) K (e + 24) _ _ _ _ (W := 2 * B + 1) (by omega) bP bN (hl.1.trans (by omega))
        (hl.2.trans (by omega)) bP.mono_bdd bN.mono_bdd hzero hcan hrep hrefl
      have fin : RealizesEach _ hyps (e + 78) _
          (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1))) ≐
            addI (mulI x y) (mulI x z)) :=
        (mulPkg_interface_eqSeqs_symm_realizesEach key).mono_depth
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulI_add.pack`. -/
def mulI_add.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (hs : List (Sequent V)) (x y z : Interface V B) :
    List (Derivation V) :=
  (mulI_add.pack τ κ).1 V B hs x y z

/-- `mulI_add_derivesEach` with the generator named. -/
@[blueprint "uni:muli-add-realized"
  (statement := /-- The statement `mulI\_add\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulI_add_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      {hs : List (Sequent V)} [ListHyps hyps hs] (x y z : Interface V B) (M e : ℕ),
      x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
        RealizesEach (mulI_add.gen τ κ V B hs x y z) hyps (e + 78) (c * ((B + 1) * (M + 1)) ^ c)
          (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1))) ≐ addI
            (mulI x y) (mulI x z)) :=
  (mulI_add.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulI_add_derivesEach`, from the pack. -/
theorem mulI_add' : type_of% @TC0SubExp.ArithImpl.mulI_add_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulI_add_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y z M e h1 h2 h3 h4 h5 h6
  exact ((hc {H | H ∈ ([] : List (Sequent V))} x y z M e h1 h2 h3 h4 h5 h6).derivesEach).mono_hyps
    fun _ hH => absurd hH List.not_mem_nil

/-- `mulAddLaw_derivable` (`ArithImpl/MulLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulAddLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B).Realized
            (ρ B) mulD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulI_add_realizesEach.{0} hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The formal inputs have size $B+1$ and depth $0$: depth $78\le d_0$. -/
      have hin₀ := depth_size_input (m := 3) (B := B) 0
      have hin₁ := depth_size_input (m := 3) (B := B) 1
      have hin₂ := depth_size_input (m := 3) (B := B) 2
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw
          B).hyps}
        (input 0) (input 1) (input 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le hin₁.1.le
        hin₂.1.le
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
        (mulAddLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `mulAddLaw.pack`. -/
def mulAddLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B))) :=
  (mulAddLaw.pack τ κ).1 B

/-- `mulAddLaw_derivable` with the generator named. -/
@[blueprint "uni:muladdlaw-realized"
  (statement := /-- The statement `mulAddLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem mulAddLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B).Realized
          (mulAddLaw.gen τ κ B) mulD₀ (c * B ^ c) :=
  (mulAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulAddLaw_derivable`, from the pack. -/
theorem mulAddLaw' : type_of% @TC0SubExp.ArithImpl.mulAddLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := mulAddLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `mulLaws_derivable` (`ArithImpl/MulLaws.lean`) with the derivations named: one constant for
the eight laws of the multiplication template, each realized by its own generator (the
generators of the packs of this file and of `Arith/MulLawsSigned.lean`). The proof is the proof of
the library after renaming. -/
@[blueprint "uni:mullaws-realized"
  (statement := /-- The statement `mulLaws\_derivable` of the library with its derivations named:
    one constant $c$, at least $836992$ and at least the size constant of the iterated-addition
    package, such that the generator of each of the eight laws of the multiplication template
    realizes it with depth $d_0$ and size $c\,B^c$ ($c\,B'^c$ for the padding law), relative to
    the generators that are its parameters. -/)]
theorem mulLaws_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, 836992 ≤ c ∧ sumPackage.c₀ ≤ c ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B).Realized
        (mulCanLaw.gen B) mulD₀ (c * B ^ c)) ∧
    (∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw B B'
        h).Realized (mulPaddingLaw.gen τ κ B B' h) mulD₀ (c * B' ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B).Realized
        (mulCommLaw.gen τ κ B) mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B).Realized
        (mulAssocLaw.gen τ κ B) mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B).Realized
        (mulOneLaw.gen τ κ B) mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B).Realized
        (mulAddLaw.gen τ κ B) mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B).Realized
        (sqNonnegLaw.gen τ B) mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw
        B).Realized (mulEqZeroLaw.gen τ κ B) mulD₀ (c * B ^ c)) := by
  obtain ⟨c₁, h₁⟩ := mulCanLaw_realized
  obtain ⟨c₂, h₂⟩ := mulPaddingLaw_realized hτ hκ
  obtain ⟨c₃, h₃⟩ := mulCommLaw_realized hτ hκ
  obtain ⟨c₄, h₄⟩ := mulAssocLaw_realized hτ hκ
  obtain ⟨c₅, h₅⟩ := mulOneLaw_realized hτ hκ
  obtain ⟨c₆, h₆⟩ := mulAddLaw_realized hτ hκ
  obtain ⟨c₇, h₇⟩ := sqNonnegLaw_realized hτ
  obtain ⟨c₈, h₈⟩ := mulEqZeroLaw_realized hτ hκ
  refine ⟨836992 + sumPackage.c₀ + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun B hB => (h₁ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B B' h hB => (h₂ B B' h hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans h))
  · exact fun B hB => (h₃ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₄ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₅ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₆ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₇ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₈ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)

/-- The statement of the library, `mulLaws_derivable`, from the realized bundle. -/
theorem mulLaws' : type_of% @TC0SubExp.ArithImpl.mulLaws_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := mulLaws_realized hτ hκ
  exact ⟨c, h0, h1, fun B hB => (h2 B hB).derivable, fun B B' h hB => (h3 B B' h hB).derivable,
    fun B hB => (h4 B hB).derivable, fun B hB => (h5 B hB).derivable,
    fun B hB => (h6 B hB).derivable, fun B hB => (h7 B hB).derivable,
    fun B hB => (h8 B hB).derivable, fun B hB => (h9 B hB).derivable⟩

end ArithImpl

end TC0SubExp
