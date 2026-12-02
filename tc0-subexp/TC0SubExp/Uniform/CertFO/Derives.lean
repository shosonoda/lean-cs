import TC0SubExp.Uniform.CertFO.Basic

/-!
# The first-order form of the certified calculus: derivations

* `FDerives.toDerives`: a derivation over the twins translates to a derivation of the
  certified calculus, from the translated hypotheses, of the translated judgement, with the
  **same** operation depth and the **same** cost.
* `FProof.sound`: a tree accepted by the checker is a derivation over the twins, of its
  computed depth and cost; `FDerives.exists_proof`: every derivation over the twins is such a
  tree. So a certificate is finite data, and "the checker accepts" is the same notion as
  `FDerives`.
* `FDerives.compile`, `FProof.compile`: the compile theorem `Cert.compile` applies unchanged:
  a first-order certificate of operation depth `c` and cost `s` gives a PTK derivation of depth
  `compileDepth A.d₀ c` and size `K * s ^ K`, with the constant `K` of the library.
* `FProof.cnf_refutation`: an accepted certificate of the empty judgement from the clauses of
  a CNF gives a certified refutation in the form used by `Certified.Main` (the hypotheses are
  literally `Certified.cnfHyps F`: clauses contain no table).
-/

namespace TC0SubExp

namespace CertFO

open Cert

universe u

variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem FJudgement.weight_mk_map (Γ Δ : List (FAtom V)) :
    (Γ.map FAtom.toAtom ⟹ᶜ Δ.map FAtom.toAtom).weight = (⟨Γ, Δ⟩ : FJudgement V).weight :=
  FJudgement.weight_toJ ⟨Γ, Δ⟩

omit [DecidableEq V] in
theorem FJudgement.depth_mk_map (Γ Δ : List (FAtom V)) :
    (Γ.map FAtom.toAtom ⟹ᶜ Δ.map FAtom.toAtom).depth = (⟨Γ, Δ⟩ : FJudgement V).depth :=
  FJudgement.depth_toJ ⟨Γ, Δ⟩

/-! ### Derivations over the twins are derivations of the calculus -/

/-- A derivation over the twins translates to a derivation of the certified calculus with the
same operation depth and the same cost. -/
@[blueprint "uni:certfo-toderives"
  (statement := /-- \textbf{Translation of derivations.} If
    $\mathsf{Cert}^{\mathrm{fo}}[c,s]\vdash_{\mathcal H}J$ for first-order judgements, then
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H^\circ}J^\circ$ for their translations, with the same
    operation depth $c$ and the same cost $s$. (Each rule is translated to the same rule; an
    admissible raw axiom to the axiom of the same kind; weights and depths are preserved by
    the translation.) -/)]
theorem FDerives.toDerives {H : Set (FJudgement V)} {c s : ℕ} {J : FJudgement V}
    (h : FDerives H c s J) : Derives (FJudgement.toJ '' H) c s J.toJ := by
  induction h with
  | @hyp H c J hJ hc =>
    have key := Derives.hyp (c := c) (Set.mem_image_of_mem FJudgement.toJ hJ)
      (by rwa [FJudgement.depth_toJ])
    rwa [FJudgement.weight_toJ] at key
  | @ax H c a ha hc =>
    have key := Derives.ax (H := FJudgement.toJ '' H) (c := c) (a.toAxiom ha)
      (by rwa [FAxiom.judgement_toAxiom, FJudgement.depth_toJ])
    rwa [FAxiom.cost_toAxiom, FAxiom.judgement_toAxiom] at key
  | @struct H c s Γ Δ Γ' Δ' h hΓ hΔ hc ih =>
    have key := Derives.struct (Γ' := Γ'.map FAtom.toAtom) (Δ' := Δ'.map FAtom.toAtom) ih
      (List.map_subset _ hΓ) (List.map_subset _ hΔ) (by rwa [FJudgement.depth_mk_map])
    rwa [FJudgement.weight_mk_map] at key
  | @cut H c s₁ s₂ Γ Δ P h₁ h₂ ih₁ ih₂ =>
    have key := Derives.cut (Γ := Γ.map FAtom.toAtom) (Δ := Δ.map FAtom.toAtom) P.toAtom ih₁ ih₂
    rwa [FJudgement.weight_mk_map] at key
  | @chain H c s₁ s₂ J₁ J₂ h₁ h₂ ih₁ ih₂ =>
    rw [Set.image_insert_eq] at ih₂
    exact Derives.chain ih₁ ih₂
  | @mono H c c' s s' J h hc hs ih => exact ih.mono hc hs

/-! ### Certificates as trees -/

namespace FProof

/-- Soundness of the checker: an accepted tree is a derivation over the twins of its
conclusion, with its computed operation depth and cost. -/
@[blueprint "uni:certfo-proof-sound"
  (statement := /-- \emph{Soundness of the checker.} If the checker accepts the first-order
    certificate $t$ for the list $\mathcal H$ of hypotheses, then
    $\mathsf{Cert}^{\mathrm{fo}}[\mathrm{od}(t),\mathrm{cost}(t)]\vdash_{\mathcal H}
    \mathrm{concl}(t)$. -/)]
theorem sound {t : FProof V} : ∀ {H : List (FJudgement V)}, t.check H = true →
    FDerives {J | J ∈ H} t.depth t.cost t.concl := by
  induction t with
  | hyp J =>
    intro H h
    exact FDerives.hyp (by simpa [check] using h) le_rfl
  | ax a =>
    intro H h
    exact FDerives.ax a (by simpa [check] using h) le_rfl
  | struct t Γ' Δ' ih =>
    intro H h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hΓ, hΔ⟩ := h
    exact FDerives.struct ((ih h0).mono (le_max_left _ _) le_rfl) hΓ hΔ (le_max_right _ _)
  | cut P t₁ t₂ ih₁ ih₂ =>
    intro H h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, hhead, hconcl⟩ := h
    have hsucc : (concl t₁).succ = P :: (concl t₁).succ.tail := by
      cases hs : (concl t₁).succ with
      | nil => simp [hs] at hhead
      | cons Q Δ =>
        rw [hs] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp [hhead]
    have d1 : FDerives {J | J ∈ H} (max t₁.depth t₂.depth) t₁.cost
        ⟨(concl t₁).ante, P :: (concl t₁).succ.tail⟩ := by
      rw [← hsucc]
      exact (ih₁ h1).mono (le_max_left _ _) le_rfl
    have d2 : FDerives {J | J ∈ H} (max t₁.depth t₂.depth) t₂.cost
        ⟨P :: (concl t₁).ante, (concl t₁).succ.tail⟩ := by
      rw [← hconcl]
      exact (ih₂ h2).mono (le_max_right _ _) le_rfl
    exact FDerives.cut P d1 d2
  | chain t₁ t₂ ih₁ ih₂ =>
    intro H h
    simp only [check, Bool.and_eq_true] at h
    have d1 := (ih₁ h.1).mono (le_max_left _ t₂.depth) le_rfl
    have d2 := (ih₂ h.2).mono (le_max_right t₁.depth _) le_rfl
    have hset : {J | J ∈ concl t₁ :: H} = insert (concl t₁) {J | J ∈ H} := by
      ext J
      simp
    rw [hset] at d2
    exact FDerives.chain d1 d2

end FProof

/-- Every derivation over the twins is a tree that the checker accepts, of at most the same
cost and operation depth. -/
@[blueprint "uni:certfo-exists-proof"
  (statement := /-- \emph{Completeness of the checker.} If
    $\mathsf{Cert}^{\mathrm{fo}}[c,s]\vdash_{\mathcal H}J$ and the list $\mathcal H'$ contains
    $\mathcal H$, there is a first-order certificate $t$ accepted for $\mathcal H'$ with
    conclusion $J$, $\mathrm{cost}(t)\le s$ and $\mathrm{od}(t)\le c$. -/)]
theorem FDerives.exists_proof {Hs : Set (FJudgement V)} {c s : ℕ} {J : FJudgement V}
    (h : FDerives Hs c s J) : ∀ H : List (FJudgement V), (∀ J' ∈ Hs, J' ∈ H) →
      ∃ t : FProof V, t.check H = true ∧ t.concl = J ∧ t.cost ≤ s ∧ t.depth ≤ c := by
  induction h with
  | @hyp Hs c J hJ hc =>
    intro H hH
    exact ⟨.hyp J, by simp [FProof.check, hH J hJ], rfl, le_rfl, hc⟩
  | @ax Hs c a ha hc =>
    intro H hH
    exact ⟨.ax a, ha, rfl, le_rfl, hc⟩
  | @struct Hs c s Γ Δ Γ' Δ' h hΓ hΔ hc ih =>
    intro H hH
    obtain ⟨t, ht, hcl, hcost, hd⟩ := ih H hH
    refine ⟨.struct t Γ' Δ', ?_, rfl, ?_, max_le hd hc⟩
    · simp [FProof.check, ht, hcl, hΓ, hΔ]
    · simp only [FProof.cost]
      omega
  | @cut Hs c s₁ s₂ Γ Δ P h₁ h₂ ih₁ ih₂ =>
    intro H hH
    obtain ⟨t₁, ht₁, hcl₁, hcost₁, hd₁⟩ := ih₁ H hH
    obtain ⟨t₂, ht₂, hcl₂, hcost₂, hd₂⟩ := ih₂ H hH
    refine ⟨.cut P t₁ t₂, ?_, ?_, ?_, max_le hd₁ hd₂⟩
    · simp [FProof.check, ht₁, ht₂, hcl₁, hcl₂]
    · simp [FProof.concl, hcl₁]
    · simp only [FProof.cost, hcl₁, List.tail_cons]
      omega
  | @chain Hs c s₁ s₂ J₁ J₂ h₁ h₂ ih₁ ih₂ =>
    intro H hH
    obtain ⟨t₁, ht₁, hcl₁, hcost₁, hd₁⟩ := ih₁ H hH
    obtain ⟨t₂, ht₂, hcl₂, hcost₂, hd₂⟩ := ih₂ (J₁ :: H) (by
      intro J' hJ'
      rcases Set.mem_insert_iff.1 hJ' with rfl | hJ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hH J' hJ'))
    refine ⟨.chain t₁ t₂, ?_, hcl₂, ?_, max_le hd₁ hd₂⟩
    · simp [FProof.check, ht₁, hcl₁, ht₂]
    · simp only [FProof.cost]
      omega
  | @mono Hs c c' s s' J h hc hs ih =>
    intro H hH
    obtain ⟨t, ht, hcl, hcost, hd⟩ := ih H hH
    exact ⟨t, ht, hcl, hcost.trans hs, hd.trans hc⟩

/-! ### The compile theorem applies unchanged -/

/-- The compile theorem for derivations over the twins: the statement of `Cert.compile`, with
the same depth, the same size bound and the same constant. -/
@[blueprint "uni:certfo-compile"
  (statement := /-- \textbf{The compile theorem for first-order certificates.} For an
    arithmetic package and $c\in\mathbb N$ let $K$ be the constant of Lemma
    \texttt{lem:arith}. Then for all first-order judgements:
    \[ \mathsf{Cert}^{\mathrm{fo}}[c,s]\vdash_{\mathcal H}J\quad\Longrightarrow\quad
       \mathsf{PTK}\bigl[(c+2)(d_0+2)+8,\ K\,s^K\bigr]\vdash_{[\![\mathcal H^\circ]\!]}
       [\![J^\circ]\!]. \]
    (Translation of derivations, then Lemma \texttt{lem:arith} unchanged.) -/)]
theorem FDerives.compile (A : ArithPackage) (c : ℕ) :
    ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (H : Set (FJudgement V)) (s : ℕ)
      (J : FJudgement V), FDerives H c s J →
        PTK.Derives (encJ A.toArithTemplates '' (FJudgement.toJ '' H)) (compileDepth A.d₀ c)
          (K * s ^ K) (encJ A.toArithTemplates J.toJ) := by
  obtain ⟨K, hK⟩ := Cert.compile A c
  exact ⟨K, fun V _ H s J h => hK V _ s _ h.toDerives⟩

/-- The compile theorem for accepted certificates: the conclusion of the tree has a PTK
derivation whose depth and size are bounded by the computed depth and cost of the tree. -/
@[blueprint "uni:certfo-proof-compile"
  (statement := /-- \textbf{From a checked certificate to a threshold proof.} For an
    arithmetic package and $c\in\mathbb N$, with the constant $K$ of Lemma
    \texttt{lem:arith}: if the checker accepts the first-order certificate $t$ for the list
    $\mathcal H$ and $\mathrm{od}(t)\le c$, then the sequent of the conclusion of $t$ has a
    PTK derivation from the sequents of $\mathcal H$ of depth $(c+2)(d_0+2)+8$ and size
    $K\,\mathrm{cost}(t)^K$. Conclusion, cost and depth are computed from the tree. -/)]
theorem FProof.compile (A : ArithPackage) (c : ℕ) :
    ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (H : List (FJudgement V)) (t : FProof V),
      t.check H = true → t.depth ≤ c →
        PTK.Derives (encJ A.toArithTemplates '' (FJudgement.toJ '' {J | J ∈ H}))
          (compileDepth A.d₀ c) (K * t.cost ^ K) (encJ A.toArithTemplates t.concl.toJ) := by
  obtain ⟨K, hK⟩ := FDerives.compile A c
  exact ⟨K, fun V _ H t ht hc => hK V _ _ _ ((FProof.sound ht).mono hc le_rfl)⟩

/-! ### Refutations of a CNF -/

/-- The first-order judgement `⟹ ℓ₁, …, ℓ_k` of a clause. -/
@[blueprint "uni:certfo-clause"
  (statement := /-- The first-order judgement of a clause $(\ell_1,\dots,\ell_k)$:
    $\Rightarrow\ell_1,\dots,\ell_k$ with literal atoms. Its translation is the judgement of
    the clause of the certified layer. -/)]
def clauseFJ {n : ℕ} (C : Clause n) : FJudgement (Fin n) :=
  ⟨[], C.map fun l => FAtom.lit l.1 l.2⟩

theorem toJ_clauseFJ {n : ℕ} (C : Clause n) : (clauseFJ C).toJ = Certified.clauseJ C := by
  simp [clauseFJ, FJudgement.toJ, Certified.clauseJ, FAtom.toAtom]

/-- An accepted certificate of the empty judgement from the clauses of a CNF is a certified
refutation of the CNF in the sense of the certified layer, of its computed depth and cost. -/
@[blueprint "uni:certfo-cnf-refutation"
  (statement := /-- \emph{Refutations.} If the checker accepts the first-order certificate
    $t$ for the list of the judgements of the clauses of a CNF $F$, and the conclusion of $t$
    is the empty judgement, then
    $\mathsf{Cert}[\mathrm{od}(t),\mathrm{cost}(t)]\vdash_{\mathcal H_F}\ \Rightarrow$ with
    the hypotheses $\mathcal H_F$ of the certified layer: no table occurs in the hypotheses
    or in the conclusion, so nothing is lost in the translation. -/)]
theorem FProof.cnf_refutation {n : ℕ} {F : CNF n} {t : FProof (Fin n)}
    (ht : t.check (F.map clauseFJ) = true) (hcl : t.concl = ⟨[], []⟩) :
    Derives (Certified.cnfHyps F) t.depth t.cost ([] ⟹ᶜ []) := by
  have h := (FProof.sound ht).toDerives
  have hH : FJudgement.toJ '' {J | J ∈ F.map clauseFJ} = Certified.cnfHyps F := by
    ext J
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, Certified.cnfHyps]
    constructor
    · rintro ⟨J', ⟨C, hC, rfl⟩, rfl⟩
      exact ⟨C, hC, toJ_clauseFJ C⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨clauseFJ C, ⟨C, hC, rfl⟩, toJ_clauseFJ C⟩
  rw [hH, hcl] at h
  exact h

end CertFO

end TC0SubExp
