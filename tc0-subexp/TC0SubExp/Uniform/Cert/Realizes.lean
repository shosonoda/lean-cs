import TC0SubExp.Uniform.CertFO.Flat
import TC0SubExp.Cert.Derived

/-!
# The list-valued realizer of the certified calculus (stage U5, pilot P1)

`LRealizes π H c s J`: the judgement `J` is derivable in the certified calculus
(`Cert.Derives H c s J`), and the flat first-order certificate `π : List (FStep V)` is accepted
relative to the first-order forms of the hypotheses, has `ofJ J` among its conclusions,
operation depth `≤ c`, and **`cost π + wt J ≤ 2 s`**.

* **The cost clause.** A flat step charges the premises that it uses (`FStep.cost`), so the
  list of a cut costs more than the library's `s₁ + s₂ + wt J`. The invariant
  `cost π + wt J ≤ 2 s` (the one of `FCert.ofProof_aux`) is preserved by all six rules of
  `Cert.Derives`; it gives `cost π ≤ 2 s` (`LRealizes.cost_le`).
* **The acceptance clause.** A list is checked relative to a list of hypotheses, while the
  judgement of the library has a set. `LValid H E π` is the `Prop` form of `FCert.checkFrom`
  for a *set* `H` of first-order hypotheses and the list `E` of earlier conclusions; it is
  monotone in `H` and in `E` (`LValid.mono`), so the rule `chain` (the second list uses the
  conclusion of the first as a hypothesis) is the concatenation of the lists. For a set given
  by a list (`∀ J, J ∈ H ↔ J ∈ Hs`) it is the Boolean checker (`LRealizes.check`).
* The six rules are theorems with explicit generators: `[hyp]`, `[ax]`,
  `π ++ [struct J₀ J']`, `π₁ ++ π₂ ++ [cut P J]`, `π₁ ++ π₂`, `π`; every derivation of the
  library is realized by a list (`Cert.Derives.exists_lrealizes`).
-/

namespace TC0SubExp

namespace Cert

open CertFO

universe u

/-! ### Fullness of the first-order forms -/

section Full

variable {V : Type u}

theorem full_ofAtom (P : Atom V) : (ofAtom P).full = true := by
  cases P <;> simp [ofAtom, FAtom.full, FExpr.full_ofExpr]

theorem full_ofAtoms (Ps : List (Atom V)) : (Ps.map ofAtom).all FAtom.full = true := by
  simp [List.all_eq_true, full_ofAtom]

theorem full_ofJ (J : Judgement V) : (ofJ J).full = true := by
  simp [ofJ, FJudgement.full, full_ofAtom]

theorem full_ofAxiom (a : Axiom V) : (ofAxiom a).full = true := by
  simp only [FAxiom.full, judgement_ofAxiom, full_ofJ]

end Full

/-! ### Acceptance relative to a set of hypotheses -/

section Valid

variable {V : Type u} [DecidableEq V]

/-- Admissibility of one step for a set `H` of hypotheses and the list `E` of the earlier
conclusions (the `Prop` form of `FStep.ok`). -/
def FStep.okS (H : Set (FJudgement V)) (E : List (FJudgement V)) : FStep V → Prop
  | .hyp J => J ∈ H ∨ J ∈ E
  | .ax a => a.ok = true
  | .struct J₀ J => J₀ ∈ E ∧ J₀.ante ⊆ J.ante ∧ J₀.succ ⊆ J.succ
  | .cut P J => FStep.cutLeft P J ∈ E ∧ FStep.cutRight P J ∈ E

/-- Acceptance of a flat certificate for a set of hypotheses, after the earlier conclusions
`E` (the `Prop` form of `FCert.checkFrom`). -/
@[blueprint "uni:lvalid"
  (statement := /-- A flat first-order certificate is \emph{accepted} for a set
    $\mathcal H$ of first-order judgements after the list $E$ of earlier conclusions if its
    first step is admissible for $\mathcal H$ and $E$ (a hypothesis lies in $\mathcal H$ or
    in $E$; the premises of a structural step or of a cut lie in $E$) with full tables, and
    the rest is accepted after $E$ extended by the conclusion of the first step. For a set
    given by a list this is the Boolean checker \texttt{FCert.checkFrom}. -/)]
def LValid (H : Set (FJudgement V)) : List (FJudgement V) → List (FStep V) → Prop
  | _, [] => True
  | E, s :: t => (FStep.okS H E s ∧ s.full = true) ∧ LValid H (s.concl :: E) t

theorem FStep.okS_iff {Hs E : List (FJudgement V)} {s : FStep V} :
    s.ok Hs E = true ↔ FStep.okS {J | J ∈ Hs} E s := by
  cases s <;> simp [FStep.ok, FStep.okS]

@[blueprint "uni:lvalid-iff"
  (statement := /-- For a set of hypotheses given by a list, acceptance is the Boolean
    checker of flat certificates. -/)]
theorem checkFrom_iff_lvalid {Hs : List (FJudgement V)} :
    ∀ {E : List (FJudgement V)} {t : List (FStep V)},
      FCert.checkFrom Hs E t = true ↔ LValid {J | J ∈ Hs} E t
  | _, [] => by simp [FCert.checkFrom, LValid]
  | E, s :: t => by
    simp only [FCert.checkFrom, Bool.and_eq_true, LValid, FStep.okS_iff,
      checkFrom_iff_lvalid (E := s.concl :: E) (t := t)]

theorem FStep.okS_mono {H H' : Set (FJudgement V)} {E E' : List (FJudgement V)}
    {s : FStep V} (h : FStep.okS H E s) (hH : ∀ J, J ∈ H ∨ J ∈ E → J ∈ H' ∨ J ∈ E')
    (hE : E ⊆ E') : FStep.okS H' E' s := by
  cases s with
  | hyp J => exact hH J h
  | ax a => exact h
  | struct J₀ J => exact ⟨hE h.1, h.2⟩
  | cut P J => exact ⟨hE h.1, hE h.2⟩

/-- Acceptance is monotone in the hypotheses and in the earlier conclusions. -/
@[blueprint "uni:lvalid-mono"
  (statement := /-- If a flat certificate is accepted for $\mathcal H$ after $E$, every member
    of $\mathcal H\cup E$ lies in $\mathcal H'\cup E'$ and $E\subseteq E'$, then it is accepted
    for $\mathcal H'$ after $E'$. -/)]
theorem LValid.mono {H H' : Set (FJudgement V)} :
    ∀ {E E' : List (FJudgement V)} {t : List (FStep V)}, LValid H E t →
      (∀ J, J ∈ H ∨ J ∈ E → J ∈ H' ∨ J ∈ E') → E ⊆ E' → LValid H' E' t
  | _, _, [], _, _, _ => trivial
  | E, E', s :: t, h, hH, hE => by
    refine ⟨⟨FStep.okS_mono h.1.1 hH hE, h.1.2⟩, LValid.mono h.2 ?_ (List.cons_subset_cons _ hE)⟩
    intro J hJ
    rcases hJ with hJ | hJ
    · exact (hH J (Or.inl hJ)).imp id (List.mem_cons_of_mem _)
    · rcases List.mem_cons.1 hJ with rfl | hJ
      · exact Or.inr List.mem_cons_self
      · exact (hH J (Or.inr hJ)).imp id (List.mem_cons_of_mem _)

theorem LValid.append_iff {H : Set (FJudgement V)} :
    ∀ {E : List (FJudgement V)} {t t' : List (FStep V)},
      LValid H E (t ++ t') ↔ LValid H E t ∧ LValid H ((t.map FStep.concl).reverse ++ E) t'
  | E, [], t' => by simp [LValid]
  | E, s :: t, t' => by
    simp only [List.cons_append, LValid, LValid.append_iff (E := s.concl :: E) (t := t),
      List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      and_assoc]

theorem LValid.singleton {H : Set (FJudgement V)} {E : List (FJudgement V)} {s : FStep V} :
    LValid H E [s] ↔ FStep.okS H E s ∧ s.full = true := by
  simp [LValid]

end Valid

/-! ### The realizer -/

section Realizer

variable {V : Type u} [DecidableEq V]

/-- `LRealizes π H c s J`: `Cert[c,s] ⊢_H J`, and the flat first-order certificate `π` is a
certificate of it. -/
@[blueprint "uni:lrealizes"
  (statement := /-- A list $\pi$ of flat first-order steps \emph{realizes}
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ if this judgement holds, $\pi$ is accepted for the
    first-order forms of $\mathcal H$, the first-order form of $J$ is the conclusion of a step
    of $\pi$, $\mathrm{od}(\pi)\le c$, and $\mathrm{cost}(\pi)+\mathrm{wt}(J)\le2s$. (A flat step
    charges the premises it uses, so the cost of a list exceeds the bound $s$ of the calculus;
    the invariant $\mathrm{cost}+\mathrm{wt}\le2s$ is the one that the six rules preserve.) -/)]
def LRealizes (π : List (FStep V)) (H : Set (Judgement V)) (c s : ℕ) (J : Judgement V) :
    Prop :=
  Derives H c s J ∧ LValid (ofJ '' H) [] π ∧ ofJ J ∈ π.map FStep.concl ∧
    FCert.depth π ≤ c ∧ FCert.cost π + J.weight ≤ 2 * s

variable {H : Set (Judgement V)} {c c' s s' s₁ s₂ : ℕ} {J J₁ J₂ : Judgement V}
  {Γ Δ Γ' Δ' : List (Atom V)} {π π₁ π₂ : List (FStep V)}

theorem LRealizes.derives (h : LRealizes π H c s J) : Derives H c s J := h.1

theorem LRealizes.depth_le (h : LRealizes π H c s J) : J.depth ≤ c := h.1.depth_le

/-- The cost of the list is at most twice the cost bound of the calculus. -/
@[blueprint "uni:lrealizes-cost-le"
  (statement := /-- If $\pi$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ then
    $\mathrm{cost}(\pi)\le2s$. -/)]
theorem LRealizes.cost_le (h : LRealizes π H c s J) : FCert.cost π ≤ 2 * s := by
  have := h.2.2.2.2
  omega

/-- What the end statement uses: for a set of hypotheses given by a list, the Boolean checker
accepts the list. -/
@[blueprint "uni:lrealizes-check"
  (statement := /-- If $\pi$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ and the members
    of $\mathcal H$ are those of the list $h$, then the checker of flat certificates accepts
    $\pi$ for the first-order forms of $h$; $\pi$ has the first-order form of $J$ among its
    conclusions, depth $\le c$ and cost $\le 2s$. -/)]
theorem LRealizes.check {Hs : List (Judgement V)} (h : LRealizes π H c s J)
    (hH : ∀ J, J ∈ H ↔ J ∈ Hs) :
    FCert.check (Hs.map ofJ) π = true ∧ ofJ J ∈ π.map FStep.concl ∧ FCert.depth π ≤ c ∧
      FCert.cost π ≤ 2 * s := by
  refine ⟨?_, h.2.2.1, h.2.2.2.1, h.cost_le⟩
  have e : ofJ '' H = {J | J ∈ Hs.map ofJ} := by
    ext J
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, hH]
  rw [FCert.check, checkFrom_iff_lvalid, ← e]
  exact h.2.1

/-! ### The six rules (explicit generators) -/

@[blueprint "uni:lrealizes-hyp"
  (statement := /-- \emph{Hypothesis.} If $J\in\mathcal H$ and $\mathrm{od}(J)\le c$, the
    one-step list (hypothesis $J$) realizes $\mathsf{Cert}[c,\mathrm{wt}(J)]\vdash_{\mathcal H}
    J$. -/)]
theorem LRealizes.hyp (hJ : J ∈ H) (hc : J.depth ≤ c) :
    LRealizes [.hyp (ofJ J)] H c J.weight J := by
  refine ⟨Derives.hyp hJ hc, ?_, by simp [FStep.concl], ?_, ?_⟩
  · exact LValid.singleton.2 ⟨Or.inl (Set.mem_image_of_mem _ hJ), full_ofJ J⟩
  · rw [FCert.depth_singleton]; simpa [FStep.depth, depth_ofJ] using hc
  · rw [FCert.cost_singleton]; simp [FStep.cost, weight_ofJ]; omega

@[blueprint "uni:lrealizes-ax"
  (statement := /-- \emph{Axiom.} The one-step list (the raw form of the axiom $a$) realizes
    $\mathsf{Cert}[c,\mathrm{cost}(a)]\vdash_{\mathcal H}J_a$ if $\mathrm{od}(J_a)\le c$. -/)]
theorem LRealizes.ax (a : Axiom V) (hc : a.judgement.depth ≤ c) :
    LRealizes [.ax (ofAxiom a)] H c a.cost a.judgement := by
  refine ⟨Derives.ax a hc, ?_, by simp [FStep.concl, judgement_ofAxiom], ?_, ?_⟩
  · exact LValid.singleton.2 ⟨ok_ofAxiom a, full_ofAxiom a⟩
  · rw [FCert.depth_singleton]; simpa [FStep.depth, judgement_ofAxiom, depth_ofJ] using hc
  · rw [FCert.cost_singleton]
    have h1 := FAxiom.weight_le_cost (ofAxiom a)
    rw [judgement_ofAxiom, weight_ofJ, cost_ofAxiom] at h1
    simp only [FStep.cost, cost_ofAxiom]
    omega

/-- A truth-table axiom: the one-step list of its raw form, which does not contain the proofs
of the axiom (so that the generator does not depend on them). -/
@[blueprint "uni:lrealizes-ax-tt"
  (statement := /-- \emph{Truth-table axiom.} The one-step list (the raw truth-table axiom on
    $X$ for $\Gamma\Rightarrow\Delta$, without its proofs) realizes the axiom rule for the
    truth-table axiom. -/)]
theorem LRealizes.ax_tt (X : List V) (Γ Δ : List (Atom V)) (hΓ : ∀ P ∈ Γ, P.vars ⊆ X)
    (hΔ : ∀ P ∈ Δ, P.vars ⊆ X) (hvalid : (Γ ⟹ᶜ Δ).Valid)
    (hc : (Axiom.tt X Γ Δ hΓ hΔ hvalid).judgement.depth ≤ c) :
    LRealizes [.ax (.tt X (Γ.map ofAtom) (Δ.map ofAtom))] H c
      (Axiom.tt X Γ Δ hΓ hΔ hvalid).cost (Axiom.tt X Γ Δ hΓ hΔ hvalid).judgement :=
  LRealizes.ax (.tt X Γ Δ hΓ hΔ hvalid) hc

@[blueprint "uni:lrealizes-struct"
  (statement := /-- \emph{Structural rule.} If $\pi$ realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$, $\Gamma\subseteq\Gamma'$,
    $\Delta\subseteq\Delta'$ and $\mathrm{od}(\Gamma'\Rightarrow\Delta')\le c$, then $\pi$
    followed by the structural step from $\Gamma\Rightarrow\Delta$ to
    $\Gamma'\Rightarrow\Delta'$ realizes
    $\mathsf{Cert}[c,s+\mathrm{wt}(\Gamma'\Rightarrow\Delta')]\vdash_{\mathcal H}
    \Gamma'\Rightarrow\Delta'$. -/)]
theorem LRealizes.struct (h : LRealizes π H c s (Γ ⟹ᶜ Δ)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (hc : (Γ' ⟹ᶜ Δ').depth ≤ c) :
    LRealizes (π ++ [.struct (ofJ (Γ ⟹ᶜ Δ)) (ofJ (Γ' ⟹ᶜ Δ'))]) H c
      (s + (Γ' ⟹ᶜ Δ').weight) (Γ' ⟹ᶜ Δ') := by
  obtain ⟨hd, hv, hcl, hdep, hcost⟩ := h
  have hd0 := hd.depth_le
  refine ⟨Derives.struct hd hΓ hΔ hc, ?_, by simp [FStep.concl], ?_, ?_⟩
  · refine LValid.append_iff.2 ⟨hv, LValid.singleton.2 ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · exact List.mem_append_left _ (List.mem_reverse.2 hcl)
    · exact List.map_subset _ hΓ
    · exact List.map_subset _ hΔ
    · simp [FStep.full, full_ofJ]
  · rw [FCert.depth_append, FCert.depth_singleton]
    simp only [FStep.depth, depth_ofJ]
    omega
  · rw [FCert.cost_append, FCert.cost_singleton]
    simp only [FStep.cost, weight_ofJ]
    omega

@[blueprint "uni:lrealizes-cut"
  (statement := /-- \emph{Cut.} If $\pi_1$ realizes
    $\mathsf{Cert}[c,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow P,\Delta$ and $\pi_2$ realizes
    $\mathsf{Cert}[c,s_2]\vdash_{\mathcal H}P,\Gamma\Rightarrow\Delta$, then $\pi_1\pi_2$
    followed by the cut step on $P$ with conclusion $\Gamma\Rightarrow\Delta$ realizes
    $\mathsf{Cert}[c,s_1+s_2+\mathrm{wt}(\Gamma\Rightarrow\Delta)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. -/)]
theorem LRealizes.cut (P : Atom V) (h₁ : LRealizes π₁ H c s₁ (Γ ⟹ᶜ P :: Δ))
    (h₂ : LRealizes π₂ H c s₂ (P :: Γ ⟹ᶜ Δ)) :
    LRealizes (π₁ ++ π₂ ++ [.cut (ofAtom P) (ofJ (Γ ⟹ᶜ Δ))]) H c
      (s₁ + s₂ + (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) := by
  obtain ⟨hd₁, hv₁, hcl₁, hdep₁, hcost₁⟩ := h₁
  obtain ⟨hd₂, hv₂, hcl₂, hdep₂, hcost₂⟩ := h₂
  have hP := Judgement.depth_le_iff.1 hd₁.depth_le
  have hPd : P.depth ≤ c := hP.2 P List.mem_cons_self
  have hJd : (Γ ⟹ᶜ Δ).depth ≤ c := (Derives.cut P hd₁ hd₂).depth_le
  refine ⟨Derives.cut P hd₁ hd₂, ?_, by simp [FStep.concl], ?_, ?_⟩
  · refine LValid.append_iff.2 ⟨LValid.append_iff.2 ⟨hv₁, ?_⟩, LValid.singleton.2 ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact hv₂.mono (fun J hJ => hJ.imp id (List.mem_append_right _)) (by simp)
    · refine List.mem_append_left _ (List.mem_reverse.2 ?_)
      rw [List.map_append]
      exact List.mem_append_left _ hcl₁
    · refine List.mem_append_left _ (List.mem_reverse.2 ?_)
      rw [List.map_append]
      exact List.mem_append_right _ hcl₂
    · simp [FStep.full, full_ofJ, full_ofAtom]
  · rw [FCert.depth_append, FCert.depth_append, FCert.depth_singleton]
    simp only [FStep.depth, depth_ofJ, depth_ofAtom]
    omega
  · rw [FCert.cost_append, FCert.cost_append, FCert.cost_singleton]
    have e1 : (FStep.cutLeft (ofAtom P) (ofJ (Γ ⟹ᶜ Δ))).weight = (Γ ⟹ᶜ P :: Δ).weight :=
      weight_ofJ (Γ ⟹ᶜ P :: Δ)
    have e2 : (FStep.cutRight (ofAtom P) (ofJ (Γ ⟹ᶜ Δ))).weight = (P :: Γ ⟹ᶜ Δ).weight :=
      weight_ofJ (P :: Γ ⟹ᶜ Δ)
    simp only [FStep.cost, e1, e2, weight_ofJ]
    omega

@[blueprint "uni:lrealizes-chain"
  (statement := /-- \emph{Chain.} If $\pi_1$ realizes
    $\mathsf{Cert}[c,s_1]\vdash_{\mathcal H}J_1$ and $\pi_2$ realizes
    $\mathsf{Cert}[c,s_2]\vdash_{\mathcal H\cup\{J_1\}}J_2$, then the concatenation
    $\pi_1\pi_2$ realizes $\mathsf{Cert}[c,s_1+s_2]\vdash_{\mathcal H}J_2$. -/)]
theorem LRealizes.chain (h₁ : LRealizes π₁ H c s₁ J₁)
    (h₂ : LRealizes π₂ (insert J₁ H) c s₂ J₂) : LRealizes (π₁ ++ π₂) H c (s₁ + s₂) J₂ := by
  obtain ⟨hd₁, hv₁, hcl₁, hdep₁, hcost₁⟩ := h₁
  obtain ⟨hd₂, hv₂, hcl₂, hdep₂, hcost₂⟩ := h₂
  refine ⟨Derives.chain hd₁ hd₂, ?_, ?_, ?_, ?_⟩
  · refine LValid.append_iff.2 ⟨hv₁, hv₂.mono ?_ (by simp)⟩
    intro J hJ
    rcases hJ with hJ | hJ
    · rw [Set.image_insert_eq] at hJ
      rcases hJ with rfl | hJ
      · exact Or.inr (by simpa using hcl₁)
      · exact Or.inl hJ
    · simp at hJ
  · rw [List.map_append]; exact List.mem_append_right _ hcl₂
  · rw [FCert.depth_append]; omega
  · rw [FCert.cost_append]; omega

@[blueprint "uni:lrealizes-mono"
  (statement := /-- \emph{Monotonicity.} A list that realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ realizes $\mathsf{Cert}[c',s']\vdash_{\mathcal H}J$
    for $c\le c'$, $s\le s'$. -/)]
theorem LRealizes.mono (h : LRealizes π H c s J) (hc : c ≤ c') (hs : s ≤ s') :
    LRealizes π H c' s' J :=
  ⟨Derives.mono h.1 hc hs, h.2.1, h.2.2.1, h.2.2.2.1.trans hc, by have := h.2.2.2.2; omega⟩

theorem LRealizes.mono_cost (h : LRealizes π H c s J) (hs : s ≤ s') : LRealizes π H c s' J :=
  h.mono le_rfl hs

/-- `Cert.Derives.mono_hyps` (an induction in the library): the same list. -/
@[blueprint "uni:lrealizes-mono-hyps"
  (statement := /-- A list that realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H'}J$ for $\mathcal H\subseteq\mathcal H'$. -/)]
theorem LRealizes.mono_hyps {H' : Set (Judgement V)} (h : LRealizes π H c s J) (hH : H ⊆ H') :
    LRealizes π H' c s J :=
  ⟨h.1.mono_hyps hH, h.2.1.mono (fun _ hJ => hJ.imp (Set.image_mono hH ·) id)
    (List.Subset.refl _),
    h.2.2⟩

end Realizer

/-! ### Every derivation is realized by a list -/

/-- Every derivation of the certified calculus is realized by a list of flat steps (induction
on the derivation, by the six rules). -/
@[blueprint "uni:derives-exists-lrealizes"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$, some list of flat
    first-order steps realizes it. -/)]
theorem Derives.exists_lrealizes {V : Type u} [DecidableEq V] {H : Set (Judgement V)}
    {c s : ℕ} {J : Judgement V} (h : Derives H c s J) : ∃ π, LRealizes π H c s J := by
  induction h with
  | hyp hJ hc => exact ⟨_, LRealizes.hyp hJ hc⟩
  | ax a hc => exact ⟨_, LRealizes.ax a hc⟩
  | struct _ hΓ hΔ hc ih =>
    obtain ⟨π, hπ⟩ := ih
    exact ⟨_, LRealizes.struct hπ hΓ hΔ hc⟩
  | cut P _ _ ih₁ ih₂ =>
    obtain ⟨π₁, h₁⟩ := ih₁
    obtain ⟨π₂, h₂⟩ := ih₂
    exact ⟨_, LRealizes.cut P h₁ h₂⟩
  | chain _ _ ih₁ ih₂ =>
    obtain ⟨π₁, h₁⟩ := ih₁
    obtain ⟨π₂, h₂⟩ := ih₂
    exact ⟨_, LRealizes.chain h₁ h₂⟩
  | mono _ hc hs ih =>
    obtain ⟨π, hπ⟩ := ih
    exact ⟨_, hπ.mono hc hs⟩

end Cert

end TC0SubExp
