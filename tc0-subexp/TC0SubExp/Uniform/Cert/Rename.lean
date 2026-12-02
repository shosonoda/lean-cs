import TC0SubExp.Uniform.Cert.Realizes
import TC0SubExp.Uniform.Cert.View

/-!
# Renaming of variables with the list named (stage U5, part M)

The four producing statements of `Cert/Rename.lean` with their lists named. The library proves
`Derives.rename` by an induction on the derivation; a list of flat steps is not a derivation, so
the generator of the renaming is the renaming of the list itself, step by step:
`L.rename.gen θ π = π.map (FStep.map θ)`. The realized statement
(`LRealizes.rename`) needs the invariance of the flat checker under renaming, proved here on
first-order data (`FStep.okS_map`, `LValid.map`): the translations commute with renaming
(`FExpr.toExpr_map`, `FAtom.toAtom_map`, `FJudgement.toJ_map`), so sizes, depths and truth
values are those of the library (`Expr.size_rename`, `Judgement.holds_rename`); a truth-table
axiom stays admissible because its judgement is valid (`ttOK_valid`) and validity is preserved
by renaming (`Judgement.Valid.rename`), for every map of variables, injective or not.

The three corollaries (`rename_of_hyps`, `rename_closed`, `rename_clauses`) have the same
generator.
-/

namespace TC0SubExp

namespace CertFO

open Cert

universe u v

/-! ### Renaming commutes with the translations -/

section Map

variable {V : Type u} {W : Type v} (θ : V → W)

/-- The translation of a renamed first-order expression is the renamed translation. -/
@[blueprint "uni:rename-toexpr-map"
  (statement := /-- The translation of the renaming $e^\theta$ of a first-order expression is
    the renaming of its translation. -/)]
theorem FExpr.toExpr_map (e : FExpr V) : (e.map θ).toExpr = e.toExpr.rename θ := by
  induction e with
  | const c => rfl
  | tab xs vals => simp [FExpr.map, FExpr.toExpr, Expr.rename]
  | neg a ih => simp only [FExpr.map, FExpr.toExpr, Expr.rename, ih]
  | add a b iha ihb => simp only [FExpr.map, FExpr.toExpr, Expr.rename, iha, ihb]
  | mul a b iha ihb => simp only [FExpr.map, FExpr.toExpr, Expr.rename, iha, ihb]
  | sum es ih =>
    simp only [FExpr.map, FExpr.toExpr, Expr.rename, FExpr.mapList_eq_map,
      FExpr.toExprList_eq_map, Expr.renameList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)
  | prod es ih =>
    simp only [FExpr.map, FExpr.toExpr, Expr.rename, FExpr.mapList_eq_map,
      FExpr.toExprList_eq_map, Expr.renameList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)

@[simp] theorem FExpr.size_map (e : FExpr V) : (e.map θ).size = e.size := by
  rw [← FExpr.size_toExpr, FExpr.toExpr_map, Expr.size_rename, FExpr.size_toExpr]

@[simp] theorem FExpr.opDepth_map (e : FExpr V) : (e.map θ).opDepth = e.opDepth := by
  rw [← FExpr.opDepth_toExpr, FExpr.toExpr_map, Expr.opDepth_rename, FExpr.opDepth_toExpr]

@[simp] theorem FExpr.vars_map (e : FExpr V) : (e.map θ).vars = e.vars.map θ := by
  rw [← FExpr.vars_toExpr, FExpr.toExpr_map, Expr.vars_rename, FExpr.vars_toExpr]

theorem FExpr.eval_map (σ : W → Bool) (e : FExpr V) :
    (e.map θ).eval σ = e.eval (σ ∘ θ) := by
  rw [← FExpr.eval_toExpr, FExpr.toExpr_map, Expr.eval_rename, FExpr.eval_toExpr]

@[simp] theorem FExpr.full_map (e : FExpr V) : (e.map θ).full = e.full := by
  induction e with
  | const c => rfl
  | tab xs vals => simp [FExpr.map, FExpr.full]
  | neg a ih => simp only [FExpr.map, FExpr.full, ih]
  | add a b iha ihb => simp only [FExpr.map, FExpr.full, iha, ihb]
  | mul a b iha ihb => simp only [FExpr.map, FExpr.full, iha, ihb]
  | sum es ih =>
    simp only [FExpr.map, FExpr.full, FExpr.mapList_eq_map, FExpr.fullList_eq_all, List.all_map]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun e he => by rw [Function.comp_apply, ih e he]
  | prod es ih =>
    simp only [FExpr.map, FExpr.full, FExpr.mapList_eq_map, FExpr.fullList_eq_all, List.all_map]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun e he => by rw [Function.comp_apply, ih e he]

theorem FAtom.toAtom_map (P : FAtom V) : (P.map θ).toAtom = P.toAtom.rename θ := by
  cases P <;> simp [FAtom.map, FAtom.toAtom, Atom.rename, FExpr.toExpr_map]

@[simp] theorem FAtom.size_map (P : FAtom V) : (P.map θ).size = P.size := by
  rw [← FAtom.size_toAtom, FAtom.toAtom_map, Atom.size_rename, FAtom.size_toAtom]

@[simp] theorem FAtom.depth_map (P : FAtom V) : (P.map θ).depth = P.depth := by
  rw [← FAtom.depth_toAtom, FAtom.toAtom_map, Atom.depth_rename, FAtom.depth_toAtom]

@[simp] theorem FAtom.vars_map (P : FAtom V) : (P.map θ).vars = P.vars.map θ := by
  rw [← FAtom.vars_toAtom, FAtom.toAtom_map, Atom.vars_rename, FAtom.vars_toAtom]

@[simp] theorem FAtom.full_map (P : FAtom V) : (P.map θ).full = P.full := by
  cases P <;> simp [FAtom.map, FAtom.full]

theorem FJudgement.toJ_map (J : FJudgement V) : (J.map θ).toJ = J.toJ.rename θ := by
  simp [FJudgement.map, FJudgement.toJ, Judgement.rename, List.map_map, Function.comp_def,
    FAtom.toAtom_map]

@[simp] theorem FJudgement.weight_map (J : FJudgement V) : (J.map θ).weight = J.weight := by
  rw [← FJudgement.weight_toJ, FJudgement.toJ_map, Judgement.weight_rename,
    FJudgement.weight_toJ]

@[simp] theorem FJudgement.depth_map (J : FJudgement V) : (J.map θ).depth = J.depth := by
  rw [← FJudgement.depth_toJ, FJudgement.toJ_map, Judgement.depth_rename, FJudgement.depth_toJ]

@[simp] theorem FJudgement.full_map (J : FJudgement V) : (J.map θ).full = J.full := by
  simp [FJudgement.map, FJudgement.full, List.all_map, Function.comp_def]

theorem FJudgement.holds_map (σ : W → Bool) (J : FJudgement V) :
    (J.map θ).holds σ = J.holds (σ ∘ θ) := by
  rw [Bool.eq_iff_iff, ← FJudgement.holds_toJ, ← FJudgement.holds_toJ, FJudgement.toJ_map,
    Judgement.holds_rename]

@[simp] theorem FAxiom.judgement_map (a : FAxiom V) :
    (a.map θ).judgement = a.judgement.map θ := by
  cases a <;> simp [FAxiom.map, FAxiom.judgement, FJudgement.map, FAtom.map, FExpr.map,
    FExpr.mapList_eq_map, List.map_zipWith, List.zipWith_map]

@[simp] theorem FAxiom.cost_map (a : FAxiom V) : (a.map θ).cost = a.cost := by
  cases a with
  | tt X Γ Δ =>
    simp only [FAxiom.map, FAxiom.cost, List.length_map]
    exact congrArg _ (FJudgement.weight_map θ ⟨Γ, Δ⟩)
  | _ =>
    exact Eq.trans (congrArg FJudgement.weight (FAxiom.judgement_map θ _))
      (FJudgement.weight_map θ _)

@[simp] theorem FAxiom.full_map (a : FAxiom V) : (a.map θ).full = a.full := by
  simp [FAxiom.full]

theorem FAxiom.ok_map [DecidableEq V] [DecidableEq W] {a : FAxiom V} (h : a.ok = true) :
    (a.map θ).ok = true := by
  cases a with
  | tt X Γ Δ =>
    obtain ⟨hΓ, hΔ, -⟩ := FAxiom.ttOK_iff.1 h
    have hv := FAxiom.ttOK_valid h
    refine FAxiom.ttOK_iff.2 ⟨?_, ?_, fun b _ => ?_⟩
    · intro P hP v hv
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
      rw [FAtom.vars_map] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact List.mem_map_of_mem (hΓ Q hQ u hu)
    · intro P hP v hv
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
      rw [FAtom.vars_map] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact List.mem_map_of_mem (hΔ Q hQ u hu)
    · change (FJudgement.map θ ⟨Γ, Δ⟩).holds _ = true
      rw [FJudgement.holds_map]
      exact (FJudgement.holds_toJ _ ⟨Γ, Δ⟩).1 (hv _)
  | congrSum es es' => simpa [FAxiom.map, FAxiom.ok] using h
  | congrProd es es' => simpa [FAxiom.map, FAxiom.ok] using h
  | _ => rfl

@[simp] theorem FStep.concl_map (s : FStep V) : (s.map θ).concl = s.concl.map θ := by
  cases s <;> simp [FStep.map, FStep.concl]

theorem FStep.cutLeft_map (P : FAtom V) (J : FJudgement V) :
    FStep.cutLeft (P.map θ) (J.map θ) = (FStep.cutLeft P J).map θ := rfl

theorem FStep.cutRight_map (P : FAtom V) (J : FJudgement V) :
    FStep.cutRight (P.map θ) (J.map θ) = (FStep.cutRight P J).map θ := rfl

@[simp] theorem FStep.cost_map (s : FStep V) : (s.map θ).cost = s.cost := by
  cases s <;> simp [FStep.map, FStep.cost, FStep.cutLeft_map, FStep.cutRight_map]

@[simp] theorem FStep.depth_map (s : FStep V) : (s.map θ).depth = s.depth := by
  cases s <;> simp [FStep.map, FStep.depth]

@[simp] theorem FStep.full_map (s : FStep V) : (s.map θ).full = s.full := by
  cases s <;> simp [FStep.map, FStep.full]

theorem FCert.cost_map (π : List (FStep V)) :
    FCert.cost (π.map (FStep.map θ)) = FCert.cost π := by
  simp [FCert.cost, List.map_map, Function.comp_def]

theorem FCert.depth_map (π : List (FStep V)) :
    FCert.depth (π.map (FStep.map θ)) = FCert.depth π := by
  simp [FCert.depth, List.map_map, Function.comp_def]

/-- Admissibility of a step is preserved by renaming. -/
@[blueprint "uni:rename-oks-map"
  (statement := /-- If a flat step is admissible for the set $\mathcal H$ of first-order
    hypotheses after the earlier conclusions $E$, its renaming $s^\theta$ is admissible for
    $\mathcal H^\theta$ after $E^\theta$; the tables of $s^\theta$ are full iff those of $s$
    are. A truth-table axiom stays admissible for every map $\theta$ (injective or not): its
    judgement is valid, and validity is preserved by renaming. -/)]
theorem FStep.okS_map [DecidableEq V] [DecidableEq W] {H : Set (FJudgement V)}
    {E : List (FJudgement V)} {s : FStep V} (h : FStep.okS H E s) :
    FStep.okS (FJudgement.map θ '' H) (E.map (FJudgement.map θ)) (s.map θ) := by
  cases s with
  | hyp J =>
    rcases h with h | h
    · exact Or.inl (Set.mem_image_of_mem _ h)
    · exact Or.inr (List.mem_map_of_mem h)
  | ax a => exact FAxiom.ok_map θ h
  | struct J₀ J =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨List.mem_map_of_mem h1, List.map_subset _ h2, List.map_subset _ h3⟩
  | cut P J =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨FStep.cutLeft_map θ P J ▸ List.mem_map_of_mem h1,
      FStep.cutRight_map θ P J ▸ List.mem_map_of_mem h2⟩

/-- Acceptance of a list is preserved by renaming. -/
@[blueprint "uni:rename-lvalid-map"
  (statement := /-- If a flat certificate $\pi$ is accepted for $\mathcal H$ after $E$, its
    renaming $\pi^\theta$ (step by step) is accepted for $\mathcal H^\theta$ after
    $E^\theta$. -/)]
theorem LValid.map [DecidableEq V] [DecidableEq W] {H : Set (FJudgement V)} :
    ∀ {E : List (FJudgement V)} {π : List (FStep V)}, LValid H E π →
      LValid (FJudgement.map θ '' H) (E.map (FJudgement.map θ)) (π.map (FStep.map θ))
  | _, [], _ => trivial
  | E, s :: π, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨⟨FStep.okS_map θ h1, by rw [FStep.full_map]; exact h2⟩, ?_⟩
    have := LValid.map (E := s.concl :: E) h3
    rwa [List.map_cons, ← FStep.concl_map] at this

end Map

end CertFO

namespace Cert

open CertFO

universe w

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
theorem ofJ_image_rename (θ : V → W) (H : Set (Judgement V)) :
    ofJ '' (Judgement.rename θ '' H) = FJudgement.map θ '' (ofJ '' H) := by
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun J _ => ofJ_rename θ J

namespace L

/-- `Cert.Derives.rename`: the list renamed step by step (the library's induction on the
derivation is not a function of the list). -/
def rename.pack (θ : V → W) (π : List (FStep V)) :
    {ρ : List (FStep W) // ∀ {H : Set (Judgement V)} {c s : ℕ} {J : Judgement V},
      LRealizes π H c s J → LRealizes ρ (Judgement.rename θ '' H) c s (J.rename θ)} :=
  ⟨π.map (FStep.map θ), fun {H c s J} h => by
    obtain ⟨hd, hv, hcl, hdep, hcost⟩ := h
    refine ⟨hd.rename θ, ?_, ?_, ?_, ?_⟩
    · rw [ofJ_image_rename]
      exact LValid.map θ hv
    · rw [ofJ_rename, List.map_map]
      have : (FStep.concl ∘ FStep.map θ) = FJudgement.map θ ∘ FStep.concl :=
        funext fun s => FStep.concl_map θ s
      rw [this, ← List.map_map]
      exact List.mem_map_of_mem hcl
    · rwa [FCert.depth_map]
    · rwa [FCert.cost_map, Judgement.weight_rename]⟩

/-- The generator of `rename`: the renaming of every step. -/
def rename.gen (θ : V → W) (π : List (FStep V)) : List (FStep W) := (rename.pack θ π).1

theorem rename.gen_eq (θ : V → W) (π : List (FStep V)) :
    rename.gen θ π = π.map (FStep.map θ) := rfl

end L

/-- **Renaming of variables, with the list named.** -/
@[blueprint "uni:lrealizes-rename"
  (statement := /-- \emph{Renaming of variables, with the list named.} If $\pi$ realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ over $V$ and $\theta\colon V\to W$ is any map,
    the renaming $\pi^\theta$ of $\pi$ step by step realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H^\theta}J^\theta$ over $W$. -/)]
theorem LRealizes.rename (θ : V → W) {H : Set (Judgement V)} {c s : ℕ} {J : Judgement V}
    {π : List (FStep V)} (h : LRealizes π H c s J) :
    LRealizes (L.rename.gen θ π) (Judgement.rename θ '' H) c s (J.rename θ) :=
  (L.rename.pack θ π).2 h

namespace L

/-- The generator of `rename_of_hyps`: the generator of `rename`. -/
def renameOfHyps.gen (θ : V → W) (π : List (FStep V)) : List (FStep W) := rename.gen θ π

/-- The generator of `rename_closed`: the generator of `rename`. -/
def renameClosed.gen (θ : V → W) (π : List (FStep V)) : List (FStep W) := rename.gen θ π

/-- The generator of `rename_clauses`: the generator of `rename`. -/
def renameClauses.gen (θ : V → W) (π : List (FStep V)) : List (FStep W) := rename.gen θ π

end L

@[blueprint "uni:lrealizes-rename-of-hyps"
  (statement := /-- If $\pi$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ over $V$,
    $\theta\colon V\to W$, and $I^\theta\in\mathcal H'$ for every $I\in\mathcal H$, then
    $\pi^\theta$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H'}J^\theta$. -/)]
theorem LRealizes.rename_of_hyps (θ : V → W) {H : Set (Judgement V)} {H' : Set (Judgement W)}
    {c s : ℕ} {J : Judgement V} {π : List (FStep V)} (h : LRealizes π H c s J)
    (hH : ∀ J' ∈ H, J'.rename θ ∈ H') :
    LRealizes (L.renameOfHyps.gen θ π) H' c s (J.rename θ) :=
  (h.rename θ).mono_hyps (Set.image_subset_iff.2 hH)

@[blueprint "uni:lrealizes-rename-closed"
  (statement := /-- If $\pi$ realizes $\mathsf{Cert}[c,s]\vdash J$ over $V$ (no hypotheses)
    and $\theta\colon V\to W$, then $\pi^\theta$ realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H'}J^\theta$ for every set $\mathcal H'$. -/)]
theorem LRealizes.rename_closed (θ : V → W) {c s : ℕ} {J : Judgement V} {π : List (FStep V)}
    (h : LRealizes π (∅ : Set (Judgement V)) c s J) (H' : Set (Judgement W)) :
    LRealizes (L.renameClosed.gen θ π) H' c s (J.rename θ) :=
  h.rename_of_hyps θ fun _ hJ => absurd hJ (Set.notMem_empty _)

@[blueprint "uni:lrealizes-rename-clauses"
  (statement := /-- If $\pi$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H_F}J$ for the
    judgements $\mathcal H_F$ of a list $F$ of clauses and $\theta\colon V\to W$, then
    $\pi^\theta$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H_{F^\theta}}J^\theta$. -/)]
theorem LRealizes.rename_clauses (θ : V → W) {F : List (List (V × Bool))} {c s : ℕ}
    {J : Judgement V} {π : List (FStep V)}
    (h : LRealizes π {J' | ∃ C ∈ F, J' = ([] ⟹ᶜ C.map fun l => Atom.lit l.1 l.2)} c s J) :
    LRealizes (L.renameClauses.gen θ π) {J' | ∃ C ∈ F.map (List.map (Prod.map θ id)),
      J' = ([] ⟹ᶜ C.map fun l => Atom.lit l.1 l.2)} c s (J.rename θ) := by
  refine h.rename_of_hyps θ ?_
  rintro J' ⟨C, hC, rfl⟩
  exact ⟨C.map (Prod.map θ id), List.mem_map_of_mem hC, Judgement.rename_lits θ [] C⟩

/-! ### The library's statements, recovered -/

example : type_of% @Derives.rename.{u, v} := fun θ => fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.rename θ h).derives

example : type_of% @Derives.rename_of_hyps.{u, v} := fun θ => fun h hH => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.rename_of_hyps θ h hH).derives

example : type_of% @Derives.rename_closed.{u, v} := fun θ => fun h H' => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.rename_closed θ h H').derives

example : type_of% @Derives.rename_clauses.{u, v} := fun θ => fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.rename_clauses θ h).derives

end Cert

end TC0SubExp
