import TC0SubExp.Uniform.Cert.TwoLayoutRep
import TC0SubExp.Uniform.Cert.TwoLayoutLinCert
import TC0SubExp.Uniform.Cert.CommonCert
import TC0SubExp.Uniform.Cert.RepAlgebraACert
import TC0SubExp.Uniform.Cert.RestrictCert

/-!
# Certificates of the levels of the two-layout certificate (stage U5, parts M4)
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO

section Transport

variable {V W : Type} [DecidableEq V] [DecidableEq W]

@[blueprint "uni:tl-two-base-gen-transport"
  (statement := /-- Transport of the generator of the invariant of level $0$: renaming of the
    variables along an injection and reindexing of the indices along a map. -/)]
theorem Lin.L.twoBase.gen_transport {f : V → W} {β γ : Type}
    (e : γ → β) (ks : List γ) (Δ : ℤ) (g : Expr V) (Cy gy : β → Expr V)
    (πg : β → List (FStep V)) :
    (Lin.L.twoBase.gen (ks.map e) Δ g Cy gy πg).map (FStep.map f) =
      Lin.L.twoBase.gen ks Δ (g.rename f) (fun a => (Cy (e a)).rename f)
        (fun a => (gy (e a)).rename f) (fun a => (πg (e a)).map (FStep.map f)) := by
  erase_simp [Lin.L.twoBase.gen, Lin.L.twoBase.pack, lcert_unfold,
    Cert.Example.L.sumMul.gen_map, ofExpr_rename, ofAtom_rename, Expr.rename,
    Expr.renameList_eq_map]

@[blueprint "uni:tl-two-coord-step-gen-transport"
  (statement := /-- Transport of the generator of the coordinate identities: renaming of the
    variables along an injection and reindexing of the two index lists along maps. -/)]
theorem Lin.L.twoCoordStep.gen_transport {f : V → W} (hf : Function.Injective f)
    {ι α κ μ : Type} (e₁ : κ → ι) (e₂ : μ → α) (ks : List κ) (ms : List μ) (k₀ : κ) (Δ : ℤ)
    (P : ι → ι → ℤ) (M : α → ι → ℤ) (M' : ι → ℤ) (Vx Vx' T : ι → Expr V) (E : α → Expr V)
    (πA πI πT : ι → List (FStep V)) :
    (Lin.L.twoCoordStep.gen (ks.map e₁) (ms.map e₂) (e₁ k₀) Δ P M M' Vx Vx' T E πA πI
      πT).map (FStep.map f) =
      Lin.L.twoCoordStep.gen ks ms k₀ Δ (fun a b => P (e₁ a) (e₁ b))
        (fun m a => M (e₂ m) (e₁ a)) (fun a => M' (e₁ a)) (fun a => (Vx (e₁ a)).rename f)
        (fun a => (Vx' (e₁ a)).rename f) (fun a => (T (e₁ a)).rename f)
        (fun m => (E (e₂ m)).rename f) (fun a => (πA (e₁ a)).map (FStep.map f))
        (fun a => (πI (e₁ a)).map (FStep.map f)) (fun a => (πT (e₁ a)).map (FStep.map f)) := by
  erase_simp [Lin.L.twoCoordStep.gen, Lin.L.twoCoordStep.pack, lcert_unfold,
    Lin.L.sumMulSumAssoc.gen_transport hf, Lin.L.basisStepMid.gen_transport hf,
    Lin.L.basisStepRight.gen_transport, Cert.Example.L.mulSum.gen_map, ofExpr_rename,
    ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:tl-two-step-left-gen-transport"
  (statement := /-- Transport of the left half of the step. -/)]
theorem Lin.L.twoStepLeft.gen_transport {f : V → W} {α β κ μ : Type} (e₁ : κ → α) (e₂ : μ → β)
    (ks : List κ) (ms : List μ) (Δ Δ' : ℤ)
    (g : Expr V) (Cx gx : α → Expr V) (gy : β → Expr V) (E : α → β → Expr V)
    (πT : α → List (FStep V)) :
    (Lin.L.twoStepLeft.gen (ks.map e₁) (ms.map e₂) Δ Δ' g Cx gx gy E πT).map (FStep.map f) =
      Lin.L.twoStepLeft.gen ks ms Δ Δ' (g.rename f) (fun a => (Cx (e₁ a)).rename f)
        (fun a => (gx (e₁ a)).rename f) (fun b => (gy (e₂ b)).rename f)
        (fun a b => (E (e₁ a) (e₂ b)).rename f) (fun a => (πT (e₁ a)).map (FStep.map f)) := by
  erase_simp [Lin.L.twoStepLeft.gen, Lin.L.twoStepLeft.pack, lcert_unfold,
    Lin.L.mulSumAssoc.gen_transport, Cert.Example.L.mulSum.gen_map, Cert.Example.L.sumMul.gen_map,
    ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:tl-two-step-right-gen-transport"
  (statement := /-- Transport of the right half of the step. -/)]
theorem Lin.L.twoStepRight.gen_transport {f : V → W} (hf : Function.Injective f)
    {α β κ μ : Type} (e₁ : κ → α) (e₂ : μ → β) (ks : List κ) (ms : List μ) (Δ : ℤ)
    (Cx : α → Expr V) (Cy gy : β → Expr V) (E : α → β → Expr V) (πC : β → List (FStep V)) :
    (Lin.L.twoStepRight.gen (ks.map e₁) (ms.map e₂) Δ Cx Cy gy E πC).map (FStep.map f) =
      Lin.L.twoStepRight.gen ks ms Δ (fun a => (Cx (e₁ a)).rename f)
        (fun b => (Cy (e₂ b)).rename f) (fun b => (gy (e₂ b)).rename f)
        (fun a b => (E (e₁ a) (e₂ b)).rename f) (fun b => (πC (e₂ b)).map (FStep.map f)) := by
  erase_simp [Lin.L.twoStepRight.gen, Lin.L.twoStepRight.pack, lcert_unfold,
    Lin.L.sumMulSumAssoc.gen_transport hf, Lin.L.mulSumAssoc.gen_transport,
    Cert.L.sumComm.gen_map hf, Cert.Example.L.mulSum.gen_map, Cert.Example.L.sumMul.gen_map,
    ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:tl-two-step-gen-transport"
  (statement := /-- Transport of the generator of the step of the levels: renaming of the
    variables along an injection and reindexing of the two index lists along maps. -/)]
theorem Lin.L.twoStep.gen_transport {f : V → W} (hf : Function.Injective f)
    {α β κ μ : Type} (e₁ : κ → α) (e₂ : μ → β) (ks : List κ) (ms : List μ) (Δ Δ' : ℤ)
    (g : Expr V) (Cx gx : α → Expr V) (Cy gy : β → Expr V) (E : α → β → Expr V)
    (πT : α → List (FStep V)) (πC : β → List (FStep V)) :
    (Lin.L.twoStep.gen (ks.map e₁) (ms.map e₂) Δ Δ' g Cx gx Cy gy E πT πC).map
      (FStep.map f) =
      Lin.L.twoStep.gen ks ms Δ Δ' (g.rename f) (fun a => (Cx (e₁ a)).rename f)
        (fun a => (gx (e₁ a)).rename f) (fun b => (Cy (e₂ b)).rename f)
        (fun b => (gy (e₂ b)).rename f) (fun a b => (E (e₁ a) (e₂ b)).rename f)
        (fun a => (πT (e₁ a)).map (FStep.map f)) (fun b => (πC (e₂ b)).map (FStep.map f)) := by
  erase_simp [Lin.L.twoStep.gen, Lin.L.twoStep.pack, lcert_unfold,
    Lin.L.twoStepLeft.gen_transport, Lin.L.twoStepRight.gen_transport hf,
    Cert.Example.L.mulSum.gen_map, ofExpr_rename, ofAtom_rename, Expr.rename,
    Expr.renameList_eq_map]

@[blueprint "uni:tl-two-final-left-gen-transport"
  (statement := /-- Transport of the comparison at the last level, first representation. -/)]
theorem Lin.L.twoFinalLeft.gen_transport {f : V → W} (hf : Function.Injective f)
    {ι κ : Type} (e : κ → ι) (ks : List κ) (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ) (wv : ι → ℤ)
    (Vx : ι → Expr V) (πI : ι → List (FStep V)) :
    (Lin.L.twoFinalLeft.gen (ks.map e) Δ u P wv Vx πI).map (FStep.map f) =
      Lin.L.twoFinalLeft.gen ks Δ (fun a => u (e a)) (fun a b => P (e a) (e b))
        (fun a => wv (e a)) (fun a => (Vx (e a)).rename f)
        (fun a => (πI (e a)).map (FStep.map f)) := by
  erase_simp [Lin.L.twoFinalLeft.gen, Lin.L.twoFinalLeft.pack, lcert_unfold,
    CFB.lincombComp_gen_transport hf, List.map_nil, Lin.L.sumMulSumAssoc.gen_transport hf,
    Lin.L.mulSumAssoc.gen_transport,
    Cert.L.sumComm.gen_map hf, Cert.Example.L.mulSum.gen_map, Cert.Example.L.sumMul.gen_map,
    ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:tl-two-final-right-gen-transport"
  (statement := /-- Transport of the comparison at the last level, second representation. -/)]
theorem Lin.L.twoFinalRight.gen_transport {f : V → W} (hf : Function.Injective f)
    {ι β κ μ : Type} (e₁ : κ → ι) (e₂ : μ → β) (ks : List κ) (ms : List μ) (Δ : ℤ)
    (g : Expr V) (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V)
    (gy : β → Expr V) (πq : β → List (FStep V)) :
    (Lin.L.twoFinalRight.gen (ks.map e₁) (ms.map e₂) Δ g M q wv Vx gy πq).map
      (FStep.map f) =
      Lin.L.twoFinalRight.gen ks ms Δ (g.rename f) (fun b a => M (e₂ b) (e₁ a))
        (fun b => q (e₂ b)) (fun a => wv (e₁ a)) (fun a => (Vx (e₁ a)).rename f)
        (fun b => (gy (e₂ b)).rename f) (fun b => (πq (e₂ b)).map (FStep.map f)) := by
  erase_simp [Lin.L.twoFinalRight.gen, Lin.L.twoFinalRight.pack, lcert_unfold,
    CFB.lincombComp_gen_transport hf, List.map_nil, Lin.L.sumMulSumAssoc.gen_transport hf,
    Lin.L.mulSumAssoc.gen_transport,
    Cert.L.sumComm.gen_map hf, Cert.Example.L.mulSum.gen_map, Cert.Example.L.sumMul.gen_map,
    ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:tl-two-final-gen-transport"
  (statement := /-- Transport of the generator of the last level: renaming of the variables
    along an injection and reindexing of the two index lists along maps. -/)]
theorem Lin.L.twoFinal.gen_transport {f : V → W} (hf : Function.Injective f)
    {ι β κ μ : Type} (e₁ : κ → ι) (e₂ : μ → β) (ks : List κ) (ms : List μ) (Δ : ℤ)
    (g : Expr V) (u : ι → ℤ) (P : ι → ι → ℤ) (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ)
    (Vx : ι → Expr V) (gy : β → Expr V) (πq : β → List (FStep V))
    (πI : ι → List (FStep V)) :
    (Lin.L.twoFinal.gen (ks.map e₁) (ms.map e₂) Δ g u P M q wv Vx gy πq πI).map
      (FStep.map f) =
      Lin.L.twoFinal.gen ks ms Δ (g.rename f) (fun a => u (e₁ a))
        (fun a b => P (e₁ a) (e₁ b)) (fun b a => M (e₂ b) (e₁ a)) (fun b => q (e₂ b))
        (fun a => wv (e₁ a)) (fun a => (Vx (e₁ a)).rename f) (fun b => (gy (e₂ b)).rename f)
        (fun b => (πq (e₂ b)).map (FStep.map f)) (fun a => (πI (e₁ a)).map (FStep.map f)) := by
  erase_simp [Lin.L.twoFinal.gen, Lin.L.twoFinal.pack, lcert_unfold,
    Lin.L.twoFinalLeft.gen_transport hf, Lin.L.twoFinalRight.gen_transport hf,
    ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

open CFB in
@[blueprint "uni:tl-two-coord-step-pos"
  (statement := /-- The erased generator of the coordinate identities over two lists of indices,
    at the entry $l_{n_0}$, is the generator over the positions of the two lists at the position
    $n_0$, with the families read at the positions (\texttt{posF}). -/)]
theorem Lin.L.twoCoordStep_pos {f : V → W} (hf : Function.Injective f) {ι α : Type}
    (l : List ι) (l₁ : List α) {n₀ : ℕ} (hn₀ : n₀ < l.length) (Δ : ℤ) (P : ι → ι → ℤ)
    (M : α → ι → ℤ) (M' : ι → ℤ) (Vx Vx' T : ι → Expr V) (E : α → Expr V)
    (πA πI πT : ι → List (FStep V)) :
    (Lin.L.twoCoordStep.gen l l₁ l[n₀] Δ P M M' Vx Vx' T E πA πI πT).map (FStep.map f) =
      Lin.L.twoCoordStep.gen (List.range l.length) (List.range l₁.length) n₀ Δ (posF2 l P 0)
        (posF2' l₁ l M 0) (posF l M' 0) (posF l (fun i => (Vx i).rename f) (.const 0))
        (posF l (fun i => (Vx' i).rename f) (.const 0))
        (posF l (fun i => (T i).rename f) (.const 0))
        (posF l₁ (fun k => (E k).rename f) (.const 0))
        (posF l (fun i => (πA i).map (FStep.map f)) [])
        (posF l (fun i => (πI i).map (FStep.map f)) [])
        (posF l (fun i => (πT i).map (FStep.map f)) []) := by
  have h1 := Lin.L.twoCoordStep.gen_transport hf (fun k : Fin l.length => l[k])
    (fun k : Fin l₁.length => l₁[k]) (List.finRange l.length) (List.finRange l₁.length)
    ⟨n₀, hn₀⟩ Δ P M M' Vx Vx' T E πA πI πT
  rw [map_finRange_getElem_id, map_finRange_getElem_id] at h1
  have h2 := Lin.L.twoCoordStep.gen_transport (f := (id : W → W)) Function.injective_id
    Fin.val Fin.val (List.finRange l.length) (List.finRange l₁.length) ⟨n₀, hn₀⟩ Δ
    (posF2 l P 0) (posF2' l₁ l M 0) (posF l M' 0)
    (posF l (fun i => (Vx i).rename f) (.const 0))
    (posF l (fun i => (Vx' i).rename f) (.const 0))
    (posF l (fun i => (T i).rename f) (.const 0))
    (posF l₁ (fun k => (E k).rename f) (.const 0))
    (posF l (fun i => (πA i).map (FStep.map f)) [])
    (posF l (fun i => (πI i).map (FStep.map f)) [])
    (posF l (fun i => (πT i).map (FStep.map f)) [])
  simp only [map_val_finRange, fstep_map_id_fun, List.map_id_fun, id_eq, expr_rename_id,
    posF_val, posF2_val, posF2'_val] at h2
  exact h1.trans h2.symm

open CFB in
@[blueprint "uni:tl-two-base-pos"
  (statement := /-- The erased generator of the invariant of level $0$ over a list of indices is
    the generator over its positions, with the families read at the positions. -/)]
theorem Lin.L.twoBase_pos {f : V → W} {β : Type} (l : List β) (Δ : ℤ) (g : Expr V)
    (Cy gy : β → Expr V) (πg : β → List (FStep V)) :
    (Lin.L.twoBase.gen l Δ g Cy gy πg).map (FStep.map f) =
      Lin.L.twoBase.gen (List.range l.length) Δ (g.rename f)
        (posF l (fun h => (Cy h).rename f) (.const 0)) (posF l (fun h => (gy h).rename f)
          (.const 0)) (posF l (fun h => (πg h).map (FStep.map f)) []) := by
  have h1 := Lin.L.twoBase.gen_transport (f := f) (fun k : Fin l.length => l[k])
    (List.finRange l.length) Δ g Cy gy πg
  rw [map_finRange_getElem_id] at h1
  have h2 := Lin.L.twoBase.gen_transport (f := (id : W → W)) Fin.val
    (List.finRange l.length) Δ (g.rename f) (posF l (fun h => (Cy h).rename f) (.const 0))
    (posF l (fun h => (gy h).rename f) (.const 0)) (posF l (fun h => (πg h).map (FStep.map f)) [])
  simp only [map_val_finRange, fstep_map_id_fun, List.map_id_fun, id_eq, expr_rename_id,
    posF_val] at h2
  exact h1.trans h2.symm

/-! #### The case split over the assignments of a list of variables -/

@[blueprint "uni:tl-assign-of-lits-map"
  (statement := /-- The assignment of a list of values on the renamed list of variables, at a
    renamed variable, is the assignment on the list (for an injective renaming). -/)]
theorem assignOfLits_map {f : V → W} (hf : Function.Injective f) (X : List V) (bs : List Bool)
    (v : V) : Literals.assignOfLits (X.map f) bs (f v) = Literals.assignOfLits X bs v := by
  have hidx : ∀ X : List V, (X.map f).idxOf (f v) = X.idxOf v := by
    intro X
    induction X with
    | nil => rfl
    | cons w X ih =>
      by_cases hw : w = v
      · subst hw
        simp
      · have hfw : f w ≠ f v := fun e => hw (hf e)
        rw [List.map_cons, List.idxOf_cons_ne _ hfw, List.idxOf_cons_ne _ hw, ih]
  simp only [Literals.assignOfLits, hidx]

@[blueprint "uni:tl-cases-lit-map"
  (statement := /-- The generator of the case split on a bit commutes with renaming. -/)]
theorem casesLit_map (f : V → W) (Γ Δ : List (Atom V)) (v : V) (π₁ π₀ : List (FStep V)) :
    (Cert.L.casesLit.gen Γ Δ v π₁ π₀).map (FStep.map f) =
      Cert.L.casesLit.gen (Γ.map (Atom.rename f)) (Δ.map (Atom.rename f)) (f v)
        (π₁.map (FStep.map f)) (π₀.map (FStep.map f)) := by
  erase_simp [ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map, List.map_map,
    Function.comp_def]

@[blueprint "uni:tl-cases-list-sharp-genr-map"
  (statement := /-- The generator of the case split over a list of variables commutes with
    renaming. -/)]
theorem casesListSharp_genR_map (f : V → W) (Δ : List (Atom V)) :
    ∀ (r : List V) (Γ : List (Atom V)) (π : List Bool → List (FStep V)),
      (Cert.L.casesListSharp.genR Δ r Γ π).map (FStep.map f) =
        Cert.L.casesListSharp.genR (Δ.map (Atom.rename f)) (r.map f) (Γ.map (Atom.rename f))
          (fun bs => (π bs).map (FStep.map f))
  | [], _, _ => rfl
  | v :: r, Γ, π => by
    simp only [Cert.L.casesListSharp.genR, casesLit_map, List.map_cons,
      casesListSharp_genR_map f Δ r]
    rfl

@[blueprint "uni:tl-weaken-ante-map"
  (statement := /-- The generator of the weakening of the antecedent commutes with renaming. -/)]
theorem weakenAnte_map (f : V → W) (Γ Γ' Δ : List (Atom V)) (π : List (FStep V)) :
    (Cert.L.weakenAnte.gen Γ Γ' Δ π).map (FStep.map f) =
      Cert.L.weakenAnte.gen (Γ.map (Atom.rename f)) (Γ'.map (Atom.rename f))
        (Δ.map (Atom.rename f)) (π.map (FStep.map f)) := by
  erase_simp [Cert.L.weakenAnte.gen, Cert.L.weakenAnte.pack, ofExpr_rename, ofAtom_rename,
    Expr.rename, Expr.renameList_eq_map, List.map_map, Function.comp_def]

@[blueprint "uni:tl-cases-assign-map"
  (statement := /-- The generator of the case split over the assignments of a list of variables
    commutes with an injective renaming: the case of an assignment $a'$ of the renamed
    variables is the renamed case of $a'\circ f$. -/)]
theorem casesAssign_map {f : V → W} (hf : Function.Injective f) (X : List V)
    (Γ Δ : List (Atom V)) (π : (V → Bool) → List (FStep V)) (π' : (W → Bool) → List (FStep W))
    (hπ : ∀ a', (π (a' ∘ f)).map (FStep.map f) = π' a') :
    (Cert.L.casesAssign.gen X Γ Δ π).map (FStep.map f) =
      Cert.L.casesAssign.gen (X.map f) (Γ.map (Atom.rename f)) (Δ.map (Atom.rename f)) π' := by
  simp only [Cert.L.casesAssign.gen, Cert.L.casesAssignNodup.gen, Cert.L.casesListLe.gen,
    Cert.L.casesList.gen, Cert.L.casesListSharp.gen, casesListSharp_genR_map,
    ← List.dedup_map_of_injective hf, List.map_reverse]
  congr 1
  funext bs
  have ha : Literals.assignOfLits X.dedup bs =
      Literals.assignOfLits (X.map f).dedup bs ∘ f := by
    funext v
    rw [Function.comp_apply, List.dedup_map_of_injective hf, assignOfLits_map hf]
  rw [weakenAnte_map, ha, hπ]
  simp only [List.map_append, List.map_map, Function.comp_def, Atom.rename,
    List.dedup_map_of_injective hf]

@[blueprint "uni:tl-two-trans-case-gen-transport"
  (statement := /-- Transport of the generator of one case of the symbolic transition: renaming
    of the variables along an injection (the partial assignment on the source is
    $\rho'\circ f$) and reindexing of the columns along a map. -/)]
theorem Lin.L.twoTransCase.gen_transport (f : V → W) {β μ : Type} (e₂ : μ → β)
    (Λ : List (Atom V)) (Xs : List V) (ms : List μ) (Δ' : ℤ) (gk : Expr V)
    (ρ' : W → Option Bool) (gy E : β → Expr V) (e : β → ℤ) (πt : List (FStep V)) :
    (Lin.L.twoTransCase.gen Λ Xs (ms.map e₂) Δ' gk (fun v => ρ' (f v)) gy E e πt).map
      (FStep.map f) =
      Lin.L.twoTransCase.gen (Λ.map (Atom.rename f)) (Xs.map f) ms Δ' (gk.rename f) ρ'
        (fun b => (gy (e₂ b)).rename f) (fun b => (E (e₂ b)).rename f) (fun b => e (e₂ b))
        (πt.map (FStep.map f)) := by
  erase_simp [Lin.L.twoTransCase.gen, Lin.L.twoTransCase.pack, lcert_unfold,
    Cert.L.restrictEq.gen, Cert.L.restrictEqAux.gen_map, Expr.restrict_rename,
    Lists.L.weaken.gen, Lists.L.weaken.pack, ofExpr_rename, ofAtom_rename, Expr.rename,
    Expr.renameList_eq_map, List.map_map, Function.comp_def]

@[blueprint "uni:tl-two-trans-cases-gen-transport"
  (statement := /-- Transport of the generator of the symbolic transition (the case split over
    the assignments of a block): renaming of the variables along an injection and reindexing of
    the columns; the families of the cases on the target are read at $a'\circ f$. -/)]
theorem Lin.L.twoTransCases.gen_transport {f : V → W} (hf : Function.Injective f)
    {β μ : Type} (e₂ : μ → β) (Xs : List V) (ms : List μ) (Δ' : ℤ) (gk : Expr V)
    (ρ : (V → Bool) → V → Option Bool) (ρ' : (W → Bool) → W → Option Bool)
    (hρ : ∀ a' v, ρ (a' ∘ f) v = ρ' a' (f v)) (gy E : β → Expr V) (e : (V → Bool) → β → ℤ)
    (πt : (V → Bool) → List (FStep V)) :
    (Lin.L.twoTransCases.gen Xs (ms.map e₂) Δ' gk ρ gy E e πt).map (FStep.map f) =
      Lin.L.twoTransCases.gen (Xs.map f) ms Δ' (gk.rename f) ρ'
        (fun b => (gy (e₂ b)).rename f) (fun b => (E (e₂ b)).rename f)
        (fun a' b => e (a' ∘ f) (e₂ b)) (fun a' => (πt (a' ∘ f)).map (FStep.map f)) := by
  simp only [Lin.L.twoTransCases.gen, Lin.L.twoTransCases.pack]
  rw [casesAssign_map hf _ _ _ _ (fun a' => Lin.L.twoTransCase.gen
    ((Xs.map f).map fun w => Atom.lit w (a' w)) (Xs.map f) ms Δ' (gk.rename f) (ρ' a')
    (fun b => (gy (e₂ b)).rename f) (fun b => (E (e₂ b)).rename f) (fun b => e (a' ∘ f) (e₂ b))
    ((πt (a' ∘ f)).map (FStep.map f))) fun a' => by
      have e1 : ρ (a' ∘ f) = fun v => ρ' a' (f v) := funext (hρ a')
      rw [e1, Lin.L.twoTransCase.gen_transport]
      simp only [List.map_map, Function.comp_def, Atom.rename]]
  simp only [List.map_cons, List.map_nil, Atom.rename, Expr.rename, Expr.renameList_eq_map,
    List.map_map, Function.comp_def]

open CFB in
@[blueprint "uni:tl-two-trans-cases-pos"
  (statement := /-- The erased generator of the symbolic transition over a list of columns is the
    generator over the positions of the list, with the families read at the positions. -/)]
theorem Lin.L.twoTransCases_pos {f : V → W} (hf : Function.Injective f) {β : Type}
    (Xs : List V) (l : List β) (Δ' : ℤ) (gk : Expr V)
    (ρ : (V → Bool) → V → Option Bool) (ρ' : (W → Bool) → W → Option Bool)
    (hρ : ∀ a' v, ρ (a' ∘ f) v = ρ' a' (f v)) (gy E : β → Expr V) (e : (V → Bool) → β → ℤ)
    (πt : (V → Bool) → List (FStep V)) :
    (Lin.L.twoTransCases.gen Xs l Δ' gk ρ gy E e πt).map (FStep.map f) =
      Lin.L.twoTransCases.gen (Xs.map f) (List.range l.length) Δ' (gk.rename f) ρ'
        (posF l (fun b => (gy b).rename f) (.const 0))
        (posF l (fun b => (E b).rename f) (.const 0))
        (fun a' => posF l (e (a' ∘ f)) 0) (fun a' => (πt (a' ∘ f)).map (FStep.map f)) := by
  have h1 := Lin.L.twoTransCases.gen_transport hf (fun k : Fin l.length => l[k]) Xs
    (List.finRange l.length) Δ' gk ρ ρ' hρ gy E e πt
  rw [map_finRange_getElem_id] at h1
  have h2 := Lin.L.twoTransCases.gen_transport (f := (id : W → W)) Function.injective_id
    Fin.val (Xs.map f) (List.finRange l.length) Δ' (gk.rename f) ρ' ρ' (fun _ _ => rfl)
    (posF l (fun b => (gy b).rename f) (.const 0)) (posF l (fun b => (E b).rename f) (.const 0))
    (fun a' => posF l (e (a' ∘ f)) 0) (fun a' => (πt (a' ∘ f)).map (FStep.map f))
  simp only [map_val_finRange, fstep_map_id_fun, List.map_id_fun, id_eq, expr_rename_id,
    posF_val, Function.comp_id] at h2
  exact h1.trans h2.symm

end Transport

end Certified

namespace BlockProduct

open Certified Cert CertFO

/-! ### The local truth tables of the coordinate identity -/

/-- The erased list of `two_coord_tt`: one truth-table axiom on the variables of the block
`j`, from the values `tv k` of the transition tables (column `h` fixed), the views of the
bases of lengths `j`, `j + 1`, the views of the terms and the positions `hN`, `iN`. -/
@[blueprint "uni:tl-coord-tt-f"
  (statement := /-- The first-order list of \texttt{two\_coord\_tt}: one truth-table axiom on
    the variables of the block $j$ for
    $\sum_k E_{kh}\cdot\underline{(M_j)_{ki}}=\sum_{i'}(\underline{(M_{j+1})_{hi'}}\cdot
    T_{i'j})\cdot\underline{(P_j)_{i'i}}$, the tables $E_{kh}$ given by their lists of
    values. -/)]
def coordTtF (ℓ : LView) (j r : ℕ) (tv : ℕ → List ℤ) (pj pj1 : PBView) (vs : TView)
    (hN iN : ℕ) : List (FStep ℕ) :=
  [.ax (.tt (ℓ.blockVarsN j) [] [.eq
    (.sum ((List.range r).map fun k =>
      (FExpr.tab (ℓ.blockVarsN j) (tv k)).mul (.const ((pj.2.2.1.getD k []).getD iN 0))))
    (.sum (List.zipWith (fun c q => ((FExpr.const c).mul
        (.tab (ℓ.blockVarsN j) (q.1.2.getD j []))).mul (.const q.2))
      (pj1.2.2.1.getD hN []) (vs.zip (pj.2.2.2.map fun r => r.getD iN 0))))])]

section CoordTt

variable {ℓ : LView} {h : ℓ.OK} {ι : Type} [Fintype ι] [FinEnum ι] [DecidableEq ι]
  {F : BlockProduct (ℓ.blk h) ι}

@[blueprint "uni:tl-pbis-inv-entry"
  (statement := /-- The entry $(M_j)_{k,i}$ for the term $i$ at the position $n$ of the
    enumeration is read from the view of the basis. -/)]
theorem _root_.TC0SubExp.CertFO.PBIs.inv_entry {j : ℕ} {B : F.PrefixBasis j} {p : PBView}
    (hp : PBIs ℓ h F B p) (k : Fin B.rank) {i : ι} {n : ℕ} (hi : (enum ι)[n]? = some i) :
    B.inv k i = (p.2.2.1.getD k []).getD n 0 := by
  rw [← hp.inv_row k, List.getD_eq_getElem?_getD, List.getElem?_map, hi]
  rfl

@[blueprint "uni:tl-coord-tt-erase"
  (statement := /-- The erased list of \texttt{two\_coord\_tt} is its first-order list, if the
    transition tables of the column $h$ have the lists of values $tv(k)$. -/)]
theorem coordTt_erase {B : (j : ℕ) → F.PrefixBasis j} {v : ι → ℤ × List (List ℤ)}
    {vs : TView} (hv : ∀ i, TermIs ℓ h F i (v i)) (hvs : (enum ι).map v = vs) {j : ℕ}
    (hj : j < ℓ.1) {p p' : PBView} (hp : PBIs ℓ h F (B j) p) (hp' : PBIs ℓ h F (B (j + 1)) p')
    (hh : Fin (B (j + 1)).rank) {tv : ℕ → List ℤ}
    (htv : ∀ k : Fin (B j).rank, (ofExpr (F.transTab hj (B j) (B (j + 1)) k hh)).map Fin.val =
      .tab (ℓ.blockVarsN j) (tv k))
    {i : ι} {iN : ℕ} (hi : (enum ι)[iN]? = some i) :
    (P.coordTt.gen F B j hj hh i).map (FStep.map Fin.val) =
      coordTtF ℓ j (B j).rank tv p p' vs hh iN := by
  erase_simp [P.coordTt.gen, L.ttEq.gen, L.ttEq.pack, htv,
    fun i k => img_tabExpr_termIs (hv i) k, LView.map_blockVars]
  simp only [map_mul_tab, hp'.inv_row hh, hp.proj_col hi, hvs, enum_fin]
  rw [BlockProduct.map_finRange_of_eq (fun k => (FExpr.tab (ℓ.blockVarsN j) (tv k)).mul
    (.const ((p.2.2.1.getD k []).getD iN 0))) fun k => by rw [hp.inv_entry k hi]]
  rfl

end CoordTt

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:tl-coord-tt-f-poly-time"
  (statement := /-- The first-order list of \texttt{two\_coord\_tt} is polynomial-time. -/)]
theorem coordTtF_polyTime {ℓ : α → LView} {j r hN iN : α → ℕ} {tv : α → ℕ → List ℤ}
    {pj pj1 : α → PBView} {vs : α → TView} (hℓ : PolyTime ℓ) (hj : PolyTime j)
    (hr : PolyTime r) (htv : PolyTime fun q : α × ℕ => tv q.1 q.2) (hpj : PolyTime pj)
    (hpj1 : PolyTime pj1) (hvs : PolyTime vs) (hhN : PolyTime hN) (hiN : PolyTime iN) :
    PolyTime fun x => coordTtF (ℓ x) (j x) (r x) (tv x) (pj x) (pj1 x) (vs x) (hN x) (iN x) := by
  unfold coordTtF
  have hℓ₃ := polyTime_fst (β := ℤ × (ℤ × List (List ℤ)) × ℤ) hℓ
  have hj₃ := polyTime_fst (β := ℤ × (ℤ × List (List ℤ)) × ℤ) hj
  have hf : PolyTime fun q : α × ℤ × ((ℤ × List (List ℤ)) × ℤ) =>
      ((FExpr.const q.2.1).mul (FExpr.tab ((ℓ q.1).blockVarsN (j q.1))
        (q.2.2.1.2.getD (j q.1) []))).mul (FExpr.const q.2.2.2) := by fun_prop
  have hz₀ : PolyTime fun x => (vs x).zip ((pj x).2.2.2.map fun r => r.getD (iN x) 0) :=
    PolyTime.zipWithFO (f := fun _ a b => (a, b)) (by fun_prop) (by fun_prop) (by fun_prop)
  have hz : PolyTime fun x => List.zipWith (fun c q =>
      ((FExpr.const c).mul (FExpr.tab ((ℓ x).blockVarsN (j x)) (q.1.2.getD (j x) []))).mul
        (FExpr.const q.2)) ((pj1 x).2.2.1.getD (hN x) [])
      ((vs x).zip ((pj x).2.2.2.map fun r => r.getD (iN x) 0)) :=
    PolyTime.zipWithFO hf (by fun_prop) hz₀
  have hℓ₁ := polyTime_fst (β := ℕ) hℓ
  have hj₁ := polyTime_fst (β := ℕ) hj
  have hpj₁ := polyTime_fst (β := ℕ) hpj
  have hiN₁ := polyTime_fst (β := ℕ) hiN
  fun_prop

@[blueprint "uni:tl-coord-tt-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{two\_coord\_tt} is polynomial-time}
    in the layout view, the views of the terms, the views of the prefix bases, the level, the
    lists of values of the transition tables (as a function of the two columns) and the
    positions of the column $h$ and of the term $i$. -/)]
theorem P.coordTt.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {tv : α → ℕ → ℕ → List ℤ}
    (htv : ∀ x (k : Fin (B x (j x)).rank) (hh : Fin (B x (j x + 1)).rank),
      (ofExpr ((F x).transTab (hj x) (B x (j x)) (B x (j x + 1)) k hh)).map Fin.val =
        .tab ((ℓ x).blockVarsN (j x)) (tv x k hh))
    {hh : (x : α) → Fin (B x (j x + 1)).rank} {hN : α → ℕ} (hhN : ∀ x, (hh x : ℕ) = hN x)
    {i : (x : α) → ι x} {iN : α → ℕ} (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (htvp : PolyTime fun q : α × ℕ × ℕ => tv q.1 q.2.1 q.2.2)
    (hNp : PolyTime hN) (hip : PolyTime iN) :
    PolyTime fun x =>
      (P.coordTt.gen (F x) (B x) (j x) (hj x) (hh x) (i x)).map (FStep.map Fin.val) := by
  have hp₀ : PolyTime fun x => p x (j x) :=
    PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  have hp₁ : PolyTime fun x => p x (j x + 1) :=
    PolyTime.comp (g := fun x => (x, j x + 1)) hpp (by fun_prop)
  have htv' : PolyTime fun q : α × ℕ => tv q.1 q.2 (hN q.1) :=
    PolyTime.comp (g := fun q : α × ℕ => (q.1, q.2, hN q.1)) htvp (by fun_prop)
  refine (coordTtF_polyTime (r := fun x => (p x (j x)).1.length) (tv := fun x k => tv x k (hN x))
    hℓp hjp (by fun_prop) htv' hp₀ hp₁ hvsp hNp hip).congr fun x => ?_
  rw [coordTt_erase (hv x) (hvs x) (hj x) (hp x (j x)) (hp x (j x + 1)) (hh x)
    (tv := fun k => tv x k (hN x)) (fun k => by rw [htv, hhN]) (hi x), (hp x (j x)).rank_eq,
    hhN]

open CFB in
@[blueprint "uni:tl-two-coord-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{two\_coord} is polynomial-time} in
    the layout view, the views of the terms, the views of the prefix bases, the level, the
    lists of values of the transition tables and the positions of the column $h$ and of the
    term $i_0$: the coordinate step over the positions of the terms and of the columns, with
    the recurrences, the flattened prefix identities (at the term of a position, $i_0$ beyond
    the end) and the local truth tables. -/)]
theorem P.twoCoord.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {tv : α → ℕ → ℕ → List ℤ}
    (htv : ∀ x (k : Fin (B x (j x)).rank) (hh : Fin (B x (j x + 1)).rank),
      (ofExpr ((F x).transTab (hj x) (B x (j x)) (B x (j x + 1)) k hh)).map Fin.val =
        .tab ((ℓ x).blockVarsN (j x)) (tv x k hh))
    {hh : (x : α) → Fin (B x (j x + 1)).rank} {hN : α → ℕ} (hhN : ∀ x, (hh x : ℕ) = hN x)
    {i₀ : (x : α) → ι x} {i0N : α → ℕ} (hi₀ : ∀ x, (enum (ι x))[i0N x]? = some (i₀ x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (htvp : PolyTime fun q : α × ℕ × ℕ => tv q.1 q.2.1 q.2.2)
    (hNp : PolyTime hN) (hi0p : PolyTime i0N) :
    PolyTime fun x =>
      (P.twoCoord.gen (F x) (B x) (j x) (hj x) (i₀ x) (hh x)).map (FStep.map Fin.val) := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  have hpos : ∀ x a (ha : a < (enum (ι x)).length), (enum (ι x))[a]? = some (enum (ι x))[a] :=
    fun x a ha => List.getElem?_eq_getElem ha
  have hview : ∀ x a (ha : a < (enum (ι x)).length),
      v x (enum (ι x))[a] = (vs x).getD a (0, []) :=
    fun x a ha => view_eq_getD (0, []) (hvs x) (hpos x a ha)
  have hp₀ : PolyTime fun x => p x (j x) :=
    PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  have hp₁ : PolyTime fun x => p x (j x + 1) :=
    PolyTime.comp (g := fun x => (x, j x + 1)) hpp (by fun_prop)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hj₁ := polyTime_fst (β := ℕ) hjp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hN₁ := polyTime_fst (β := ℕ) hNp
  have hi0₁ := polyTime_fst (β := ℕ) hi0p
  have hp₀₁ := polyTime_fst (β := ℕ) hp₀
  have hp₁₁ := polyTime_fst (β := ℕ) hp₁
  have hvs₂ := polyTime_fst (β := ℕ × ℕ) hvsp
  have hp₀₂ := polyTime_fst (β := ℕ × ℕ) hp₀
  have hl : PolyTime fun x => List.range (enum (ι x)).length :=
    (show PolyTime fun x => List.range (vs x).length by fun_prop).congr fun x => by rw [hlen]
  have hl₁ : PolyTime fun x => List.range (List.finRange (B x (j x)).rank).length :=
    (show PolyTime fun x => List.range (p x (j x)).1.length by fun_prop).congr fun x => by
      rw [List.length_finRange, (hp _ _).rank_eq]
  have hΔ : PolyTime fun x => (B x (j x)).den :=
    (show PolyTime fun x => (p x (j x)).2.1 by fun_prop).congr fun x => ((hp x _).2.1).symm
  have hP : PolyTime fun q : α × ℕ × ℕ =>
      posF2 (enum (ι q.1)) (B q.1 (j q.1)).proj 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (vs q.1).length then
        (if q.2.2 < (vs q.1).length then
          ((p q.1 (j q.1)).2.2.2.getD q.2.1 []).getD q.2.2 0 else 0) else 0 by
      fun_prop).congr fun q => ?_
    rw [posF2_eq_ite (fun a b ha hb => (hp _ _).proj_entry (hpos _ a ha) (hpos _ b hb)), hlen]
  have hM : PolyTime fun q : α × ℕ × ℕ =>
      posF2' (List.finRange (B q.1 (j q.1)).rank) (enum (ι q.1))
        (fun k i => (B q.1 (j q.1)).inv k i) 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (p q.1 (j q.1)).1.length then
        (if q.2.2 < (vs q.1).length then ((p q.1 (j q.1)).2.2.1.getD q.2.1 []).getD q.2.2 0
          else 0) else 0 by fun_prop).congr fun q => ?_
    rw [posF2'_eq_ite (fun a b ha hb => by
      simp only [List.getElem_finRange, Fin.cast_mk]
      exact pbIs_inv_entry (hp _ _) _ hb), List.length_finRange, (hp _ _).rank_eq, hlen]
  have hM' : PolyTime fun q : α × ℕ =>
      posF (enum (ι q.1)) (fun i => (B q.1 (j q.1 + 1)).inv (hh q.1) i) 0 q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        ((p q.1 (j q.1 + 1)).2.2.1.getD (hN q.1) []).getD q.2 0 else 0 by
      fun_prop).congr fun q => ?_
    rw [posF_eq_ite (fun a ha => by rw [(hp _ _).inv_entry _ (hpos _ a ha), hhN]), hlen]
  have hV : ∀ d : α → ℕ, PolyTime d → PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (fun i => ((F q.1).vecExpr (j q.1 + d q.1) i).rename Fin.val)
        (.const 0) q.2) := fun d hd => by
    have hd₁ := polyTime_fst (β := ℕ) hd
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        vecOf (ℓ q.1) (j q.1 + d q.1) ((vs q.1).getD q.2 (0, [])) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite
      (G := fun a => vecOf (ℓ q.1) (j q.1 + d q.1) ((vs q.1).getD a (0, [])))
      (fun a ha => by rw [ofExpr_rename, img_vecExpr_termIs (hv _ _), hview _ a ha]), hlen]
    rfl
  have hV₀ := hV (fun _ => 0) (by fun_prop)
  have hV₁ := hV (fun _ => 1) (by fun_prop)
  simp only [Nat.add_zero] at hV₀
  have hT : PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (fun i => ((F q.1).tabExpr i ⟨j q.1, hj q.1⟩).rename Fin.val)
        (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        FExpr.tab ((ℓ q.1).blockVarsN (j q.1)) (((vs q.1).getD q.2 (0, [])).2.getD (j q.1) [])
        else FExpr.const 0 by fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite
      (G := fun a => FExpr.tab ((ℓ q.1).blockVarsN (j q.1))
        (((vs q.1).getD a (0, [])).2.getD (j q.1) []))
      (fun a ha => by rw [ofExpr_rename, img_tabExpr_termIs (hv _ _), hview _ a ha]), hlen]
    rfl
  have hE : PolyTime fun q : α × ℕ =>
      ofExpr (posF (List.finRange (B q.1 (j q.1)).rank)
        (fun k => ((F q.1).transTab (hj q.1) (B q.1 (j q.1)) (B q.1 (j q.1 + 1)) k
          (hh q.1)).rename Fin.val) (.const 0) q.2) := by
    have htv' : PolyTime fun q : α × ℕ => tv q.1 q.2 (hN q.1) :=
      PolyTime.comp (g := fun q : α × ℕ => (q.1, q.2, hN q.1)) htvp (by fun_prop)
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (j q.1)).1.length then
        FExpr.tab ((ℓ q.1).blockVarsN (j q.1)) (tv q.1 q.2 (hN q.1)) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite
      (G := fun a => FExpr.tab ((ℓ q.1).blockVarsN (j q.1)) (tv q.1 a (hN q.1)))
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, htv, hhN]), List.length_finRange, (hp _ _).rank_eq]
    rfl
  have hπA : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i => (P.flatRec.gen (F q.1) (hj q.1) i).map (FStep.map Fin.val)) [] q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        recF (ℓ q.1) (j q.1) ((vs q.1).getD q.2 (0, [])) else [] by
      unfold recF; fun_prop).congr fun q => ?_
    rw [posF_eq_ite (fun a ha => by rw [flatRec_erase (hj _) (hv _ _), hview _ a ha]), hlen]
  have hπI : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i => (P.flatLine.gen (F q.1) (B q.1) (j q.1) i).map (FStep.map Fin.val)) [] q.2 := by
    have hG := P.flatLine.gen_polyTime (α := α × ℕ) (fun q => hℓ q.1) (ι := fun q => ι q.1)
      (F := fun q => F q.1) (B := fun q => B q.1) (v := fun q => v q.1) (fun q => hv q.1)
      (vs := fun q => vs q.1) (fun q => hvs q.1) (p := fun q => p q.1) (fun q => hp q.1)
      (j := fun q => j q.1) (i := fun q => termAt (i₀ q.1) q.2)
      (iN := fun q => if q.2 < (vs q.1).length then q.2 else i0N q.1)
      (fun q => by rw [← hlen]; exact getElem?_termAt (hi₀ q.1) q.2)
      (by fun_prop) (by fun_prop)
      (PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hpp (by fun_prop))
      (by fun_prop) (by fun_prop)
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        (P.flatLine.gen (F q.1) (B q.1) (j q.1) (termAt (i₀ q.1) q.2)).map
          (FStep.map Fin.val) else [] by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (G := fun a => (P.flatLine.gen (F q.1) (B q.1) (j q.1)
      (termAt (i₀ q.1) a)).map (FStep.map Fin.val)) (fun a ha => by
        simp only [termAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
          Option.getD_some]), hlen]
  have hπT : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i => (P.coordTt.gen (F q.1) (B q.1) (j q.1) (hj q.1) (hh q.1) i).map
        (FStep.map Fin.val)) [] q.2 := by
    have hcf := coordTtF_polyTime (α := α × ℕ) (ℓ := fun q => ℓ q.1) (j := fun q => j q.1)
      (r := fun q => (p q.1 (j q.1)).1.length) (tv := fun q k => tv q.1 k (hN q.1))
      (pj := fun q => p q.1 (j q.1)) (pj1 := fun q => p q.1 (j q.1 + 1))
      (vs := fun q => vs q.1) (hN := fun q => hN q.1) (iN := fun q => q.2) (by fun_prop)
      (by fun_prop) (by fun_prop)
      (PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, hN q.1.1)) htvp (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        coordTtF (ℓ q.1) (j q.1) (p q.1 (j q.1)).1.length (fun k => tv q.1 k (hN q.1))
          (p q.1 (j q.1)) (p q.1 (j q.1 + 1)) (vs q.1) (hN q.1) q.2 else [] by
      fun_prop).congr fun q => ?_
    rw [posF_eq_ite (fun a ha => by
      rw [coordTt_erase (hv _) (hvs _) (hj _) (hp _ _) (hp _ _) (hh _)
        (tv := fun k => tv q.1 k (hN q.1)) (fun k => by rw [htv, hhN]) (hpos _ a ha),
        (hp _ _).rank_eq, hhN]), hlen]
  refine (Lin.L.twoCoordStep.gen_polyTime (W := ℕ)
    (P := fun x => posF2 (enum (ι x)) (B x (j x)).proj 0)
    (M := fun x => posF2' (List.finRange (B x (j x)).rank) (enum (ι x))
      (fun k i => (B x (j x)).inv k i) 0)
    (M' := fun x => posF (enum (ι x)) (fun i => (B x (j x + 1)).inv (hh x) i) 0)
    (Vx := fun x => posF (enum (ι x)) (fun i => ((F x).vecExpr (j x) i).rename Fin.val)
      (.const 0))
    (Vx' := fun x => posF (enum (ι x)) (fun i => ((F x).vecExpr (j x + 1) i).rename Fin.val)
      (.const 0))
    (T := fun x => posF (enum (ι x)) (fun i => ((F x).tabExpr i ⟨j x, hj x⟩).rename Fin.val)
      (.const 0))
    (E := fun x => posF (List.finRange (B x (j x)).rank)
      (fun k => ((F x).transTab (hj x) (B x (j x)) (B x (j x + 1)) k (hh x)).rename Fin.val)
      (.const 0))
    (πA := fun x => posF (enum (ι x))
      (fun i => (P.flatRec.gen (F x) (hj x) i).map (FStep.map Fin.val)) [])
    (πI := fun x => posF (enum (ι x))
      (fun i => (P.flatLine.gen (F x) (B x) (j x) i).map (FStep.map Fin.val)) [])
    (πT := fun x => posF (enum (ι x))
      (fun i => (P.coordTt.gen (F x) (B x) (j x) (hj x) (hh x) i).map (FStep.map Fin.val)) [])
    hl hl₁ hi0p hΔ hP hM hM' hV₀ hV₁ hT hE hπA hπI hπT).congr fun x => ?_
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 (hi₀ x)
  unfold P.twoCoord.gen
  rw [← heq, enum_fin, Lin.L.twoCoordStep_pos Fin.val_injective _ _ hlt]

open CFB in
@[blueprint "uni:tl-two-coord-gen-poly-time-pos"
  (statement := /-- \textbf{The erased generator of \texttt{two\_coord} is polynomial-time} in
    the layout view, the views of the terms, the views of the prefix bases, the level, the
    lists of values of the transition tables and the positions of the column $h$ and of the
    term $i_0$: the coordinate step over the positions of the terms and of the columns, with
    the recurrences, the flattened prefix identities (at the term of a position, $i_0$ beyond
    the end) and the local truth tables. -/)]
theorem P.twoCoord.gen_polyTime_pos {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {tv : α → ℕ → ℕ → List ℤ}
    (htv : ∀ x (k : Fin (B x (j x)).rank) (hh : Fin (B x (j x + 1)).rank),
      (ofExpr ((F x).transTab (hj x) (B x (j x)) (B x (j x + 1)) k hh)).map Fin.val =
        .tab ((ℓ x).blockVarsN (j x)) (tv x k hh))
    {i₀ : (x : α) → ι x} {i0N : α → ℕ} (hi₀ : ∀ x, (enum (ι x))[i0N x]? = some (i₀ x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (htvp : PolyTime fun q : α × ℕ × ℕ => tv q.1 q.2.1 q.2.2)
    (hi0p : PolyTime i0N) :
    PolyTime fun q : α × ℕ => posF (enum (Fin (B q.1 (j q.1 + 1)).rank))
      (fun hh => (P.twoCoord.gen (F q.1) (B q.1) (j q.1) (hj q.1) (i₀ q.1) hh).map
        (FStep.map Fin.val)) [] q.2 := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  have hpos : ∀ x a (ha : a < (enum (ι x)).length), (enum (ι x))[a]? = some (enum (ι x))[a] :=
    fun x a ha => List.getElem?_eq_getElem ha
  have hview : ∀ x a (ha : a < (enum (ι x)).length),
      v x (enum (ι x))[a] = (vs x).getD a (0, []) :=
    fun x a ha => view_eq_getD (0, []) (hvs x) (hpos x a ha)
  have hp₀ : PolyTime fun x => p x (j x) :=
    PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  have hp₁ : PolyTime fun x => p x (j x + 1) :=
    PolyTime.comp (g := fun x => (x, j x + 1)) hpp (by fun_prop)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hj₁ := polyTime_fst (β := ℕ) hjp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hi0₁ := polyTime_fst (β := ℕ) hi0p
  have hp₀₁ := polyTime_fst (β := ℕ) hp₀
  have hp₁₁ := polyTime_fst (β := ℕ) hp₁
  have hvs₂ := polyTime_fst (β := ℕ × ℕ) hvsp
  have hp₀₂ := polyTime_fst (β := ℕ × ℕ) hp₀
  have hl : PolyTime fun x => List.range (enum (ι x)).length :=
    (show PolyTime fun x => List.range (vs x).length by fun_prop).congr fun x => by rw [hlen]
  have hl₁ : PolyTime fun x => List.range (List.finRange (B x (j x)).rank).length :=
    (show PolyTime fun x => List.range (p x (j x)).1.length by fun_prop).congr fun x => by
      rw [List.length_finRange, (hp _ _).rank_eq]
  have hΔ : PolyTime fun x => (B x (j x)).den :=
    (show PolyTime fun x => (p x (j x)).2.1 by fun_prop).congr fun x => ((hp x _).2.1).symm
  have hP : PolyTime fun q : α × ℕ × ℕ =>
      posF2 (enum (ι q.1)) (B q.1 (j q.1)).proj 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (vs q.1).length then
        (if q.2.2 < (vs q.1).length then
          ((p q.1 (j q.1)).2.2.2.getD q.2.1 []).getD q.2.2 0 else 0) else 0 by
      fun_prop).congr fun q => ?_
    rw [posF2_eq_ite (fun a b ha hb => (hp _ _).proj_entry (hpos _ a ha) (hpos _ b hb)), hlen]
  have hM : PolyTime fun q : α × ℕ × ℕ =>
      posF2' (List.finRange (B q.1 (j q.1)).rank) (enum (ι q.1))
        (fun k i => (B q.1 (j q.1)).inv k i) 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (p q.1 (j q.1)).1.length then
        (if q.2.2 < (vs q.1).length then ((p q.1 (j q.1)).2.2.1.getD q.2.1 []).getD q.2.2 0
          else 0) else 0 by fun_prop).congr fun q => ?_
    rw [posF2'_eq_ite (fun a b ha hb => by
      simp only [List.getElem_finRange, Fin.cast_mk]
      exact pbIs_inv_entry (hp _ _) _ hb), List.length_finRange, (hp _ _).rank_eq, hlen]
  have hV : ∀ d : α → ℕ, PolyTime d → PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (fun i => ((F q.1).vecExpr (j q.1 + d q.1) i).rename Fin.val)
        (.const 0) q.2) := fun d hd => by
    have hd₁ := polyTime_fst (β := ℕ) hd
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        vecOf (ℓ q.1) (j q.1 + d q.1) ((vs q.1).getD q.2 (0, [])) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite
      (G := fun a => vecOf (ℓ q.1) (j q.1 + d q.1) ((vs q.1).getD a (0, [])))
      (fun a ha => by rw [ofExpr_rename, img_vecExpr_termIs (hv _ _), hview _ a ha]), hlen]
    rfl
  have hV₀ := hV (fun _ => 0) (by fun_prop)
  have hV₁ := hV (fun _ => 1) (by fun_prop)
  simp only [Nat.add_zero] at hV₀
  have hT : PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (fun i => ((F q.1).tabExpr i ⟨j q.1, hj q.1⟩).rename Fin.val)
        (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        FExpr.tab ((ℓ q.1).blockVarsN (j q.1)) (((vs q.1).getD q.2 (0, [])).2.getD (j q.1) [])
        else FExpr.const 0 by fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite
      (G := fun a => FExpr.tab ((ℓ q.1).blockVarsN (j q.1))
        (((vs q.1).getD a (0, [])).2.getD (j q.1) []))
      (fun a ha => by rw [ofExpr_rename, img_tabExpr_termIs (hv _ _), hview _ a ha]), hlen]
    rfl
  have hπA : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i => (P.flatRec.gen (F q.1) (hj q.1) i).map (FStep.map Fin.val)) [] q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        recF (ℓ q.1) (j q.1) ((vs q.1).getD q.2 (0, [])) else [] by
      unfold recF; fun_prop).congr fun q => ?_
    rw [posF_eq_ite (fun a ha => by rw [flatRec_erase (hj _) (hv _ _), hview _ a ha]), hlen]
  have hπI : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i => (P.flatLine.gen (F q.1) (B q.1) (j q.1) i).map (FStep.map Fin.val)) [] q.2 := by
    have hG := P.flatLine.gen_polyTime (α := α × ℕ) (fun q => hℓ q.1) (ι := fun q => ι q.1)
      (F := fun q => F q.1) (B := fun q => B q.1) (v := fun q => v q.1) (fun q => hv q.1)
      (vs := fun q => vs q.1) (fun q => hvs q.1) (p := fun q => p q.1) (fun q => hp q.1)
      (j := fun q => j q.1) (i := fun q => termAt (i₀ q.1) q.2)
      (iN := fun q => if q.2 < (vs q.1).length then q.2 else i0N q.1)
      (fun q => by rw [← hlen]; exact getElem?_termAt (hi₀ q.1) q.2)
      (by fun_prop) (by fun_prop)
      (PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hpp (by fun_prop))
      (by fun_prop) (by fun_prop)
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        (P.flatLine.gen (F q.1) (B q.1) (j q.1) (termAt (i₀ q.1) q.2)).map
          (FStep.map Fin.val) else [] by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (G := fun a => (P.flatLine.gen (F q.1) (B q.1) (j q.1)
      (termAt (i₀ q.1) a)).map (FStep.map Fin.val)) (fun a ha => by
        simp only [termAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
          Option.getD_some]), hlen]
  have hr₁ : ∀ x, (B x (j x + 1)).rank = (p x (j x + 1)).1.length := fun x =>
    (hp x _).rank_eq
  have hM' : PolyTime fun q : (α × ℕ) × ℕ =>
      posF (enum (ι q.1.1)) (fun i => if h : q.1.2 < (B q.1.1 (j q.1.1 + 1)).rank then
        (B q.1.1 (j q.1.1 + 1)).inv ⟨q.1.2, h⟩ i else 0) 0 q.2 := by
    refine (show PolyTime fun q : (α × ℕ) × ℕ => if q.2 < (vs q.1.1).length then
        ((p q.1.1 (j q.1.1 + 1)).2.2.1.getD q.1.2 []).getD q.2 0 else 0 by
      fun_prop).congr fun q => ?_
    rw [posF_eq_ite (G := fun a => ((p q.1.1 (j q.1.1 + 1)).2.2.1.getD q.1.2 []).getD a 0)
      (fun a ha => by
        split_ifs with h
        · rw [(hp _ _).inv_entry _ (hpos _ a ha)]
        · have hl' : ((p q.1.1 (j q.1.1 + 1)).2.2.1).length ≤ q.1.2 := by
            rw [← (hp q.1.1 (j q.1.1 + 1)).2.2.1, List.length_map, List.length_finRange]
            omega
          rw [List.getD_eq_default _ _ hl']
          simp), hlen]
  have hE : PolyTime fun q : (α × ℕ) × ℕ =>
      ofExpr (posF (List.finRange (B q.1.1 (j q.1.1)).rank)
        (fun k => if h : q.1.2 < (B q.1.1 (j q.1.1 + 1)).rank then
          ((F q.1.1).transTab (hj q.1.1) (B q.1.1 (j q.1.1)) (B q.1.1 (j q.1.1 + 1)) k
            ⟨q.1.2, h⟩).rename Fin.val else .const 0) (.const 0) q.2) := by
    refine (show PolyTime fun q : (α × ℕ) × ℕ => if q.2 < (p q.1.1 (j q.1.1)).1.length then
        (if q.1.2 < (p q.1.1 (j q.1.1 + 1)).1.length then
          FExpr.tab ((ℓ q.1.1).blockVarsN (j q.1.1)) (tv q.1.1 q.2 q.1.2) else FExpr.const 0)
        else FExpr.const 0 by
      have := PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) htvp
        (by fun_prop)
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite
      (G := fun a => if q.1.2 < (p q.1.1 (j q.1.1 + 1)).1.length then
          FExpr.tab ((ℓ q.1.1).blockVarsN (j q.1.1)) (tv q.1.1 a q.1.2) else FExpr.const 0)
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk, ← hr₁]
        split_ifs with h
        · rw [ofExpr_rename, htv]
        · rfl), List.length_finRange, (hp _ _).rank_eq]
    rfl
  have hπT : PolyTime fun q : (α × ℕ) × ℕ => posF (enum (ι q.1.1))
      (fun i => if h : q.1.2 < (B q.1.1 (j q.1.1 + 1)).rank then
        (P.coordTt.gen (F q.1.1) (B q.1.1) (j q.1.1) (hj q.1.1) ⟨q.1.2, h⟩ i).map
          (FStep.map Fin.val) else []) [] q.2 := by
    have hcf := coordTtF_polyTime (α := (α × ℕ) × ℕ) (ℓ := fun q => ℓ q.1.1)
      (j := fun q => j q.1.1) (r := fun q => (p q.1.1 (j q.1.1)).1.length)
      (tv := fun q k => tv q.1.1 k q.1.2) (pj := fun q => p q.1.1 (j q.1.1))
      (pj1 := fun q => p q.1.1 (j q.1.1 + 1)) (vs := fun q => vs q.1.1) (hN := fun q => q.1.2)
      (iN := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
      (PolyTime.comp (g := fun q : ((α × ℕ) × ℕ) × ℕ => (q.1.1.1, q.2, q.1.1.2)) htvp
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    refine (show PolyTime fun q : (α × ℕ) × ℕ => if q.2 < (vs q.1.1).length then
        (if q.1.2 < (p q.1.1 (j q.1.1 + 1)).1.length then
          coordTtF (ℓ q.1.1) (j q.1.1) (p q.1.1 (j q.1.1)).1.length (fun k => tv q.1.1 k q.1.2)
            (p q.1.1 (j q.1.1)) (p q.1.1 (j q.1.1 + 1)) (vs q.1.1) q.1.2 q.2 else [])
        else [] by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (G := fun a => if q.1.2 < (p q.1.1 (j q.1.1 + 1)).1.length then
          coordTtF (ℓ q.1.1) (j q.1.1) (p q.1.1 (j q.1.1)).1.length (fun k => tv q.1.1 k q.1.2)
            (p q.1.1 (j q.1.1)) (p q.1.1 (j q.1.1 + 1)) (vs q.1.1) q.1.2 a else [])
      (fun a ha => by
        simp only [← hr₁]
        split_ifs with h
        · rw [coordTt_erase (hv _) (hvs _) (hj _) (hp _ _) (hp _ _) ⟨q.1.2, h⟩
            (tv := fun k => tv q.1.1 k q.1.2) (fun k => by rw [htv]) (hpos _ a ha),
            (hp _ _).rank_eq]
        · rfl), hlen]
  have lift : ∀ {γ : Type} [HasCode γ] {f : α × ℕ → γ}, PolyTime f →
      PolyTime fun q : (α × ℕ) × ℕ => f (q.1.1, q.2) := fun hf =>
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hf (by fun_prop)
  have hP' : PolyTime fun q : (α × ℕ) × ℕ × ℕ =>
      posF2 (enum (ι q.1.1)) (B q.1.1 (j q.1.1)).proj 0 q.2.1 q.2.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ × ℕ => (q.1.1, q.2)) hP (by fun_prop)
  have hM₂ : PolyTime fun q : (α × ℕ) × ℕ × ℕ =>
      posF2' (List.finRange (B q.1.1 (j q.1.1)).rank) (enum (ι q.1.1))
        (fun k i => (B q.1.1 (j q.1.1)).inv k i) 0 q.2.1 q.2.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ × ℕ => (q.1.1, q.2)) hM (by fun_prop)
  have hTC := Lin.L.twoCoordStep.gen_polyTime (W := ℕ) (α := α × ℕ)
    (l := fun q => List.range (enum (ι q.1)).length)
    (l₁ := fun q => List.range (List.finRange (B q.1 (j q.1)).rank).length)
    (i₀ := fun q => i0N q.1) (Δ := fun q => (B q.1 (j q.1)).den)
    (P := fun q => posF2 (enum (ι q.1)) (B q.1 (j q.1)).proj 0)
    (M := fun q => posF2' (List.finRange (B q.1 (j q.1)).rank) (enum (ι q.1))
      (fun k i => (B q.1 (j q.1)).inv k i) 0)
    (M' := fun q => posF (enum (ι q.1)) (fun i => if h : q.2 < (B q.1 (j q.1 + 1)).rank then
      (B q.1 (j q.1 + 1)).inv ⟨q.2, h⟩ i else 0) 0)
    (Vx := fun q => posF (enum (ι q.1)) (fun i => ((F q.1).vecExpr (j q.1 + 0) i).rename
      Fin.val) (.const 0))
    (Vx' := fun q => posF (enum (ι q.1)) (fun i => ((F q.1).vecExpr (j q.1 + 1) i).rename
      Fin.val) (.const 0))
    (T := fun q => posF (enum (ι q.1)) (fun i => ((F q.1).tabExpr i ⟨j q.1, hj q.1⟩).rename
      Fin.val) (.const 0))
    (E := fun q => posF (List.finRange (B q.1 (j q.1)).rank)
      (fun k => if h : q.2 < (B q.1 (j q.1 + 1)).rank then
        ((F q.1).transTab (hj q.1) (B q.1 (j q.1)) (B q.1 (j q.1 + 1)) k
          ⟨q.2, h⟩).rename Fin.val else .const 0) (.const 0))
    (πA := fun q => posF (enum (ι q.1)) (fun i => (P.flatRec.gen (F q.1) (hj q.1) i).map
      (FStep.map Fin.val)) [])
    (πI := fun q => posF (enum (ι q.1)) (fun i => (P.flatLine.gen (F q.1) (B q.1) (j q.1)
      i).map (FStep.map Fin.val)) [])
    (πT := fun q => posF (enum (ι q.1)) (fun i => if h : q.2 < (B q.1 (j q.1 + 1)).rank then
      (P.coordTt.gen (F q.1) (B q.1) (j q.1) (hj q.1) ⟨q.2, h⟩ i).map
        (FStep.map Fin.val) else []) [])
    (polyTime_fst hl) (polyTime_fst hl₁) (polyTime_fst hi0p) (polyTime_fst hΔ) hP' hM₂ hM'
    (lift hV₀) (lift hV₁) (lift hT) hE (lift hπA) (lift hπI) hπT
  refine (PolyTime.ite (c := fun q : α × ℕ => q.2 < (p q.1 (j q.1 + 1)).1.length)
    (by fun_prop) hTC (PolyTime.const [])).congr fun q => ?_
  simp only [posF, enum_fin, List.length_finRange]
  by_cases ha : q.2 < (B q.1 (j q.1 + 1)).rank
  · have ha' : q.2 < (p q.1 (j q.1 + 1)).1.length := by rwa [← hr₁]
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 (hi₀ q.1)
    simp only [ha, ha', dite_true, ite_true, List.getElem_finRange, Fin.cast_mk, Nat.add_zero]
    unfold P.twoCoord.gen
    rw [← heq, enum_fin, Lin.L.twoCoordStep_pos Fin.val_injective _ _ hlt,
      List.length_finRange]
  · have ha' : ¬ q.2 < (p q.1 (j q.1 + 1)).1.length := by rwa [← hr₁]
    simp only [ha, ha', dite_false, ite_false]

end Certs

/-! ### The level `0` -/

section CertsG

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:tl-restrict-none-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{toExpr\_eq\_restrict\_none} is
    polynomial-time} in the first-order image of $[\![G]\!]$ and the view of the partial
    assignment, for every representation $G$ in any layout. -/)]
theorem P.restrictNone.gen_polyTime {n L' : α → ℕ} {blk' : (x : α) → Fin (n x) → Fin (L' x)}
    {κ : α → Type} [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)]
    {G : (x : α) → BlockProduct (blk' x) (κ x)} {gE : α → FExpr ℕ}
    (hgE : ∀ x, (ofExpr (G x).toExpr).map Fin.val = gE x)
    {ρ : (x : α) → Fin (n x) → Option Bool} {r : α → PView}
    (hρ : ∀ x v, ρ x v = (r x).get v.1) (hgEp : PolyTime gE) (hr : PolyTime r) :
    PolyTime fun x => (P.restrictNone.gen (G x) (ρ x)).map (FStep.map Fin.val) :=
  L.restrictEq.gen_polyTime_erase 3 (Γ := fun _ => []) hρ (by simp only [List.map_nil]; fun_prop)
    (hgEp.congr fun x => (hgE x).symm) hr fun x => (G x).opDepth_toExpr_le

omit [PolyTimeCertFOModel] in
@[blueprint "uni:tl-img-restrict-prefix"
  (statement := /-- The erased image of the restriction of $[\![G]\!]$ (any layout) to the prefix
    assignment of a basis prefix of $F$ is the restriction at depth $3$ of the image of
    $[\![G]\!]$ by the view of the prefix. -/)]
theorem img_restrict_prefix {ℓ : LView} {h : ℓ.OK} {L' : ℕ} {blk' : Fin ℓ.2.length → Fin L'}
    {κ : Type} [Fintype κ] [FinEnum κ] (G : BlockProduct blk' κ) (j : ℕ)
    (pre : Fin ℓ.2.length → Bool) :
    (ofExpr (G.toExpr.restrict (Layout.prefixAssign (ℓ.blk h) j pre))).map Fin.val =
      restrictN 3 (prefixPView ℓ j ((List.finRange ℓ.2.length).map pre))
        ((ofExpr G.toExpr).map Fin.val) :=
  (restrictN_ofExpr (fun v => prefixAssign_eq j pre v) G.toExpr 3 G.opDepth_toExpr_le).symm

open CFB in
@[blueprint "uni:tl-level-zero-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{two\_level\_zero} is
    polynomial-time} in the layout view of $F$, the views of its terms and of its prefix bases
    and the first-order image of $[\![G]\!]$, for a representation $G$ in any layout on the same
    variables. -/)]
theorem P.levelZero.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {κ : α → Type}
    [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)] {G : (x : α) → BlockProduct (blk' x) (κ x)}
    {gE : α → FExpr ℕ} (hgE : ∀ x, (ofExpr (G x).toExpr).map Fin.val = gE x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hgEp : PolyTime gE) :
    PolyTime fun x => (P.levelZero.gen (F x) (G x) (B x)).map (FStep.map Fin.val) := by
  have hp₀ : PolyTime fun x => p x 0 := PolyTime.comp (g := fun x => (x, 0)) hpp (by fun_prop)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hp₀₁ := polyTime_fst (β := ℕ) hp₀
  have hgE₁ := polyTime_fst (β := ℕ) hgEp
  have hrank : ∀ x, (B x 0).rank = (p x 0).1.length := fun x => (hp x 0).rank_eq
  have hpre : ∀ x a (ha : a < (List.finRange (B x 0).rank).length),
      (List.finRange (ℓ x).2.length).map ((B x 0).pre (List.finRange (B x 0).rank)[a]) =
        (p x 0).1.getD a [] := fun x a ha => by
    simp only [List.getElem_finRange, Fin.cast_mk]
    exact (hp x 0).pre_row _
  have hl : PolyTime fun x => List.range (enum (Fin (B x 0).rank)).length :=
    (show PolyTime fun x => List.range (p x 0).1.length by fun_prop).congr fun x => by
      rw [enum_fin, List.length_finRange, hrank]
  have hΔ : PolyTime fun x => (B x 0).den :=
    (show PolyTime fun x => (p x 0).2.1 by fun_prop).congr fun x => ((hp x _).2.1).symm
  have hg : PolyTime fun x => ofExpr ((G x).toExpr.rename Fin.val) :=
    hgEp.congr fun x => by rw [ofExpr_rename, hgE]
  have hCy : PolyTime fun q : α × ℕ => ofExpr (posF (enum (Fin (B q.1 0).rank))
      (fun h => ((F q.1).coordExpr (B q.1 0) h).rename Fin.val) (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 0).1.length then
        coordOf (ℓ q.1) 0 ((p q.1 0).2.2.1.getD q.2 []) (vs q.1) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => coordOf (ℓ q.1) 0 ((p q.1 0).2.2.1.getD a []) (vs q.1))
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, img_coordExpr (hv q.1) (hp q.1 0), hvs]), List.length_finRange,
      hrank]
    rfl
  have hgy : PolyTime fun q : α × ℕ => ofExpr (posF (enum (Fin (B q.1 0).rank))
      (fun h => ((G q.1).toExpr.restrict (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1)) 0
        ((B q.1 0).pre h))).rename Fin.val) (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 0).1.length then
        restrictN 3 (prefixPView (ℓ q.1) 0 ((p q.1 0).1.getD q.2 [])) (gE q.1)
        else FExpr.const 0 by fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => restrictN 3 (prefixPView (ℓ q.1) 0 ((p q.1 0).1.getD a [])) (gE q.1))
      (fun a ha => by rw [ofExpr_rename, img_restrict_prefix, hpre _ a ha, hgE]),
      List.length_finRange, hrank]
    rfl
  have hπg : PolyTime fun q : α × ℕ => posF (enum (Fin (B q.1 0).rank))
      (fun h => (P.restrictNone.gen (G q.1) (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1)) 0
        ((B q.1 0).pre h))).map (FStep.map Fin.val)) [] q.2 := by
    have hG := P.restrictNone.gen_polyTime (α := α × ℕ) (G := fun q => G q.1)
      (gE := fun q => gE q.1) (fun q => hgE q.1)
      (ρ := fun q v => (prefixPView (ℓ q.1) 0 ((p q.1 0).1.getD q.2 [])).get v.1)
      (r := fun q => prefixPView (ℓ q.1) 0 ((p q.1 0).1.getD q.2 [])) (fun _ _ => rfl)
      (by fun_prop) (by fun_prop)
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 0).1.length then
        (P.restrictNone.gen (G q.1)
          fun v => (prefixPView (ℓ q.1) 0 ((p q.1 0).1.getD q.2 [])).get v.1).map
            (FStep.map Fin.val) else [] by fun_prop).congr fun q => ?_
    rw [enum_fin, posF_eq_ite (G := fun a => (P.restrictNone.gen (G q.1)
          fun v => (prefixPView (ℓ q.1) 0 ((p q.1 0).1.getD a [])).get v.1).map
            (FStep.map Fin.val))
      (fun a ha => by
        congr 2
        funext v
        rw [prefixAssign_eq, hpre _ a ha]), List.length_finRange, hrank]
  refine (Lin.L.twoBase.gen_polyTime (W := ℕ)
    (Cy := fun x => posF (enum (Fin (B x 0).rank))
      (fun h => ((F x).coordExpr (B x 0) h).rename Fin.val) (.const 0))
    (gy := fun x => posF (enum (Fin (B x 0).rank))
      (fun h => ((G x).toExpr.restrict (Layout.prefixAssign ((ℓ x).blk (hℓ x)) 0
        ((B x 0).pre h))).rename Fin.val) (.const 0))
    (πg := fun x => posF (enum (Fin (B x 0).rank))
      (fun h => (P.restrictNone.gen (G x) (Layout.prefixAssign ((ℓ x).blk (hℓ x)) 0
        ((B x 0).pre h))).map (FStep.map Fin.val)) [])
    hl hΔ hg hCy hgy hπg).congr fun x => ?_
  unfold P.levelZero.gen
  rw [Lin.L.twoBase_pos]

open CFB Uniform.Side in
@[blueprint "uni:tl-two-trans-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{two\_trans} is polynomial-time} in
    the layout view of $F$, the views of its terms and prefix bases, the image of $[\![G]\!]$,
    the level, the lists of values of the transition tables and the position of the column
    $k$, given that the erased transition tests are polynomial-time in the datum and the list
    of values of the assignment of the block (the case split over the assignments of the block
    $j$, at the variables of the block as numbers). -/)]
theorem P.twoTrans.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {κ : α → Type}
    [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)] [∀ x, DecidableEq (κ x)]
    {G : (x : α) → BlockProduct (blk' x) (κ x)}
    {gE : α → FExpr ℕ} (hgE : ∀ x, (ofExpr (G x).toExpr).map Fin.val = gE x)
    {Bd : (x : α) → (j : ℕ) → (k : Fin (B x j).rank) → (y : Fin (ℓ x).2.length → Bool) →
      (j' : ℕ) → ((F x).transDiff (B x j) (B x (j + 1)) (G x) k y).PrefixBasis j'}
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {tv : α → ℕ → ℕ → List ℤ}
    (htv : ∀ x (k : Fin (B x (j x)).rank) (h : Fin (B x (j x + 1)).rank),
      (tv x k h).length = 2 ^ ((ℓ x).blockVarsN (j x)).length ∧
      ∀ σ : Fin (ℓ x).2.length → Bool,
        ((B x (j x + 1)).inv * (Matrix.diagonal ((F x).diag (j x) σ) * (B x (j x)).mat)) h k =
          tabFun ((ℓ x).blockVarsN (j x)).length (tv x k h)
            ((Layout.blockVars ((ℓ x).blk (hℓ x)) ⟨j x, hj x⟩).map σ))
    {k : (x : α) → Fin (B x (j x)).rank} {kN : α → ℕ} (hkN : ∀ x, (k x : ℕ) = kN x)
    (htest : PolyTime fun q : α × List Bool =>
      (P.twoTest.gen (F q.1) (G q.1) (B q.1) (Bd q.1) (j q.1) (k q.1)
        (Literals.assignOfLits ((ℓ q.1).blockVarsN (j q.1)) q.2 ∘ Fin.val)).map
          (FStep.map Fin.val))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hgEp : PolyTime gE) (hjp : PolyTime j)
    (htvp : PolyTime fun q : α × ℕ × ℕ => tv q.1 q.2.1 q.2.2) (hkNp : PolyTime kN) :
    PolyTime fun x =>
      (P.twoTrans.gen (F x) (G x) (B x) (Bd x) (j x) (hj x) (k x)).map (FStep.map Fin.val) := by
  set Y : α → List ℕ := fun x => (ℓ x).blockVarsN (j x) with hYdef
  have hnd : ∀ x, ((ℓ x).blockVarsN (j x)).Nodup := fun x => List.nodup_range.filter _
  have hp₀ : PolyTime fun x => p x (j x) :=
    PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  have hp₁ : PolyTime fun x => p x (j x + 1) :=
    PolyTime.comp (g := fun x => (x, j x + 1)) hpp (by fun_prop)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hj₁ := polyTime_fst (β := ℕ) hjp
  have hgE₁ := polyTime_fst (β := ℕ) hgEp
  have hp₁₁ := polyTime_fst (β := ℕ) hp₁
  have hkN₁ := polyTime_fst (β := ℕ) hkNp
  have hrank : ∀ x, (B x (j x + 1)).rank = (p x (j x + 1)).1.length := fun x =>
    (hp x _).rank_eq
  have hXs : ∀ x, (Layout.blockVars ((ℓ x).blk (hℓ x)) ⟨j x, hj x⟩).map Fin.val =
      (ℓ x).blockVarsN (j x) := fun x => LView.map_blockVars _ _ _
  -- the partial assignment of a case, on the numbers
  let ρ' : α → (ℕ → Bool) → ℕ → Option Bool := fun x a' w =>
    if w < (ℓ x).2.length ∧ (ℓ x).2.getD w 0 = j x then some (a' w) else none
  have hρ : ∀ x (a' : ℕ → Bool) (w : Fin (ℓ x).2.length),
      (if (ℓ x).blk (hℓ x) w = ⟨j x, hj x⟩ then some ((a' ∘ Fin.val) w) else none) =
        ρ' x a' w := fun x a' w => by
    have hg : (ℓ x).2.getD w 0 = (ℓ x).2[w.1] := by simp [List.getD_eq_getElem?_getD]
    have e : ((ℓ x).blk (hℓ x) w = ⟨j x, hj x⟩) ↔ (ℓ x).2[w.1] = j x := by
      simp [LView.blk, Fin.ext_iff]
    simp only [ρ', hg, w.2, true_and]
    by_cases hw : (ℓ x).2[w.1] = j x
    · simp [hw, e.2 hw]
    · simp [hw, mt e.1 hw]
  let r : α → List Bool → PView := fun x bs => (List.range (ℓ x).2.length).map fun w =>
    (decide ((ℓ x).2.getD w 0 = j x), Literals.assignOfLits (Y x) bs w)
  have hr : PolyTime fun q : α × List Bool => r q.1 q.2 := by
    have := polyTime_assignOfLits (Y := fun q : (α × List Bool) × ℕ => Y q.1.1)
      (bs := fun q => q.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
    simp only [r]
    fun_prop
  have hρr : ∀ x bs w, ρ' x (Literals.assignOfLits (Y x) bs) w = (r x bs).get w := by
    intro x bs w
    by_cases hw : w < (ℓ x).2.length
    · by_cases hb : (ℓ x).2[w]?.getD 0 = j x
      · simp [ρ', r, PView.get, hw, List.getD_eq_getElem?_getD]
      · simp [ρ', r, PView.get, hw, List.getD_eq_getElem?_getD]
    · have hn : (r x bs)[w]? = none := List.getElem?_eq_none (by simpa [r] using hw)
      simp [ρ', PView.get, hw, List.getD_eq_getElem?_getD, hn]
  -- the bound of the case split
  let N : α → ℕ := fun x => (((vs x).getD 0 (0, [])).2.getD (j x) []).length
  have hN : PolyTime N := by simp only [N]; fun_prop
  have hXN : ∀ x, 2 ^ (Y x).length ≤ N x := by
    intro x
    have hcard := (B x (j x)).rank_le_card
    have hpos : 0 < (enum (ι x)).length := by
      rw [length_enum]
      have := (k x).isLt
      omega
    have h0 : (enum (ι x))[0]? = some (enum (ι x))[0] := List.getElem?_eq_getElem hpos
    have hview := view_eq_getD (0, []) (hvs x) h0
    have hT := ((hv x (enum (ι x))[0]).2 ⟨j x, hj x⟩).1
    simp only at hT
    simp only [N, ← hview, hT]
    exact le_rfl
  -- the families
  have hgk : PolyTime fun x => ofExpr (((G x).toExpr.restrict (Layout.prefixAssign
      ((ℓ x).blk (hℓ x)) (j x) ((B x (j x)).pre (k x)))).rename Fin.val) := by
    refine (show PolyTime fun x => restrictN 3 (prefixPView (ℓ x) (j x)
        ((p x (j x)).1.getD (kN x) [])) (gE x) by fun_prop).congr fun x => ?_
    rw [ofExpr_rename, img_restrict_prefix, (hp x (j x)).pre_row, hkN, hgE]
  have hgy : PolyTime fun q : α × ℕ => ofExpr (posF (enum (Fin (B q.1 (j q.1 + 1)).rank))
      (fun h => ((G q.1).toExpr.restrict (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1))
        (j q.1 + 1) ((B q.1 (j q.1 + 1)).pre h))).rename Fin.val) (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (j q.1 + 1)).1.length then
        restrictN 3 (prefixPView (ℓ q.1) (j q.1 + 1) ((p q.1 (j q.1 + 1)).1.getD q.2 []))
          (gE q.1) else FExpr.const 0 by fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => restrictN 3 (prefixPView (ℓ q.1) (j q.1 + 1)
        ((p q.1 (j q.1 + 1)).1.getD a [])) (gE q.1))
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, img_restrict_prefix, (hp _ _).pre_row, hgE]),
      List.length_finRange, hrank]
    rfl
  have hE : PolyTime fun q : α × ℕ => ofExpr (posF (enum (Fin (B q.1 (j q.1 + 1)).rank))
      (fun h => ((F q.1).transTab (hj q.1) (B q.1 (j q.1)) (B q.1 (j q.1 + 1)) (k q.1)
        h).rename Fin.val) (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (j q.1 + 1)).1.length then
        FExpr.tab ((ℓ q.1).blockVarsN (j q.1)) (tv q.1 (kN q.1) q.2) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => FExpr.tab ((ℓ q.1).blockVarsN (j q.1)) (tv q.1 (kN q.1) a))
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, img_transTab _ (hj q.1) _ _ _ _ (htv q.1 _ _).1 (htv q.1 _ _).2,
          hkN]), List.length_finRange, hrank]
    rfl
  have he : PolyTime fun q : (α × List Bool) × ℕ =>
      posF (enum (Fin (B q.1.1 (j q.1.1 + 1)).rank))
        (fun h => ((B q.1.1 (j q.1.1 + 1)).inv * (Matrix.diagonal ((F q.1.1).diag (j q.1.1)
          (Literals.assignOfLits (Y q.1.1) q.1.2 ∘ Fin.val)) * (B q.1.1 (j q.1.1)).mat)) h
            (k q.1.1)) 0 q.2 := by
    have hA := polyTime_assignOfLits (Y := fun q : ((α × List Bool) × ℕ) × ℕ => Y q.1.1.1)
      (bs := fun q => q.1.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
    have hbv : PolyTime fun q : (α × List Bool) × ℕ =>
        ((ℓ q.1.1).blockVarsN (j q.1.1)).map (Literals.assignOfLits (Y q.1.1) q.1.2) := by
      fun_prop
    refine (show PolyTime fun q : (α × List Bool) × ℕ =>
        if q.2 < (p q.1.1 (j q.1.1 + 1)).1.length then
          tabAt ((ℓ q.1.1).blockVarsN (j q.1.1)).length (tv q.1.1 (kN q.1.1) q.2)
            (((ℓ q.1.1).blockVarsN (j q.1.1)).map (Literals.assignOfLits (Y q.1.1) q.1.2))
        else 0 by fun_prop).congr fun q => ?_
    rw [enum_fin, posF_eq_ite (G := fun a =>
        tabAt ((ℓ q.1.1).blockVarsN (j q.1.1)).length (tv q.1.1 (kN q.1.1) a)
          (((ℓ q.1.1).blockVarsN (j q.1.1)).map (Literals.assignOfLits (Y q.1.1) q.1.2)))
      (fun a ha => by
      simp only [List.getElem_finRange, Fin.cast_mk]
      rw [(htv q.1.1 _ _).2, ← hkN, ← List.map_map, hXs]
      refine (tabAt_eq (htv q.1.1 _ _).1 ?_).symm
      simp), List.length_finRange, hrank]
  have hπ : PolyTime fun q : α × List Bool =>
      (P.twoTest.gen (F q.1) (G q.1) (B q.1) (Bd q.1) (j q.1) (k q.1)
        (Literals.assignOfLits (Y q.1) q.2 ∘ Fin.val)).map (FStep.map Fin.val) := htest
  refine (Lin.L.twoTransCases.gen_polyTime 3
    (Xs := fun x => (ℓ x).blockVarsN (j x)) (Y := Y)
    (l := fun x => List.range (enum (Fin (B x (j x + 1)).rank)).length)
    (Δ' := fun x => (B x (j x + 1)).den)
    (gk := fun x => ((G x).toExpr.restrict (Layout.prefixAssign ((ℓ x).blk (hℓ x)) (j x)
      ((B x (j x)).pre (k x)))).rename Fin.val)
    (ρ := ρ') (r := r)
    (gy := fun x => posF (enum (Fin (B x (j x + 1)).rank))
      (fun h => ((G x).toExpr.restrict (Layout.prefixAssign ((ℓ x).blk (hℓ x))
        (j x + 1) ((B x (j x + 1)).pre h))).rename Fin.val) (.const 0))
    (E := fun x => posF (enum (Fin (B x (j x + 1)).rank))
      (fun h => ((F x).transTab (hj x) (B x (j x)) (B x (j x + 1)) (k x) h).rename Fin.val)
      (.const 0))
    (e := fun x a' => posF (enum (Fin (B x (j x + 1)).rank))
      (fun h => ((B x (j x + 1)).inv * (Matrix.diagonal ((F x).diag (j x) (a' ∘ Fin.val)) *
        (B x (j x)).mat)) h (k x)) 0)
    (πt := fun x a' => (P.twoTest.gen (F x) (G x) (B x) (Bd x) (j x) (k x)
      (a' ∘ Fin.val)).map (FStep.map Fin.val)) (N := N)
    (by fun_prop) (by fun_prop) (fun x => ((hnd x).dedup).symm)
    ((show PolyTime fun x => List.range (p x (j x + 1)).1.length by fun_prop).congr fun x => by
      rw [enum_fin, List.length_finRange, hrank])
    ((show PolyTime fun x => (p x (j x + 1)).2.1 by fun_prop).congr fun x =>
      ((hp x _).2.1).symm)
    hgk (fun x => by
      rw [Expr.opDepth_rename, Literals.opDepth_restrict]
      exact (G x).opDepth_toExpr_le) hgy hE hr hρr he hπ hN hXN).congr fun x => ?_
  unfold P.twoTrans.gen
  rw [Lin.L.twoTransCases_pos Fin.val_injective _ _ _ _ _ (ρ' x) (fun a' w => hρ x a' w), hXs]

end CertsG

end BlockProduct

end TC0SubExp
