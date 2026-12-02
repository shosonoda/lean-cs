import TC0SubExp.Uniform.Cert.CommonFlat
import TC0SubExp.Uniform.Cert.CommonLinCert
import TC0SubExp.Uniform.Cert.ViewBasis
import TC0SubExp.Uniform.Cert.Erase

/-!
# Certificates of the generators of the flattened prefix identities (stage U5, parts M)

The generators of `Uniform/Cert/CommonFlat.lean` take typed data (a block product `F` over the
variables `Fin n` of a layout view, a family of prefix bases); their certificates are about
the erased lists `π.map (FStep.map Fin.val)` as functions of first-order data through the
views (`Uniform/Cert/{View,ViewOps,ViewBasis}.lean`):

* the layout view `ℓ x` (with `(ℓ x).OK`), and the terms through `TermIs`: a view `a x` of the
  term used, or a view `v x i` of every term with the first-order list `vs x` of the views in
  the enumeration of the terms;
* the prefix bases through `PBIs`: a view `p x j` of the basis of length `j`;
* numbers (levels, indices of terms) as natural numbers with an equation.

The proof: `erase_simp` with the generator, its pack and the
image equations of the views, a second `simp only` with the reindexing lemmas, `fun_prop`.

A generator that calls a box (a generator certified at a coded type of variables and at the
index type `ℕ`) is erased through **transport lemmas**: the recursive generators of the list
layer commute with an injective renaming of the variables (`Cert.*.gen_map`: `big_append`,
`big_insert`, `big_flatten`, `big_perm`, `big_comm`, `Example.mul_sum`, `Example.sum_mul`),
and the boxes of the abstract step commute with renaming and with a reindexing of the terms
(`Certified.Lin.L.*.gen_transport`). The terms are then indexed by their positions in the
enumeration (`termAt`), and the certificate of the box at `ℕ` applies (`flat_step`).

Certified here: `flat_rec`, `flat_hyp`, `flat_base`, `flat_tt`, `flat_step`. Not yet:
`flat_levels`, `flat_line`, `stated_of_flat` (see the notes).
-/

namespace TC0SubExp

/-! ### Naturality of the generators of the list layer -/

namespace Cert

open CertFO

section Naturality

variable {V W : Type} [DecidableEq V] [DecidableEq W]



@[blueprint "uni:nat-example-l-mulsum-genr-map"
  (statement := /-- The generator on the reversed list commutes with the renaming of the variables.
    -/)]
theorem Example.L.mulSum.genR_map (f : V → W) (a : Expr V) :
    ∀ r : List (Expr V), (Example.L.mulSum.genR a r).map (FStep.map f) =
      Example.L.mulSum.genR (a.rename f) (r.map (Expr.rename f))
  | [] => by
    simp only [Example.L.mulSum.genR, List.map_nil]
    erase_simp [Example.L.mulSum.base.pack, Example.L.mulZero.gen, Example.L.mulZero.pack,
      Example.L.eqZeroOfAddSelf.gen, Example.L.eqZeroOfAddSelf.pack, ofExpr_rename,
      Expr.rename, Expr.renameList_eq_map]
  | b :: r => by
    simp only [Example.L.mulSum.genR, List.map_cons]
    rw [← Example.L.mulSum.genR_map f a r]
    erase_simp [Example.L.mulSum.step.gen, Example.L.mulSum.step.pack, ofExpr_rename,
      Expr.rename, Expr.renameList_eq_map, List.map_reverse]




@[blueprint "uni:nat-lists-l-bigappend-genr-map"
  (statement := /-- The generator on the reversed list commutes with the renaming of the variables.
    -/)]
theorem Lists.L.bigAppend.genR_map (f : V → W) (k : Lists.Kind) (Γ : List (Atom V))
    (as : List (Expr V)) :
    ∀ r : List (Expr V), (Lists.L.bigAppend.genR k Γ as r).map (FStep.map f) =
      Lists.L.bigAppend.genR k (Γ.map (Atom.rename f)) (as.map (Expr.rename f))
        (r.map (Expr.rename f))
  | [] => by
    cases k <;>
    erase_simp [Lists.L.bigAppend.genR, Lists.L.bigAppend.base.pack, lcert_unfold,
      ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map]
  | b :: r => by
    simp only [Lists.L.bigAppend.genR, List.map_cons]
    rw [← Lists.L.bigAppend.genR_map f k Γ as r]
    cases k <;>
    erase_simp [Lists.L.bigAppend.step.gen, Lists.L.bigAppend.step.pack, lcert_unfold,
      ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map, List.map_reverse]

@[blueprint "uni:nat-lists-l-bigappend-gen-map"
  (statement := /-- The generator commutes with the renaming of the variables along an injective
    map. -/)]
theorem Lists.L.bigAppend.gen_map (f : V → W) (k : Lists.Kind) (Γ : List (Atom V))
    (as bs : List (Expr V)) :
    (Lists.L.bigAppend.gen k Γ as bs).map (FStep.map f) =
      Lists.L.bigAppend.gen k (Γ.map (Atom.rename f)) (as.map (Expr.rename f))
        (bs.map (Expr.rename f)) := by
  rw [Lists.L.bigAppend.gen, Lists.L.bigAppend.genR_map, Lists.L.bigAppend.gen,
    List.map_reverse]

@[blueprint "uni:nat-lists-l-bigflatten-genr-map"
  (statement := /-- The generator on the reversed list commutes with the renaming of the variables.
    -/)]
theorem Lists.L.bigFlatten.genR_map (f : V → W) (k : Lists.Kind) (Γ : List (Atom V)) :
    ∀ r : List (List (Expr V)), (Lists.L.bigFlatten.genR k Γ r).map (FStep.map f) =
      Lists.L.bigFlatten.genR k (Γ.map (Atom.rename f)) (r.map (List.map (Expr.rename f)))
  | [] => by
    cases k <;>
    erase_simp [Lists.L.bigFlatten.genR, Lists.Kind.big, ofExpr_rename, ofAtom_rename,
      Expr.rename, Expr.renameList_eq_map]
  | l :: r => by
    simp only [Lists.L.bigFlatten.genR, List.map_cons]
    rw [← Lists.L.bigFlatten.genR_map f k Γ r]
    cases k <;>
    erase_simp [Lists.L.bigFlatten.step.gen, Lists.L.bigFlatten.step.pack, lcert_unfold,
      Lists.L.bigAppend.gen_map, ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map,
      List.map_reverse, List.map_flatten]




@[blueprint "uni:nat-lists-l-biginsert-genr-map"
  (statement := /-- The generator on the reversed list commutes with the renaming of the variables.
    -/)]
theorem Lists.L.bigInsert.genR_map (f : V → W) (k : Lists.Kind) (Γ : List (Atom V))
    (as : List (Expr V)) (a : Expr V) :
    ∀ r : List (Expr V), (Lists.L.bigInsert.genR k Γ as a r).map (FStep.map f) =
      Lists.L.bigInsert.genR k (Γ.map (Atom.rename f)) (as.map (Expr.rename f)) (a.rename f)
        (r.map (Expr.rename f))
  | [] => by
    cases k <;>
    erase_simp [Lists.L.bigInsert.genR, Lists.L.bigInsert.base.pack, lcert_unfold,
      ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map]
  | b :: r => by
    simp only [Lists.L.bigInsert.genR, List.map_cons]
    rw [← Lists.L.bigInsert.genR_map f k Γ as a r]
    cases k <;>
    erase_simp [Lists.L.bigInsert.step.gen, Lists.L.bigInsert.step.pack, lcert_unfold,
      Lists.L.bigAppend.gen_map, ofExpr_rename, ofAtom_rename, Expr.rename,
      Expr.renameList_eq_map, List.map_reverse, List.map_flatten]

@[blueprint "uni:nat-list-map-inj"
  (statement := /-- A map is injective on lists if it is injective on their entries. -/)]
theorem list_map_inj' {α β : Type} {g : α → β} : ∀ (l l' : List α),
    (∀ e ∈ l, ∀ e', g e = g e' → e = e') → l.map g = l'.map g → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | e :: l, e' :: l', H, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [H e (by simp) e' h.1, list_map_inj' l l' (fun x hx => H x (by simp [hx])) h.2]

omit [DecidableEq V] [DecidableEq W] in
@[blueprint "uni:nat-fexpr-map-inj"
  (statement := /-- The renaming of first-order expressions along an injective map is injective.
    -/)]
theorem FExpr.map_inj {f : V → W} (hf : Function.Injective f) :
    ∀ (a b : FExpr V), a.map f = b.map f → a = b := by
  intro a
  induction a with
  | const c => intro b h; cases b <;> simp_all [FExpr.map]
  | tab xs vals => intro b h; cases b <;> simp_all [FExpr.map, List.map_inj_right hf]
  | neg a ih =>
    intro b h
    cases b <;> simp only [FExpr.map, reduceCtorEq, FExpr.neg.injEq] at h ⊢
    exact ih _ h
  | add a a' ih ih' =>
    intro b h
    cases b <;> simp only [FExpr.map, reduceCtorEq, FExpr.add.injEq] at h ⊢
    exact ⟨ih _ h.1, ih' _ h.2⟩
  | mul a a' ih ih' =>
    intro b h
    cases b <;> simp only [FExpr.map, reduceCtorEq, FExpr.mul.injEq] at h ⊢
    exact ⟨ih _ h.1, ih' _ h.2⟩
  | sum es ih =>
    intro b h
    cases b <;> simp only [FExpr.map, reduceCtorEq, FExpr.sum.injEq, FExpr.mapList_eq_map]
      at h ⊢
    exact list_map_inj' _ _ ih h
  | prod es ih =>
    intro b h
    cases b <;> simp only [FExpr.map, reduceCtorEq, FExpr.prod.injEq, FExpr.mapList_eq_map]
      at h ⊢
    exact list_map_inj' _ _ ih h

@[blueprint "uni:nat-lists-l-biginsert-gen-map"
  (statement := /-- The generator commutes with the renaming of the variables along an injective
    map. -/)]
theorem Lists.L.bigInsert.gen_map (f : V → W) (k : Lists.Kind) (Γ : List (Atom V))
    (as : List (Expr V)) (a : Expr V) (bs : List (Expr V)) :
    (Lists.L.bigInsert.gen k Γ as a bs).map (FStep.map f) =
      Lists.L.bigInsert.gen k (Γ.map (Atom.rename f)) (as.map (Expr.rename f)) (a.rename f)
        (bs.map (Expr.rename f)) := by
  rw [Lists.L.bigInsert.gen, Lists.L.bigInsert.genR_map, Lists.L.bigInsert.gen,
    List.map_reverse]

@[blueprint "uni:nat-lists-l-bigperm-idx-map"
  (statement := /-- The split position of the permutation rule is invariant under an injective
    renaming. -/)]
theorem Lists.L.bigPerm.idx_map {f : V → W} (hf : Function.Injective f) (a : Expr V)
    (bs : List (Expr V)) :
    Lists.L.bigPerm.idx (a.rename f) (bs.map (Expr.rename f)) = Lists.L.bigPerm.idx a bs := by
  simp only [Lists.L.bigPerm.idx, List.findIdx_map, Function.comp_def, ofExpr_rename]
  congr 1
  funext b
  exact decide_eq_decide.2 ⟨FExpr.map_inj hf _ _, congrArg _⟩

@[blueprint "uni:nat-lists-l-bigperm-genn-map"
  (statement := /-- The generator of the permutation rule on normal forms commutes with an
    injective renaming. -/)]
theorem Lists.L.bigPerm.genN_map {f : V → W} (hf : Function.Injective f) (k : Lists.Kind)
    (Γ : List (Atom V)) :
    ∀ r bs : List (Expr V), (Lists.L.bigPerm.genN k Γ r bs).map (FStep.map f) =
      Lists.L.bigPerm.genN k (Γ.map (Atom.rename f)) (r.map (Expr.rename f))
        (bs.map (Expr.rename f))
  | [], bs => by
    cases k <;>
    erase_simp [Lists.L.bigPerm.genN, lcert_unfold, ofExpr_rename, ofAtom_rename, Expr.rename,
      Expr.renameList_eq_map]
  | a :: r, bs => by
    simp only [Lists.L.bigPerm.genN, List.map_cons, Lists.L.bigPerm.idx_map hf,
      ← List.map_take, ← List.map_drop, ← List.map_append]
    rw [← Lists.L.bigPerm.genN_map hf k Γ r]
    cases k <;>
    erase_simp [Lists.L.bigPerm.step.gen, Lists.L.bigPerm.step.pack, lcert_unfold,
      Lists.L.bigInsert.gen_map, ofExpr_rename, ofAtom_rename, Expr.rename,
      Expr.renameList_eq_map, List.map_reverse, List.map_flatten]

omit [DecidableEq V] [DecidableEq W] in
@[blueprint "uni:nat-fexpr-toexpr-map"
  (statement := /-- The translation of a renamed first-order expression is the renamed translation.
    -/)]
theorem FExpr.toExpr_map' (θ : V → W) (e : FExpr V) : (e.map θ).toExpr = e.toExpr.rename θ := by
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

omit [DecidableEq V] [DecidableEq W] in
@[blueprint "uni:nat-nf-rename"
  (statement := /-- The normal form of a renamed expression is the renamed normal form. -/)]
theorem nf_rename (f : V → W) (e : Expr V) : nf (e.rename f) = (nf e).rename f := by
  rw [nf, nf, ofExpr_rename, FExpr.toExpr_map']

@[blueprint "uni:nat-lists-l-bigperm-gen-map"
  (statement := /-- The generator commutes with the renaming of the variables along an injective
    map. -/)]
theorem Lists.L.bigPerm.gen_map {f : V → W} (hf : Function.Injective f) (k : Lists.Kind)
    (Γ : List (Atom V)) (as bs : List (Expr V)) :
    (Lists.L.bigPerm.gen k Γ as bs).map (FStep.map f) =
      Lists.L.bigPerm.gen k (Γ.map (Atom.rename f)) (as.map (Expr.rename f))
        (bs.map (Expr.rename f)) := by
  simp only [Lists.L.bigPerm.gen, Lists.L.bigPerm.genN_map hf, List.map_reverse, List.map_map,
    Function.comp_def, nf_rename]

@[blueprint "uni:nat-lists-l-bigflatten-gen-map"
  (statement := /-- The generator commutes with the renaming of the variables along an injective
    map. -/)]
theorem Lists.L.bigFlatten.gen_map (f : V → W) (k : Lists.Kind) (Γ : List (Atom V))
    (ls : List (List (Expr V))) :
    (Lists.L.bigFlatten.gen k Γ ls).map (FStep.map f) =
      Lists.L.bigFlatten.gen k (Γ.map (Atom.rename f)) (ls.map (List.map (Expr.rename f))) := by
  rw [Lists.L.bigFlatten.gen, Lists.L.bigFlatten.genR_map, Lists.L.bigFlatten.gen,
    List.map_reverse]

@[blueprint "uni:nat-lists-l-bigcomm-gen-map"
  (statement := /-- The generator commutes with the renaming of the variables along an injective
    map. -/)]
theorem Lists.L.bigComm.gen_map {f : V → W} (hf : Function.Injective f) (k : Lists.Kind)
    {ι κ : Type} (Γ : List (Atom V)) (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) :
    (Lists.L.bigComm.gen k Γ l₁ l₂ a).map (FStep.map f) =
      Lists.L.bigComm.gen k (Γ.map (Atom.rename f)) l₁ l₂ (fun i j => (a i j).rename f) := by
  cases k <;>
  erase_simp [Lists.L.bigComm.gen, Lists.L.bigComm.pack, lcert_unfold,
    Lists.L.bigFlatten.gen_map, Lists.L.bigPerm.gen_map hf, ofExpr_rename, ofAtom_rename,
    Expr.rename, Expr.renameList_eq_map, List.map_reverse, List.map_flatten]

@[blueprint "uni:nat-example-l-mulsum-gen-map"
  (statement := /-- The generator commutes with the renaming of the variables along an injective
    map. -/)]
theorem Example.L.mulSum.gen_map (f : V → W) (a : Expr V) (bs : List (Expr V)) :
    (Example.L.mulSum.gen a bs).map (FStep.map f) =
      Example.L.mulSum.gen (a.rename f) (bs.map (Expr.rename f)) := by
  rw [Example.L.mulSum.gen, Example.L.mulSum.genR_map, Example.L.mulSum.gen, List.map_reverse]

@[blueprint "uni:nat-example-l-summul-gen-map"
  (statement := /-- The generator commutes with the renaming of the variables along an injective
    map. -/)]
theorem Example.L.sumMul.gen_map (f : V → W) (as : List (Expr V)) (b : Expr V) :
    (Example.L.sumMul.gen as b).map (FStep.map f) =
      Example.L.sumMul.gen (as.map (Expr.rename f)) (b.rename f) := by
  erase_simp [Example.L.sumMul.gen, Example.L.sumMul.pack, lcert_unfold,
    Example.L.mulSum.gen_map, ofExpr_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:nat-l-sumcomm-gen-map"
  (statement := /-- The generator commutes with the renaming of the variables along an injective
    map. -/)]
theorem L.sumComm.gen_map {f : V → W} (hf : Function.Injective f)
    {ι κ : Type} (Γ : List (Atom V)) (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) :
    (L.sumComm.gen Γ l₁ l₂ a).map (FStep.map f) =
      L.sumComm.gen (Γ.map (Atom.rename f)) l₁ l₂ (fun i j => (a i j).rename f) := by
  rw [L.sumComm.gen, Lists.L.bigComm.gen_map hf, L.sumComm.gen]

omit [DecidableEq W] in
@[blueprint "uni:nat-l-sumcomm-gen-reindex"
  (statement := /-- Reindexing the index lists of the rule along maps reindexes its families. -/)]
theorem L.sumComm.gen_reindex {α β κ μ : Type} (e₁ : κ → α) (e₂ : μ → β) (Γ : List (Atom V))
    (ks : List κ) (ms : List μ) (a : α → β → Expr V) :
    L.sumComm.gen Γ (ks.map e₁) (ms.map e₂) a =
      L.sumComm.gen Γ ks ms (fun k m => a (e₁ k) (e₂ m)) := by
  simp only [L.sumComm.gen, Lists.L.bigComm.gen, Lists.L.bigComm.pack, List.map_map,
    Function.comp_def]

end Naturality

end Cert

/-! ### Transport of the generators of the abstract step -/

namespace Certified

open Cert CertFO

section Transport

variable {V W : Type} [DecidableEq V] [DecidableEq W]

@[blueprint "uni:nat-lin-l-mulsumassoc-gen-transport"
  (statement := /-- Transport of the generator: renaming of the variables along an injection and
    reindexing of the indices along a map. -/)]
theorem Lin.L.mulSumAssoc.gen_transport {f : V → W} {ι κ : Type} (e : κ → ι)
    (Γ : List (Atom V)) (ks : List κ) (a : Expr V) (b x : ι → Expr V) :
    (Lin.L.mulSumAssoc.gen Γ (ks.map e) a b x).map (FStep.map f) =
      Lin.L.mulSumAssoc.gen (Γ.map (Atom.rename f)) ks (a.rename f)
        (fun k => (b (e k)).rename f) (fun k => (x (e k)).rename f) := by
  erase_simp [Lin.L.mulSumAssoc.gen, Lin.L.mulSumAssoc.pack, lcert_unfold,
    Cert.Example.L.mulSum.gen_map, ofExpr_rename, ofAtom_rename, Expr.rename,
    Expr.renameList_eq_map]

@[blueprint "uni:nat-lin-l-summulsumassoc-gen-transport"
  (statement := /-- Transport of the generator: renaming of the variables along an injection and
    reindexing of the indices along a map. -/)]
theorem Lin.L.sumMulSumAssoc.gen_transport {f : V → W} (hf : Function.Injective f)
    {α β κ μ : Type} (e₁ : κ → α) (e₂ : μ → β) (Γ : List (Atom V)) (ks : List κ)
    (ms : List μ) (a : α → Expr V) (b : α → β → Expr V) (x : β → Expr V) :
    (Lin.L.sumMulSumAssoc.gen Γ (ks.map e₁) (ms.map e₂) a b x).map (FStep.map f) =
      Lin.L.sumMulSumAssoc.gen (Γ.map (Atom.rename f)) ks ms (fun k => (a (e₁ k)).rename f)
        (fun k m => (b (e₁ k) (e₂ m)).rename f) (fun m => (x (e₂ m)).rename f) := by
  erase_simp [Lin.L.sumMulSumAssoc.gen, Lin.L.sumMulSumAssoc.pack, lcert_unfold,
    Lin.L.mulSumAssoc.gen_transport, Cert.L.sumComm.gen_map hf, Cert.Example.L.sumMul.gen_map,
    Cert.L.sumComm.gen_reindex,
    ofExpr_rename, ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:nat-lin-l-basisstepleft-gen-transport"
  (statement := /-- Transport of the generator: renaming of the variables along an injection and
    reindexing of the indices along a map. -/)]
theorem Lin.L.basisStepLeft.gen_transport {f : V → W} {ι κ : Type} (e : κ → ι) (ks : List κ)
    (Δ Δ' : ℤ) (P P' : ι → ι → ℤ)
    (Vx Vx' T : ι → Expr V) (πA πI : ι → List (FStep V)) (πT : ι → ι → List (FStep V))
    (k : κ) :
    (Lin.L.basisStepLeft.gen (ks.map e) Δ Δ' P P' Vx Vx' T πA πI πT (e k)).map
        (FStep.map f) =
      Lin.L.basisStepLeft.gen ks Δ Δ' (fun a b => P (e a) (e b)) (fun a b => P' (e a) (e b))
        (fun a => (Vx (e a)).rename f) (fun a => (Vx' (e a)).rename f)
        (fun a => (T (e a)).rename f) (fun a => (πA (e a)).map (FStep.map f))
        (fun a => (πI (e a)).map (FStep.map f))
        (fun a b => (πT (e a) (e b)).map (FStep.map f)) k := by
  erase_simp [Lin.L.basisStepLeft.gen, Lin.L.basisStepLeft.pack, lcert_unfold,
    Lin.L.mulSumAssoc.gen_transport, ofExpr_rename, ofAtom_rename, Expr.rename,
    Expr.renameList_eq_map]

@[blueprint "uni:nat-lin-l-basisstepmid-gen-transport"
  (statement := /-- Transport of the generator: renaming of the variables along an injection and
    reindexing of the indices along a map. -/)]
theorem Lin.L.basisStepMid.gen_transport {f : V → W} (hf : Function.Injective f)
    {ι κ : Type} (e : κ → ι) (ks : List κ) (Δ : ℤ) (P P' : ι → ι → ℤ) (Vx T : ι → Expr V)
    (πI : ι → List (FStep V)) (k : κ) :
    (Lin.L.basisStepMid.gen (ks.map e) Δ P P' Vx T πI (e k)).map (FStep.map f) =
      Lin.L.basisStepMid.gen ks Δ (fun a b => P (e a) (e b)) (fun a b => P' (e a) (e b))
        (fun a => (Vx (e a)).rename f) (fun a => (T (e a)).rename f)
        (fun a => (πI (e a)).map (FStep.map f)) k := by
  erase_simp [Lin.L.basisStepMid.gen, Lin.L.basisStepMid.pack, lcert_unfold,
    Lin.L.mulSumAssoc.gen_transport, Lin.L.sumMulSumAssoc.gen_transport hf, ofExpr_rename,
    ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:nat-lin-l-basisstepright-gen-transport"
  (statement := /-- Transport of the generator: renaming of the variables along an injection and
    reindexing of the indices along a map. -/)]
theorem Lin.L.basisStepRight.gen_transport {f : V → W} {ι κ : Type} (e : κ → ι)
    (ks : List κ) (Δ : ℤ) (P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V)
    (πA : ι → List (FStep V)) (k : κ) :
    (Lin.L.basisStepRight.gen (ks.map e) Δ P' Vx Vx' T πA (e k)).map (FStep.map f) =
      Lin.L.basisStepRight.gen ks Δ (fun a b => P' (e a) (e b))
        (fun a => (Vx (e a)).rename f) (fun a => (Vx' (e a)).rename f)
        (fun a => (T (e a)).rename f) (fun a => (πA (e a)).map (FStep.map f)) k := by
  erase_simp [Lin.L.basisStepRight.gen, Lin.L.basisStepRight.pack, lcert_unfold,
    Cert.Example.L.mulSum.gen_map, ofExpr_rename, ofAtom_rename, Expr.rename,
    Expr.renameList_eq_map]

@[blueprint "uni:nat-lin-l-basisstep-gen-transport"
  (statement := /-- Transport of the generator: renaming of the variables along an injection and
    reindexing of the indices along a map. -/)]
theorem Lin.L.basisStep.gen_transport {f : V → W} (hf : Function.Injective f) {ι κ : Type}
    (e : κ → ι) (ks : List κ) (Δ Δ' : ℤ) (P P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V)
    (πA πI : ι → List (FStep V)) (πT : ι → ι → List (FStep V)) (k : κ) :
    (Lin.L.basisStep.gen (ks.map e) Δ Δ' P P' Vx Vx' T πA πI πT (e k)).map (FStep.map f) =
      Lin.L.basisStep.gen ks Δ Δ' (fun a b => P (e a) (e b)) (fun a b => P' (e a) (e b))
        (fun a => (Vx (e a)).rename f) (fun a => (Vx' (e a)).rename f)
        (fun a => (T (e a)).rename f) (fun a => (πA (e a)).map (FStep.map f))
        (fun a => (πI (e a)).map (FStep.map f))
        (fun a b => (πT (e a) (e b)).map (FStep.map f)) k := by
  erase_simp [Lin.L.basisStep.gen, Lin.L.basisStep.pack, lcert_unfold,
    Lin.L.basisStepLeft.gen_transport, Lin.L.basisStepMid.gen_transport hf,
    Lin.L.basisStepRight.gen_transport, ofExpr_rename, ofAtom_rename, Expr.rename,
    Expr.renameList_eq_map]

end Transport

end Certified

namespace BlockProduct

open Certified Cert CertFO

/-- A map over the blocks `k < j` of `Fin L`, as a map over the numbers `k < j` (the form that
`fun_prop` reads; for any function of the blocks). -/
@[blueprint "uni:flat-map-filter-fin-range"
  (statement := /-- The map of a function $f$ of the blocks over the blocks $k<j$ of
    $\{0,\dots,L-1\}$ is the map over the numbers $k<j$, $k<L$, of $k\mapsto f(k)$. -/)]
theorem map_filter_finRange_lt_eq {β : Type*} [Inhabited β] (L j : ℕ) (f : Fin L → β) :
    ((List.finRange L).filter fun k : Fin L => decide ((k : ℕ) < j)).map f =
      ((List.range L).filter fun k => decide (k < j)).map
        fun k => if h : k < L then f ⟨k, h⟩ else default := by
  rw [← map_val_finRange, List.filter_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp [k.2]

/-! ### Views of the rows and of the terms read at a position of the enumeration -/

section Rows

variable {ℓ : LView} {h : ℓ.OK} {ι : Type*} [Fintype ι] [FinEnum ι] [DecidableEq ι]
  {F : BlockProduct (ℓ.blk h) ι} {j : ℕ} {B : F.PrefixBasis j} {p : PBView}

@[blueprint "uni:flat-pbis-proj-row"
  (statement := /-- If $i$ is the entry $n$ of the enumeration of the terms, the row $i$ of
    $P_j$ is the entry $n$ of the rows of the view of the basis. -/)]
theorem _root_.TC0SubExp.CertFO.PBIs.proj_row (hp : PBIs ℓ h F B p) {i : ι} {n : ℕ}
    (hi : (enum ι)[n]? = some i) :
    (enum ι).map (B.proj i) = p.2.2.2.getD n [] := by
  rw [← hp.2.2.2, List.getD_eq_getElem?_getD, List.getElem?_map, hi]
  rfl

@[blueprint "uni:flat-pbis-proj-entry"
  (statement := /-- The entry $(i,i')$ of $P_j$ is read from the view of the basis at the
    positions of $i$ and $i'$ in the enumeration of the terms. -/)]
theorem _root_.TC0SubExp.CertFO.PBIs.proj_entry (hp : PBIs ℓ h F B p) {i i' : ι} {n n' : ℕ}
    (hi : (enum ι)[n]? = some i) (hi' : (enum ι)[n']? = some i') :
    B.proj i i' = (p.2.2.2.getD n []).getD n' 0 := by
  rw [← hp.proj_row hi, List.getD_eq_getElem?_getD, List.getElem?_map, hi']
  rfl

@[blueprint "uni:flat-pbis-proj-col"
  (statement := /-- The column $i'$ of $P_j$, in the enumeration of the terms, is the list of
    the entries at the position of $i'$ of the rows of the view of the basis. -/)]
theorem _root_.TC0SubExp.CertFO.PBIs.proj_col (hp : PBIs ℓ h F B p) {i' : ι} {n' : ℕ}
    (hi' : (enum ι)[n']? = some i') :
    (enum ι).map (fun i'' => B.proj i'' i') = p.2.2.2.map fun r => r.getD n' 0 := by
  rw [← hp.2.2.2, List.map_map]
  refine List.map_congr_left fun i'' _ => ?_
  simp [List.getD_eq_getElem?_getD, hi']

end Rows

@[blueprint "uni:flat-view-eq-getd"
  (statement := /-- If $(v_i)_i$ in the enumeration of the terms is the list $vs$ and $i$ is
    the entry $n$ of the enumeration, then $v_i$ is the entry $n$ of $vs$. -/)]
theorem view_eq_getD {ι : Type*} [FinEnum ι] {β : Type*} {v : ι → β} {vs : List β} (d : β)
    (hvs : (enum ι).map v = vs) {i : ι} {n : ℕ} (hi : (enum ι)[n]? = some i) :
    v i = vs.getD n d := by
  rw [← hvs, List.getD_eq_getElem?_getD, List.getElem?_map, hi]
  rfl

@[blueprint "uni:flat-map-coord"
  (statement := /-- A sum $\sum_{i'}\underline{f_{i'}}\cdot V_{j,i'}$ over a list, as the
    first-order zip of the list of the constants with the list of the views. -/)]
theorem map_mul_vecOf {ι : Type*} (l : List ι) (ℓ : LView) (j : ℕ) (f : ι → ℤ)
    (v : ι → ℤ × List (List ℤ)) :
    l.map (fun i' => FExpr.mul (FExpr.const (f i')) (vecOf ℓ j (v i'))) =
      List.zipWith (fun c a => FExpr.mul (FExpr.const c) (vecOf ℓ j a)) (l.map f) (l.map v) := by
  rw [List.zipWith_map, List.zipWith_self]

@[blueprint "uni:flat-map-tt"
  (statement := /-- The right-hand side of a local truth table over a list, as a first-order
    zip of the lists of the constants and of the views. -/)]
theorem map_mul_tab {ι : Type*} (l : List ι) (xs : List ℕ) (j : ℕ) (f g : ι → ℤ)
    (v : ι → ℤ × List (List ℤ)) :
    l.map (fun i'' => FExpr.mul (FExpr.mul (FExpr.const (f i''))
      (FExpr.tab xs ((v i'').2.getD j []))) (FExpr.const (g i''))) =
      List.zipWith (fun c q => FExpr.mul (FExpr.mul (FExpr.const c)
        (FExpr.tab xs (q.1.2.getD j []))) (FExpr.const q.2)) (l.map f)
        (List.zip (l.map v) (l.map g)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons, ih]

/-! ### The terms at the positions of the enumeration -/

/-- The term at the position `k` of the enumeration, and the term `i` beyond its end. -/
@[blueprint "uni:flat-term-at"
  (statement := /-- The term at the position $k$ of the enumeration of the terms, and a given
    term $i$ for the positions beyond its end. -/)]
def termAt {ι : Type*} [FinEnum ι] (i : ι) (k : ℕ) : ι := (enum ι).getD k i

@[blueprint "uni:flat-enum-eq-map-term-at"
  (statement := /-- The enumeration of the terms is the map of the positions
    $0,\dots,|I|-1$ to the terms at these positions. -/)]
theorem enum_eq_map_termAt {ι : Type*} [FinEnum ι] (i : ι) :
    enum ι = (List.range (enum ι).length).map (termAt i) := by
  refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
  simp [termAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]

@[blueprint "uni:flat-term-at-idx"
  (statement := /-- If $i$ is at the position $n$, the term at the position $n$ is $i$. -/)]
theorem termAt_idx {ι : Type*} [FinEnum ι] {i : ι} {n : ℕ} (hi : (enum ι)[n]? = some i) :
    termAt i n = i := by
  simp [termAt, List.getD_eq_getElem?_getD, hi]

@[blueprint "uni:flat-term-at-pos"
  (statement := /-- The term at the position $k$ is at the position $k$ if $k<|I|$, and at the
    position $n$ of $i$ otherwise. -/)]
theorem getElem?_termAt {ι : Type*} [FinEnum ι] {i : ι} {n : ℕ} (hi : (enum ι)[n]? = some i)
    (k : ℕ) : (enum ι)[if k < (enum ι).length then k else n]? = some (termAt i k) := by
  by_cases hk : k < (enum ι).length
  · simp [hk, termAt, List.getD_eq_getElem?_getD]
  · simp [hk, termAt, List.getD_eq_getElem?_getD, hi]

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:flat-rec-gen-poly-time"
  (statement := /-- The erased generator of \texttt{flat\_rec} is polynomial-time in the
    layout view, the view of the term and the level: if the term $i$ of $F$ has the view
    $a$, the erased list is the axiom of a product with one more factor on the table terms of
    $a$ on the blocks $<j$ and on the block $j$. -/)]
theorem P.flatRec.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)} {i : (x : α) → ι x}
    {a : α → ℤ × List (List ℤ)} (hF : ∀ x, TermIs (ℓ x) (hℓ x) (F x) (i x) (a x))
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) (hℓp : PolyTime ℓ) (hap : PolyTime a)
    (hjp : PolyTime j) :
    PolyTime fun x => (P.flatRec.gen (F x) (hj x) (i x)).map (FStep.map Fin.val) := by
  erase_simp [P.flatRec.gen, P.flatRec.pack, img_tabExpr_termIs (hF _)]
  simp only [map_filter_finRange_lt_eq, dite_eq_ite]
  fun_prop

@[blueprint "uni:flat-hyp-gen-poly-time"
  (statement := /-- The erased generator of \texttt{flat\_hyp} is polynomial-time in the
    layout view, the views of the terms, the views of the prefix bases, the level and the
    position of the term: it is one hypothesis step on the first-order flattened identity. -/)]
theorem P.flatHyp.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} {i : (x : α) → ι x} {iN : α → ℕ} (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (hip : PolyTime iN) :
    PolyTime fun x => (P.flatHyp.gen (F x) (B x) (j x) (i x)).map (FStep.map Fin.val) := by
  erase_simp [P.flatHyp.gen, P.flatHyp.pack, Lin.L.hypEq.gen, Lin.L.hypEq.pack,
    fun x i j => img_vecExpr_termIs (hv x i) j]
  simp only [map_mul_vecOf, (hp _ _).proj_row (hi _), hvs, (hp _ _).2.1,
    view_eq_getD (0, []) (hvs _) (hi _)]
  have hp' : PolyTime fun x => p x (j x) :=
    PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  fun_prop

@[blueprint "uni:flat-base-gen-poly-time"
  (statement := /-- The erased generator of \texttt{flat\_base} is polynomial-time in the
    layout view, the views of the terms, the views of the prefix bases and the position of the
    term: one closed evaluation of the first-order flattened identity of level $0$. -/)]
theorem P.flatBase.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {i : (x : α) → ι x} {iN : α → ℕ} (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hip : PolyTime iN) :
    PolyTime fun x => (P.flatBase.gen (F x) (B x) (i x)).map (FStep.map Fin.val) := by
  erase_simp [P.flatBase.gen, P.flatBase.pack, flatJ, Lists.L.weaken.gen, Lists.L.weaken.pack,
    L.closedEq.gen, L.closedEq.pack, fun x i j => img_vecExpr_termIs (hv x i) j]
  simp only [map_mul_vecOf, (hp _ _).proj_row (hi _), hvs, (hp _ _).2.1,
    view_eq_getD (0, []) (hvs _) (hi _)]
  have hp' : PolyTime fun x => p x 0 :=
    PolyTime.comp (g := fun x => (x, 0)) hpp (by fun_prop)
  fun_prop

@[blueprint "uni:flat-tt-gen-poly-time"
  (statement := /-- The erased generator of \texttt{flat\_tt} is polynomial-time in the layout
    view, the views of the terms, the views of the prefix bases, the level and the positions
    of the two terms: one truth-table axiom on the variables of the block $j$. -/)]
theorem P.flatTt.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {i i' : (x : α) → ι x} {iN i'N : α → ℕ}
    (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hi' : ∀ x, (enum (ι x))[i'N x]? = some (i' x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (hip : PolyTime iN) (hi'p : PolyTime i'N) :
    PolyTime fun x =>
      (P.flatTt.gen (F x) (B x) (j x) (hj x) (i x) (i' x)).map (FStep.map Fin.val) := by
  erase_simp [P.flatTt.gen, P.flatTt.pack, L.ttEq.gen, L.ttEq.pack,
    fun x i k => img_tabExpr_termIs (hv x i) k, LView.map_blockVars]
  simp only [map_mul_tab, (hp _ _).proj_row (hi _), (hp _ _).proj_col (hi' _),
    (hp _ _).proj_entry (hi _) (hi' _), hvs, (hp _ _).2.1,
    view_eq_getD (0, []) (hvs _) (hi _)]
  have hp' : PolyTime fun x => p x (j x) :=
    PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  have hp'' : PolyTime fun x => p x (j x + 1) :=
    PolyTime.comp (g := fun x => (x, j x + 1)) hpp (by fun_prop)
  have hℓ₃ := polyTime_fst (β := ℤ × (ℤ × List (List ℤ)) × ℤ) hℓp
  have hj₃ := polyTime_fst (β := ℤ × (ℤ × List (List ℤ)) × ℤ) hjp
  have hf : PolyTime fun q : α × ℤ × ((ℤ × List (List ℤ)) × ℤ) =>
      ((FExpr.const q.2.1).mul (FExpr.tab ((ℓ q.1).blockVarsN (j q.1))
        (q.2.2.1.2.getD (j q.1) []))).mul (FExpr.const q.2.2.2) := by fun_prop
  have hz₀ : PolyTime fun x => (vs x).zip ((p x (j x)).2.2.2.map fun r => r.getD (i'N x) 0) :=
    PolyTime.zipWithFO (f := fun _ a b => (a, b)) (by fun_prop) (by fun_prop) (by fun_prop)
  have hz : PolyTime fun x => List.zipWith (fun c q =>
      ((FExpr.const c).mul (FExpr.tab ((ℓ x).blockVarsN (j x)) (q.1.2.getD (j x) []))).mul
        (FExpr.const q.2)) ((p x (j x + 1)).2.2.2.getD (iN x) [])
      ((vs x).zip ((p x (j x)).2.2.2.map fun r => r.getD (i'N x) 0)) :=
    PolyTime.zipWithFO hf (by fun_prop) hz₀
  fun_prop

omit [PolyTimeCertFOModel] in
/-- The generator of `flat_step` is the generator of the abstract step on the typed data. -/
theorem P.flatStep.gen_eq {X : Type} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L) (i : ι) :
    P.flatStep.gen F B j hj i = Lin.L.basisStep.gen (enum ι) (B j).den (B (j + 1)).den
      (B j).proj (B (j + 1)).proj (F.vecExpr j) (F.vecExpr (j + 1))
      (fun i => F.tabExpr i ⟨j, hj⟩) (fun i => P.flatRec.gen F hj i)
      (fun i => P.flatHyp.gen F B j i) (fun i i' => P.flatTt.gen F B j hj i i') i := rfl

omit [PolyTimeCertFOModel] in
/-- The erased generator of `flat_step`, indexed by the positions of the enumeration. -/
theorem P.flatStep.gen_erase {n : ℕ} {L : ℕ} {blk : Fin n → Fin L} {ι : Type} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j)
    (j : ℕ) (hj : j < L) {i : ι} {iN : ℕ} (hi : (enum ι)[iN]? = some i) :
    (P.flatStep.gen F B j hj i).map (FStep.map Fin.val) =
      Lin.L.basisStep.gen (List.range (enum ι).length) (B j).den (B (j + 1)).den
        (fun a b => (B j).proj (termAt i a) (termAt i b))
        (fun a b => (B (j + 1)).proj (termAt i a) (termAt i b))
        (fun a => (F.vecExpr j (termAt i a)).rename Fin.val)
        (fun a => (F.vecExpr (j + 1) (termAt i a)).rename Fin.val)
        (fun a => (F.tabExpr (termAt i a) ⟨j, hj⟩).rename Fin.val)
        (fun a => (P.flatRec.gen F hj (termAt i a)).map (FStep.map Fin.val))
        (fun a => (P.flatHyp.gen F B j (termAt i a)).map (FStep.map Fin.val))
        (fun a b => (P.flatTt.gen F B j hj (termAt i a) (termAt i b)).map
          (FStep.map Fin.val)) iN := by
  have h := Lin.L.basisStep.gen_transport Fin.val_injective (termAt i)
    (List.range (enum ι).length) (B j).den (B (j + 1)).den (B j).proj (B (j + 1)).proj
    (F.vecExpr j) (F.vecExpr (j + 1)) (fun i => F.tabExpr i ⟨j, hj⟩)
    (fun i => P.flatRec.gen F hj i) (fun i => P.flatHyp.gen F B j i)
    (fun i i' => P.flatTt.gen F B j hj i i') iN
  rw [← enum_eq_map_termAt, termAt_idx hi] at h
  rw [P.flatStep.gen_eq]
  exact h

@[blueprint "uni:flat-step-gen-poly-time"
  (statement := /-- \textbf{The erased generator of the step of the flattened prefix
    identities is polynomial-time} in the layout view, the views of the terms, the views of
    the prefix bases, the level and the position of the term. It is the generator of the
    abstract step (renamed and indexed by the positions of the enumeration) on the erased
    generators of the recurrence, of the lines of level $j$ and of the local truth tables. -/)]
theorem P.flatStep.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {i : (x : α) → ι x} {iN : α → ℕ}
    (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (hip : PolyTime iN) :
    PolyTime fun x => (P.flatStep.gen (F x) (B x) (j x) (hj x) (i x)).map (FStep.map Fin.val) := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  have hpos : ∀ x k, (enum (ι x))[if k < (vs x).length then k else iN x]? =
      some (termAt (i x) k) := fun x k => by
    simpa only [hlen] using getElem?_termAt (hi x) k
  have hview : ∀ x k, v x (termAt (i x) k) =
      (vs x).getD (if k < (vs x).length then k else iN x) (0, []) :=
    fun x k => view_eq_getD (0, []) (hvs x) (hpos x k)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hj₁ := polyTime_fst (β := ℕ) hjp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hiN₁ := polyTime_fst (β := ℕ) hip
  have hp₁ : PolyTime fun x => p x (j x) :=
    PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  have hp₂ : PolyTime fun x => p x (j x + 1) :=
    PolyTime.comp (g := fun x => (x, j x + 1)) hpp (by fun_prop)
  have hl : PolyTime fun x => List.range (enum (ι x)).length :=
    (show PolyTime fun x => List.range (vs x).length by fun_prop).congr fun x => by rw [hlen]
  have hΔ : PolyTime fun x => (B x (j x)).den :=
    (show PolyTime fun x => (p x (j x)).2.1 by fun_prop).congr fun x => ((hp x _).2.1).symm
  have hΔ' : PolyTime fun x => (B x (j x + 1)).den :=
    (show PolyTime fun x => (p x (j x + 1)).2.1 by fun_prop).congr fun x =>
      ((hp x _).2.1).symm
  have hP : PolyTime fun q : α × ℕ × ℕ =>
      (B q.1 (j q.1)).proj (termAt (i q.1) q.2.1) (termAt (i q.1) q.2.2) := by
    have h₁ := polyTime_fst (β := ℕ × ℕ) hp₁
    have h₂ := polyTime_fst (β := ℕ × ℕ) hvsp
    have h₃ := polyTime_fst (β := ℕ × ℕ) hip
    refine (show PolyTime fun q : α × ℕ × ℕ =>
        ((p q.1 (j q.1)).2.2.2.getD (if q.2.1 < (vs q.1).length then q.2.1 else iN q.1)
          []).getD (if q.2.2 < (vs q.1).length then q.2.2 else iN q.1) 0 by fun_prop).congr
      fun q => ?_
    exact ((hp _ _).proj_entry (hpos _ _) (hpos _ _)).symm
  have hP' : PolyTime fun q : α × ℕ × ℕ =>
      (B q.1 (j q.1 + 1)).proj (termAt (i q.1) q.2.1) (termAt (i q.1) q.2.2) := by
    have h₁ := polyTime_fst (β := ℕ × ℕ) hp₂
    have h₂ := polyTime_fst (β := ℕ × ℕ) hvsp
    have h₃ := polyTime_fst (β := ℕ × ℕ) hip
    refine (show PolyTime fun q : α × ℕ × ℕ =>
        ((p q.1 (j q.1 + 1)).2.2.2.getD (if q.2.1 < (vs q.1).length then q.2.1 else iN q.1)
          []).getD (if q.2.2 < (vs q.1).length then q.2.2 else iN q.1) 0 by fun_prop).congr
      fun q => ?_
    exact ((hp _ _).proj_entry (hpos _ _) (hpos _ _)).symm
  have hV : PolyTime fun q : α × ℕ =>
      ofExpr (((F q.1).vecExpr (j q.1) (termAt (i q.1) q.2)).rename Fin.val) :=
    (show PolyTime fun q : α × ℕ => vecOf (ℓ q.1) (j q.1)
        ((vs q.1).getD (if q.2 < (vs q.1).length then q.2 else iN q.1) (0, [])) by
      fun_prop).congr fun q => by
      rw [ofExpr_rename, img_vecExpr_termIs (hv _ _), hview]
  have hV' : PolyTime fun q : α × ℕ =>
      ofExpr (((F q.1).vecExpr (j q.1 + 1) (termAt (i q.1) q.2)).rename Fin.val) :=
    (show PolyTime fun q : α × ℕ => vecOf (ℓ q.1) (j q.1 + 1)
        ((vs q.1).getD (if q.2 < (vs q.1).length then q.2 else iN q.1) (0, [])) by
      fun_prop).congr fun q => by
      rw [ofExpr_rename, img_vecExpr_termIs (hv _ _), hview]
  have hT : PolyTime fun q : α × ℕ =>
      ofExpr (((F q.1).tabExpr (termAt (i q.1) q.2) ⟨j q.1, hj q.1⟩).rename Fin.val) :=
    (show PolyTime fun q : α × ℕ => FExpr.tab ((ℓ q.1).blockVarsN (j q.1))
        (((vs q.1).getD (if q.2 < (vs q.1).length then q.2 else iN q.1) (0, [])).2.getD
          (j q.1) []) by fun_prop).congr fun q => by
      rw [ofExpr_rename, img_tabExpr_termIs (hv _ _), hview]
  have hπA := P.flatRec.gen_polyTime (α := α × ℕ) (ℓ := fun q => ℓ q.1) (fun q => hℓ q.1)
    (ι := fun q => ι q.1) (F := fun q => F q.1) (i := fun q => termAt (i q.1) q.2)
    (a := fun q => (vs q.1).getD (if q.2 < (vs q.1).length then q.2 else iN q.1) (0, []))
    (fun q => hview q.1 q.2 ▸ hv q.1 _) (j := fun q => j q.1) (fun q => hj q.1) hℓ₁
    (by fun_prop) hj₁
  have hπI := P.flatHyp.gen_polyTime (α := α × ℕ) (ℓ := fun q => ℓ q.1) (fun q => hℓ q.1)
    (ι := fun q => ι q.1) (F := fun q => F q.1) (B := fun q => B q.1) (v := fun q => v q.1)
    (fun q => hv q.1) (vs := fun q => vs q.1) (fun q => hvs q.1) (p := fun q => p q.1)
    (fun q => hp q.1) (j := fun q => j q.1) (i := fun q => termAt (i q.1) q.2)
    (iN := fun q => if q.2 < (vs q.1).length then q.2 else iN q.1) (fun q => hpos q.1 q.2)
    hℓ₁ hvs₁ (PolyTime.comp (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) hpp (by fun_prop))
    hj₁ (by fun_prop)
  have hπT := P.flatTt.gen_polyTime (α := α × ℕ × ℕ) (ℓ := fun q => ℓ q.1) (fun q => hℓ q.1)
    (ι := fun q => ι q.1) (F := fun q => F q.1) (B := fun q => B q.1) (v := fun q => v q.1)
    (fun q => hv q.1) (vs := fun q => vs q.1) (fun q => hvs q.1) (p := fun q => p q.1)
    (fun q => hp q.1) (j := fun q => j q.1) (fun q => hj q.1)
    (i := fun q => termAt (i q.1) q.2.1) (i' := fun q => termAt (i q.1) q.2.2)
    (iN := fun q => if q.2.1 < (vs q.1).length then q.2.1 else iN q.1)
    (i'N := fun q => if q.2.2 < (vs q.1).length then q.2.2 else iN q.1)
    (fun q => hpos q.1 q.2.1) (fun q => hpos q.1 q.2.2)
    (polyTime_fst hℓp) (polyTime_fst hvsp)
    (PolyTime.comp (g := fun r : (α × ℕ × ℕ) × ℕ => (r.1.1, r.2)) hpp (by fun_prop))
    (polyTime_fst hjp) (by have := polyTime_fst (β := ℕ × ℕ) hvsp
                           have := polyTime_fst (β := ℕ × ℕ) hip; fun_prop)
    (by have := polyTime_fst (β := ℕ × ℕ) hvsp
        have := polyTime_fst (β := ℕ × ℕ) hip; fun_prop)
  exact (Lin.L.basisStep.gen_polyTime hl hΔ hΔ' hP hP' hV hV' hT hπA hπI hπT hip).congr
    fun x => (P.flatStep.gen_erase (F x) (B x) (j x) (hj x) (hi x)).symm

end Certs

end BlockProduct

end TC0SubExp
