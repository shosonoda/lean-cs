import TC0SubExp.Uniform.Cert.RepAlgebraB
import TC0SubExp.Uniform.Cert.RepAlgebraACert

/-!
# Certificates of the generators of the representation algebra, part B (stage U5, parts M2)

The generators of `Uniform/Cert/RepAlgebraB.lean`, in the form of part A
(`Uniform/Cert/RepAlgebraACert.lean`): erased lists of steps as functions of the layout view,
the views of the terms (`TermIs`), the views of the partial assignments and the erased
context; the boxes of the list layer through their erased certificates.
-/

namespace TC0SubExp

open Cert CertFO

universe u

namespace BlockProduct

open Certified

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:rep-reindex-gen-poly-time"
  (statement := /-- The erased generator of the reindexing rule is polynomial-time in the
    layout view, the list of the views of the terms of $G$ (in the enumeration of its index
    set), the list of the views of the terms $e(i)$ of $G$ (in the enumeration of the index set
    of $F$) and the erased context. -/)]
theorem P.toExprReindex.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι κ : α → Type*}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)]
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))} {e : (x : α) → ι x ≃ κ x}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (κ x)}
    {w : (x : α) → κ x → ℤ × List (List ℤ)} (hw : ∀ x i, TermIs (ℓ x) (hℓ x) (G x) i (w x i))
    {ws us : α → List (ℤ × List (List ℤ))} (hws : ∀ x, (enum (κ x)).map (w x) = ws x)
    (hus : ∀ x, (enum (ι x)).map (fun a => w x (e x a)) = us x)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hwsp : PolyTime ws) (husp : PolyTime us) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprReindex.gen (Γ x) (e x) (F x) (G x)).map (FStep.map Fin.val) := by
  refine (Cert.L.sumPerm.gen_polyTime_erase (hΓp.congr fun x => (hΓ x).symm)
    (as := fun x => (enum (ι x)).map fun a => (G x).termExpr (e x a))
    (bs := fun x => (enum (κ x)).map (G x).termExpr)
    ((show PolyTime fun x => (us x).map (termOf (ℓ x)) by fun_prop).congr fun x => by
      rw [← hus, List.map_map, List.map_map]
      exact List.map_congr_left fun a _ => (img_termExpr_termIs (hw x (e x a))).symm)
    ((show PolyTime fun x => (ws x).map (termOf (ℓ x)) by fun_prop).congr fun x =>
      (img_map_termExpr' (hw x) (hws x)).symm)).congr fun x => ?_
  simp only [P.toExprReindex.gen, P.toExprReindex.pack, Certified.L.sumEnumEquiv.gen,
    Certified.L.sumEnumEquiv.pack]

@[blueprint "uni:rep-enum-gen-poly-time"
  (statement := /-- The erased generator of the change of enumeration of the terms is
    polynomial-time in the layout view, the lists of the views of the terms in the
    enumeration and in the given order, and the erased context. -/)]
theorem P.toExprEqSumOfPerm.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)]
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)} {l : (x : α) → List (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs ls : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    (hls : ∀ x, (l x).map (v x) = ls x)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hlsp : PolyTime ls) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprEqSumOfPerm.gen (Γ x) (F x) (l x)).map (FStep.map Fin.val) := by
  refine (Cert.L.sumPerm.gen_polyTime_erase (hΓp.congr fun x => (hΓ x).symm)
    (as := fun x => (enum (ι x)).map (F x).termExpr)
    (bs := fun x => (l x).map (F x).termExpr)
    ((show PolyTime fun x => (vs x).map (termOf (ℓ x)) by fun_prop).congr fun x =>
      (img_map_termExpr' (hv x) (hvs x)).symm)
    ((show PolyTime fun x => (ls x).map (termOf (ℓ x)) by fun_prop).congr fun x => by
      rw [← hls, List.map_map, List.map_map]
      exact List.map_congr_left fun a _ => (img_termExpr_termIs (hv x a)).symm)).congr
    fun x => ?_
  simp only [P.toExprEqSumOfPerm.gen, P.toExprEqSumOfPerm.pack, Certified.L.sumMapPerm.gen,
    Certified.L.sumMapPerm.pack]

@[blueprint "uni:rep-smul-restrict-gen-poly-time"
  (statement := /-- The erased generator of the rule for a scalar multiple of a restriction is
    polynomial-time in the layout view, the scalar, the views of the terms, the view $r$ of the
    partial assignment and the erased context. -/)]
theorem P.toExprSmulRestrict.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))} {k : α → ℤ}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ρ : (x : α) → Fin (ℓ x).2.length → Option Bool} {r : α → PView}
    (hr : ∀ x v, ρ x v = (r x).get v.1)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hkp : PolyTime k)
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2) (hrp : PolyTime r) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSmulRestrict.gen (Γ x) (k x) (F x) (ρ x)).map
      (FStep.map Fin.val) := by
  have h1 := P.toExprSmul.gen_polyTime hℓ (k := k) (F := fun x => (F x).restrict (ρ x))
    (v := fun x j => TView.restrictTerm (ℓ x) (r x) (v x j))
    (fun x i => termIs_restrict (hF x i) (hr x)) hΓ hℓp hmp hkp (by fun_prop) hΓp
  have h2 := P.toExprRestrict.gen_polyTime hℓ hF hr hΓ hℓp hmp hvp hrp hΓp
  erase_simp [P.toExprSmulRestrict.gen, P.toExprSmulRestrict.pack, enum_fin,
    ofExpr_restrict_toExpr, fun x => img_toExpr_termIs fun i => termIs_restrict (hF x i) (hr x),
    fun x => img_toExpr_termIs fun i => termIs_smul (termIs_restrict (hF x i) (hr x)) (k x), hΓ]
  simp only [map_finRange_eq_range, dite_eq_ite]
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the unfolded generator of `prod_mul_prod` (through `big_op`) is a large term
@[blueprint "uni:rep-term-mul-gen-poly-time"
  (statement := /-- The erased generator of the rule for the product of two terms is
    polynomial-time in the layout view, the views of the two terms and the erased context. -/)]
theorem P.termExprMul.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι κ : α → Type u}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (κ x)} {i : (x : α) → ι x}
    {i' : (x : α) → κ x} {a b : α → ℤ × List (List ℤ)}
    (hF : ∀ x, TermIs (ℓ x) (hℓ x) (F x) (i x) (a x))
    (hG : ∀ x, TermIs (ℓ x) (hℓ x) (G x) (i' x) (b x))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hap : PolyTime a) (hbp : PolyTime b) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.termExprMul.gen (Γ x) (F x) (G x) (i x) (i' x)).map
      (FStep.map Fin.val) := by
  have hΓ' : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val :=
    hΓp.congr fun x => (hΓ x).symm
  have iA := fun x j => img_tabExpr_termIs (hF x) j
  have iB := fun x j => img_tabExpr_termIs (hG x) j
  have h1 := Lists.L.bigFlatten.gen_polyTime_erase .times hΓ'
    (ls := fun x => (List.finRange (ℓ x).1).map fun j =>
      [(F x).tabExpr (i x) j, (G x).tabExpr (i' x) j])
    ((show PolyTime fun x => (List.range (ℓ x).1).map fun k =>
        [FExpr.tab ((ℓ x).blockVarsN k) ((a x).2.getD k []),
          FExpr.tab ((ℓ x).blockVarsN k) ((b x).2.getD k [])] by fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_finRange_of_eq _ fun j => by simp [iA, iB]).symm)
  have h2 := Lists.L.bigPerm.gen_polyTime_erase .times hΓ'
    (as := fun x => ((List.finRange (ℓ x).1).map fun j =>
      [(F x).tabExpr (i x) j, (G x).tabExpr (i' x) j]).flatten)
    (bs := fun x => (List.finRange (ℓ x).1).map (fun j => (F x).tabExpr (i x) j) ++
      (List.finRange (ℓ x).1).map fun j => (G x).tabExpr (i' x) j)
    ((show PolyTime fun x => ((List.range (ℓ x).1).map fun k =>
        [FExpr.tab ((ℓ x).blockVarsN k) ((a x).2.getD k []),
          FExpr.tab ((ℓ x).blockVarsN k) ((b x).2.getD k [])]).flatten by fun_prop).congr
      fun x => by
      rw [List.map_flatten, List.map_map]
      exact congrArg List.flatten (map_finRange_of_eq _ fun j => by simp [iA, iB]).symm)
    ((show PolyTime fun x => (List.range (ℓ x).1).map (fun k =>
        FExpr.tab ((ℓ x).blockVarsN k) ((a x).2.getD k [])) ++
        (List.range (ℓ x).1).map fun k => FExpr.tab ((ℓ x).blockVarsN k) ((b x).2.getD k [])
        by fun_prop).congr fun x => by
      rw [List.map_append, List.map_map, List.map_map]
      exact congrArg₂ (· ++ ·) (map_finRange_of_eq _ fun j => by simp [iA]).symm
        (map_finRange_of_eq _ fun j => by simp [iB]).symm)
  have h3 := Lists.L.bigAppend.gen_polyTime_erase .times hΓ'
    (as := fun x => (List.finRange (ℓ x).1).map fun j => (F x).tabExpr (i x) j)
    (bs := fun x => (List.finRange (ℓ x).1).map fun j => (G x).tabExpr (i' x) j)
    ((show PolyTime fun x => (List.range (ℓ x).1).map (fun k =>
        FExpr.tab ((ℓ x).blockVarsN k) ((a x).2.getD k [])) by fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_finRange_of_eq _ fun j => by simp [iA]).symm)
    ((show PolyTime fun x => (List.range (ℓ x).1).map (fun k =>
        FExpr.tab ((ℓ x).blockVarsN k) ((b x).2.getD k [])) by fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_finRange_of_eq _ fun j => by simp [iB]).symm)
  erase_simp [P.termExprMul.gen, P.termExprMul.pack, lcert_unfold,
    Certified.L.mulMulMulComm.gen, Certified.L.mulMulMulComm.pack, Cert.L.prodMulProd.gen,
    Lists.L.bigOp.gen, Lists.L.bigOp.pack, List.map_flatten, iA, iB,
    fun x j => img_tabExpr_termIs (termIs_mul (hF x) (hG x)) j, LView.map_blockVars, hΓ,
    (hF _).1, (hG _).1]
  simp only [map_finRange_eq_range, dite_eq_ite] at h1 h2 h3 ⊢
  have hℓ₂ := polyTime_fst (β := ℕ) hℓp
  have ha₂ := polyTime_fst (β := ℕ) hap
  have hb₂ := polyTime_fst (β := ℕ) hbp
  fun_prop

end Certs

end BlockProduct

end TC0SubExp
