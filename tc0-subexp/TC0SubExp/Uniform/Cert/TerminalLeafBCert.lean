import TC0SubExp.Uniform.Cert.TerminalLeafB2
import TC0SubExp.Uniform.Cert.TerminalLeafCert

/-!
# Certificates of the generators of the expansion of a leaf over its records (stage U5, MT2)

The generators of `Uniform/Cert/TerminalLeafB.lean` and `TerminalLeafB2.lean` in list form are
polynomial-time in the first-order images of their data (generic `W`, as in
`Uniform/Cert/TerminalLeafCert.lean`): one record (`recSplit`), the expansion of a coefficient
(`coeffList`, in a model with bounded folds: the expansions of the suffixes of the factor lists
are computed by the capped fold of `TerminalOrbCert.lean`), the truth tables of the blocks
(`blockList`) and a leaf with records (`leafList`). The semantic generators are these list
forms at the data renamed along `θ`.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

section Images

variable {W : Type}

@[blueprint "uni:mt2-map-of-expr-h-at"
  (statement := /-- The image of the block terms of the record $k$ of the orbit $j$ is read
    from the image of all block terms. -/)]
theorem map_ofExpr_hAt (Hs : List (List (List (Expr W)))) (j k : ℕ) :
    (hAt Hs j k).map ofExpr = ((Hs.map (List.map (List.map ofExpr))).getD j []).getD k [] := by
  simp only [hAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Hs[j]? with
  | none => rfl
  | some C =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases C[k]? <;> rfl

@[blueprint "uni:mt2-of-expr-h-at-getd"
  (statement := /-- The image of one block term of a record is read from the image of all
    block terms. -/)]
theorem ofExpr_hAt_getD (Hs : List (List (List (Expr W)))) (j k g : ℕ) :
    ofExpr ((hAt Hs j k).getD g (const 0)) =
      (((Hs.map (List.map (List.map ofExpr))).getD j []).getD k []).getD g (FExpr.const 0) := by
  rw [ofExpr_getD, map_ofExpr_hAt]
  rfl

end Images

section ChoicesCert

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-- The expansions of the suffixes of the factor lists from the number of terms, when the
bound on the number of terms is only known for a nonempty list of factors (the empty list has
the single empty choice sequence, which the capped fold also gives). -/
@[blueprint "uni:mt2-choices-drop-poly-time"
  (statement := /-- In a model with bounded folds: if the images of the factor lists and of a
    list of terms are polynomial-time, no factor list is empty and, whenever there is a factor,
    the expansion has at most as many terms as the list, then the images of the choice
    sequences of all suffixes of the factor lists are polynomial-time. -/)]
theorem choices_drop_polyTime' [PolyTimeBoundedFold] {Ls : α → List (List (Expr W))}
    {ts : α → List (Expr W)} (hLs : PolyTime fun x => (Ls x).map (List.map ofExpr))
    (hts : PolyTime fun x => (ts x).map ofExpr) (hne : ∀ x, ∀ B ∈ Ls x, B ≠ [])
    (hlen : ∀ x, Ls x ≠ [] → (choices (Ls x)).length ≤ (ts x).length) :
    PolyTime fun p : α × ℕ => (choices ((Ls p.1).drop p.2)).map (List.map ofExpr) := by
  have hN : PolyTime fun x => (ts x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((ts x).map ofExpr).length)
  have hLs1 := polyTime_fst (β := ℕ) hLs
  have hN1 := polyTime_fst (β := ℕ) hN
  have h := PolyTime.comp (g := fun p : α × ℕ => (((Ls p.1).map (List.map ofExpr),
    (ts p.1).length), p.2)) (choicesCap_drop_polyTime (β := FExpr W)) (by fun_prop)
  refine h.congr fun p => ?_
  simp only
  by_cases h0 : Ls p.1 = []
  · simp [h0, choicesCap, choices]
  rw [← List.map_drop, choicesCap_eq fun k => ?_, choices_map]
  rw [← List.map_drop, List.drop_drop, choices_map, List.length_map]
  exact (length_choices_drop_le (fun B hB => hne p.1 B hB) _).trans (hlen p.1 h0)

end ChoicesCert

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

@[blueprint "uni:mt2-rec-split-gen-poly-time"
  (statement := /-- The generator of one record of the index, list form, is polynomial-time in
    $n$, $L$, the signs, the images of the block terms and the positions of the record. -/)]
theorem L.recSplit.gen_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold] {n Lb : α → ℕ}
    {sgs : α → List (List ℤ)}
    {Hs : α → List (List (List (Expr W)))} {r : α → List ℕ} (hn : PolyTime n)
    (hL : PolyTime Lb) (hs : PolyTime sgs)
    (hH : PolyTime fun x => (Hs x).map (List.map (List.map ofExpr))) (hr : PolyTime r) :
    PolyTime fun x => L.recSplit.gen (n x) (Lb x) (sgs x) (Hs x) (r x) := by
  have hH1 := polyTime_fst (β := ℕ) hH
  have hr1 := polyTime_fst (β := ℕ) hr
  have hs1 := polyTime_fst (β := ℕ) hs
  have hH2 := polyTime_fst (β := ℕ) hH1
  have hr2 := polyTime_fst (β := ℕ) hr1
  have hHt : PolyTime fun p : α × ℕ => (hAt (Hs p.1) p.2 ((r p.1).getD p.2 0)).map ofExpr := by
    simp only [map_ofExpr_hAt]
    fun_prop
  have hHt2 := polyTime_fst (β := ℕ) hHt
  have hsg : PolyTime fun p : α × ℕ => sgAt (sgs p.1) p.2 ((r p.1).getD p.2 0) := by
    unfold sgAt
    fun_prop
  have hE : PolyTime fun p : (α × ℕ) × ℕ =>
      ofExpr ((hAt (Hs p.1.1) p.1.2 ((r p.1.1).getD p.1.2 0)).getD p.2 (const 0)) := by
    simp only [ofExpr_getD]
    simp only [ofExpr]
    fun_prop
  have iC : PolyTime fun x => ofExpr (prod ((List.range (n x)).map fun j =>
      (const (sgAt (sgs x) j ((r x).getD j 0)) : Expr W))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def]
    fun_prop
  have iP : PolyTime fun x => ofExpr (prod ((List.range (n x)).map fun j =>
      prod (hAt (Hs x) j ((r x).getD j 0)))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def] at hHt ⊢
    fun_prop
  have iT : PolyTime fun x => ofExpr (prod ((List.range (n x)).map fun j =>
      mul (const (sgAt (sgs x) j ((r x).getD j 0))) (prod (hAt (Hs x) j ((r x).getD j 0))))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def] at hHt ⊢
    fun_prop
  have iM : PolyTime fun x => ofExpr (mul (prod ((List.range (n x)).map fun j =>
      (const (sgAt (sgs x) j ((r x).getD j 0)) : Expr W))) (prod ((List.range (n x)).map fun j =>
      prod (hAt (Hs x) j ((r x).getD j 0))))) := by
    simp only [ofExpr] at iC iP ⊢
    fun_prop
  have iS0 : PolyTime fun x => signL (n x) (sgs x) (r x) :=
    PolyTime.intProd (by unfold sgAt; fun_prop)
  have iS : PolyTime fun x => ofExpr (const (signL (n x) (sgs x) (r x)) : Expr W) := by
    simp only [ofExpr]
    fun_prop
  have iHW : PolyTime fun x => ofExpr (hwL (n x) (Lb x) (Hs x) (r x)) := by
    simp only [hwL, ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def,
      ofExpr_hAt_getD]
    fun_prop
  have iD : PolyTime fun x => ofExpr (mul (const (signL (n x) (sgs x) (r x)))
      (hwL (n x) (Lb x) (Hs x) (r x))) := by
    simp only [ofExpr] at iS iHW ⊢
    fun_prop
  have b31 := L.prodMulProd₀.gen_polyTime (l := fun x => List.range (n x))
    (a := fun x j => (const (sgAt (sgs x) j ((r x).getD j 0)) : Expr W))
    (b := fun x j => prod (hAt (Hs x) j ((r x).getD j 0))) (by fun_prop)
    (by simp only [ofExpr]; fun_prop)
    (by simp only [ofExpr, ofExprList_eq_map]; fun_prop)
  have b32 := L.closedEq₀.gen_polyTime iC iS
  have b33 := L.prodComm₀.gen_polyTime (l₁ := fun x => List.range (n x))
    (l₂ := fun x => List.range (Lb x))
    (a := fun x j g => (hAt (Hs x) j ((r x).getD j 0)).getD g (const 0)) (by fun_prop)
    (by fun_prop) (hE.comp (g := fun p : α × ℕ × ℕ => ((p.1, p.2.1), p.2.2)) (by fun_prop))
  simp only [L.recSplit.gen, L.recSplit.pack]
  exact L.eqTrans₀.gen_polyTime iT iM iD b31 (L.congrMul₀.gen_polyTime iC iS iP iHW b32 b33)

omit [PolyTimeCertFOModel] [HasCode α] [HasCode W] [DecidableEq W] in
@[blueprint "uni:mt2-fac-l-image"
  (statement := /-- The image of the factor lists is read from the signs and the image of the
    block terms. -/)]
theorem map_ofExpr_facL (sgs : List (List ℤ)) (Hs : List (List (List (Expr W)))) :
    (facL sgs Hs).map (List.map ofExpr) = (List.range Hs.length).map fun j =>
      (List.range ((Hs.map (List.map (List.map ofExpr))).getD j []).length).map fun k =>
        FExpr.mul (FExpr.const (sgAt sgs j k))
          (FExpr.prod (((Hs.map (List.map (List.map ofExpr))).getD j []).getD k [])) := by
  simp only [facL, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  have e : ((Hs.map (List.map (List.map ofExpr))).getD j []).length = (Hs.getD j []).length := by
    rw [show ([] : List (List (FExpr W))) = List.map (List.map ofExpr) [] from rfl, List.getD_map,
      List.length_map]
  simp only [Function.comp_apply, List.map_map, e]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, recT, ofExpr, ofExprList_eq_map, map_ofExpr_hAt]

omit [PolyTimeCertFOModel] [HasCode α] [HasCode W] [DecidableEq W] in
@[blueprint "uni:mt2-rec-term-l-image"
  (statement := /-- The image of the term of a record of the index is read from the signs and
    the image of the block terms. -/)]
theorem ofExpr_recTermL (n : ℕ) (sgs : List (List ℤ)) (Hs : List (List (List (Expr W))))
    (r : List ℕ) : ofExpr (recTermL n sgs Hs r) = FExpr.prod ((List.range n).map fun j =>
      FExpr.mul (FExpr.const (sgAt sgs j (r.getD j 0)))
        (FExpr.prod (((Hs.map (List.map (List.map ofExpr))).getD j []).getD (r.getD j 0) []))) := by
  simp only [recTermL, recT, ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def,
    map_ofExpr_hAt]

omit [PolyTimeCertFOModel] [HasCode α] [HasCode W] [DecidableEq W] in
@[blueprint "uni:mt2-hw-l-image"
  (statement := /-- The image of the product of the block terms of a record is read from the
    image of the block terms. -/)]
theorem ofExpr_hwL (n Lb : ℕ) (Hs : List (List (List (Expr W)))) (r : List ℕ) :
    ofExpr (hwL n Lb Hs r) = FExpr.prod ((List.range Lb).map fun g =>
      FExpr.prod ((List.range n).map fun j =>
        (((Hs.map (List.map (List.map ofExpr))).getD j []).getD (r.getD j 0) []).getD g
          (FExpr.const 0))) := by
  simp only [hwL, ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, ofExpr_hAt_getD]

/-- **Certificate of the expansion of a coefficient, list form**: if the images of the data are
polynomial-time, no orbit has an empty list of records and the expansion has at most as many
terms as there are records of the index, the generator is polynomial-time. -/
@[blueprint "uni:mt2-coeff-list-gen-poly-time"
  (statement := /-- \textbf{Certificate of the expansion of a coefficient, list form.} In a
    model with bounded folds and integer division: if the images of the tables, the variables,
    the signs, the block terms, $L$ and the positions of the records are polynomial-time, no
    orbit has an empty list of records and the expansion has at most as many terms as there are
    records, the generator is polynomial-time. -/)]
theorem L.coeffList.gen_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold] {As : α → List (Expr W)}
    {Xs : α → List (List W)} {sgs : α → List (List ℤ)} {Hs : α → List (List (List (Expr W)))}
    {Lb : α → ℕ} {ks : α → List (List ℕ)} (hA : PolyTime fun x => (As x).map ofExpr)
    (hX : PolyTime Xs) (hs : PolyTime sgs)
    (hH : PolyTime fun x => (Hs x).map (List.map (List.map ofExpr))) (hL : PolyTime Lb)
    (hk : PolyTime ks) (hne : ∀ x, ∀ j < (Hs x).length, (Hs x).getD j [] ≠ [])
    (hlen : ∀ x, Hs x ≠ [] → (choices (facL (sgs x) (Hs x))).length ≤ (ks x).length) :
    PolyTime fun x => L.coeffList.gen (As x) (Xs x) (sgs x) (Hs x) (Lb x) (ks x) := by
  have hn : PolyTime fun x => (Hs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((Hs x).map (List.map (List.map ofExpr))).length)
  have hm : PolyTime fun x => (ks x).length := by fun_prop
  have hA1 := polyTime_fst (β := ℕ) hA
  have hX1 := polyTime_fst (β := ℕ) hX
  have hs1 := polyTime_fst (β := ℕ) hs
  have hH1 := polyTime_fst (β := ℕ) hH
  have hk1 := polyTime_fst (β := ℕ) hk
  have hn1 := polyTime_fst (β := ℕ) hn
  have hL1 := polyTime_fst (β := ℕ) hL
  have hs2 := polyTime_fst (β := ℕ) hs1
  have hH2 := polyTime_fst (β := ℕ) hH1
  have hk2 := polyTime_fst (β := ℕ) hk1
  have hH3 := polyTime_fst (β := ℕ) hH2
  have hk3 := polyTime_fst (β := ℕ) hk2
  have hs3 := polyTime_fst (β := ℕ) hs2
  have hn2 := polyTime_fst (β := ℕ) hn1
  have hn3 := polyTime_fst (β := ℕ) hn2
  have hL2 := polyTime_fst (β := ℕ) hL1
  have hLs : PolyTime fun x => (facL (sgs x) (Hs x)).map (List.map ofExpr) := by
    simp only [map_ofExpr_facL, sgAt]
    fun_prop
  have hLs1 := polyTime_fst (β := ℕ) hLs
  have hT : PolyTime fun x => ((List.range (ks x).length).map fun i =>
      recTermL (Hs x).length (sgs x) (Hs x) ((ks x).getD i [])).map ofExpr := by
    simp only [List.map_map, Function.comp_def, ofExpr_recTermL, sgAt]
    fun_prop
  have hR : PolyTime fun x => ((List.range (ks x).length).map fun i =>
      mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i []))).map ofExpr := by
    have : PolyTime fun p : α × ℕ => signL (Hs p.1).length (sgs p.1) ((ks p.1).getD p.2 []) :=
      PolyTime.intProd (by unfold sgAt; fun_prop)
    simp only [List.map_map, Function.comp_def, ofExpr, ofExpr_hwL]
    fun_prop
  have hC := choices_drop_polyTime' hLs hT (fun x C hC => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hC
      have := hne x j (List.mem_range.1 hj)
      intro h
      have h2 := congrArg List.length h
      simp only [List.length_map, List.length_range, List.length_nil] at h2
      exact this (List.eq_nil_of_length_eq_zero h2))
    (fun x hx => by
      have h1 : Hs x ≠ [] := fun h => hx (by simp [facL, h])
      simpa using hlen x h1)
  have hC0 : PolyTime fun x => (choices (facL (sgs x) (Hs x))).map (List.map ofExpr) := by
    simpa using PolyTime.comp (g := fun x => (x, 0)) hC (by fun_prop)
  have hP : PolyTime fun x => ((choices (facL (sgs x) (Hs x))).map prod).map ofExpr := by
    simpa [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x =>
        ((choices (facL (sgs x) (Hs x))).map (List.map ofExpr)).map FExpr.prod)
  have ia : PolyTime fun p : α × ℕ => ofExpr ((As p.1).getD p.2 (const 0)) := by
    simp only [ofExpr_getD]
    simp only [ofExpr]
    fun_prop
  have ib : PolyTime fun p : α × ℕ => ofExpr (sum ((facL (sgs p.1) (Hs p.1)).getD p.2 [])) := by
    simp only [ofExpr, ofExprList_eq_map, getD_map_ofExprs]
    fun_prop
  have hXD : PolyTime fun p : α × ℕ => (Xs p.1).getD p.2 [] := by fun_prop
  have c1 := L.congrProd₀.gen_polyTime (l := fun x => List.range (Hs x).length)
    (a := fun x j => (As x).getD j (const 0))
    (b := fun x j => sum ((facL (sgs x) (Hs x)).getD j []))
    (π := fun x j => L.ttEq₀.gen ((Xs x).getD j []) ((As x).getD j (const 0))
      (sum ((facL (sgs x) (Hs x)).getD j []))) (by fun_prop) ia ib
    (L.ttEq₀.gen_polyTime hXD ia ib)
  have c2 := L.prodSumAux.gen_polyTime hLs hC
  have c3 := L.sumPerm₀.gen_polyTime hP hT
  have iT2 : PolyTime fun p : α × ℕ =>
      ofExpr (recTermL (Hs p.1).length (sgs p.1) (Hs p.1) ((ks p.1).getD p.2 [])) := by
    simp only [ofExpr_recTermL, sgAt]
    fun_prop
  have iR2 : PolyTime fun p : α × ℕ => ofExpr (mul (const (signL (Hs p.1).length (sgs p.1)
      ((ks p.1).getD p.2 []))) (hwL (Hs p.1).length (Lb p.1) (Hs p.1) ((ks p.1).getD p.2 []))) := by
    have : PolyTime fun p : α × ℕ => signL (Hs p.1).length (sgs p.1) ((ks p.1).getD p.2 []) :=
      PolyTime.intProd (by unfold sgAt; fun_prop)
    simp only [ofExpr, ofExpr_hwL]
    fun_prop
  have hπ := L.recSplit.gen_polyTime (n := fun p : α × ℕ => (Hs p.1).length)
    (Lb := fun p => Lb p.1) (sgs := fun p => sgs p.1) (Hs := fun p => Hs p.1)
    (r := fun p => (ks p.1).getD p.2 []) hn1 hL1 hs1 hH1 (by fun_prop)
  have c4 := L.congrSum₀.gen_polyTime (l := fun x => List.range (ks x).length)
    (a := fun x i => recTermL (Hs x).length (sgs x) (Hs x) ((ks x).getD i []))
    (b := fun x i => mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
      (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i [])))
    (π := fun x i => L.recSplit.gen (Hs x).length (Lb x) (sgs x) (Hs x) ((ks x).getD i []))
    (by fun_prop) iT2 iR2 hπ
  have iA : PolyTime fun x => ofExpr (prod (As x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iTs : PolyTime fun x => ofExpr (sum ((List.range (ks x).length).map fun i =>
      recTermL (Hs x).length (sgs x) (Hs x) ((ks x).getD i []))) := by
    simp only [ofExpr, ofExprList_eq_map] at hT ⊢
    fun_prop
  have iRs : PolyTime fun x => ofExpr (sum ((List.range (ks x).length).map fun i =>
      mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i [])))) := by
    simp only [ofExpr, ofExprList_eq_map] at hR ⊢
    fun_prop
  have iPS : PolyTime fun x => ofExpr (prod ((List.range (Hs x).length).map fun j =>
      sum ((facL (sgs x) (Hs x)).getD j []))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, getD_map_ofExprs]
    fun_prop
  have iCh : PolyTime fun x => ofExpr (sum ((choices (facL (sgs x) (Hs x))).map prod)) := by
    simp only [ofExpr, ofExprList_eq_map] at hP ⊢
    fun_prop
  simp only [L.coeffList.gen, L.coeffList.pack]
  exact L.eqTrans₀.gen_polyTime iA iTs iRs
    (L.eqTrans₀.gen_polyTime iA iPS iTs c1 (L.eqTrans₀.gen_polyTime iPS iCh iTs c2 c3)) c4

/-- **Certificate of the truth tables of the physical blocks, list form.** -/
@[blueprint "uni:mt2-block-list-gen-poly-time"
  (statement := /-- \textbf{Certificate of the truth tables of the physical blocks, list
    form}: the generator is polynomial-time in the images of the predicate tables (flat and by
    block), of the block terms, of the variables and of the tables of the blocks. -/)]
theorem L.blockList.gen_polyTime {ps : α → List (Expr W)} {bs hw : α → List (List (Expr W))}
    {Xb : α → List (List W)} {Tb : α → List (Expr W)} (hps : PolyTime fun x => (ps x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map (List.map ofExpr))
    (hhw : PolyTime fun x => (hw x).map (List.map ofExpr)) (hX : PolyTime Xb)
    (hT : PolyTime fun x => (Tb x).map ofExpr) :
    PolyTime fun x => L.blockList.gen (ps x) (bs x) (hw x) (Xb x) (Tb x) := by
  have hn : PolyTime fun x => (bs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((bs x).map (List.map ofExpr)).length)
  have hbs1 := polyTime_fst (β := ℕ) hbs
  have hhw1 := polyTime_fst (β := ℕ) hhw
  have hT1 := polyTime_fst (β := ℕ) hT
  have hX1 := polyTime_fst (β := ℕ) hX
  have hn1 := polyTime_fst (β := ℕ) hn
  have iHW : PolyTime fun x => ofExpr (prod ((List.range (bs x).length).map fun g =>
      prod ((hw x).getD g []))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, getD_map_ofExprs]
    fun_prop
  have iPs : PolyTime fun x => ofExpr (prod (ps x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iBl : PolyTime fun x => ofExpr (prod ((List.range (bs x).length).map fun g =>
      prod ((bs x).getD g []))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, getD_map_ofExprs]
    fun_prop
  have iA : PolyTime fun x => ofExpr (mul (prod (ps x)) (prod ((List.range (bs x).length).map
      fun g => prod ((hw x).getD g [])))) := by
    simp only [ofExpr] at iPs iHW ⊢
    fun_prop
  have iM : PolyTime fun x => ofExpr (mul (prod ((List.range (bs x).length).map fun g =>
      prod ((bs x).getD g []))) (prod ((List.range (bs x).length).map fun g =>
      prod ((hw x).getD g [])))) := by
    simp only [ofExpr] at iBl iHW ⊢
    fun_prop
  have ia : PolyTime fun p : α × ℕ =>
      ofExpr (mul (prod ((bs p.1).getD p.2 [])) (prod ((hw p.1).getD p.2 []))) := by
    simp only [ofExpr, ofExprList_eq_map, getD_map_ofExprs]
    fun_prop
  have ib : PolyTime fun p : α × ℕ => ofExpr ((Tb p.1).getD p.2 (const 0)) := by
    simp only [ofExpr_getD]
    simp only [ofExpr]
    fun_prop
  have iB : PolyTime fun x => ofExpr (prod ((List.range (bs x).length).map fun g =>
      mul (prod ((bs x).getD g [])) (prod ((hw x).getD g [])))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, getD_map_ofExprs]
    fun_prop
  have iD : PolyTime fun x => ofExpr (prod ((List.range (bs x).length).map fun g =>
      (Tb x).getD g (const 0))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def]
    simp only [ofExpr_getD] at ib ⊢
    simp only [ofExpr] at ib ⊢
    fun_prop
  have hXD : PolyTime fun p : α × ℕ => (Xb p.1).getD p.2 [] := by fun_prop
  have q1 := L.phiList.gen_polyTime hps hbs
  have q1' := L.mulRight₀.gen_polyTime iHW iPs iBl q1
  have q2 := L.prodMulProd₀.gen_polyTime (l := fun x => List.range (bs x).length)
    (a := fun x g => prod ((bs x).getD g [])) (b := fun x g => prod ((hw x).getD g []))
    (by fun_prop) (by simp only [ofExpr, ofExprList_eq_map, getD_map_ofExprs]; fun_prop)
    (by simp only [ofExpr, ofExprList_eq_map, getD_map_ofExprs]; fun_prop)
  have q3 := L.congrProd₀.gen_polyTime (l := fun x => List.range (bs x).length)
    (a := fun x g => mul (prod ((bs x).getD g [])) (prod ((hw x).getD g [])))
    (b := fun x g => (Tb x).getD g (const 0))
    (π := fun x g => L.ttEq₀.gen ((Xb x).getD g []) (mul (prod ((bs x).getD g []))
      (prod ((hw x).getD g []))) ((Tb x).getD g (const 0))) (by fun_prop) ia ib
    (L.ttEq₀.gen_polyTime hXD ia ib)
  simp only [L.blockList.gen, L.blockList.pack]
  exact L.eqTrans₀.gen_polyTime iA iB iD
    (L.eqTrans₀.gen_polyTime iA iM iB q1' (L.eqSymm₀.gen_polyTime iB iM q2)) q3

/-- **Certificate of the terminal representation of a leaf with records, list form.** -/
@[blueprint "uni:mt2-leaf-list-gen-poly-time"
  (statement := /-- \textbf{Certificate of the terminal representation of a leaf with records,
    list form.} In a model with bounded folds and integer division: if the images of the data
    are polynomial-time, no orbit has an empty list of records and the expansion has at most as
    many terms as there are records, the generator is polynomial-time. -/)]
theorem L.leafList.gen_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold]
    {ps : α → List (Expr W)} {bs : α → List (List (Expr W))} {Xb : α → List (List W)}
    {gsg : α → ℤ} {As : α → List (Expr W)} {Xs : α → List (List W)}
    {sgs : α → List (List ℤ)} {Hs : α → List (List (List (Expr W)))} {Lb : α → ℕ}
    {ks : α → List (List ℕ)} {Tbs : α → List (List (Expr W))}
    (hps : PolyTime fun x => (ps x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map (List.map ofExpr)) (hXb : PolyTime Xb)
    (hg : PolyTime gsg) (hA : PolyTime fun x => (As x).map ofExpr) (hX : PolyTime Xs)
    (hs : PolyTime sgs) (hH : PolyTime fun x => (Hs x).map (List.map (List.map ofExpr)))
    (hL : PolyTime Lb) (hk : PolyTime ks)
    (hT : PolyTime fun x => (Tbs x).map (List.map ofExpr))
    (hne : ∀ x, ∀ j < (Hs x).length, (Hs x).getD j [] ≠ [])
    (hlen : ∀ x, Hs x ≠ [] → (choices (facL (sgs x) (Hs x))).length ≤ (ks x).length) :
    PolyTime fun x => L.leafList.gen (ps x) (bs x) (Xb x) (gsg x) (As x) (Xs x) (sgs x) (Hs x)
      (Lb x) (ks x) (Tbs x) := by
  have hn : PolyTime fun x => (Hs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((Hs x).map (List.map (List.map ofExpr))).length)
  have hps1 := polyTime_fst (β := ℕ) hps
  have hbs1 := polyTime_fst (β := ℕ) hbs
  have hXb1 := polyTime_fst (β := ℕ) hXb
  have hg1 := polyTime_fst (β := ℕ) hg
  have hs1 := polyTime_fst (β := ℕ) hs
  have hH1 := polyTime_fst (β := ℕ) hH
  have hk1 := polyTime_fst (β := ℕ) hk
  have hn1 := polyTime_fst (β := ℕ) hn
  have hL1 := polyTime_fst (β := ℕ) hL
  have hT1 := polyTime_fst (β := ℕ) hT
  have hs2 := polyTime_fst (β := ℕ) hs1
  have hH2 := polyTime_fst (β := ℕ) hH1
  have hk2 := polyTime_fst (β := ℕ) hk1
  have hn2 := polyTime_fst (β := ℕ) hn1
  have hL2 := polyTime_fst (β := ℕ) hL1
  have hT2 := polyTime_fst (β := ℕ) hT1
  have hH3 := polyTime_fst (β := ℕ) hH2
  have hk3 := polyTime_fst (β := ℕ) hk2
  have hn3 := polyTime_fst (β := ℕ) hn2
  have C1 := L.coeffList.gen_polyTime hA hX hs hH hL hk hne hlen
  have hsg1 : PolyTime fun p : α × ℕ => signL (Hs p.1).length (sgs p.1) ((ks p.1).getD p.2 []) :=
    PolyTime.intProd (by unfold sgAt; fun_prop)
  have hsg2 := polyTime_fst (β := ℕ) hsg1
  have iHW : PolyTime fun p : α × ℕ =>
      ofExpr (hwL (Hs p.1).length (Lb p.1) (Hs p.1) ((ks p.1).getD p.2 [])) := by
    simp only [ofExpr_hwL]
    fun_prop
  have iHW1 := polyTime_fst (β := ℕ) iHW
  have iTb : PolyTime fun p : α × ℕ => ofExpr (tabsL (Lb p.1) ((Tbs p.1).getD p.2 [])) := by
    simp only [tabsL, ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, ofExpr_getD,
      getD_map_ofExprs]
    fun_prop
  have iTb1 := polyTime_fst (β := ℕ) iTb
  have iPs : PolyTime fun x => ofExpr (prod (ps x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iPs1 := polyTime_fst (β := ℕ) iPs
  have iPs2 := polyTime_fst (β := ℕ) iPs1
  have iG : PolyTime fun x => ofExpr (const (gsg x) : Expr W) := by
    simp only [ofExpr]
    fun_prop
  have iAs : PolyTime fun x => ofExpr (prod (As x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iGA : PolyTime fun x => ofExpr (mul (const (gsg x)) (prod (As x))) := by
    simp only [ofExpr] at iG iAs ⊢
    fun_prop
  have iL : PolyTime fun x => ofExpr (mul (prod (ps x)) (mul (const (gsg x)) (prod (As x)))) := by
    simp only [ofExpr] at iPs iGA ⊢
    fun_prop
  have hR1 : PolyTime fun x => ((List.range (ks x).length).map fun i =>
      mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i []))).map ofExpr := by
    simp only [List.map_map, Function.comp_def]
    simp only [ofExpr] at iHW ⊢
    fun_prop
  have hR2 : PolyTime fun x => ((List.range (ks x).length).map fun i => mul (const (gsg x))
      (mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i [])))).map ofExpr := by
    simp only [List.map_map, Function.comp_def]
    simp only [ofExpr] at iHW ⊢
    fun_prop
  have hR3 : PolyTime fun x => ((List.range (ks x).length).map fun i => mul (prod (ps x))
      (mul (const (gsg x)) (mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i []))))).map ofExpr := by
    simp only [List.map_map, Function.comp_def]
    simp only [ofExpr] at iHW iPs1 ⊢
    fun_prop
  have hR4 : PolyTime fun x => ((List.range (ks x).length).map fun i =>
      mul (const (gsg x * signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (tabsL (Lb x) ((Tbs x).getD i []))).map ofExpr := by
    simp only [List.map_map, Function.comp_def]
    simp only [ofExpr] at iTb ⊢
    fun_prop
  have iS1 : PolyTime fun x => ofExpr (sum ((List.range (ks x).length).map fun i =>
      mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i [])))) := by
    simp only [ofExpr, ofExprList_eq_map] at hR1 ⊢
    fun_prop
  have iGS1 : PolyTime fun x => ofExpr (mul (const (gsg x)) (sum ((List.range (ks x).length).map
      fun i => mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i []))))) := by
    simp only [ofExpr] at iG iS1 ⊢
    fun_prop
  have iS2 : PolyTime fun x => ofExpr (sum ((List.range (ks x).length).map fun i =>
      mul (const (gsg x)) (mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i []))))) := by
    simp only [ofExpr, ofExprList_eq_map] at hR2 ⊢
    fun_prop
  have iPS2 : PolyTime fun x => ofExpr (mul (prod (ps x)) (sum ((List.range (ks x).length).map
      fun i => mul (const (gsg x)) (mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i [])))))) := by
    simp only [ofExpr] at iPs iS2 ⊢
    fun_prop
  have iS3 : PolyTime fun x => ofExpr (sum ((List.range (ks x).length).map fun i =>
      mul (prod (ps x)) (mul (const (gsg x)) (mul (const (signL (Hs x).length (sgs x)
        ((ks x).getD i []))) (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i [])))))) := by
    simp only [ofExpr, ofExprList_eq_map] at hR3 ⊢
    fun_prop
  have iS4 : PolyTime fun x => ofExpr (sum ((List.range (ks x).length).map fun i =>
      mul (const (gsg x * signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (tabsL (Lb x) ((Tbs x).getD i [])))) := by
    simp only [ofExpr, ofExprList_eq_map] at hR4 ⊢
    fun_prop
  have m1 := L.mulLeft₀.gen_polyTime iG iAs iS1 C1
  have m2 := L.mulSum₀.gen_polyTime iG hR1
  have m3 := L.mulLeft₀.gen_polyTime iPs iGA iS2 (L.eqTrans₀.gen_polyTime iGA iGS1 iS2 m1 m2)
  have m4 := L.mulSum₀.gen_polyTime iPs hR2
  have hwI : PolyTime fun p : α × ℕ =>
      (hwIL (Hs p.1).length (Lb p.1) (Hs p.1) ((ks p.1).getD p.2 [])).map (List.map ofExpr) := by
    simp only [hwIL, List.map_map, Function.comp_def, ofExpr_hAt_getD]
    fun_prop
  have hTD : PolyTime fun p : α × ℕ => ((Tbs p.1).getD p.2 []).map ofExpr := by
    simp only [getD_map_ofExprs]
    fun_prop
  have hB := L.blockList.gen_polyTime (ps := fun p : α × ℕ => ps p.1)
    (bs := fun p => bs p.1) (Xb := fun p => Xb p.1) hps1 hbs1 hwI hXb1 hTD
  have hπ := L.scalarShuffle₀.gen_polyTime (Φ := fun p : α × ℕ => prod (ps p.1))
    (F := fun p => hwL (Hs p.1).length (Lb p.1) (Hs p.1) ((ks p.1).getD p.2 []))
    (R := fun p => tabsL (Lb p.1) ((Tbs p.1).getD p.2 [])) (a := fun p => gsg p.1)
    (b := fun p => signL (Hs p.1).length (sgs p.1) ((ks p.1).getD p.2 [])) iPs1 iHW iTb hg1 hsg1 hB
  have ia : PolyTime fun p : α × ℕ => ofExpr (mul (prod (ps p.1)) (mul (const (gsg p.1))
      (mul (const (signL (Hs p.1).length (sgs p.1) ((ks p.1).getD p.2 [])))
        (hwL (Hs p.1).length (Lb p.1) (Hs p.1) ((ks p.1).getD p.2 []))))) := by
    simp only [ofExpr] at iPs1 iHW ⊢
    fun_prop
  have ib : PolyTime fun p : α × ℕ => ofExpr (mul (const (gsg p.1 * signL (Hs p.1).length
      (sgs p.1) ((ks p.1).getD p.2 []))) (tabsL (Lb p.1) ((Tbs p.1).getD p.2 []))) := by
    simp only [ofExpr] at iTb ⊢
    fun_prop
  have m5 := L.congrSum₀.gen_polyTime (l := fun x => List.range (ks x).length)
    (a := fun x i => mul (prod (ps x)) (mul (const (gsg x))
      (mul (const (signL (Hs x).length (sgs x) ((ks x).getD i [])))
        (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i [])))))
    (b := fun x i => mul (const (gsg x * signL (Hs x).length (sgs x) ((ks x).getD i [])))
      (tabsL (Lb x) ((Tbs x).getD i [])))
    (π := fun x i => L.scalarShuffle₀.gen (prod (ps x))
      (hwL (Hs x).length (Lb x) (Hs x) ((ks x).getD i [])) (tabsL (Lb x) ((Tbs x).getD i []))
      (gsg x) (signL (Hs x).length (sgs x) ((ks x).getD i []))
      (L.blockList.gen (ps x) (bs x) (hwIL (Hs x).length (Lb x) (Hs x) ((ks x).getD i []))
        (Xb x) ((Tbs x).getD i []))) (by fun_prop) ia ib hπ
  simp only [L.leafList.gen, L.leafList.pack]
  exact L.eqTrans₀.gen_polyTime iL iS3 iS4 (L.eqTrans₀.gen_polyTime iL iPS2 iS3 m3 m4) m5

end Certs

end Certified

end TC0SubExp
