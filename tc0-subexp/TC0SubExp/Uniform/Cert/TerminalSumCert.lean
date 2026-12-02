import TC0SubExp.Uniform.Cert.TerminalSum
import TC0SubExp.Uniform.Cert.TerminalLeafBCert
import TC0SubExp.Uniform.Side.TupleCert

/-!
# Certificates of the generators of the terminal expansion (stage U5, part MT2)

The list forms of `Uniform/Cert/TerminalSum.lean` are polynomial-time in the first-order images
of their data: the zero leaf (`leafZ`), one leaf (`leafT`, a test on the numbers of records of
the orbits and the two branches) and the terminal expansion (`termList`), in a model with
bounded folds and integer division. The semantic generators of `TerminalSum2.lean` are these
list forms at the data renamed along `θ`.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

@[blueprint "uni:mt2-getd-map-map"
  (statement := /-- $F(l_i)=(F(l))_i$ for a map $F$ of the entries of lists, with the empty
    list as default. -/)]
theorem getD_map_map {β γ : Type*} (l : List (List β)) (F : β → γ) (i : ℕ) :
    (l.getD i []).map F = (l.map (List.map F)).getD i [] := by
  rw [show ([] : List γ) = List.map F [] from rfl, List.getD_map]

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

@[blueprint "uni:mt2-leaf-z-gen-poly-time"
  (statement := /-- The generator of the zero leaf, list form, is polynomial-time in the images
    of $\Phi$, $g$, the factors, the variables and the position of the zero factor. -/)]
theorem L.leafZ.gen_polyTime {Φ : α → Expr W} {g : α → ℤ} {As : α → List (Expr W)}
    {X : α → List W} {j₀ : α → ℕ} (hΦ : PolyTime fun x => ofExpr (Φ x)) (hg : PolyTime g)
    (hA : PolyTime fun x => (As x).map ofExpr) (hX : PolyTime X) (hj : PolyTime j₀) :
    PolyTime fun x => L.leafZ.gen (Φ x) (g x) (As x) (X x) (j₀ x) := by
  have ie : PolyTime fun x => ofExpr ((As x).getD (j₀ x) (const 0)) := by
    simp only [ofExpr_getD]
    simp only [ofExpr]
    fun_prop
  have i0 : PolyTime fun _ : α => ofExpr (const 0 : Expr W) := by simp only [ofExpr]; fun_prop
  have z1 := L.ttEq₀.gen_polyTime hX ie i0
  have h₁ : PolyTime fun x => ((As x).take (j₀ x)).map ofExpr := by
    simpa [List.map_take] using (by fun_prop : PolyTime fun x => ((As x).map ofExpr).take (j₀ x))
  have h₂ : PolyTime fun x => ((As x).drop (j₀ x + 1)).map ofExpr := by
    simpa [List.map_drop] using
      (by fun_prop : PolyTime fun x => ((As x).map ofExpr).drop (j₀ x + 1))
  have z2 := L.prodEqZero₀.gen_polyTime h₁ h₂ ie z1
  have ig : PolyTime fun x => ofExpr (const (g x) : Expr W) := by simp only [ofExpr]; fun_prop
  have z4 := L.mulZero₀.gen_polyTime ig
  have z6 := L.mulZero₀.gen_polyTime hΦ
  lcertL [L.leafZ.gen, L.leafZ.pack]

/-- The branch of a leaf with records of one leaf, list form, is polynomial-time (under the
hypotheses of the certificate of a leaf with records). -/
@[blueprint "uni:mt2-leaf-t-branch-poly-time"
  (statement := /-- The branch of a leaf with records (the terminal representation followed by
    the reindexing) is polynomial-time in the images of its data, if no orbit has an empty list
    of records and the expansion never has more terms than there are records. -/)]
theorem L.leafT.branch_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold]
    {ps : α → List (Expr W)} {bs : α → List (List (Expr W))} {Xb : α → List (List W)}
    {gsg : α → ℤ} {As : α → List (Expr W)} {Xs : α → List (List W)}
    {sgs : α → List (List ℤ)} {Hs : α → List (List (List (Expr W)))} {Lb : α → ℕ}
    {ks : α → List (List ℕ)} {Tbs : α → List (List (Expr W))} {trs : α → List (Expr W)}
    (hps : PolyTime fun x => (ps x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map (List.map ofExpr)) (hXb : PolyTime Xb)
    (hg : PolyTime gsg) (hA : PolyTime fun x => (As x).map ofExpr) (hX : PolyTime Xs)
    (hs : PolyTime sgs) (hH : PolyTime fun x => (Hs x).map (List.map (List.map ofExpr)))
    (hL : PolyTime Lb) (hk : PolyTime ks)
    (hT : PolyTime fun x => (Tbs x).map (List.map ofExpr))
    (htrs : PolyTime fun x => (trs x).map ofExpr)
    (hne : ∀ x, ∀ j < (Hs x).length, (Hs x).getD j [] ≠ [])
    (hlen : ∀ x, Hs x ≠ [] → (choices (facL (sgs x) (Hs x))).length ≤ (ks x).length) :
    PolyTime fun x => L.eqTrans₀.gen (mul (prod (ps x)) (mul (const (gsg x)) (prod (As x))))
      (sum (leafTermsL (gsg x) (Hs x).length (Lb x) (sgs x) (ks x) (Tbs x))) (sum (trs x))
      (L.leafList.gen (ps x) (bs x) (Xb x) (gsg x) (As x) (Xs x) (sgs x) (Hs x) (Lb x) (ks x)
        (Tbs x))
      (L.sumPerm₀.gen (leafTermsL (gsg x) (Hs x).length (Lb x) (sgs x) (ks x) (Tbs x))
        (trs x)) := by
  have hn : PolyTime fun x => (Hs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((Hs x).map (List.map (List.map ofExpr))).length)
  have hs1 := polyTime_fst (β := ℕ) hs
  have hk1 := polyTime_fst (β := ℕ) hk
  have hn1 := polyTime_fst (β := ℕ) hn
  have hL1 := polyTime_fst (β := ℕ) hL
  have hT1 := polyTime_fst (β := ℕ) hT
  have hg1 := polyTime_fst (β := ℕ) hg
  have hL2 := polyTime_fst (β := ℕ) hL1
  have hT2 := polyTime_fst (β := ℕ) hT1
  have hsg1 : PolyTime fun p : α × ℕ => signL (Hs p.1).length (sgs p.1) ((ks p.1).getD p.2 []) :=
    PolyTime.intProd (by unfold sgAt; fun_prop)
  have iTb : PolyTime fun p : α × ℕ => ofExpr (tabsL (Lb p.1) ((Tbs p.1).getD p.2 [])) := by
    simp only [tabsL, ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, ofExpr_getD,
      getD_map_ofExprs]
    fun_prop
  have hLT : PolyTime fun x =>
      (leafTermsL (gsg x) (Hs x).length (Lb x) (sgs x) (ks x) (Tbs x)).map ofExpr := by
    simp only [leafTermsL, List.map_map, Function.comp_def]
    simp only [ofExpr] at iTb ⊢
    fun_prop
  have h1 := L.leafList.gen_polyTime hps hbs hXb hg hA hX hs hH hL hk hT hne hlen
  have h2 := L.sumPerm₀.gen_polyTime hLT htrs
  have ia : PolyTime fun x => ofExpr (mul (prod (ps x)) (mul (const (gsg x)) (prod (As x)))) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have ib : PolyTime fun x =>
      ofExpr (sum (leafTermsL (gsg x) (Hs x).length (Lb x) (sgs x) (ks x) (Tbs x))) := by
    simp only [ofExpr, ofExprList_eq_map] at hLT ⊢
    fun_prop
  have id : PolyTime fun x => ofExpr (sum (trs x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  exact L.eqTrans₀.gen_polyTime ia ib id h1 h2

/-- **Certificate of one leaf, list form.** The test on the numbers of records is a function of
the images; in the branch of a leaf with records the data are those of the list form when the
test succeeds and empty otherwise (the branch is not taken), so that the certificate of the
leaf with records applies to every input. -/
@[blueprint "uni:mt2-leaf-t-gen-poly-time"
  (statement := /-- \textbf{Certificate of one leaf, list form.} In a model with bounded folds
    and integer division: if the images of the data are polynomial-time and the expansion of
    the factor lists never has more terms than there are records, the generator of one leaf is
    polynomial-time. -/)]
theorem L.leafT.gen_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold]
    {ps : α → List (Expr W)} {bs : α → List (List (Expr W))} {Xb : α → List (List W)}
    {gsg : α → ℤ} {As : α → List (Expr W)} {Xs : α → List (List W)}
    {sgs : α → List (List ℤ)} {Hs : α → List (List (List (Expr W)))} {Lb : α → ℕ}
    {ks : α → List (List ℕ)} {Tbs : α → List (List (Expr W))} {trs : α → List (Expr W)}
    (hps : PolyTime fun x => (ps x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map (List.map ofExpr)) (hXb : PolyTime Xb)
    (hg : PolyTime gsg) (hA : PolyTime fun x => (As x).map ofExpr) (hX : PolyTime Xs)
    (hs : PolyTime sgs) (hH : PolyTime fun x => (Hs x).map (List.map (List.map ofExpr)))
    (hL : PolyTime Lb) (hk : PolyTime ks)
    (hT : PolyTime fun x => (Tbs x).map (List.map ofExpr))
    (htrs : PolyTime fun x => (trs x).map ofExpr)
    (hlen : ∀ x, Hs x ≠ [] → (choices (facL (sgs x) (Hs x))).length ≤ (ks x).length) :
    PolyTime fun x => L.leafT.gen (ps x) (bs x) (Xb x) (gsg x) (As x) (Xs x) (sgs x) (Hs x)
      (Lb x) (ks x) (Tbs x) (trs x) := by
  have hlH : PolyTime fun x => (Hs x).map List.length := by
    refine (by fun_prop : PolyTime fun x =>
      ((Hs x).map (List.map (List.map ofExpr))).map List.length).congr fun x => ?_
    simp
  have hn : PolyTime fun x => (Hs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((Hs x).map (List.map (List.map ofExpr))).length)
  have hc : PolyTime fun x => decide (((Hs x).map List.length).idxOf 0 = (Hs x).length) := by
    fun_prop
  /- the branch of a leaf with records, on sanitized data -/
  have hH' : PolyTime fun x => (if ((Hs x).map List.length).idxOf 0 = (Hs x).length then Hs x
      else []).map (List.map (List.map ofExpr)) := by
    refine (PolyTime.ite (c := fun x => ((Hs x).map List.length).idxOf 0 = (Hs x).length) hc hH
      (by fun_prop : PolyTime fun _ : α => ([] : List (List (List (FExpr W)))))).congr
        fun x => ?_
    split_ifs <;> rfl
  have hk' : PolyTime fun x => if ((Hs x).map List.length).idxOf 0 = (Hs x).length then ks x
      else [[]] := PolyTime.ite hc hk (by fun_prop)
  have hne' : ∀ x, ∀ j < (if ((Hs x).map List.length).idxOf 0 = (Hs x).length then Hs x
      else []).length, (if ((Hs x).map List.length).idxOf 0 = (Hs x).length then Hs x
      else []).getD j [] ≠ [] := by
    intro x j hj he
    split_ifs at hj he with h0
    · have hmem : 0 ∈ (Hs x).map List.length := List.mem_map.2 ⟨(Hs x).getD j [],
        by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _, by rw [he]; rfl⟩
      have := List.idxOf_lt_length_iff.2 hmem
      rw [h0, List.length_map] at this
      exact lt_irrefl _ this
    · simp at hj
  have hlen' : ∀ x, (if ((Hs x).map List.length).idxOf 0 = (Hs x).length then Hs x
      else []) ≠ [] → (choices (facL (sgs x) (if ((Hs x).map List.length).idxOf 0 = (Hs x).length
      then Hs x else []))).length ≤ (if ((Hs x).map List.length).idxOf 0 = (Hs x).length
      then ks x else [[]]).length := by
    intro x hx
    split_ifs at hx ⊢
    · exact hlen x hx
    · exact absurd rfl hx
  have b1 := L.leafT.branch_polyTime hps hbs hXb hg hA hX hs hH' hL hk' hT htrs hne' hlen'
  have hj : PolyTime fun x => ((Hs x).map List.length).idxOf 0 := by fun_prop
  have iPs : PolyTime fun x => ofExpr (prod (ps x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have b2 := L.leafZ.gen_polyTime iPs hg hA (X := fun x => (Xs x).getD
    (((Hs x).map List.length).idxOf 0) []) (by fun_prop) hj
  refine (PolyTime.ite (c := fun x => ((Hs x).map List.length).idxOf 0 = (Hs x).length) hc b1
    b2).congr fun x => ?_
  simp only [L.leafT.gen, L.leafT.pack]
  by_cases h : ((Hs x).map List.length).idxOf 0 = (Hs x).length
  · simp only [h, ite_true]
  · simp only [h, ite_false]

/-- **Certificate of the terminal expansion, list form.** -/
@[blueprint "uni:mt2-term-list-gen-poly-time"
  (statement := /-- \textbf{Certificate of the terminal expansion, list form.} In a model with
    bounded folds and integer division: if the images of all data are polynomial-time, no
    factor list of the orbit-labelled decomposition is empty, its expansion has at most as many
    terms as there are indices, and the expansion of every leaf never has more terms than its
    records, the generator is polynomial-time. -/)]
theorem L.termList.gen_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold]
    {ws : α → List (Expr W)} {gs : α → List (List (Expr W))} {Xs : α → List (List W)}
    {sgo : α → List ℤ} {gsg : α → ℤ} {Ls : α → List (List (Expr W))} {ps : α → List (Expr W)}
    {bsL : α → List (List (List (Expr W)))} {XbL : α → List (List (List W))}
    {AsL : α → List (List (Expr W))} {sgsL : α → List (List (List ℤ))}
    {HsL : α → List (List (List (List (Expr W))))} {Lb : α → ℕ}
    {ksL : α → List (List (List ℕ))} {TbsL : α → List (List (List (Expr W)))}
    {trsL : α → List (List (Expr W))} {tts : α → List (Expr W)}
    (hws : PolyTime fun x => (ws x).map ofExpr)
    (hgs : PolyTime fun x => (gs x).map (List.map ofExpr)) (hXs : PolyTime Xs)
    (hsgo : PolyTime sgo) (hg : PolyTime gsg)
    (hLs : PolyTime fun x => (Ls x).map (List.map ofExpr))
    (hps : PolyTime fun x => (ps x).map ofExpr)
    (hbs : PolyTime fun x => (bsL x).map (List.map (List.map ofExpr))) (hXb : PolyTime XbL)
    (hA : PolyTime fun x => (AsL x).map (List.map ofExpr)) (hs : PolyTime sgsL)
    (hH : PolyTime fun x => (HsL x).map (List.map (List.map (List.map ofExpr))))
    (hL : PolyTime Lb) (hk : PolyTime ksL)
    (hT : PolyTime fun x => (TbsL x).map (List.map (List.map ofExpr)))
    (htrs : PolyTime fun x => (trsL x).map (List.map ofExpr))
    (htts : PolyTime fun x => (tts x).map ofExpr)
    (hne : ∀ x, ∀ B ∈ Ls x, B ≠ [])
    (hlenO : ∀ x, (choices (Ls x)).length ≤ (AsL x).length)
    (hlen : ∀ x i, (HsL x).getD i [] ≠ [] →
      (choices (facL ((sgsL x).getD i []) ((HsL x).getD i []))).length ≤
      ((ksL x).getD i []).length) :
    PolyTime fun x => L.termList.gen (ws x) (gs x) (Xs x) (sgo x) (gsg x) (Ls x) (ps x) (bsL x)
      (XbL x) (AsL x) (sgsL x) (HsL x) (Lb x) (ksL x) (TbsL x) (trsL x) (tts x) := by
  have hM : PolyTime fun x => (AsL x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((AsL x).map (List.map ofExpr)).length)
  have hA1 := polyTime_fst (β := ℕ) hA
  have hg1 := polyTime_fst (β := ℕ) hg
  have htrs1 := polyTime_fst (β := ℕ) htrs
  have hps1 := polyTime_fst (β := ℕ) hps
  have hbs1 := polyTime_fst (β := ℕ) hbs
  have hH1 := polyTime_fst (β := ℕ) hH
  have hT1 := polyTime_fst (β := ℕ) hT
  have hts : PolyTime fun x =>
      ((List.range (AsL x).length).map fun i => prod ((AsL x).getD i [])).map ofExpr := by
    simp only [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map, getD_map_ofExprs]
    fun_prop
  have o1 := L.orbList.gen_polyTime hws hgs hXs hsgo hg hLs hts hne
    (fun x => by simpa using hlenO x)
  have iPs : PolyTime fun x => ofExpr (prod (ps x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iWs : PolyTime fun x => ofExpr (prod (ws x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iG : PolyTime fun x => ofExpr (const (gsg x) : Expr W) := by
    simp only [ofExpr]
    fun_prop
  have iSt : PolyTime fun x => ofExpr (sum ((List.range (AsL x).length).map fun i =>
      prod ((AsL x).getD i []))) := by
    simp only [ofExpr, ofExprList_eq_map] at hts ⊢
    fun_prop
  have iGS : PolyTime fun x => ofExpr (mul (const (gsg x)) (sum ((List.range (AsL x).length).map
      fun i => prod ((AsL x).getD i [])))) := by
    simp only [ofExpr] at iG iSt ⊢
    fun_prop
  have hts2 : PolyTime fun x => ((List.range (AsL x).length).map fun i =>
      mul (const (gsg x)) (prod ((AsL x).getD i []))).map ofExpr := by
    simp only [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map, getD_map_ofExprs]
    fun_prop
  have iS2 : PolyTime fun x => ofExpr (sum ((List.range (AsL x).length).map fun i =>
      mul (const (gsg x)) (prod ((AsL x).getD i [])))) := by
    simp only [ofExpr, ofExprList_eq_map] at hts2 ⊢
    fun_prop
  have iPS2 : PolyTime fun x => ofExpr (mul (prod (ps x)) (sum ((List.range (AsL x).length).map
      fun i => mul (const (gsg x)) (prod ((AsL x).getD i []))))) := by
    simp only [ofExpr] at iPs iS2 ⊢
    fun_prop
  have hts3 : PolyTime fun x => ((List.range (AsL x).length).map fun i =>
      mul (prod (ps x)) (mul (const (gsg x)) (prod ((AsL x).getD i [])))).map ofExpr := by
    simp only [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map, getD_map_ofExprs]
    fun_prop
  have iS3 : PolyTime fun x => ofExpr (sum ((List.range (AsL x).length).map fun i =>
      mul (prod (ps x)) (mul (const (gsg x)) (prod ((AsL x).getD i []))))) := by
    simp only [ofExpr, ofExprList_eq_map] at hts3 ⊢
    fun_prop
  have hts4 : PolyTime fun x => ((List.range (AsL x).length).map fun i =>
      sum ((trsL x).getD i [])).map ofExpr := by
    simp only [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map, getD_map_ofExprs]
    fun_prop
  have iS4 : PolyTime fun x => ofExpr (sum ((List.range (AsL x).length).map fun i =>
      sum ((trsL x).getD i []))) := by
    simp only [ofExpr, ofExprList_eq_map] at hts4 ⊢
    fun_prop
  have iTT : PolyTime fun x => ofExpr (sum (tts x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iL : PolyTime fun x => ofExpr (mul (prod (ps x)) (prod (ws x))) := by
    simp only [ofExpr] at iPs iWs ⊢
    fun_prop
  have iR1 : PolyTime fun x => ofExpr (mul (prod (ps x)) (mul (const (gsg x))
      (sum ((List.range (AsL x).length).map fun i => prod ((AsL x).getD i []))))) := by
    simp only [ofExpr] at iPs iGS ⊢
    fun_prop
  have t1 := L.mulLeft₀.gen_polyTime iPs iWs iGS o1
  have t2 := L.mulSum₀.gen_polyTime iG hts
  have t3 := L.mulLeft₀.gen_polyTime iPs iGS iS2 t2
  have t4 := L.mulSum₀.gen_polyTime iPs hts2
  have ibs : PolyTime fun p : α × ℕ => ((bsL p.1).getD p.2 []).map (List.map ofExpr) := by
    simp only [getD_map_map]
    fun_prop
  have iAs : PolyTime fun p : α × ℕ => ((AsL p.1).getD p.2 []).map ofExpr := by
    simp only [getD_map_map]
    fun_prop
  have iHs : PolyTime fun p : α × ℕ =>
      ((HsL p.1).getD p.2 []).map (List.map (List.map ofExpr)) := by
    simp only [getD_map_map]
    fun_prop
  have iTbs : PolyTime fun p : α × ℕ => ((TbsL p.1).getD p.2 []).map (List.map ofExpr) := by
    simp only [getD_map_map]
    fun_prop
  have itrs : PolyTime fun p : α × ℕ => ((trsL p.1).getD p.2 []).map ofExpr := by
    simp only [getD_map_map]
    fun_prop
  have hπ := L.leafT.gen_polyTime (ps := fun p : α × ℕ => ps p.1)
    (Xb := fun p => (XbL p.1).getD p.2 []) (gsg := fun p => gsg p.1) (Xs := fun p => Xs p.1)
    (sgs := fun p => (sgsL p.1).getD p.2 []) (Lb := fun p => Lb p.1)
    (ks := fun p => (ksL p.1).getD p.2 []) (polyTime_fst (β := ℕ) hps) ibs (by fun_prop) hg1 iAs
    (polyTime_fst (β := ℕ) hXs) (by fun_prop) iHs (polyTime_fst (β := ℕ) hL) (by fun_prop) iTbs
    itrs (fun p => hlen p.1 p.2)
  have ia : PolyTime fun p : α × ℕ =>
      ofExpr (mul (prod (ps p.1)) (mul (const (gsg p.1)) (prod ((AsL p.1).getD p.2 [])))) := by
    simp only [ofExpr, ofExprList_eq_map] at iAs ⊢
    fun_prop
  have ib : PolyTime fun p : α × ℕ => ofExpr (sum ((trsL p.1).getD p.2 [])) := by
    simp only [ofExpr, ofExprList_eq_map] at itrs ⊢
    fun_prop
  have t5 := L.congrSum₀.gen_polyTime (l := fun x => List.range (AsL x).length)
    (a := fun x i => mul (prod (ps x)) (mul (const (gsg x)) (prod ((AsL x).getD i []))))
    (b := fun x i => sum ((trsL x).getD i []))
    (π := fun x i => L.leafT.gen (ps x) ((bsL x).getD i []) ((XbL x).getD i []) (gsg x)
      ((AsL x).getD i []) (Xs x) ((sgsL x).getD i []) ((HsL x).getD i []) (Lb x)
      ((ksL x).getD i []) ((TbsL x).getD i []) ((trsL x).getD i [])) (by fun_prop) ia ib hπ
  have t6 := L.sumPerm₀.gen_polyTime hts4 htts
  simp only [L.termList.gen, L.termList.pack]
  exact L.eqTrans₀.gen_polyTime iL iS4 iTT
    (L.eqTrans₀.gen_polyTime iL iS3 iS4
      (L.eqTrans₀.gen_polyTime iL iPS2 iS3
        (L.eqTrans₀.gen_polyTime iL iR1 iPS2 t1 t3) t4) t5) t6

end Certs

end Certified

end TC0SubExp
