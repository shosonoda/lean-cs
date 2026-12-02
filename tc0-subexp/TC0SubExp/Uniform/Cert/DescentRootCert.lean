import TC0SubExp.Uniform.Cert.Descent
import TC0SubExp.Uniform.Cert.Erase
import TC0SubExp.Uniform.Cert.ListsACert
import TC0SubExp.Uniform.Side.TupleCert2

/-!
# Certificates of the root of the descent (stage U5, part G-root)

The generators of `Uniform/Cert/Descent.lean` whose data are semantic: the three rules for a
block product with constant tables (`tabExpr_eq_const_cert`, `termExpr_eq_constTermExpr_cert`,
`toExpr_eq_constExpr_cert`) and the root of the descent (`root_cert`).

* **Closed forms.** For a block product in a layout `blk : X → Fin L` read through a layout view
  `ℓ` along an erasure `θ` (`LayoutIs`, `Uniform/Side/TupleView.lean`) whose terms have views
  (`TermIsAt`), the erased lists of the three generators are first-order functions of the
  layout view and of the views of the terms: `rcTabF ℓ a j`, `rcTermF ℓ a`, `rcRepF ℓ vs`
  (`rcTab_erase`, `rcTerm_erase`, `rcRep_erase`). The constant of a table is the last entry of
  its list of values (the value at the all-zero assignment, `tab_false_termIsAt`), so no
  hypothesis of constancy enters the certificates.
* **Certificates** (`…gen_polyTime`): for families of block products over any variable and
  index types, with `TermIsAt` views along `LayoutIs`; and over `{0,…,n-1}` with `TermIs` views
  (`…gen_polyTime_fin`, erasure `Fin.val`).
* **The root.** The representation of `root_cert` lives over the endpoint bits `Fin nE ⊕ Fin nE`
  of a network over `Fin` types, in the layout of the physical blocks of a direction, read through
  `physLView` along `bitNum`: the `TermIsAt` form is the one it consumes. With the adapted
  permutations and the enumerations `tupleRecordsEnumL` of the records, the erased generator is
  `rcRootF` of the pad, the cap `S`, the number of letters, the network view, the atlas datum, the
  descent blocks as lists and the list of the (direction, entries) data of the tuples in the
  enumeration of the tuples (`rcRoot_erase`), through the closed forms of
  `Uniform/Side/TupleView3.lean` (`termIsAt_tupleRep`, `tupleRecsF_eq`); certificate
  `Certified.L.rootCert.gen_polyTime`.
-/

namespace TC0SubExp

namespace Uniform.Side

open CertFO Certified

/-! ## The closed forms of the constant-table generators -/

section ClosedForms

@[blueprint "uni:groot-cst-of"
  (statement := /-- The constant of a list of values of a table: its last entry (the value at the
    all-zero assignment, the last assignment of the enumeration). -/)]
def cstOfVals (vals : List ℤ) : ℤ := vals.getD (vals.length - 1) 0

@[blueprint "uni:groot-idx-of-map-cons"
  (statement := /-- The position of $b\,r$ among the lists $b\,a$, $a\in A$, is the position of
    $r$ in $A$. -/)]
theorem idxOf_map_cons (b : Bool) (r : List Bool) :
    ∀ A : List (List Bool), (A.map (b :: ·)).idxOf (b :: r) = A.idxOf r
  | [] => rfl
  | c :: A => by
    simp only [List.map_cons, List.idxOf_cons, idxOf_map_cons b r A]
    simp

@[blueprint "uni:groot-idx-of-replicate-false"
  (statement := /-- The all-zero assignment is the last of the $2^q$ assignments of $q$
    variables. -/)]
theorem idxOf_replicate_false : ∀ q : ℕ,
    (Cert.assignments q).idxOf (List.replicate q false) = 2 ^ q - 1
  | 0 => rfl
  | q + 1 => by
    rw [Cert.assignments, List.replicate_succ, List.idxOf_append_of_notMem, List.length_map,
      idxOf_map_cons, idxOf_replicate_false q, Cert.EncSize.length_assignments]
    · have := Nat.one_le_two_pow (n := q)
      rw [pow_succ]
      omega
    · simp

variable {X : Type*} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ}
  {ℓ : LView} {ι : Type*}

omit [DecidableEq X] in
@[blueprint "uni:groot-tab-false-term-is-at"
  (statement := /-- If the term $i$ has the view $(u,(\mathbf f_j)_j)$ through a layout view, the
    value of the table $f_{ij}$ at the all-zero assignment is the last entry of
    $\mathbf f_j$. -/)]
theorem tab_false_termIsAt (hL : LayoutIs blk θ ℓ) {F : BlockProduct blk ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIsAt blk ℓ F i a) (j : Fin L) :
    F.tab i j (fun _ => false) = cstOfVals (a.2.getD j []) := by
  have h := (hF.2 j).2 fun _ => false
  have hlen := (hF.2 j).1
  have hq : (Layout.blockVars blk j).length = (ℓ.blockVarsN j).length := by
    rw [← hL.map_blockVars j, List.length_map]
  change F.tab i j (fun _ => false) = _ at h
  rw [h, List.map_const', hq, tabFun, List.take_replicate, min_self, idxOf_replicate_false,
    cstOfVals, hlen, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by have := Nat.one_le_two_pow (n := (ℓ.blockVarsN j).length); omega),
    List.getD_eq_getElem?_getD]

@[blueprint "uni:groot-tabulate-term-is-at"
  (statement := /-- If the term $i$ has the view $(u,(\mathbf f_j)_j)$ through a layout view, the
    tabulation of $f_{ij}$ on the assignments of the variables of the block $j$ is
    $\mathbf f_j$. -/)]
theorem tabulate_termIsAt (hL : LayoutIs blk θ ℓ) {F : BlockProduct blk ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIsAt blk ℓ F i a) (j : Fin L) :
    (tabulate (Layout.blockVars blk j).length fun b =>
      F.tab i j (Layout.restr blk j (assignOf (Layout.blockVars blk j) b))) = a.2.getD j [] := by
  have h := img_tabExpr_termIsAt hL hF j
  simp only [BlockProduct.tabExpr, tabOf, ofExpr, FExpr.map] at h
  exact (FExpr.tab.inj h).2

@[blueprint "uni:groot-tab-eq-f"
  (statement := /-- The first-order equation $\mathrm{Tab}_{\mathbf f_j}(X_j)=\underline c$ of the
    block $j$ of a term view, $c$ the constant of $\mathbf f_j$. -/)]
def rcTabEqF (ℓ : LView) (a : ℤ × List (List ℤ)) (j : ℕ) : FAtom ℕ :=
  .eq (.tab (ℓ.blockVarsN j) (a.2.getD j [])) (.const (cstOfVals (a.2.getD j [])))

@[blueprint "uni:groot-tab-f"
  (statement := /-- \textbf{The erased list of a constant table}: one truth-table axiom on the
    variables of the block and a weakening. -/)]
def rcTabF (ℓ : LView) (a : ℤ × List (List ℤ)) (j : ℕ) : List (FStep ℕ) :=
  [.ax (.tt (ℓ.blockVarsN j) [] [rcTabEqF ℓ a j]),
    .struct ⟨[], [rcTabEqF ℓ a j]⟩ ⟨[], [rcTabEqF ℓ a j]⟩]

@[blueprint "uni:groot-tabs-f"
  (statement := /-- The table terms of a term view, in the order of the blocks. -/)]
def rcTabsF (ℓ : LView) (a : ℤ × List (List ℤ)) : List (FExpr ℕ) :=
  (List.range ℓ.1).map fun j => .tab (ℓ.blockVarsN j) (a.2.getD j [])

@[blueprint "uni:groot-csts-f"
  (statement := /-- The constants of the tables of a term view, in the order of the blocks. -/)]
def rcCstsF (ℓ : LView) (a : ℤ × List (List ℤ)) : List (FExpr ℕ) :=
  (List.range ℓ.1).map fun j => .const (cstOfVals (a.2.getD j []))

@[blueprint "uni:groot-tab-eqs-f"
  (statement := /-- The equations of the tables of a term view with their constants. -/)]
def rcTabEqsF (ℓ : LView) (a : ℤ × List (List ℤ)) : List (FAtom ℕ) :=
  (List.range ℓ.1).map fun j => rcTabEqF ℓ a j

@[blueprint "uni:groot-tab-boxes-f"
  (statement := /-- The equations of the tables with their erased lists. -/)]
def rcTabBoxesF (ℓ : LView) (a : ℤ × List (List ℤ)) : List (FAtom ℕ × List (FStep ℕ)) :=
  (List.range ℓ.1).map fun j => (rcTabEqF ℓ a j, rcTabF ℓ a j)

@[blueprint "uni:groot-const-term-of"
  (statement := /-- The first-order closed expression of a term view:
    $\underline u\cdot\prod(\underline{c_j})_{j<L}$. -/)]
def rcConstTermOf (ℓ : LView) (a : ℤ × List (List ℤ)) : FExpr ℕ :=
  .mul (.const a.1) (.prod (rcCstsF ℓ a))

@[blueprint "uni:groot-term-eq-f"
  (statement := /-- The equation of a term view with its closed expression. -/)]
def rcTermEqF (ℓ : LView) (a : ℤ × List (List ℤ)) : FAtom ℕ :=
  .eq (termOf ℓ a) (rcConstTermOf ℓ a)

@[blueprint "uni:groot-prod-eq-f"
  (statement := /-- The equation of the product of the tables of a term view with the product of
    their constants. -/)]
def rcProdEqF (ℓ : LView) (a : ℤ × List (List ℤ)) : FAtom ℕ :=
  .eq (.prod (rcTabsF ℓ a)) (.prod (rcCstsF ℓ a))

@[blueprint "uni:groot-coef-eq-f"
  (statement := /-- The reflexive equation of the coefficient of a term view. -/)]
def rcCoefEqF (a : ℤ × List (List ℤ)) : FAtom ℕ := .eq (.const a.1) (.const a.1)

@[blueprint "uni:groot-term-f"
  (statement := /-- \textbf{The erased list of a term with constant tables}: reflexivity of the
    coefficient, congruence of the product over the tables (with the lists of the tables), and
    congruence of the product with the coefficient, assembled by the first-order cut. -/)]
def rcTermF (ℓ : LView) (a : ℤ × List (List ℤ)) : List (FStep ℕ) :=
  Cert.cutListF [] [rcTermEqF ℓ a]
    [(rcCoefEqF a, Cert.cutListF [] [rcCoefEqF a] []
        ([.ax (.refl (.const a.1))] ++ [.struct ⟨[], [rcCoefEqF a]⟩ ⟨[], [rcCoefEqF a]⟩])),
      (rcProdEqF ℓ a, Cert.cutListF [] [rcProdEqF ℓ a] (rcTabBoxesF ℓ a)
        ([.ax (.congrProd (rcTabsF ℓ a) (rcCstsF ℓ a))] ++
          [.struct ⟨rcTabEqsF ℓ a, [rcProdEqF ℓ a]⟩ ⟨rcTabEqsF ℓ a ++ [], [rcProdEqF ℓ a]⟩]))]
    ([.ax (.congrMul (.const a.1) (.const a.1) (.prod (rcTabsF ℓ a)) (.prod (rcCstsF ℓ a)))] ++
      [.struct ⟨[rcCoefEqF a, rcProdEqF ℓ a], [rcTermEqF ℓ a]⟩
        ⟨[rcCoefEqF a, rcProdEqF ℓ a] ++ [], [rcTermEqF ℓ a]⟩])

@[blueprint "uni:groot-rep-eq-f"
  (statement := /-- The equation of the expression of a terms view with its closed
    expression. -/)]
def rcRepEqF (ℓ : LView) (vs : List (ℤ × List (List ℤ))) : FAtom ℕ :=
  .eq (.sum (vs.map (termOf ℓ))) (.sum (vs.map (rcConstTermOf ℓ)))

@[blueprint "uni:groot-rep-f"
  (statement := /-- \textbf{The erased list of a representation with constant tables}: the lists
    of the terms and congruence of the sum, assembled by the first-order cut. -/)]
def rcRepF (ℓ : LView) (vs : List (ℤ × List (List ℤ))) : List (FStep ℕ) :=
  Cert.cutListF [] [rcRepEqF ℓ vs] (vs.map fun a => (rcTermEqF ℓ a, rcTermF ℓ a))
    ([.ax (.congrSum (vs.map (termOf ℓ)) (vs.map (rcConstTermOf ℓ)))] ++
      [.struct ⟨vs.map (rcTermEqF ℓ), [rcRepEqF ℓ vs]⟩
        ⟨vs.map (rcTermEqF ℓ) ++ [], [rcRepEqF ℓ vs]⟩])

omit [DecidableEq X] in
@[blueprint "uni:groot-map-fin-range-layout"
  (statement := /-- A map over the blocks $0,\dots,L-1$ of a function of the number of the block
    is the map over $0,\dots,L'-1$, $L'$ the number of blocks of the layout view. -/)]
theorem map_finRange_layout {β : Type*} (hL : LayoutIs blk θ ℓ) (g : ℕ → β) :
    (List.finRange L).map (fun j => g j.val) = (List.range ℓ.1).map g := by
  rw [hL.1, map_finRange_val]

omit [DecidableEq X] in
@[blueprint "uni:groot-img-const-term-expr"
  (statement := /-- If the term $i$ has the view $a$ through a layout view along $\theta$, the
    erased first-order form of its closed expression is the closed expression of $a$. -/)]
theorem img_constTermExpr_termIsAt (hL : LayoutIs blk θ ℓ) {F : BlockProduct blk ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIsAt blk ℓ F i a) :
    (ofExpr (F.constTermExpr i)).map θ = rcConstTermOf ℓ a := by
  have h2 := map_finRange_layout hL fun j => (FExpr.const (cstOfVals (a.2.getD j [])) : FExpr ℕ)
  simp only [BlockProduct.constTermExpr, ofExpr, FExpr.map, ofExprList_eq_map,
    FExpr.mapList_eq_map, List.map_map, Function.comp_def, tab_false_termIsAt hL hF, hF.1, h2,
    rcConstTermOf, rcCstsF]

variable [Fintype X]

@[blueprint "uni:groot-tab-erase"
  (statement := /-- \textbf{The erased generator of a constant table} is the closed form
    $\mathrm{rcTabF}$ of the layout view, the view of the term and the block. -/)]
theorem rcTab_erase [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (i : ι)
    {a : ℤ × List (List ℤ)} (hL : LayoutIs blk θ ℓ) (hF : TermIsAt blk ℓ F i a) (j : Fin L) :
    (BlockProduct.L.tabExprEqConstCert.gen F i j).map (FStep.map θ) = rcTabF ℓ a j := by
  erase_simp [BlockProduct.L.tabExprEqConstCert.gen, BlockProduct.L.tabExprEqConstCert.pack,
    Cert.L.tabConst.gen, Cert.L.tabConst.pack, Cert.Lists.L.weaken.gen, Cert.Lists.L.weaken.pack,
    tabulate_termIsAt hL hF, tab_false_termIsAt hL hF, hL.map_blockVars]
  simp only [rcTabF, rcTabEqF, List.singleton_append]

@[blueprint "uni:groot-term-erase"
  (statement := /-- \textbf{The erased generator of a term with constant tables} is the closed
    form $\mathrm{rcTermF}$ of the layout view and the view of the term. -/)]
theorem rcTerm_erase [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (i : ι)
    {a : ℤ × List (List ℤ)} (hL : LayoutIs blk θ ℓ) (hF : TermIsAt blk ℓ F i a) :
    (BlockProduct.L.termExprEqConstTermExprCert.gen F i).map (FStep.map θ) = rcTermF ℓ a := by
  have h1 := map_finRange_layout hL fun j => FExpr.tab (ℓ.blockVarsN j) (a.2.getD j [])
  have h2 := map_finRange_layout hL fun j => (FExpr.const (cstOfVals (a.2.getD j [])) : FExpr ℕ)
  have h3 := map_finRange_layout hL fun j => rcTabEqF ℓ a j
  have h4 := map_finRange_layout hL fun j => (rcTabEqF ℓ a j, rcTabF ℓ a j)
  simp only [rcTabEqF] at h3 h4
  erase_simp [BlockProduct.L.termExprEqConstTermExprCert.gen,
    BlockProduct.L.termExprEqConstTermExprCert.pack, rcTab_erase F i hL hF,
    img_tabExpr_termIsAt hL hF, tab_false_termIsAt hL hF, hF.1, h1, h2, h3, h4]
  rfl

@[blueprint "uni:groot-rep-erase"
  (statement := /-- \textbf{The erased generator of a representation with constant tables} is the
    closed form $\mathrm{rcRepF}$ of the layout view and the list of the views of the terms in
    the enumeration. -/)]
theorem rcRep_erase [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    {v : ι → ℤ × List (List ℤ)} (hL : LayoutIs blk θ ℓ) (hF : ∀ i, TermIsAt blk ℓ F i (v i))
    {vs : List (ℤ × List (List ℤ))} (hvs : (enum ι).map v = vs) :
    (BlockProduct.L.toExprEqConstExprCert.gen F).map (FStep.map θ) = rcRepF ℓ vs := by
  subst hvs
  erase_simp [BlockProduct.L.toExprEqConstExprCert.gen,
    BlockProduct.L.toExprEqConstExprCert.pack, fun i => rcTerm_erase F i hL (hF i),
    fun i => img_termExpr_termIsAt hL (hF i), fun i => img_constTermExpr_termIsAt hL (hF i),
    rcRepF, rcRepEqF, rcTermEqF]

omit [Fintype X] in
@[blueprint "uni:groot-img-to-expr"
  (statement := /-- If every term $i$ has the view $v(i)$ through a layout view along $\theta$ and
    $(v(i))_i$ in the enumeration is $vs$, the erased first-order form of $[\![F]\!]$ is the
    expression of $vs$. -/)]
theorem img_toExpr_termIsAt' [Fintype ι] [FinEnum ι] {F : BlockProduct blk ι}
    {v : ι → ℤ × List (List ℤ)} (hL : LayoutIs blk θ ℓ) (hF : ∀ i, TermIsAt blk ℓ F i (v i))
    {vs : List (ℤ × List (List ℤ))} (hvs : (enum ι).map v = vs) :
    (ofExpr F.toExpr).map θ = toF ℓ vs := by
  rw [img_toExpr_termIsAt hL hF, hvs]

omit [DecidableEq X] [Fintype X] in
@[blueprint "uni:groot-img-const-expr"
  (statement := /-- Under the same hypotheses, the erased first-order form of the closed
    expression of $F$ is the sum of the closed expressions of the entries of $vs$. -/)]
theorem img_constExpr_termIsAt [Fintype ι] [FinEnum ι] {F : BlockProduct blk ι}
    {v : ι → ℤ × List (List ℤ)} (hL : LayoutIs blk θ ℓ) (hF : ∀ i, TermIsAt blk ℓ F i (v i))
    {vs : List (ℤ × List (List ℤ))} (hvs : (enum ι).map v = vs) :
    (ofExpr F.constExpr).map θ = .sum (vs.map (rcConstTermOf ℓ)) := by
  subst hvs
  simp only [BlockProduct.constExpr, ofExpr, FExpr.map, ofExprList_eq_map, FExpr.mapList_eq_map,
    List.map_map, Function.comp_def, img_constTermExpr_termIsAt hL (hF _)]

end ClosedForms

/-! ## The root of the descent -/

section Root

open CertFO Certified Lift TC0SubExp.Atlas

variable {nU nV nE d L : ℕ}

@[blueprint "uni:groot-lview"
  (statement := /-- The layout view of the physical blocks of a direction $s$, computed from the
    number $L$ of letters, the network view and the atlas datum. -/)]
def rcLView (L s : ℕ) (w : NetView) (ad : AtlasData) : LView :=
  physLView L s w (wordsN L ad.1) (wordsN L ad.2.1)

@[blueprint "uni:groot-views"
  (statement := /-- The views of the terms of the representation of a tuple in the direction $s$
    with the data $\boldsymbol\lambda_F$ of its entries: the views $\mathrm{tupleViewF}$ of the
    families of records on numbers. -/)]
def rcViews (pad S L s : ℕ) (w : NetView) (ad : AtlasData) (BsF : List (List ℕ))
    (lamFs : List (List (ℕ × List ℕ))) : List (ℤ × List (List ℤ)) :=
  (tupleRecsF pad S (ovsF pad L s ad w) lamFs).map
    (tupleViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) BsF (ovsF pad L s ad w) lamFs)

variable (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
  (A : TC0SubExp.Atlas.Atlas N.toBigraph d L)

@[blueprint "uni:groot-tup-eq-f"
  (statement := /-- The equation of the expression of the representation of a tuple (direction
    and data of the entries $t$) with its closed expression. -/)]
def rcTupEqF (pad S L : ℕ) (w : NetView) (ad : AtlasData) (BsF : List (List ℕ))
    (t : ℕ × List (List (ℕ × List ℕ))) : FAtom ℕ :=
  .eq (toF (rcLView L t.1 w ad) (rcViews pad S L t.1 w ad BsF t.2))
    (.sum ((rcViews pad S L t.1 w ad BsF t.2).map (rcConstTermOf (rcLView L t.1 w ad))))

@[blueprint "uni:groot-flats-f"
  (statement := /-- The expressions of the representations of the tuples $ts$. -/)]
def rcFlatsF (pad S L : ℕ) (w : NetView) (ad : AtlasData) (BsF : List (List ℕ))
    (ts : List (ℕ × List (List (ℕ × List ℕ)))) : List (FExpr ℕ) :=
  ts.map fun t => toF (rcLView L t.1 w ad) (rcViews pad S L t.1 w ad BsF t.2)

@[blueprint "uni:groot-consts-f"
  (statement := /-- The closed expressions of the representations of the tuples $ts$. -/)]
def rcConstsF (pad S L : ℕ) (w : NetView) (ad : AtlasData) (BsF : List (List ℕ))
    (ts : List (ℕ × List (List (ℕ × List ℕ)))) : List (FExpr ℕ) :=
  ts.map fun t =>
    .sum ((rcViews pad S L t.1 w ad BsF t.2).map (rcConstTermOf (rcLView L t.1 w ad)))

@[blueprint "uni:groot-root-f"
  (statement := /-- \textbf{The erased list of the root of the descent}: the lists of the
    representations of the tuples with congruence of the sum, the closed evaluation of the sum of
    the closed expressions, and transitivity, assembled by the first-order cut; a function of the
    pad, the cap $S$, the number $L$ of letters, the network view, the atlas datum, the descent
    blocks as lists and the list $ts$ of the (direction, data of the entries) of the
    tuples. -/)]
def rcRootF (pad S L : ℕ) (w : NetView) (ad : AtlasData) (BsF : List (List ℕ))
    (ts : List (ℕ × List (List (ℕ × List ℕ)))) : List (FStep ℕ) :=
  Cert.cutListF [] [.eq (.sum (rcFlatsF pad S L w ad BsF ts)) (.const 0)]
    [(.eq (.sum (rcFlatsF pad S L w ad BsF ts)) (.sum (rcConstsF pad S L w ad BsF ts)),
        Cert.cutListF []
          [.eq (.sum (rcFlatsF pad S L w ad BsF ts)) (.sum (rcConstsF pad S L w ad BsF ts))]
          (ts.map fun t => (rcTupEqF pad S L w ad BsF t,
            rcRepF (rcLView L t.1 w ad) (rcViews pad S L t.1 w ad BsF t.2)))
          ([.ax (.congrSum (rcFlatsF pad S L w ad BsF ts) (rcConstsF pad S L w ad BsF ts))] ++
            [.struct ⟨ts.map (rcTupEqF pad S L w ad BsF),
                [.eq (.sum (rcFlatsF pad S L w ad BsF ts)) (.sum (rcConstsF pad S L w ad BsF ts))]⟩
              ⟨ts.map (rcTupEqF pad S L w ad BsF) ++ [],
                [.eq (.sum (rcFlatsF pad S L w ad BsF ts))
                  (.sum (rcConstsF pad S L w ad BsF ts))]⟩])),
      (.eq (.sum (rcConstsF pad S L w ad BsF ts)) (.const 0),
        [.ax (.tt [] [] [.eq (.sum (rcConstsF pad S L w ad BsF ts)) (.const 0)])] ++
          [.struct ⟨[], [.eq (.sum (rcConstsF pad S L w ad BsF ts)) (.const 0)]⟩
            ⟨[], [.eq (.sum (rcConstsF pad S L w ad BsF ts)) (.const 0)]⟩])]
    ([.ax (.trans (.sum (rcFlatsF pad S L w ad BsF ts)) (.sum (rcConstsF pad S L w ad BsF ts))
        (.const 0))] ++
      [.struct ⟨[.eq (.sum (rcFlatsF pad S L w ad BsF ts)) (.sum (rcConstsF pad S L w ad BsF ts)),
            .eq (.sum (rcConstsF pad S L w ad BsF ts)) (.const 0)],
          [.eq (.sum (rcFlatsF pad S L w ad BsF ts)) (.const 0)]⟩
        ⟨[.eq (.sum (rcFlatsF pad S L w ad BsF ts)) (.sum (rcConstsF pad S L w ad BsF ts)),
            .eq (.sum (rcConstsF pad S L w ad BsF ts)) (.const 0)] ++ [],
          [.eq (.sum (rcFlatsF pad S L w ad BsF ts)) (.const 0)]⟩])

variable (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
  (A : TC0SubExp.Atlas.Atlas N.toBigraph d L)

@[blueprint "uni:groot-lam-f"
  (statement := /-- The data of the entries of a tuple of global indices, read along the leaves
    and the orbits (the input $\boldsymbol\lambda_F$ of the closed forms). -/)]
def rcLamF {w : A.Orbit → ℕ} {k : ℕ} (lam : Tuple (A.globalIndex w) k) :
    List (List (ℕ × List ℕ)) :=
  (leafList k).map fun p => (orbA N A).map fun ω => encIdx ((lam p).1 ω)

@[blueprint "uni:groot-views-eq"
  (statement := /-- \textbf{The views of the terms of a tuple representation, listed.} Under the
    hypotheses of `uni:ct2-img-to-expr-tuple-rep-f`, the views $\mathrm{tupleViewF}$ of the
    families of records in the order of $\mathrm{tupleRecordsEnumL}$ are $\mathrm{rcViews}$ at
    the data of the entries of the tuple. -/)]
theorem rcViews_eq {w : NetView} (hw : NetIs N w) {ad : AtlasData} (ha : AtlasIs N A ad)
    (s : Fin d) {Bs : List (Finset (Fin nE ⊕ Fin nE))} (BsF : List (List ℕ))
    (lam : Tuple A.Index Bs.length) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) (hS : (A.tupleRecords s lam).card ≤ S) :
    (@enum _ (tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) s lam)).map
        (fun ρ => tupleViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) BsF (ovsF pad L s ad w)
          ((leafList Bs.length).map fun p => (orbA N A).map fun ω => encIdx (lam p ω))
          ((leafList Bs.length).map fun p => (orbA N A).map fun ω => encRec (ρ.1 p ω))) =
      rcViews pad S L s w ad BsF
        ((leafList Bs.length).map fun p => (orbA N A).map fun ω => encIdx (lam p ω)) := by
  have hos := isEnum_orbA ha.2.2.2.2
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have hov := forall₂_ovsF hw ha s hpo
  rw [rcViews, tupleRecsF_eq A hos s lam (hov.imp fun _ _ h => ⟨h.1, h.2.1⟩) hpad2 hS,
    ← enum_tupleRecordsEnumL A hos s lam, List.map_map]
  rfl

@[blueprint "uni:groot-root-erase"
  (statement := /-- \textbf{The erased generator of the root of the descent, in closed form.} Let
    $N$ be a network over $\{0,\dots,n-1\}$-types with its view, $\mathit{ad}$ the datum of an
    atlas $A$, $D_1,\dots,D_k$ descent blocks represented by lists, $s(\boldsymbol\lambda)$ a
    direction for every tuple, and $ts$ the list of the pairs (direction, data of the entries) of
    the tuples in their enumeration. If the pad satisfies the hypotheses of
    `uni:ct2-img-to-expr-tuple-rep-f` (for every direction) and $S$ bounds the number of families
    of records of every tuple, then with the adapted permutations and the enumerations
    $\mathrm{tupleRecordsEnumL}$ the generator of `uni:lrealizes-root-cert`, erased along the
    numbering of the endpoint bits, is $\mathrm{rcRootF}(\mathit{pad},S,L,w,\mathit{ad},
    \mathbf D,ts)$. -/)]
theorem rcRoot_erase {w : A.Orbit → ℕ} {Bs : List (Finset (Fin nE ⊕ Fin nE))}
    [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
    {wv : NetView} (hw : NetIs N wv) {ad : AtlasData} (ha : AtlasIs N A ad)
    {BsF : List (List ℕ)} (hB : BsIs Bs BsF) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) (hk : 2 ^ Bs.length ≤ pad)
    (hn : Fintype.card (TreeVar Bs) ≤ pad)
    (hpad' : ∀ (s : Fin d) (g : Fin L), 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (hg : ∀ (s : Fin d) (g : Fin L), 2 ^ A.summedBits s Bs g ≤ pad)
    (hS : ∀ lam, (A.tupleRecords (dir lam) fun p => (lam p).1).card ≤ S)
    {ts : List (ℕ × List (List (ℕ × List ℕ)))}
    (hts : (enum (Tuple (A.globalIndex w) Bs.length)).map
      (fun lam => ((dir lam : ℕ), rcLamF N A lam)) = ts) :
    (@Certified.L.rootCert.gen _ _ _ _ _ _ _ _ _ _ N d L A adaptedPerm w Bs _ dir
      (fun lam => tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) (dir lam)
        fun p => (lam p).1)).map (FStep.map (bitNum nE)) = rcRootF pad S L wv ad BsF ts := by
  have hos := isEnum_orbA ha.2.2.2.2
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have hL : ∀ lam : Tuple (A.globalIndex w) Bs.length,
      LayoutIs (A.physLayout (dir lam)) (bitNum nE) (rcLView L (dir lam) wv ad) :=
    fun lam => layoutIs_physLView N hw A ha.wordsU ha.wordsV (dir lam)
  have hv := fun (lam : Tuple (A.globalIndex w) Bs.length) ρ =>
    termIsAt_tupleRep N A (dir lam) hw ha.wordsU ha.wordsV hos (forall₂_ovsF hw ha (dir lam) hpo)
      hB (fun p => (lam p).1) ρ hpad hk hn (hpad' (dir lam)) (hg (dir lam))
  have hvs := fun (lam : Tuple (A.globalIndex w) Bs.length) =>
    rcViews_eq N A hw ha (dir lam) BsF (fun p => (lam p).1) hpad hpad2 (hS lam)
  subst hts
  erase_simp [Certified.L.rootCert.gen, Cert.L.closedEq.gen, Cert.L.closedEq.pack,
    Cert.Lists.L.weaken.gen, Cert.Lists.L.weaken.pack, Network.flatExpr,
    fun lam => letI := tupleRecordsEnumL A hos (dir lam) fun p => (lam p).1
      rcRep_erase _ (hL lam) (hv lam) (hvs lam),
    fun lam => letI := tupleRecordsEnumL A hos (dir lam) fun p => (lam p).1
      img_toExpr_termIsAt' (hL lam) (hv lam) (hvs lam),
    fun lam => letI := tupleRecordsEnumL A hos (dir lam) fun p => (lam p).1
      img_constExpr_termIsAt (hL lam) (hv lam) (hvs lam),
    rcRootF, rcFlatsF, rcConstsF, rcTupEqF, rcLamF]

end Root

/-! ## Polynomial time of the closed forms -/

section ClosedCerts

open CertFO

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:groot-cst-of-poly-time"
  (statement := /-- The constant of a list of values is polynomial-time. -/)]
theorem cstOfVals_polyTime {v : α → List ℤ} (hv : PolyTime v) :
    PolyTime fun x => cstOfVals (v x) := by
  unfold cstOfVals
  fun_prop

@[fun_prop, blueprint "uni:groot-tab-eq-f-poly-time"
  (statement := /-- The equation of a table with its constant is polynomial-time. -/)]
theorem rcTabEqF_polyTime {ℓ : α → LView} {a : α → ℤ × List (List ℤ)} {j : α → ℕ}
    (hℓ : PolyTime ℓ) (ha : PolyTime a) (hj : PolyTime j) :
    PolyTime fun x => rcTabEqF (ℓ x) (a x) (j x) := by
  unfold rcTabEqF
  fun_prop

@[fun_prop, blueprint "uni:groot-tab-f-poly-time"
  (statement := /-- The erased list of a constant table is a polynomial-time function of the
    layout view, the term view and the block. -/)]
theorem rcTabF_polyTime {ℓ : α → LView} {a : α → ℤ × List (List ℤ)} {j : α → ℕ}
    (hℓ : PolyTime ℓ) (ha : PolyTime a) (hj : PolyTime j) :
    PolyTime fun x => rcTabF (ℓ x) (a x) (j x) := by
  unfold rcTabF
  fun_prop

@[fun_prop, blueprint "uni:groot-tabs-f-poly-time"
  (statement := /-- The lists of the tables, of their constants, of their equations and of their
    erased lists, of a term view, are polynomial-time. -/)]
theorem rcTabsF_polyTime {ℓ : α → LView} {a : α → ℤ × List (List ℤ)} (hℓ : PolyTime ℓ)
    (ha : PolyTime a) :
    PolyTime fun x => (rcTabsF (ℓ x) (a x), rcCstsF (ℓ x) (a x), rcTabEqsF (ℓ x) (a x),
      rcTabBoxesF (ℓ x) (a x)) := by
  have hℓ' : PolyTime fun p : α × ℕ => ℓ p.1 := hℓ.comp (g := Prod.fst) (by fun_prop)
  have ha' : PolyTime fun p : α × ℕ => a p.1 := ha.comp (g := Prod.fst) (by fun_prop)
  unfold rcTabsF rcCstsF rcTabEqsF rcTabBoxesF
  fun_prop

@[fun_prop, blueprint "uni:groot-term-f-poly-time"
  (statement := /-- The erased list of a term with constant tables is a polynomial-time function
    of the layout view and the term view. -/)]
theorem rcTermF_polyTime {ℓ : α → LView} {a : α → ℤ × List (List ℤ)} (hℓ : PolyTime ℓ)
    (ha : PolyTime a) : PolyTime fun x => rcTermF (ℓ x) (a x) := by
  have h := rcTabsF_polyTime hℓ ha
  have h1 : PolyTime fun x => rcTabsF (ℓ x) (a x) := h.fst
  have h2 : PolyTime fun x => rcCstsF (ℓ x) (a x) := h.snd.fst
  have h3 : PolyTime fun x => rcTabEqsF (ℓ x) (a x) := h.snd.snd.fst
  have h4 : PolyTime fun x => rcTabBoxesF (ℓ x) (a x) := h.snd.snd.snd
  unfold rcTermF rcTermEqF rcConstTermOf rcProdEqF rcCoefEqF
  fun_prop

@[fun_prop, blueprint "uni:groot-rep-f-poly-time"
  (statement := /-- The erased list of a representation with constant tables is a polynomial-time
    function of the layout view and the list of the term views. -/)]
theorem rcRepF_polyTime {ℓ : α → LView} {vs : α → List (ℤ × List (List ℤ))} (hℓ : PolyTime ℓ)
    (hvs : PolyTime vs) : PolyTime fun x => rcRepF (ℓ x) (vs x) := by
  unfold rcRepF rcRepEqF rcTermEqF rcConstTermOf rcCstsF
  fun_prop

@[fun_prop, blueprint "uni:groot-const-term-of-poly-time"
  (statement := /-- The closed expression of a term view is polynomial-time. -/)]
theorem rcConstTermOf_polyTime {ℓ : α → LView} {a : α → ℤ × List (List ℤ)} (hℓ : PolyTime ℓ)
    (ha : PolyTime a) : PolyTime fun x => rcConstTermOf (ℓ x) (a x) := by
  have h2 : PolyTime fun x => rcCstsF (ℓ x) (a x) := (rcTabsF_polyTime hℓ ha).snd.fst
  unfold rcConstTermOf
  fun_prop

@[fun_prop, blueprint "uni:groot-lview-poly-time"
  (statement := /-- The layout view of the physical blocks of a direction is polynomial-time. -/)]
theorem rcLView_polyTime {L s : α → ℕ} {w : α → NetView} {ad : α → AtlasData}
    (hL : PolyTime L) (hs : PolyTime s) (hw : PolyTime w) (had : PolyTime ad) :
    PolyTime fun x => rcLView (L x) (s x) (w x) (ad x) := by
  unfold rcLView
  fun_prop

@[fun_prop, blueprint "uni:groot-views-poly-time"
  (statement := /-- The views of the terms of a tuple representation are polynomial-time in the
    pad, the cap, the number of letters, the direction, the network view, the atlas datum, the
    descent blocks as lists and the data of the entries. -/)]
theorem rcViews_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold] {pad S L s : α → ℕ}
    {w : α → NetView} {ad : α → AtlasData} {BsF : α → List (List ℕ)}
    {lamFs : α → List (List (ℕ × List ℕ))} (hpad : PolyTime pad) (hS : PolyTime S)
    (hL : PolyTime L) (hs : PolyTime s) (hw : PolyTime w) (had : PolyTime ad)
    (hB : PolyTime BsF) (hlam : PolyTime lamFs) :
    PolyTime fun x => rcViews (pad x) (S x) (L x) (s x) (w x) (ad x) (BsF x) (lamFs x) := by
  have hf {β : Type} [HasCode β] {f : α → β} (h : PolyTime f) :
      PolyTime fun q : α × List (List RecF) => f q.1 := h.comp (g := Prod.fst) (by fun_prop)
  have := hf hpad; have := hf hS; have := hf hL; have := hf hs; have := hf hw; have := hf had
  have := hf hB; have := hf hlam
  unfold rcViews
  fun_prop

@[fun_prop, blueprint "uni:groot-root-f-poly-time"
  (statement := /-- \textbf{The erased list of the root is polynomial-time} in the pad, the cap
    $S$, the number $L$ of letters, the network view, the atlas datum, the descent blocks as
    lists and the list $ts$ of the tuple data, on every input. -/)]
theorem rcRootF_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold] {pad S L : α → ℕ}
    {w : α → NetView} {ad : α → AtlasData} {BsF : α → List (List ℕ)}
    {ts : α → List (ℕ × List (List (ℕ × List ℕ)))} (hpad : PolyTime pad) (hS : PolyTime S)
    (hL : PolyTime L) (hw : PolyTime w) (had : PolyTime ad) (hB : PolyTime BsF)
    (hts : PolyTime ts) :
    PolyTime fun x => rcRootF (pad x) (S x) (L x) (w x) (ad x) (BsF x) (ts x) := by
  have hf {β : Type} [HasCode β] {f : α → β} (h : PolyTime f) :
      PolyTime fun q : α × (ℕ × List (List (ℕ × List ℕ))) => f q.1 :=
    h.comp (g := Prod.fst) (by fun_prop)
  have := hf hpad; have := hf hS; have := hf hL; have := hf hw; have := hf had; have := hf hB
  unfold rcRootF rcFlatsF rcConstsF rcTupEqF
  fun_prop

end ClosedCerts

end Uniform.Side

/-! ## The certificates -/

namespace BlockProduct

open CertFO Certified Uniform.Side

variable [PolyTimeCertFOModel] {α : Type} [HasCode α] {X : α → Type*} [∀ x, Fintype (X x)]
  [∀ x, FinEnum (X x)] [∀ x, DecidableEq (X x)] {nb : α → ℕ} {blk : (x : α) → X x → Fin (nb x)}
  {θ : (x : α) → X x → ℕ} {ℓ : α → LView} {ι : α → Type*} [∀ x, Fintype (ι x)]
  [∀ x, FinEnum (ι x)] {F : (x : α) → BlockProduct (blk x) (ι x)}

@[blueprint "uni:groot-tab-gen-poly-time"
  (statement := /-- \textbf{Certificate of `uni:lrealizes-bp-tab-const`.} For block products in
    layouts read through layout views along erasures $\theta$ (`uni:ct-layout-is`) whose term
    $i$ has the view $a$ (`uni:ct-term-is-at`), the generator erased along $\theta$ is
    polynomial-time in the layout view, the view of the term and the number of the block. -/)]
theorem L.tabExprEqConstCert.gen_polyTime (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x))
    {i : (x : α) → ι x} {a : α → ℤ × List (List ℤ)}
    (hF : ∀ x, TermIsAt (blk x) (ℓ x) (F x) (i x) (a x)) {j : (x : α) → Fin (nb x)}
    (hℓ : PolyTime ℓ) (ha : PolyTime a) (hj : PolyTime fun x => (j x : ℕ)) :
    PolyTime fun x => (L.tabExprEqConstCert.gen (F x) (i x) (j x)).map (FStep.map (θ x)) :=
  (rcTabF_polyTime hℓ ha hj).congr fun x => (rcTab_erase (F x) (i x) (hL x) (hF x) (j x)).symm

@[blueprint "uni:groot-term-gen-poly-time"
  (statement := /-- \textbf{Certificate of `uni:lrealizes-bp-term-const`}: under the same
    hypotheses, the erased generator is polynomial-time in the layout view and the view of the
    term. -/)]
theorem L.termExprEqConstTermExprCert.gen_polyTime (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x))
    {i : (x : α) → ι x} {a : α → ℤ × List (List ℤ)}
    (hF : ∀ x, TermIsAt (blk x) (ℓ x) (F x) (i x) (a x)) (hℓ : PolyTime ℓ) (ha : PolyTime a) :
    PolyTime fun x => (L.termExprEqConstTermExprCert.gen (F x) (i x)).map (FStep.map (θ x)) :=
  (rcTermF_polyTime hℓ ha).congr fun x => (rcTerm_erase (F x) (i x) (hL x) (hF x)).symm

@[blueprint "uni:groot-rep-gen-poly-time"
  (statement := /-- \textbf{Certificate of `uni:lrealizes-bp-rep-const`}: if every term $i$ of
    $F$ has the view $v(i)$ through the layout view and $(v(i))_i$ in the enumeration of the
    terms is $vs$, the erased generator is polynomial-time in the layout view and $vs$. -/)]
theorem L.toExprEqConstExprCert.gen_polyTime (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x))
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hF : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    (hℓ : PolyTime ℓ) (hvsp : PolyTime vs) :
    PolyTime fun x => (L.toExprEqConstExprCert.gen (F x)).map (FStep.map (θ x)) :=
  (rcRepF_polyTime hℓ hvsp).congr fun x => (rcRep_erase (F x) (hL x) (hF x) (hvs x)).symm

end BlockProduct

namespace BlockProduct

open CertFO Certified Uniform.Side

variable [PolyTimeCertFOModel] {α : Type} [HasCode α] {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK)
  {ι : α → Type*} [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)]
  {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}

@[blueprint "uni:groot-tab-gen-poly-time-fin"
  (statement := /-- The certificate of `uni:lrealizes-bp-tab-const` for the variables
    $\{0,\dots,n-1\}$ in the layout of a well-formed view, with the term view of
    `uni:viewops-term-is` and the erasure $\mathrm{val}$. -/)]
theorem L.tabExprEqConstCert.gen_polyTime_fin {i : (x : α) → ι x} {a : α → ℤ × List (List ℤ)}
    (hF : ∀ x, TermIs (ℓ x) (hℓ x) (F x) (i x) (a x)) {j : (x : α) → Fin (ℓ x).1}
    (hℓp : PolyTime ℓ) (ha : PolyTime a) (hj : PolyTime fun x => (j x : ℕ)) :
    PolyTime fun x => (L.tabExprEqConstCert.gen (F x) (i x) (j x)).map (FStep.map Fin.val) :=
  L.tabExprEqConstCert.gen_polyTime (θ := fun _ => Fin.val) (fun x => layoutIs_blk _ (hℓ x))
    hF hℓp ha hj

@[blueprint "uni:groot-term-gen-poly-time-fin"
  (statement := /-- The certificate of `uni:lrealizes-bp-term-const` for the variables
    $\{0,\dots,n-1\}$ in the layout of a well-formed view. -/)]
theorem L.termExprEqConstTermExprCert.gen_polyTime_fin {i : (x : α) → ι x}
    {a : α → ℤ × List (List ℤ)} (hF : ∀ x, TermIs (ℓ x) (hℓ x) (F x) (i x) (a x))
    (hℓp : PolyTime ℓ) (ha : PolyTime a) :
    PolyTime fun x => (L.termExprEqConstTermExprCert.gen (F x) (i x)).map (FStep.map Fin.val) :=
  L.termExprEqConstTermExprCert.gen_polyTime (θ := fun _ => Fin.val)
    (fun x => layoutIs_blk _ (hℓ x)) hF hℓp ha

@[blueprint "uni:groot-rep-gen-poly-time-fin"
  (statement := /-- The certificate of `uni:lrealizes-bp-rep-const` for the variables
    $\{0,\dots,n-1\}$ in the layout of a well-formed view, with the list of the views of the
    terms in the enumeration. -/)]
theorem L.toExprEqConstExprCert.gen_polyTime_fin {v : (x : α) → ι x → ℤ × List (List ℤ)}
    (hF : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i)) {vs : α → List (ℤ × List (List ℤ))}
    (hvs : ∀ x, (enum (ι x)).map (v x) = vs x) (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) :
    PolyTime fun x => (L.toExprEqConstExprCert.gen (F x)).map (FStep.map Fin.val) :=
  L.toExprEqConstExprCert.gen_polyTime (θ := fun _ => Fin.val) (fun x => layoutIs_blk _ (hℓ x))
    hF hvs hℓp hvsp

end BlockProduct

namespace Certified

open CertFO Uniform.Side Kernel Lift TC0SubExp.Atlas

@[blueprint "uni:groot-card-le-size"
  (statement := /-- The number of terms of a block product is at most its size. -/)]
theorem card_le_size {X : Type*} [Fintype X] [DecidableEq X] {nb : ℕ} {blk : X → Fin nb}
    {ι : Type*} [Fintype ι] (F : BlockProduct blk ι) : Fintype.card ι ≤ F.size := by
  unfold BlockProduct.size
  rw [Nat.mul_assoc]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))

@[blueprint "uni:groot-card-records-le"
  (statement := /-- The number of families of records of a tuple is at most the size of the
    representation of the tuple: the bound $|\mathrm{Rec}(s,\boldsymbol\lambda)|\le S$ of the
    closed forms follows from the hypothesis $\mathrm{size}\le S_{\max}$ of
    `uni:lrealizes-root-cert`. -/)]
theorem card_tupleRecords_le_of_size {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq E]
    (N : Network U V E)
    {d L : ℕ} (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length) {S : ℕ}
    (hS : (N.tupleRep A π s Bs lam).size ≤ S) : (A.tupleRecords s lam).card ≤ S := by
  rw [← Fintype.card_coe]
  exact (card_le_size _).trans hS

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]
  {nU nV nE d L : α → ℕ} {N : (x : α) → Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x))}
  {A : (x : α) → Atlas.Atlas (N x).toBigraph (d x) (L x)} {w : (x : α) → (A x).Orbit → ℕ}
  {Bs : (x : α) → List (Finset (Fin (nE x) ⊕ Fin (nE x)))}
  [∀ x, FinEnum (Tuple ((A x).globalIndex (w x)) (Bs x).length)]
  {dir : (x : α) → Tuple ((A x).globalIndex (w x)) (Bs x).length → Fin (d x)}

@[blueprint "uni:groot-root-gen-poly-time"
  (statement := /-- \textbf{Certificate of `uni:lrealizes-root-cert`.} For networks over
    $\{0,\dots,n-1\}$-types with their views $w$, atlases with their data $\mathit{ad}$
    (`uni:ct2-atlas-is`), descent blocks represented by lists (`uni:ct2-bs-is`), the adapted
    permutations and the enumerations $\mathrm{tupleRecordsEnumL}$ of the records: if the pad
    satisfies the hypotheses of `uni:ct2-img-to-expr-tuple-rep-f` (every direction), $S$ bounds
    the number of families of records of every tuple, and $ts$ is the list of the
    (direction, data of the entries) of the tuples in their enumeration, then the generator
    erased along the numbering of the endpoint bits is polynomial-time in
    $(\mathit{pad},S,L,w,\mathit{ad},\mathbf D,ts)$. -/)]
theorem L.rootCert.gen_polyTime {wv : α → NetView} (hw : ∀ x, NetIs (N x) (wv x))
    {ad : α → AtlasData} (ha : ∀ x, AtlasIs (N x) (A x) (ad x)) {BsF : α → List (List ℕ)}
    (hB : ∀ x, BsIs (Bs x) (BsF x)) {pad S : α → ℕ}
    (hpad : ∀ x (ω : (A x).Orbit), (2 ^ (A x).orbitDim ω).factorial ≤ pad x)
    (hpad2 : ∀ x (ω : (A x).Orbit), 2 ^ 2 ^ (A x).orbitDim ω ≤ pad x)
    (hk : ∀ x, 2 ^ (Bs x).length ≤ pad x) (hn : ∀ x, Fintype.card (TreeVar (Bs x)) ≤ pad x)
    (hpad' : ∀ x (s : Fin (d x)) (g : Fin (L x)),
      2 ^ Fintype.card {y // (A x).physLayout s y = g} ≤ pad x)
    (hg : ∀ x (s : Fin (d x)) (g : Fin (L x)), 2 ^ (A x).summedBits s (Bs x) g ≤ pad x)
    (hS : ∀ x lam, ((A x).tupleRecords (dir x lam) fun p => (lam p).1).card ≤ S x)
    {ts : α → List (ℕ × List (List (ℕ × List ℕ)))}
    (hts : ∀ x, (enum (Tuple ((A x).globalIndex (w x)) (Bs x).length)).map
      (fun lam => ((dir x lam : ℕ), rcLamF (N x) (A x) lam)) = ts x)
    (hpadp : PolyTime pad) (hSp : PolyTime S) (hLp : PolyTime L) (hwp : PolyTime wv)
    (hadp : PolyTime ad) (hBp : PolyTime BsF) (htsp : PolyTime ts) :
    PolyTime fun x => (@Certified.L.rootCert.gen _ _ _ _ _ _ _ _ _ _ (N x) (d x) (L x) (A x)
      adaptedPerm (w x) (Bs x) _ (dir x) (fun lam => tupleRecordsEnumL (A x)
        (isEnum_orbA (ha x).2.2.2.2) (dir x lam) fun p => (lam p).1)).map
          (FStep.map (bitNum (nE x))) :=
  (rcRootF_polyTime hpadp hSp hLp hwp hadp hBp htsp).congr fun x =>
    (rcRoot_erase (N x) (A x) (dir x) (hw x) (ha x) (hB x) (hpad x) (hpad2 x) (hk x) (hn x)
      (hpad' x) (hg x) (hS x) (hts x)).symm

end Cert

section CertBlock

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]
  {nU nV nE d ℓ : α → ℕ} {N : (x : α) → Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x))}
  {A : (x : α) → Atlas.Atlas (N x).toBigraph (d x) (2 ^ ℓ x)} {w : (x : α) → (A x).Orbit → ℕ}
  {Bs : (x : α) → List (Finset (Fin (nE x) ⊕ Fin (nE x)))}
  [∀ x, FinEnum (Tuple ((A x).globalIndex (w x)) (Bs x).length)]
  {dir : (x : α) → Tuple ((A x).globalIndex (w x)) (Bs x).length → Fin (d x)}

@[blueprint "uni:groot-root-gen-poly-time-of-block"
  (statement := /-- \textbf{Certificate of `uni:lrealizes-root-cert` with the pad of the
    network.} Under the hypotheses of `uni:ct-pad-terminal-of-block` and
    `uni:ct2-pad-tuple-of-block` ($L=2^\ell$, $\mathit{pad}\ge(2^b)^{2(c+1)}$, at most $r$ descent
    blocks), and with the size bound $S_{\max}$ of `uni:lrealizes-root-cert` as the cap, the
    erased generator is polynomial-time in $(\mathit{pad},S_{\max},2^\ell,w,\mathit{ad},
    \mathbf D,ts)$. -/)]
theorem L.rootCert.gen_polyTime_of_block {M r b c : α → ℕ}
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d x) (r x)) (hbM : ∀ x, 2 * M x ≤ r x * b x)
    (hE : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hr : ∀ x, (Bs x).length ≤ r x) {wv : α → NetView} (hw : ∀ x, NetIs (N x) (wv x))
    {ad : α → AtlasData} (ha : ∀ x, AtlasIs (N x) (A x) (ad x)) {BsF : α → List (List ℕ)}
    (hB : ∀ x, BsIs (Bs x) (BsF x)) {pad Smax : α → ℕ}
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hS : ∀ x lam, (Network.tupleRep (N x) (A x) adaptedPerm (dir x lam) (Bs x)
      fun p => (lam p).1).size ≤ Smax x)
    {ts : α → List (ℕ × List (List (ℕ × List ℕ)))}
    (hts : ∀ x, (enum (Tuple ((A x).globalIndex (w x)) (Bs x).length)).map
      (fun lam => ((dir x lam : ℕ), rcLamF (N x) (A x) lam)) = ts x)
    (hpadp : PolyTime pad) (hSp : PolyTime Smax) (hLp : PolyTime fun x => 2 ^ ℓ x)
    (hwp : PolyTime wv) (hadp : PolyTime ad) (hBp : PolyTime BsF) (htsp : PolyTime ts) :
    PolyTime fun x => (@Certified.L.rootCert.gen _ _ _ _ _ _ _ _ _ _ (N x) (d x) (2 ^ ℓ x)
      (A x) adaptedPerm (w x) (Bs x) _ (dir x) (fun lam => tupleRecordsEnumL (A x)
        (isEnum_orbA (ha x).2.2.2.2) (dir x lam) fun p => (lam p).1)).map
          (FStep.map (bitNum (nE x))) := by
  have hcard : ∀ x, Fintype.card (Fin (nE x)) = M x := fun x => by rw [Fintype.card_fin, hE x]
  have hT := fun x => pad_terminal_of_block (hadm x) (hbM x) (A x) (hcard x) (hA x)
  have hR := fun x => pad_records_of_block (hadm x) (hbM x) (A x) (hpad x)
  have hU := fun x (s : Fin (d x)) =>
    pad_tuple_of_block (hadm x) (hbM x) (A x) (hcard x) (hA x) s (Bs x) (hr x) (hpad x)
  have hd : ∀ x, 0 < d x := fun x =>
    lt_of_lt_of_le Nat.one_pos (le_trans Nat.one_le_two_pow (hadm x).pow_depth_le)
  exact Certified.L.rootCert.gen_polyTime hw ha hB (fun x => (hT x ⟨0, hd x⟩ (hpad x)).1) hR
    (fun x => (hU x ⟨0, hd x⟩).1) (fun x => (hU x ⟨0, hd x⟩).2.1)
    (fun x s => (hT x s (hpad x)).2) (fun x s => (hU x s).2.2)
    (fun x lam => card_tupleRecords_le_of_size _ _ _ _ _ _ (hS x lam)) hts hpadp hSp hLp hwp hadp
    hBp htsp

end CertBlock

end Certified

end TC0SubExp
