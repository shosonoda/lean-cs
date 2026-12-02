import TC0SubExp.Uniform.Side.TupleEnumF
import TC0SubExp.Uniform.Side.TupleCert2

/-!
# Certificates of the global indices, the tuples, the directions and the flat levels

The first-order functions of `TupleEnumF.lean` are polynomial-time in the classes
`[PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]` (machine instances:
`@X certFOModel Bridge.intDiv Bridge.boundedFold`), on every input and every pad (the numbers
`pad`, `S`, `d`, `r`, `n_E` in unary):

* the index sets and the tuples on numbers (`tagIndexF`, `globalIndexF`, `tuplesF`: capped
  products, at most `pad` entries each), the sharp cutoffs (`budF`), the active directions of
  the orbits (`orbActsF`);
* the read vectors, the read budgets and the direction (`readVecF`, `readBudgetF`, `dirOfF`: a
  fold whose state is a number below `d`);
* the descent blocks and their numbers of assignments (`blocksF`, `nsF`);
* the flat expressions of one level and of all levels (`flatExprF`, `flatLevelsF`), and the end
  form `flatLevelsSharpF_polyTime`: the images of the flat levels of the construction as a
  function of the view of the network, the atlas datum, the blocks on numbers, the pad and the
  cap only.
-/

namespace TC0SubExp

open Uniform.Side Uniform.Side.PermList CertFO

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtup-poly-time-product"
  (statement := /-- The product of two lists is polynomial-time. -/)]
theorem listProduct' {β γ : Type} [HasCode β] [HasCode γ] {l₁ : α → List β} {l₂ : α → List γ}
    (h₁ : PolyTime l₁) (h₂ : PolyTime l₂) : PolyTime fun x => l₁ x ×ˢ l₂ x := by
  change PolyTime fun x => (l₁ x).flatMap fun a => (l₂ x).map (Prod.mk a)
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:gtup-poly-time-tag-index-f"
  (statement := /-- The index set of one orbit on numbers is polynomial-time (at most
    $(W+1)\cdot\mathit{pad}$ entries). -/)]
theorem tagIndexF' {pad D W : α → ℕ} (hpad : PolyTime pad) (hD : PolyTime D) (hW : PolyTime W) :
    PolyTime fun x => tagIndexF (pad x) (D x) (W x) := by
  unfold tagIndexF
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:gtup-poly-time-global-index-f"
  (statement := /-- The global index set on numbers is polynomial-time (a capped product). -/)]
theorem globalIndexF' {pad : α → ℕ} {dw : α → List (ℕ × ℕ)} (hpad : PolyTime pad)
    (hdw : PolyTime dw) : PolyTime fun x => globalIndexF (pad x) (dw x) := by
  unfold globalIndexF
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:gtup-poly-time-tuples-f"
  (statement := /-- The tuples on numbers are polynomial-time (a capped product of at most
    $\mathit{pad}$ factors). -/)]
theorem tuplesF' {pad k : α → ℕ} {gi : α → List (List (ℕ × List ℕ))} (hpad : PolyTime pad)
    (hk : PolyTime k) (hgi : PolyTime gi) : PolyTime fun x => tuplesF (pad x) (k x) (gi x) := by
  unfold tuplesF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtup-poly-time-popc-n"
  (statement := /-- The number of digits $1$ among the first $D$ digits is polynomial-time. -/)]
theorem popcN' {D a : α → ℕ} (hD : PolyTime D) (ha : PolyTime a) :
    PolyTime fun x => popcN (D x) (a x) := by
  unfold popcN
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtup-poly-time-win-count-f"
  (statement := /-- The count outside a window is polynomial-time. -/)]
theorem winCountF' {pad D j : α → ℕ} (hpad : PolyTime pad) (hD : PolyTime D) (hj : PolyTime j) :
    PolyTime fun x => winCountF (pad x) (D x) (j x) := by
  unfold winCountF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtup-poly-time-bud-f"
  (statement := /-- The sharp degree budget on numbers is polynomial-time. -/)]
theorem budF' {pad D : α → ℕ} (hpad : PolyTime pad) (hD : PolyTime D) :
    PolyTime fun x => budF (pad x) (D x) := by
  unfold budF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtup-poly-time-orb-acts-f"
  (statement := /-- The active directions of the orbits on numbers are polynomial-time. -/)]
theorem orbActsF' {L : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hL : PolyTime L)
    (had : PolyTime ad) (hw : PolyTime w) : PolyTime fun x => orbActsF (L x) (ad x) (w x) := by
  unfold orbActsF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtup-poly-time-dw-f"
  (statement := /-- The pairs (dimension, sharp cutoff) on numbers are polynomial-time. -/)]
theorem dwF' {pad : α → ℕ} {acts : α → List (List ℕ)} (hpad : PolyTime pad)
    (hacts : PolyTime acts) : PolyTime fun x => dwF (pad x) (acts x) := by
  unfold dwF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtup-poly-time-read-vec-f"
  (statement := /-- The read vector on numbers is polynomial-time. -/)]
theorem readVecF' {acts : α → List (List ℕ)} {lamF : α → List (ℕ × List ℕ)} {s : α → ℕ}
    (hacts : PolyTime acts) (hlam : PolyTime lamF) (hs : PolyTime s) :
    PolyTime fun x => readVecF (acts x) (lamF x) (s x) := by
  unfold readVecF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtup-poly-time-read-budget-f"
  (statement := /-- The read budget on numbers is polynomial-time. -/)]
theorem readBudgetF' {acts : α → List (List ℕ)} {t : α → List (List (ℕ × List ℕ))}
    {s : α → ℕ} (hacts : PolyTime acts) (ht : PolyTime t) (hs : PolyTime s) :
    PolyTime fun x => readBudgetF (acts x) (t x) (s x) := by
  unfold readBudgetF
  fun_prop

end PolyTime

omit [PolyTimeIntDiv] in
@[blueprint "uni:gtup-dir-of-f-poly-time"
  (statement := /-- \textbf{The direction of a tuple on numbers is polynomial-time} in
    $(d,\mathit{acts},t)$ ($d$ in unary), on every input: the state of the fold is a number
    below $d$ (or $0$). -/)]
theorem dirOfF_polyTime :
    PolyTime fun y : ℕ × List (List ℕ) × List (List (ℕ × List ℕ)) =>
      dirOfF y.1 y.2.1 y.2.2 := by
  unfold dirOfF
  refine PolyTime.foldlNatLe (B := fun y => y.1) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) fun y j => ?_
  -- the state is `0` or an element of the list
  have key : ∀ (l : List ℕ) (b : ℕ), b ≤ y.1 → (∀ s ∈ l, s ≤ y.1) →
      l.foldl (fun best s => if readBudgetF y.2.1 y.2.2 s < readBudgetF y.2.1 y.2.2 best then s
        else best) b ≤ y.1 := by
    intro l
    induction l with
    | nil => intro b hb _; exact hb
    | cons a l ih =>
      intro b hb hl
      simp only [List.foldl_cons]
      refine ih _ ?_ fun s hs => hl s (List.mem_cons_of_mem _ hs)
      split_ifs
      · exact hl a List.mem_cons_self
      · exact hb
  exact key _ 0 (Nat.zero_le _) fun s hs =>
    (List.mem_range.1 (List.mem_of_mem_take hs)).le

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:gtup-poly-time-dir-of-f"
  (statement := /-- The direction on numbers, as a function of polynomial-time arguments, is
    polynomial-time. -/)]
theorem PolyTime.dirOfF' {d : α → ℕ} {acts : α → List (List ℕ)}
    {t : α → List (List (ℕ × List ℕ))} (hd : PolyTime d) (hacts : PolyTime acts)
    (ht : PolyTime t) : PolyTime fun x => dirOfF (d x) (acts x) (t x) :=
  PolyTime.comp dirOfF_polyTime (g := fun x => (d x, acts x, t x)) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:gtup-blocks-f-poly-time"
  (statement := /-- \textbf{The descent blocks on numbers and their numbers of assignments are
    polynomial-time} in $(n_E,r)$ and in $(\mathit{pad},\mathbf L)$ (unary), on every input. -/)]
theorem blocksF_nsF_polyTime :
    (PolyTime fun y : ℕ × ℕ => blocksF y.1 y.2) ∧
      PolyTime fun y : ℕ × List (List ℕ) => nsF y.1 y.2 := by
  refine ⟨?_, ?_⟩
  · unfold blocksF
    fun_prop
  · unfold nsF
    fun_prop

@[fun_prop, blueprint "uni:gtup-poly-time-tuple-expr-f"
  (statement := /-- The image of the expression of a tuple representation, as a function of
    polynomial-time arguments, is polynomial-time. -/)]
theorem PolyTime.tupleExprF' {pad S L s : α → ℕ} {w : α → NetView} {ad : α → AtlasData}
    {BsF : α → List (List ℕ)} {lamFs : α → List (List (ℕ × List ℕ))} (hpad : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (hs : PolyTime s) (hw : PolyTime w) (had : PolyTime ad)
    (hB : PolyTime BsF) (hlam : PolyTime lamFs) :
    PolyTime fun x => tupleExprF (pad x) (S x) (L x) (s x) (w x) (ad x) (BsF x) (lamFs x) :=
  PolyTime.comp tupleExprF_polyTime
    (g := fun x => (pad x, S x, L x, s x, w x, ad x, BsF x, lamFs x)) (by fun_prop)

/-- The flat expression of one level on numbers, for a direction function `dirF` that is
polynomial-time jointly in its parameter and the tuple. -/
@[fun_prop, blueprint "uni:gtup-poly-time-flat-expr-f"
  (statement := /-- \textbf{The flat expression of a level on numbers is polynomial-time} in
    (the pad, the cap $S$, $L$, the view of the network, the atlas datum, the blocks on numbers,
    the tuples on numbers), for a direction function that is polynomial-time; on every input
    and every pad. -/)]
theorem PolyTime.flatExprF' {pad S L : α → ℕ} {w : α → NetView} {ad : α → AtlasData}
    {dirF : α → List (List (ℕ × List ℕ)) → ℕ} {BsF : α → List (List ℕ)}
    {ts : α → List (List (List (ℕ × List ℕ)))} (hpad : PolyTime pad) (hS : PolyTime S)
    (hL : PolyTime L) (hw : PolyTime w) (had : PolyTime ad)
    (hdir : PolyTime fun p : α × List (List (ℕ × List ℕ)) => dirF p.1 p.2)
    (hB : PolyTime BsF) (hts : PolyTime ts) :
    PolyTime fun x => flatExprF (pad x) (S x) (L x) (w x) (ad x) (dirF x) (BsF x) (ts x) := by
  unfold flatExprF
  fun_prop

@[fun_prop, blueprint "uni:gtup-poly-time-flat-levels-f"
  (statement := /-- \textbf{The flat expressions of all levels on numbers are polynomial-time},
    for a polynomial-time direction function; on every input and every pad. -/)]
theorem PolyTime.flatLevelsF' {pad S L : α → ℕ} {w : α → NetView} {ad : α → AtlasData}
    {dirF : α → List (List (ℕ × List ℕ)) → ℕ} {gi : α → List (List (ℕ × List ℕ))}
    {BsF : α → List (List ℕ)} (hpad : PolyTime pad) (hS : PolyTime S) (hL : PolyTime L)
    (hw : PolyTime w) (had : PolyTime ad)
    (hdir : PolyTime fun p : α × List (List (ℕ × List ℕ)) => dirF p.1 p.2)
    (hgi : PolyTime gi) (hB : PolyTime BsF) :
    PolyTime fun x => flatLevelsF (pad x) (S x) (L x) (w x) (ad x) (dirF x) (gi x) (BsF x) := by
  unfold flatLevelsF
  have hdir' : PolyTime fun p : (α × ℕ) × List (List (ℕ × List ℕ)) => dirF p.1.1 p.2 :=
    PolyTime.comp hdir (g := fun p : (α × ℕ) × List (List (ℕ × List ℕ)) => (p.1.1, p.2))
      (by fun_prop)
  have h := PolyTime.flatExprF' (α := α × ℕ) (pad := fun p => pad p.1) (S := fun p => S p.1)
    (L := fun p => L p.1) (w := fun p => w p.1) (ad := fun p => ad p.1)
    (dirF := fun p => dirF p.1) (BsF := fun p => (BsF p.1).drop p.2)
    (ts := fun p => tuplesF (pad p.1) ((BsF p.1).length - p.2) (gi p.1)) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hdir' (by fun_prop) (by fun_prop)
  fun_prop

@[blueprint "uni:gtup-flat-levels-sharp-f-poly-time"
  (statement := /-- \textbf{The images of the flat levels of the construction are
    polynomial-time} in (the pad, the cap $S$, the number $L$ of letters, the dimension $d$, the
    view of the network, the atlas datum, the blocks on numbers), on every input and every pad:
    the closed form of `uni:gtup-img-flat-levels-f-sharp`. -/)]
theorem flatLevelsSharpF_polyTime :
    PolyTime fun y : ℕ × ℕ × ℕ × ℕ × NetView × AtlasData × List (List ℕ) =>
      flatLevelsF y.1 y.2.1 y.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
        (dirOfF y.2.2.2.1 (orbActsF y.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.1))
        (globalIndexF y.1 (dwF y.1 (orbActsF y.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.1)))
        y.2.2.2.2.2.2 := by
  refine PolyTime.flatLevelsF' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) ?_ (by fun_prop) (by fun_prop)
  fun_prop

end Cert

end TC0SubExp
