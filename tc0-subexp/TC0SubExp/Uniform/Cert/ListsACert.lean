import TC0SubExp.Uniform.Cert.ListsA
import TC0SubExp.Uniform.Cert.DerivedCert

/-!
# Certificates of the generators of the rules for sums and products (stage U5, part L)

The generators of `Uniform/Cert/ListsA.lean` are polynomial-time functions of the first-order
images of their data in every `PolyTimeCertFOModel` (the inputs as in `DerivedCert.lean`: an
expression `a x` through `PolyTime fun x => ofExpr (a x)`, a list of expressions through
`PolyTime fun x => (as x).map ofExpr`, a context through the images of its atoms, a family
indexed by numbers through the images of its entries as a function of the pair). A kind `k`
is a fixed parameter (the rules are used at `.plus` and `.times`).

* **Callees (the convention of this layer).** A certificate unfolds the generators that its
  generator calls, by name, down to the tool layer of `DerivedCert.lean`: the non-recursive
  generators and their packs are in the simp set `lcert_unfold`, and `lcertL [X.gen]` unfolds
  the whole call chain and closes the goal by `fun_prop`. No first-order twin is written for a
  non-recursive generator.
* **Recursive generators.** A recursion on a list is certified as a recursion on the length of
  a prefix (`natRecWrapS`): the step puts the list of the previous prefix between two chunks
  (`IsWrap`, proved by unfolding the step to concatenations), and the two chunks are recovered
  from the step by two marker steps (`wrapPre`, `wrapPost`), so no closed form is written by
  hand. The certificate of a recursive generator is stated for the images of its data; a
  caller that passes compound data instantiates it with `have` before `lcertL`.
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

theorem ofExpr_getD {V : Type*} (l : List (Expr V)) (n : ℕ) (d : Expr V) :
    ofExpr (l.getD n d) = (l.map ofExpr).getD n (ofExpr d) := by
  rw [List.getD_map]

/-- A function of the first component of a pair. -/
theorem polyTime_fst [PolyTimeCertFOModel] {α β γ : Type} [HasCode α] [HasCode β] [HasCode γ]
    {f : α → γ} (h : PolyTime f) : PolyTime fun p : α × β => f p.1 :=
  PolyTime.comp (g := Prod.fst) h (by fun_prop)

/-- A map over the first-order images of a list of expressions (the form that `simp` gives to
the image of a mapped list of expressions). -/
theorem map_ofExpr_polyTime [PolyTimeCertFOModel] {α γ W : Type} [HasCode α] [HasCode γ]
    [HasCode W] {l : α → List (Expr W)} {F : α → FExpr W → γ}
    (hl : PolyTime fun x => (l x).map ofExpr) (hF : PolyTime fun p : α × FExpr W => F p.1 p.2) :
    PolyTime fun x => (l x).map fun e => F x (ofExpr e) := by
  simpa [List.map_map, Function.comp_def] using (by fun_prop :
    PolyTime fun x => ((l x).map ofExpr).map (F x))

/-! ### Wraps: a step that puts the previous list between two chunks -/

section Wrap

variable {γ : Type*}

/-- `S` puts its argument between two fixed lists. -/
@[blueprint "uni:is-wrap"
  (statement := /-- A map $S$ on lists is a \emph{wrap} if there are lists $P$, $Q$ with
    $S(\pi)=P\,\pi\,Q$ for every $\pi$. -/)]
def IsWrap (S : List γ → List γ) : Prop := ∃ P Q : List γ, ∀ π, S π = P ++ π ++ Q

theorem IsWrap.id : IsWrap (fun π : List γ => π) := ⟨[], [], fun π => by simp⟩

theorem IsWrap.append_left (l : List γ) {S : List γ → List γ} (h : IsWrap S) :
    IsWrap fun π => l ++ S π := by
  obtain ⟨P, Q, h⟩ := h
  exact ⟨l ++ P, Q, fun π => by simp [h]⟩

theorem IsWrap.append_right (l : List γ) {S : List γ → List γ} (h : IsWrap S) :
    IsWrap fun π => S π ++ l := by
  obtain ⟨P, Q, h⟩ := h
  exact ⟨P, Q ++ l, fun π => by simp [h]⟩

theorem IsWrap.cons (a : γ) {S : List γ → List γ} (h : IsWrap S) :
    IsWrap fun π => a :: S π := by
  obtain ⟨P, Q, h⟩ := h
  exact ⟨a :: P, Q, fun π => by simp [h]⟩

theorem IsWrap.ite {p : Prop} [Decidable p] {S T : List γ → List γ} (hS : IsWrap S)
    (hT : IsWrap T) : IsWrap fun π => if p then S π else T π := by
  by_cases h : p
  · simpa [h] using hS
  · simpa [h] using hT

variable [DecidableEq γ]

/-- The sum of the positions where two lists differ (the position of the only difference
when there is one). -/
def diffIdx (d : γ) (l₁ l₂ : List γ) : ℕ :=
  ((List.range l₁.length).flatMap fun i => if l₁.getD i d = l₂.getD i d then [] else [i]).sum

theorem diffIdx_list (d m₁ m₂ : γ) (h : m₁ ≠ m₂) (Q : List γ) : ∀ P : List γ,
    ((List.range (P ++ m₁ :: Q).length).flatMap fun i =>
      if (P ++ m₁ :: Q).getD i d = (P ++ m₂ :: Q).getD i d then [] else [i]) = [P.length]
  | [] => by
    simp only [List.nil_append, List.length_cons]
    rw [List.range_succ_eq_map]
    simp [h]
  | x :: P => by
    simp only [List.cons_append, List.length_cons]
    rw [List.range_succ_eq_map]
    have ih := diffIdx_list d m₁ m₂ h Q P
    simp only [List.flatMap_cons, List.getD_cons_zero, ite_true, List.nil_append,
      List.flatMap_map, List.getD_cons_succ]
    have e : ∀ i, (if (P ++ m₁ :: Q).getD i d = (P ++ m₂ :: Q).getD i d then [] else [i + 1]) =
        (if (P ++ m₁ :: Q).getD i d = (P ++ m₂ :: Q).getD i d then [] else [i]).map
          Nat.succ := fun i => by split <;> rfl
    simp only [e, ← List.map_flatMap, ih]
    simp

theorem diffIdx_wrap (d m₁ m₂ : γ) (h : m₁ ≠ m₂) (P Q : List γ) :
    diffIdx d (P ++ m₁ :: Q) (P ++ m₂ :: Q) = P.length := by
  rw [diffIdx, diffIdx_list d m₁ m₂ h Q P]
  simp

/-- The chunk in front of the argument of a wrap, read off at two markers. -/
def wrapPre (m₁ m₂ : γ) (S : List γ → List γ) : List γ :=
  (S [m₁]).take (diffIdx m₁ (S [m₁]) (S [m₂]))

/-- The chunk after the argument of a wrap, read off at two markers. -/
def wrapPost (m₁ m₂ : γ) (S : List γ → List γ) : List γ :=
  (S [m₁]).drop (diffIdx m₁ (S [m₁]) (S [m₂]) + 1)

/-- The chunks of a wrap are found by applying it to two different one-element lists. -/
@[blueprint "uni:is-wrap-eq"
  (statement := /-- If $S$ is a wrap and $m_1\ne m_2$, then $S(\pi)=P\,\pi\,Q$ where $P$ is
    the part of $S(m_1)$ before the only position where $S(m_1)$ and $S(m_2)$ differ, and $Q$
    the part after it. -/)]
theorem IsWrap.eq {S : List γ → List γ} (h : IsWrap S) {m₁ m₂ : γ} (hm : m₁ ≠ m₂)
    (π : List γ) : S π = wrapPre m₁ m₂ S ++ π ++ wrapPost m₁ m₂ S := by
  obtain ⟨P, Q, h⟩ := h
  have e1 := h [m₁]
  have e2 := h [m₂]
  simp only [List.append_assoc, List.singleton_append] at e1 e2
  simp only [wrapPre, wrapPost, e1, e2, diffIdx_wrap m₁ m₁ m₂ hm, h]
  simp

end Wrap

/-- Proves `IsWrap fun π => …` for a term that is a concatenation with one occurrence of `π`
(after unfolding to concatenations). -/
macro "wrap_tac" : tactic =>
  `(tactic| repeat (first | exact IsWrap.id | apply IsWrap.cons | apply IsWrap.append_left |
      apply IsWrap.append_right))

section WrapCert

variable [PolyTimeCertFOModel] {α β W : Type} [HasCode α] [HasCode β] [HasCode W]

/-- The two marker steps. -/
def mark₁ : FStep W := .ax (.refl (.const 0))

/-- The second marker step. -/
def mark₂ : FStep W := .ax (.refl (.const 1))

omit [PolyTimeCertFOModel] [HasCode W] in
theorem mark_ne : (mark₁ : FStep W) ≠ mark₂ := by simp [mark₁, mark₂]

@[fun_prop] theorem take_polyTime {l : α → List β} {n : α → ℕ} (hl : PolyTime l)
    (hn : PolyTime n) : PolyTime fun x => (l x).take (n x) := by
  have h : PolyTime fun x => ((l x).reverse.drop ((l x).reverse.length - n x)).reverse := by
    fun_prop
  refine h.congr fun x => ?_
  rw [← List.take_reverse, List.reverse_reverse]

theorem diffIdx_polyTime [DecidableEq β] {d : α → β} {l₁ l₂ : α → List β} (hd : PolyTime d)
    (h₁ : PolyTime l₁) (h₂ : PolyTime l₂) :
    PolyTime fun x => diffIdx (d x) (l₁ x) (l₂ x) := by
  unfold diffIdx; fun_prop

variable [DecidableEq W]

theorem wrapPre_polyTime {S : α → List (FStep W) → List (FStep W)}
    (hS : PolyTime fun p : α × List (FStep W) => S p.1 p.2) :
    PolyTime fun x => wrapPre mark₁ mark₂ (S x) := by
  have h1 : PolyTime fun x => S x [mark₁] :=
    PolyTime.comp (g := fun x => (x, [mark₁])) hS (by fun_prop)
  have h2 : PolyTime fun x => S x [mark₂] :=
    PolyTime.comp (g := fun x => (x, [mark₂])) hS (by fun_prop)
  unfold wrapPre
  exact take_polyTime h1 (diffIdx_polyTime (by fun_prop) h1 h2)

theorem wrapPost_polyTime {S : α → List (FStep W) → List (FStep W)}
    (hS : PolyTime fun p : α × List (FStep W) => S p.1 p.2) :
    PolyTime fun x => wrapPost mark₁ mark₂ (S x) := by
  have h1 : PolyTime fun x => S x [mark₁] :=
    PolyTime.comp (g := fun x => (x, [mark₁])) hS (by fun_prop)
  have h2 : PolyTime fun x => S x [mark₂] :=
    PolyTime.comp (g := fun x => (x, [mark₂])) hS (by fun_prop)
  have h3 := diffIdx_polyTime (d := fun _ => mark₁) (by fun_prop) h1 h2
  unfold wrapPost
  exact PolyTime.drop h1 (by fun_prop)

omit [DecidableEq W] in
/-- A recursion on a number whose step is a wrap is polynomial-time: the chunks of the steps
are read off at the markers (`IsWrap.eq`), and the recursion is `PolyTime.natRecWrap`. -/
@[blueprint "uni:nat-rec-wrap-step"
  (statement := /-- Let $f(x,0)=b(x)$ and $f(x,k+1)=S_{x,k}(f(x,k))$, where every $S_{x,k}$ is
    a wrap and $(x,k,\pi)\mapsto S_{x,k}(\pi)$, $b$ and $n$ are polynomial-time ($n$ in
    unary). Then $x\mapsto f(x,n(x))$ is polynomial-time. -/)]
theorem natRecWrapS {f : α → ℕ → List (FStep W)} {b : α → List (FStep W)}
    {S : α → ℕ → List (FStep W) → List (FStep W)} {n : α → ℕ}
    (h0 : ∀ x, f x 0 = b x) (hs : ∀ x k, f x (k + 1) = S x k (f x k))
    (hw : ∀ x k, IsWrap (S x k)) (hb : PolyTime b)
    (hS : PolyTime fun p : (α × ℕ) × List (FStep W) => S p.1.1 p.1.2 p.2) (hn : PolyTime n) :
    PolyTime fun x => f x (n x) := by
  classical
  exact PolyTime.natRecWrap (pre := fun x k => wrapPre mark₁ mark₂ (S x k))
    (post := fun x k => wrapPost mark₁ mark₂ (S x k)) h0
    (fun x k => by rw [hs, (hw x k).eq mark_ne]) hb
    (wrapPre_polyTime (S := fun p : α × ℕ => S p.1 p.2) hS)
    (wrapPost_polyTime (S := fun p : α × ℕ => S p.1 p.2) hS) hn

omit [DecidableEq W] in
/-- A function of `x` read at the data of a step of a recursion on prefixes. -/
theorem polyTime_pre {γ : Type} [HasCode γ] {f : α → γ} (h : PolyTime f) :
    PolyTime fun p : (α × ℕ) × List (FStep W) => f p.1.1 :=
  PolyTime.comp (g := fun p : (α × ℕ) × List (FStep W) => p.1.1) h (by fun_prop)

omit [DecidableEq W] in
theorem img_take {E F : Type} [HasCode F] {img : E → F} {bs : α → List E}
    (h : PolyTime fun x => (bs x).map img) :
    PolyTime fun p : (α × ℕ) × List (FStep W) => ((bs p.1.1).take p.1.2).map img := by
  have h' := polyTime_pre (W := W) h
  simpa [List.map_take] using (by fun_prop : PolyTime fun p : (α × ℕ) × List (FStep W) =>
    ((bs p.1.1).map img).take p.1.2)

omit [DecidableEq W] in
theorem img_getD {E F : Type} [HasCode F] {img : E → F} {bs : α → List E} (d : E)
    (h : PolyTime fun x => (bs x).map img) :
    PolyTime fun p : (α × ℕ) × List (FStep W) => img ((bs p.1.1).getD p.1.2 d) := by
  have h' := polyTime_pre (W := W) h
  simpa [List.getD_map] using (by fun_prop : PolyTime fun p : (α × ℕ) × List (FStep W) =>
    ((bs p.1.1).map img).getD p.1.2 (img d))

omit [DecidableEq W] in
/-- A recursion on the prefixes of a list whose step is a wrap is polynomial-time in the
first-order images of the list. -/
@[blueprint "uni:prefix-rec-poly-time"
  (statement := /-- Let $G_x$ map lists to lists of flat steps with
    $G_x(\mathbf b,b)=T_{x,\mathbf b,b}(G_x(\mathbf b))$, every $T_{x,\mathbf b,b}$ a wrap.
    If $x\mapsto G_x()$ is polynomial-time, $T$ is polynomial-time at the prefixes of
    $\mathbf b_x$ and their next entries, and the first-order images of the entries of
    $\mathbf b_x$ are polynomial-time, then $x\mapsto G_x(\mathbf b_x)$ is polynomial-time. -/)]
theorem prefixRec_polyTime {E F : Type} [HasCode F] (img : E → F) (d : E)
    {G : α → List E → List (FStep W)} {T : α → List E → E → List (FStep W) → List (FStep W)}
    {bs : α → List E} (hsnoc : ∀ x l e, G x (l ++ [e]) = T x l e (G x l))
    (hw : ∀ x l e, IsWrap (T x l e)) (h0 : PolyTime fun x => G x [])
    (hT : PolyTime fun p : (α × ℕ) × List (FStep W) =>
      T p.1.1 ((bs p.1.1).take p.1.2) ((bs p.1.1).getD p.1.2 d) p.2)
    (hbs : PolyTime fun x => (bs x).map img) : PolyTime fun x => G x (bs x) := by
  have hl : PolyTime fun x => (bs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((bs x).map img).length)
  have hlp := polyTime_pre (W := W) hl
  have h := natRecWrapS (f := fun x n => G x ((bs x).take n)) (b := fun x => G x [])
    (S := fun x n π => if n < (bs x).length then
      T x ((bs x).take n) ((bs x).getD n d) π else π)
    (n := fun x => (bs x).length) (fun x => rfl)
    (fun x n => by
      by_cases hn : n < (bs x).length
      · simp only [hn, ite_true, List.take_add_one, List.getElem?_eq_getElem hn,
          Option.toList_some, hsnoc, List.getD_eq_getElem _ _ hn]
      · simp only [hn, ite_false]
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)])
    (fun x n => IsWrap.ite (hw _ _ _) IsWrap.id) h0
    (PolyTime.ite (by fun_prop) hT (by fun_prop)) hl
  simpa using h

end WrapCert

/-! ### The simp set of the generators -/

attribute [lcert_unfold] L.axMp.gen L.axMp.pack L.mpList.gen L.mpList.pack L.axCtx.gen
  L.axCtx.pack L.eqRefl.gen L.eqRefl.pack L.eqSymm.gen L.eqSymm.pack L.eqTrans.gen
  L.eqTrans.pack L.congrNeg.gen L.congrNeg.pack L.congrAdd.gen L.congrAdd.pack L.congrMul.gen
  L.congrMul.pack L.congrSumMap.gen L.congrSumMap.pack L.congrProdMap.gen L.congrProdMap.pack
  L.ttEq.gen L.ttEq.pack L.nonnegOfEq.gen L.nonnegOfEq.pack L.addNonneg.gen L.addNonneg.pack
  L.eqZeroOfAddEqZero.gen L.eqZeroOfAddEqZero.pack L.mulEqZero.gen L.mulEqZero.pack
  L.eqZeroOfMulSelf.gen L.eqZeroOfMulSelf.pack L.eqZeroOfConstMul.gen L.eqZeroOfConstMul.pack
  L.casesLit.gen L.casesLit.pack L.cutList.gen_eq Lists.Kind.op Lists.Kind.big Lists.Kind.unit

attribute [lcert_unfold] Lists.L.weaken.gen Lists.L.weaken.pack L.closedEq.gen L.closedEq.pack
  L.closedEval.gen L.closedEval.pack L.tabConst.gen L.tabConst.pack Lists.L.congrOp.gen
  Lists.L.congrOp.pack Lists.L.congrBigMap.gen Lists.L.congrBigMap.pack Lists.L.opComm.gen
  Lists.L.opComm.pack Lists.L.opAssoc.gen Lists.L.opAssoc.pack Lists.L.opUnit.gen
  Lists.L.opUnit.pack Lists.L.bigSnoc.gen Lists.L.bigSnoc.pack Lists.L.bigNil.gen
  Lists.L.bigNil.pack Lists.L.unitOp.gen Lists.L.unitOp.pack Lists.L.bigSingleton.gen
  Lists.L.bigSingleton.pack Lists.L.bigPair.gen Lists.L.bigPair.pack
  Lists.L.bigAppend.base.pack Lists.L.bigAppend.step.gen Lists.L.bigAppend.step.pack
  Lists.L.opRightComm.gen Lists.L.opRightComm.pack
  Lists.L.bigInsert.base.pack Lists.L.bigInsert.step.gen Lists.L.bigInsert.step.pack
  Lists.L.bigPerm.step.gen Lists.L.bigPerm.step.pack Lists.L.bigFlatten.step.gen
  Lists.L.bigFlatten.step.pack Lists.L.bigUnit.gen Lists.L.bigUnit.pack

/-- `lcertL [ts]` proves the certificate of a generator of this layer: it unfolds `ts`, the
generators of the simp set `lcert_unfold` and the first-order images of the data, and closes
the goal by `fun_prop`. -/
macro "lcertL" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ts,*, lcert_unfold, ofJ, ofAtom, ofExpr, ofAxiom, ofExprList_eq_map,
      List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
      List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.nil_append,
      zip_zipWith_map]; fun_prop))

/-- `wrap_unfold` proves that a step generator is a wrap: it unfolds it to concatenations. -/
macro "wrap_unfold" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ts,*, lcert_unfold, cutListF, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.append_assoc,
      List.cons_append, List.singleton_append, List.nil_append]; wrap_tac))

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-! ### Weakening and closed evaluation -/

@[blueprint "uni:lists-weaken-gen-poly-time"
  (statement := /-- The generator of the weakening is polynomial-time in the first-order
    images of its data. -/)]
theorem Lists.L.weaken.gen_polyTime {Γ Δ : α → List (Atom W)} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hπ : PolyTime π) : PolyTime fun x => Lists.L.weaken.gen (Γ x) (Δ x) (π x) := by
  lcertL [Lists.L.weaken.gen]

@[blueprint "uni:closedeq-gen-poly-time"
  (statement := /-- The generator of the closed evaluation is polynomial-time in the
    first-order images of its data. -/)]
theorem L.closedEq.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.closedEq.gen (Γ x) (a x) (b x) := by
  lcertL [L.closedEq.gen]

@[blueprint "uni:closedeval-gen-poly-time"
  (statement := /-- The generator of the evaluation of a closed expression is polynomial-time
    in the first-order images of its data and its value. -/)]
theorem L.closedEval.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    {σ₀ : α → W → Bool} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hv : PolyTime fun x => (a x).eval (σ₀ x)) :
    PolyTime fun x => L.closedEval.gen (Γ x) (a x) (σ₀ x) := by
  lcertL [L.closedEval.gen]

@[blueprint "uni:tabconst-gen-poly-time"
  (statement := /-- The generator of a constant table is polynomial-time in the variables, the
    tabulation of the table, the constant and the first-order images of the context. -/)]
theorem L.tabConst.gen_polyTime {Γ : α → List (Atom W)} {xs : α → List W}
    {f : α → List Bool → ℤ} {k : α → ℤ} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hxs : PolyTime xs) (hf : PolyTime fun x => tabulate (xs x).length (f x))
    (hk : PolyTime k) :
    PolyTime fun x => L.tabConst.gen (Γ x) (xs x) (f x) (k x) := by
  lcertL [L.tabConst.gen]

/-! ### The axioms of a kind -/

@[blueprint "uni:lists-congrop-gen-poly-time"
  (statement := /-- The generator of the congruence of $\odot_k$ is polynomial-time in the
    first-order images of its data. -/)]
theorem Lists.L.congrOp.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {a a' b b' : α → Expr W} {π₁ π₂ : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (ha' : PolyTime fun x => ofExpr (a' x))
    (hb : PolyTime fun x => ofExpr (b x)) (hb' : PolyTime fun x => ofExpr (b' x))
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => Lists.L.congrOp.gen k (Γ x) (a x) (a' x) (b x) (b' x) (π₁ x) (π₂ x) := by
  cases k <;> lcertL [Lists.L.congrOp.gen]

@[blueprint "uni:lists-congrbig-gen-poly-time"
  (statement := /-- The generator of the congruence of $\bigodot_k$ is polynomial-time in the
    index list and the first-order images of the entries and of their lists. -/)]
theorem Lists.L.congrBigMap.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {l : α → List ℕ} {a b : α → ℕ → Expr W} {π : α → ℕ → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => Lists.L.congrBigMap.gen k (Γ x) (l x) (a x) (b x) (π x) := by
  cases k <;> lcertL [Lists.L.congrBigMap.gen]

@[blueprint "uni:lists-opcomm-gen-poly-time"
  (statement := /-- The generator of the commutativity of $\odot_k$ is polynomial-time in the
    first-order images of its data. -/)]
theorem Lists.L.opComm.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {a b : α → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => Lists.L.opComm.gen k (Γ x) (a x) (b x) := by
  cases k <;> lcertL [Lists.L.opComm.gen]

@[blueprint "uni:lists-opassoc-gen-poly-time"
  (statement := /-- The generator of the associativity of $\odot_k$ is polynomial-time in the
    first-order images of its data. -/)]
theorem Lists.L.opAssoc.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {a b d : α → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hd : PolyTime fun x => ofExpr (d x)) :
    PolyTime fun x => Lists.L.opAssoc.gen k (Γ x) (a x) (b x) (d x) := by
  cases k <;> lcertL [Lists.L.opAssoc.gen]

@[blueprint "uni:lists-opunit-gen-poly-time"
  (statement := /-- The generator of the unit law of $\odot_k$ is polynomial-time in the
    first-order images of its data. -/)]
theorem Lists.L.opUnit.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {a : α → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => Lists.L.opUnit.gen k (Γ x) (a x) := by
  cases k <;> lcertL [Lists.L.opUnit.gen]

@[blueprint "uni:lists-bigsnoc-gen-poly-time"
  (statement := /-- The generator of the recurrence axiom of $\bigodot_k$ is polynomial-time
    in the first-order images of its data. -/)]
theorem Lists.L.bigSnoc.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {es : α → List (Expr W)} {e : α → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hes : PolyTime fun x => (es x).map ofExpr) (he : PolyTime fun x => ofExpr (e x)) :
    PolyTime fun x => Lists.L.bigSnoc.gen k (Γ x) (es x) (e x) := by
  cases k <;> lcertL [Lists.L.bigSnoc.gen]

@[blueprint "uni:lists-bigappend-step-poly-time"
  (statement := /-- The generator of the step of the concatenation rule is polynomial-time in
    the first-order images of its data and the list of the previous step. -/)]
theorem Lists.L.bigAppend.step.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {as bs : α → List (Expr W)} {b : α → Expr W} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (has : PolyTime fun x => (as x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map ofExpr) (hb : PolyTime fun x => ofExpr (b x))
    (hπ : PolyTime π) :
    PolyTime fun x => Lists.L.bigAppend.step.gen k (Γ x) (as x) (bs x) (b x) (π x) := by
  cases k <;> lcertL [Lists.L.bigAppend.step.gen]

omit [PolyTimeCertFOModel] in
theorem Lists.L.bigAppend.step.isWrap {V : Type} [DecidableEq V] (k : Lists.Kind)
    (Γ : List (Atom V)) (as bs : List (Expr V)) (b : Expr V) :
    IsWrap fun π => Lists.L.bigAppend.step.gen k Γ as bs b π := by
  cases k <;> wrap_unfold [Lists.L.bigAppend.step.gen]

@[fun_prop, blueprint "uni:lists-bigappend-gen-poly-time"
  (statement := /-- The generator of the concatenation rule is polynomial-time in the
    first-order images of its data (a recursion on the length of a prefix of the second list
    whose step is a wrap). -/)]
theorem Lists.L.bigAppend.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {as bs : α → List (Expr W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (has : PolyTime fun x => (as x).map ofExpr) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => Lists.L.bigAppend.gen k (Γ x) (as x) (bs x) :=
  prefixRec_polyTime ofExpr (const 0) (fun _ _ _ => Lists.L.bigAppend.gen_snoc _ _ _ _ _)
    (fun _ _ _ => Lists.L.bigAppend.step.isWrap _ _ _ _ _)
    (by cases k <;> lcertL [Lists.L.bigAppend.gen, Lists.L.bigAppend.genR, List.reverse_nil])
    (Lists.L.bigAppend.step.gen_polyTime k (polyTime_pre hΓ) (polyTime_pre has) (img_take hbs)
        (img_getD (const 0) hbs)
      (by fun_prop)) hbs

@[blueprint "uni:lists-bignil-gen-poly-time"
  (statement := /-- The generator of the empty $\bigodot_k$ is polynomial-time in the
    first-order images of the context. -/)]
theorem Lists.L.bigNil.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) :
    PolyTime fun x => Lists.L.bigNil.gen k (Γ x) := by
  cases k <;> lcertL [Lists.L.bigNil.gen]

@[blueprint "uni:lists-unitop-gen-poly-time"
  (statement := /-- The generator of the unit on the left is polynomial-time in the
    first-order images of its data. -/)]
theorem Lists.L.unitOp.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)} {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => Lists.L.unitOp.gen k (Γ x) (a x) := by
  cases k <;> lcertL [Lists.L.unitOp.gen]

@[blueprint "uni:lists-bigsingleton-gen-poly-time"
  (statement := /-- The generator of a singleton is polynomial-time in the first-order images
    of its data. -/)]
theorem Lists.L.bigSingleton.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {a : α → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => Lists.L.bigSingleton.gen k (Γ x) (a x) := by
  cases k <;> lcertL [Lists.L.bigSingleton.gen]

@[blueprint "uni:lists-bigpair-gen-poly-time"
  (statement := /-- The generator of a pair is polynomial-time in the first-order images of its
    data. -/)]
theorem Lists.L.bigPair.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {a b : α → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => Lists.L.bigPair.gen k (Γ x) (a x) (b x) := by
  cases k <;> lcertL [Lists.L.bigPair.gen]

@[fun_prop, blueprint "uni:lists-bigcons-gen-poly-time"
  (statement := /-- The generator of the first entry is polynomial-time in the first-order
    images of its data. -/)]
theorem Lists.L.bigCons.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {a : α → Expr W} {bs : α → List (Expr W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => Lists.L.bigCons.gen k (Γ x) (a x) (bs x) := by
  have h1 := Lists.L.bigAppend.gen_polyTime k (as := fun x => [a x]) hΓ (by simpa using
    (by fun_prop : PolyTime fun x => [ofExpr (a x)])) hbs
  cases k <;> lcertL [Lists.L.bigCons.gen, Lists.L.bigCons.pack]

@[blueprint "uni:lists-oprightcomm-gen-poly-time"
  (statement := /-- The generator of the exchange of the last two operands is polynomial-time
    in the first-order images of its data. -/)]
theorem Lists.L.opRightComm.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {x₀ a b : α → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hx : PolyTime fun x => ofExpr (x₀ x)) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => Lists.L.opRightComm.gen k (Γ x) (x₀ x) (a x) (b x) := by
  cases k <;> lcertL [Lists.L.opRightComm.gen]

@[blueprint "uni:lists-biginsert-step-poly-time"
  (statement := /-- The generator of the step of the rule moving an entry out is
    polynomial-time in the first-order images of its data and the list of the previous
    step. -/)]
theorem Lists.L.bigInsert.step.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {as bs : α → List (Expr W)} {a b : α → Expr W} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (has : PolyTime fun x => (as x).map ofExpr)
    (ha : PolyTime fun x => ofExpr (a x)) (hbs : PolyTime fun x => (bs x).map ofExpr)
    (hb : PolyTime fun x => ofExpr (b x)) (hπ : PolyTime π) :
    PolyTime fun x => Lists.L.bigInsert.step.gen k (Γ x) (as x) (a x) (bs x) (b x) (π x) := by
  cases k <;> lcertL [Lists.L.bigInsert.step.gen]

omit [PolyTimeCertFOModel] in
theorem Lists.L.bigInsert.step.isWrap {V : Type} [DecidableEq V] (k : Lists.Kind)
    (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V) (bs : List (Expr V)) (b : Expr V) :
    IsWrap fun π => Lists.L.bigInsert.step.gen k Γ as a bs b π := by
  cases k <;> wrap_unfold [Lists.L.bigInsert.step.gen]

@[fun_prop, blueprint "uni:lists-biginsert-gen-poly-time"
  (statement := /-- The generator of the rule moving an entry out is polynomial-time in the
    first-order images of its data. -/)]
theorem Lists.L.bigInsert.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {as bs : α → List (Expr W)} {a : α → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (has : PolyTime fun x => (as x).map ofExpr) (ha : PolyTime fun x => ofExpr (a x))
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => Lists.L.bigInsert.gen k (Γ x) (as x) (a x) (bs x) :=
  prefixRec_polyTime ofExpr (const 0) (fun _ _ _ => Lists.L.bigInsert.gen_snoc _ _ _ _ _ _)
    (fun _ _ _ => Lists.L.bigInsert.step.isWrap _ _ _ _ _ _)
    (by cases k <;> lcertL [Lists.L.bigInsert.gen, Lists.L.bigInsert.genR, List.reverse_nil])
    (Lists.L.bigInsert.step.gen_polyTime k (polyTime_pre hΓ) (polyTime_pre has)
      (polyTime_pre ha) (img_take hbs) (img_getD (const 0) hbs) (by fun_prop)) hbs

@[blueprint "uni:lists-bigflatten-step-poly-time"
  (statement := /-- The generator of the step of the flattening rule is polynomial-time in the
    first-order images of its data and the list of the previous step. -/)]
theorem Lists.L.bigFlatten.step.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {ls : α → List (List (Expr W))} {l : α → List (Expr W)} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hls : PolyTime fun x => (ls x).map (List.map ofExpr))
    (hl : PolyTime fun x => (l x).map ofExpr) (hπ : PolyTime π) :
    PolyTime fun x => Lists.L.bigFlatten.step.gen k (Γ x) (ls x) (l x) (π x) := by
  have h1 := Lists.L.bigAppend.gen_polyTime k (as := fun x => (ls x).flatten) hΓ
    (by simpa [List.map_flatten] using (by fun_prop :
      PolyTime fun x => ((ls x).map (List.map ofExpr)).flatten)) hl
  have h2 : PolyTime fun x => (ls x).map fun l => FExpr.sum (l.map ofExpr) := by
    simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => ((ls x).map (List.map ofExpr)).map FExpr.sum)
  have h3 : PolyTime fun x => (ls x).map fun l => FExpr.prod (l.map ofExpr) := by
    simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => ((ls x).map (List.map ofExpr)).map FExpr.prod)
  have h4 : PolyTime fun x => ((ls x).flatten).map ofExpr := by
    simpa [List.map_flatten] using (by fun_prop :
      PolyTime fun x => ((ls x).map (List.map ofExpr)).flatten)
  cases k <;> lcertL [Lists.L.bigFlatten.step.gen]

omit [PolyTimeCertFOModel] in
theorem Lists.L.bigFlatten.step.isWrap {V : Type} [DecidableEq V] (k : Lists.Kind)
    (Γ : List (Atom V)) (ls : List (List (Expr V))) (l : List (Expr V)) :
    IsWrap fun π => Lists.L.bigFlatten.step.gen k Γ ls l π := by
  cases k <;> wrap_unfold [Lists.L.bigFlatten.step.gen]

@[fun_prop, blueprint "uni:lists-bigflatten-gen-poly-time"
  (statement := /-- The generator of the flattening rule is polynomial-time in the first-order
    images of the lists. -/)]
theorem Lists.L.bigFlatten.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {ls : α → List (List (Expr W))} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hls : PolyTime fun x => (ls x).map (List.map ofExpr)) :
    PolyTime fun x => Lists.L.bigFlatten.gen k (Γ x) (ls x) :=
  prefixRec_polyTime (List.map ofExpr) [] (fun _ _ _ => Lists.L.bigFlatten.gen_snoc _ _ _ _)
    (fun _ _ _ => Lists.L.bigFlatten.step.isWrap _ _ _ _)
    (by cases k <;> lcertL [Lists.L.bigFlatten.gen, Lists.L.bigFlatten.genR, List.reverse_nil])
    (Lists.L.bigFlatten.step.gen_polyTime k (polyTime_pre hΓ) (img_take hls)
      (img_getD [] hls) (by fun_prop)) hls

@[fun_prop, blueprint "uni:lists-bigflatmap-gen-poly-time"
  (statement := /-- The generator of the indexed flattening rule is polynomial-time in the index
    list and the first-order images of the lists, as functions of the datum and the index. -/)]
theorem Lists.L.bigFlatMap.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {l : α → List ℕ} {f : α → ℕ → List (Expr W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hl : PolyTime l) (hf : PolyTime fun p : α × ℕ => (f p.1 p.2).map ofExpr) :
    PolyTime fun x => Lists.L.bigFlatMap.gen k (Γ x) (l x) (f x) := by
  have h1 := Lists.L.bigFlatten.gen_polyTime k (ls := fun x => (l x).map (f x)) hΓ
    (by simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => (l x).map fun i => (f x i).map ofExpr))
  cases k <;> lcertL [Lists.L.bigFlatMap.gen, Lists.L.bigFlatMap.pack]

@[blueprint "uni:lists-bigunit-gen-poly-time"
  (statement := /-- The generator of the rule for entries equal to the unit is polynomial-time in
    the index list and the first-order images of the entries and of their lists. -/)]
theorem Lists.L.bigUnit.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {l : α → List ℕ} {a : α → ℕ → Expr W} {π : α → ℕ → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => Lists.L.bigUnit.gen k (Γ x) (l x) (a x) (π x) := by
  cases k <;> lcertL [Lists.L.bigUnit.gen]

end Certs

/-! ### The permutation rule -/

section DiffLemmas

variable {β : Type*} [DecidableEq β]

/-- The list `l` without the entries of `m` (first occurrences), position by position. -/
def diffF (d : β) (l m : List β) : List β :=
  (List.range l.length).flatMap fun p =>
    if m.count (l.getD p d) ≤ (l.take p).count (l.getD p d) then [l.getD p d] else []

/-- The difference of lists (`List.diff`: the first occurrences of the entries of `m` taken out
of `l`) is the list of the entries of `l` that occur in `m` at most as often as before. -/
@[blueprint "uni:diff-eq-diff-f"
  (statement := /-- The list $l$ without (the first occurrences of) the entries of $m$ is the
    list of the entries $l_p$ such that $l_p$ occurs in $m$ at most as often as in
    $l_0,\dots,l_{p-1}$: a description without a recursion on $m$. -/)]
theorem diffF_eq (d : β) : ∀ (l m : List β), diffF d l m = l.diff m
  | [], m => by simp [diffF]
  | x :: l, m => by
    rw [List.cons_diff]
    simp only [diffF, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.getD_cons_zero, List.take_zero, List.count_nil, List.flatMap_map,
      List.getD_cons_succ, List.take_succ_cons, List.count_cons, beq_iff_eq]
    by_cases hx : x ∈ m
    · have h0 : ¬ m.count x ≤ 0 := by
        rw [Nat.not_le]; exact List.count_pos_iff.2 hx
      simp only [hx, h0, ite_true, ite_false, List.nil_append]
      rw [← diffF_eq d l (m.erase x), diffF]
      refine congrArg (List.flatMap · (List.range l.length)) (funext fun q => ?_)
      simp only [List.count_erase, beq_iff_eq]
      by_cases e : x = l.getD q d
      · rw [← e]
        simp only [ite_true]
        have hi : List.count x m ≤ List.count x (List.take q l) + 1 ↔
            List.count x m - 1 ≤ List.count x (List.take q l) := by omega
        rw [if_congr hi rfl rfl]
      · simp only [e, ite_false, Nat.add_zero, Nat.sub_zero]
    · have h0 : m.count x ≤ 0 := by
        rw [Nat.le_zero]; exact List.count_eq_zero.2 hx
      simp only [hx, h0, ite_true, ite_false, List.singleton_append]
      rw [← diffF_eq d l m, diffF]
      refine congrArg (fun L => x :: L) ?_
      refine congrArg (List.flatMap · (List.range l.length)) (funext fun q => ?_)
      by_cases e : x = l.getD q d
      · have : m.count (l.getD q d) = 0 := List.count_eq_zero.2 (e ▸ hx)
        simp only [e, ite_true, this, Nat.zero_le]
      · simp only [e, ite_false, Nat.add_zero]

/-- The position of the first occurrence, as the number of prefixes without an occurrence. -/
theorem idxOf_eq_length (a : β) : ∀ l : List β,
    l.idxOf a = ((List.range l.length).flatMap fun p => if a ∈ l.take (p + 1) then [] else
        [p]).length
  | [] => by simp
  | x :: l => by
    rw [List.idxOf_cons]
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.take_succ_cons,
      List.take_zero, List.mem_cons, List.flatMap_map, List.length_append]
    by_cases hx : x = a
    · subst hx
      simp
    · have hx' : ¬ a = x := fun h => hx h.symm
      simp only [beq_iff_eq, hx, ite_false, hx', false_or, List.not_mem_nil, or_false,
        List.length_singleton]
      rw [idxOf_eq_length a l]
      have e : ∀ q, (if a ∈ l.take (q + 1) then ([] : List ℕ) else [q + 1]) =
          (if a ∈ l.take (q + 1) then [] else [q]).map Nat.succ := fun q => by split <;> rfl
      simp only [e, ← List.map_flatMap, List.length_map]
      omega

theorem rm_eq_erase (a : β) : ∀ l : List β,
    l.take (l.idxOf a) ++ l.drop (l.idxOf a + 1) = l.erase a
  | [] => by simp
  | x :: l => by
    rw [List.idxOf_cons, List.erase_cons]
    by_cases hx : x = a
    · subst hx; simp
    · simp only [beq_iff_eq, hx, ite_false, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append, rm_eq_erase a l]

end DiffLemmas

section PermCert

variable [PolyTimeCertFOModel] {α β W : Type} [HasCode α] [HasCode β] [HasCode W]

theorem count_polyTime [DecidableEq β] {a : α → β} {l : α → List β} (ha : PolyTime a)
    (hl : PolyTime l) : PolyTime fun x => (l x).count (a x) := by
  have h : PolyTime fun x => ((l x).flatMap fun y => if y = a x then [y] else []).length := by
    fun_prop
  refine h.congr fun x => ?_
  rw [List.count_eq_length_filter]
  congr 1
  induction l x with
  | nil => rfl
  | cons y r ih => by_cases hy : y = a x <;> simp [hy, ih]

@[blueprint "uni:diff-poly-time"
  (statement := /-- The difference of two lists with decidable equality is polynomial-time. -/)]
theorem diff_polyTime [DecidableEq β] {d : α → β} {l m : α → List β} (hd : PolyTime d)
    (hl : PolyTime l) (hm : PolyTime m) : PolyTime fun x => (l x).diff (m x) := by
  have h : PolyTime fun x => diffF (d x) (l x) (m x) := by
    unfold diffF
    have h1 : PolyTime fun p : α × ℕ => (m p.1).count ((l p.1).getD p.2 (d p.1)) :=
      count_polyTime (by fun_prop) (by fun_prop)
    have h2 : PolyTime fun p : α × ℕ =>
        ((l p.1).take p.2).count ((l p.1).getD p.2 (d p.1)) :=
      count_polyTime (by fun_prop) (by fun_prop)
    fun_prop
  exact h.congr fun x => diffF_eq _ _ _

theorem idxOf_polyTime [DecidableEq β] {a : α → β} {l : α → List β} (ha : PolyTime a)
    (hl : PolyTime l) : PolyTime fun x => (l x).idxOf (a x) := by
  have h : PolyTime fun x => ((List.range (l x).length).flatMap fun p =>
      if a x ∈ (l x).take (p + 1) then [] else [p]).length := by fun_prop
  exact h.congr fun x => (idxOf_eq_length _ _).symm

end PermCert

section PermGen

variable {V : Type} [DecidableEq V]

/-- The step of the second list in the generator of `big_perm`: the entry with the first-order
form of `a` is taken out. -/
def Lists.L.bigPerm.rm (l : List (Expr V)) (a : Expr V) : List (Expr V) :=
  l.take (Lists.L.bigPerm.idx a l) ++ l.drop (Lists.L.bigPerm.idx a l + 1)

/-- The second list after `j` steps of the generator of `big_perm`. -/
def Lists.L.bigPerm.st (ras bs : List (Expr V)) (j : ℕ) : List (Expr V) :=
  (ras.take j).foldl Lists.L.bigPerm.rm bs

theorem Lists.L.bigPerm.idx_eq (a : Expr V) (l : List (Expr V)) :
    Lists.L.bigPerm.idx a l = (l.map ofExpr).idxOf (ofExpr a) := by
  rw [Lists.L.bigPerm.idx, List.idxOf, List.findIdx_map]
  congr 1

theorem Lists.L.bigPerm.map_rm (l : List (Expr V)) (a : Expr V) :
    (Lists.L.bigPerm.rm l a).map ofExpr = (l.map ofExpr).erase (ofExpr a) := by
  rw [Lists.L.bigPerm.rm, Lists.L.bigPerm.idx_eq, List.map_append, List.map_take, List.map_drop,
    rm_eq_erase]

theorem Lists.L.bigPerm.map_foldl : ∀ (L l : List (Expr V)),
    (L.foldl Lists.L.bigPerm.rm l).map ofExpr = (L.map ofExpr).foldl List.erase (l.map ofExpr)
  | [], l => rfl
  | a :: L, l => by
    rw [List.foldl_cons, Lists.L.bigPerm.map_foldl L, List.map_cons, List.foldl_cons,
      Lists.L.bigPerm.map_rm]

theorem Lists.L.bigPerm.map_st (ras bs : List (Expr V)) (j : ℕ) :
    (Lists.L.bigPerm.st ras bs j).map ofExpr = (bs.map ofExpr).diff ((ras.map ofExpr).take j) := by
  rw [Lists.L.bigPerm.st, Lists.L.bigPerm.map_foldl, List.diff_eq_foldl, List.map_take]

theorem Lists.L.bigPerm.st_succ (ras bs : List (Expr V)) {j : ℕ} (hj : j < ras.length) :
    Lists.L.bigPerm.st ras bs (j + 1) =
      Lists.L.bigPerm.rm (Lists.L.bigPerm.st ras bs j) (ras.getD j (const 0)) := by
  rw [Lists.L.bigPerm.st, Lists.L.bigPerm.st, List.take_add_one, List.getElem?_eq_getElem hj,
    Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem _ _ hj]

theorem Lists.L.bigPerm.st_of_le (ras bs : List (Expr V)) {j : ℕ} (hj : ras.length ≤ j) :
    Lists.L.bigPerm.st ras bs j = Lists.L.bigPerm.st ras bs ras.length := by
  rw [Lists.L.bigPerm.st, Lists.L.bigPerm.st, List.take_of_length_le hj, List.take_length]

/-- The generator of `big_perm` after `L - n` steps of the recursion. -/
theorem Lists.L.bigPerm.genN_drop (k : Lists.Kind) (Γ : List (Atom V)) (ras bs : List (Expr V))
    {j : ℕ} (hj : j < ras.length) :
    Lists.L.bigPerm.genN k Γ (ras.drop j) (Lists.L.bigPerm.st ras bs j) =
      Lists.L.bigPerm.step.gen k Γ (ras.drop (j + 1)).reverse (ras.getD j (const 0))
        ((Lists.L.bigPerm.st ras bs j).take
          (Lists.L.bigPerm.idx (ras.getD j (const 0)) (Lists.L.bigPerm.st ras bs j)))
        ((Lists.L.bigPerm.st ras bs j).drop
          (Lists.L.bigPerm.idx (ras.getD j (const 0)) (Lists.L.bigPerm.st ras bs j) + 1))
        (Lists.L.bigPerm.genN k Γ (ras.drop (j + 1)) (Lists.L.bigPerm.st ras bs (j + 1))) := by
  rw [List.drop_eq_getElem_cons hj, Lists.L.bigPerm.genN, Lists.L.bigPerm.st_succ ras bs hj,
    List.getD_eq_getElem _ _ hj]
  rfl

end PermGen

section PermCert2

theorem Lists.L.bigPerm.ras_img {V : Type} (as : List (Expr V)) :
    ((as.map nf).reverse).map ofExpr = (as.map ofExpr).reverse := by
  rw [List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun e _ => ofExpr_nf e

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

theorem Lists.L.bigPerm.step.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {as bs₁ bs₂ : α → List (Expr W)} {a : α → Expr W} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (has : PolyTime fun x => (as x).map ofExpr)
    (ha : PolyTime fun x => ofExpr (a x)) (hb₁ : PolyTime fun x => (bs₁ x).map ofExpr)
    (hb₂ : PolyTime fun x => (bs₂ x).map ofExpr) (hπ : PolyTime π) :
    PolyTime fun x =>
      Lists.L.bigPerm.step.gen k (Γ x) (as x) (a x) (bs₁ x) (bs₂ x) (π x) := by
  have h1 := Lists.L.bigInsert.gen_polyTime k hΓ hb₁ ha hb₂
  cases k <;> lcertL [Lists.L.bigPerm.step.gen, Lists.L.bigPerm.step.pack]

omit [PolyTimeCertFOModel] [HasCode W] in
theorem Lists.L.bigPerm.step.isWrap (k : Lists.Kind) (Γ : List (Atom W)) (as : List (Expr W))
    (a : Expr W) (bs₁ bs₂ : List (Expr W)) :
    IsWrap fun π => Lists.L.bigPerm.step.gen k Γ as a bs₁ bs₂ π := by
  cases k <;> wrap_unfold [Lists.L.bigPerm.step.gen, Lists.L.bigPerm.step.pack]

/-- The certificate of the generator of `big_perm`: a recursion on the number of entries of the
first list already placed, whose state, the rest of the second list, is the difference of
lists `bs.diff (prefix of the reversed first list)` on first-order images (`diffF_eq`). -/
@[fun_prop, blueprint "uni:lists-bigperm-gen-poly-time"
  (statement := /-- The generator of the permutation rule is polynomial-time in the
    first-order images of the two lists: the rest of the second list after $j$ steps is the
    difference of the second list and the last $j$ entries of the first, a polynomial-time
    function of the images. -/)]
theorem Lists.L.bigPerm.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {as bs : α → List (Expr W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (has : PolyTime fun x => (as x).map ofExpr) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => Lists.L.bigPerm.gen k (Γ x) (as x) (bs x) := by
  -- the data of the recursion
  let ras : α → List (Expr W) := fun x => ((as x).map nf).reverse
  let bs' : α → List (Expr W) := fun x => (bs x).map nf
  let L : α → ℕ := fun x => (as x).length
  have hL : ∀ x, (ras x).length = L x := fun x => by simp [ras, L]
  have hB : ∀ x, (bs' x).map ofExpr = (bs x).map ofExpr := fun x => by
    simp only [bs', List.map_map]
    exact List.map_congr_left fun e _ => ofExpr_nf e
  let A : (α × ℕ) × List (FStep W) → List (FExpr W) := fun p => ((as p.1.1).map ofExpr).reverse
  let j : (α × ℕ) × List (FStep W) → ℕ := fun p => L p.1.1 - p.1.2 - 1
  let D : (α × ℕ) × List (FStep W) → List (FExpr W) := fun p =>
    ((bs p.1.1).map ofExpr).diff ((A p).take (j p))
  let a' : (α × ℕ) × List (FStep W) → FExpr W := fun p => (A p).getD (j p) (ofExpr (const 0))
  have hA : PolyTime A := by have := polyTime_pre (W := W) has; fun_prop
  have hL0 : PolyTime fun x => (as x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((as x).map ofExpr).length)
  have hLp : PolyTime fun p : (α × ℕ) × List (FStep W) => (as p.1.1).length := polyTime_pre hL0
  have hj : PolyTime j := by fun_prop
  have hD : PolyTime D := by
    have := polyTime_pre (W := W) hbs
    exact diff_polyTime (d := fun _ => ofExpr (const 0)) (by fun_prop) (by fun_prop)
      (by fun_prop)
  have ha' : PolyTime a' := by fun_prop
  have hI : PolyTime fun p => (D p).idxOf (a' p) := idxOf_polyTime ha' hD
  -- the images of the data of a step
  have e_st : ∀ x m, (Lists.L.bigPerm.st (ras x) (bs' x) m).map ofExpr =
      ((bs x).map ofExpr).diff (((as x).map ofExpr).reverse.take m) := fun x m => by
    rw [Lists.L.bigPerm.map_st, hB, Lists.L.bigPerm.ras_img]
  have e_a : ∀ x m, ofExpr ((ras x).getD m (const 0)) =
      ((as x).map ofExpr).reverse.getD m (ofExpr (const 0)) := fun x m => by
    rw [ofExpr_getD, Lists.L.bigPerm.ras_img]
  have e_i : ∀ x m, Lists.L.bigPerm.idx ((ras x).getD m (const 0))
      (Lists.L.bigPerm.st (ras x) (bs' x) m) =
      (((bs x).map ofExpr).diff (((as x).map ofExpr).reverse.take m)).idxOf
        (((as x).map ofExpr).reverse.getD m (ofExpr (const 0))) := fun x m => by
    rw [Lists.L.bigPerm.idx_eq, e_st, e_a]
  have h := natRecWrapS
    (f := fun x n => Lists.L.bigPerm.genN k (Γ x) ((ras x).drop (L x - n))
      (Lists.L.bigPerm.st (ras x) (bs' x) (L x - n)))
    (b := fun x => Cert.L.eqRefl.gen (Γ x) (k.big []))
    (S := fun x n π => if n < L x then
      Lists.L.bigPerm.step.gen k (Γ x) ((ras x).drop (L x - n)).reverse
        ((ras x).getD (L x - n - 1) (const 0))
        ((Lists.L.bigPerm.st (ras x) (bs' x) (L x - n - 1)).take
          (Lists.L.bigPerm.idx ((ras x).getD (L x - n - 1) (const 0))
            (Lists.L.bigPerm.st (ras x) (bs' x) (L x - n - 1))))
        ((Lists.L.bigPerm.st (ras x) (bs' x) (L x - n - 1)).drop
          (Lists.L.bigPerm.idx ((ras x).getD (L x - n - 1) (const 0))
            (Lists.L.bigPerm.st (ras x) (bs' x) (L x - n - 1)) + 1)) π
      else π)
    (n := L)
    (fun x => by
      simp only [Nat.sub_zero]
      rw [← hL x, List.drop_length]
      rfl)
    (fun x n => by
      by_cases hn : n < L x
      · have hjx : L x - n - 1 < (ras x).length := by rw [hL]; omega
        have e1 : L x - (n + 1) = L x - n - 1 := by omega
        have e2 : L x - n - 1 + 1 = L x - n := by omega
        simp only [hn, ite_true, e1]
        rw [Lists.L.bigPerm.genN_drop k (Γ x) (ras x) (bs' x) hjx, e2]
      · have e1 : L x - (n + 1) = L x - n := by omega
        simp only [hn, ite_false, e1])
    (fun x n => IsWrap.ite (Lists.L.bigPerm.step.isWrap _ _ _ _ _ _) IsWrap.id)
    (by cases k <;> lcertL [Cert.L.eqRefl.gen])
    (PolyTime.ite (by fun_prop)
      (Lists.L.bigPerm.step.gen_polyTime k (polyTime_pre hΓ)
        ((by fun_prop : PolyTime fun p => ((A p).drop (L p.1.1 - p.1.2)).reverse).congr
          fun p => by
            rw [List.map_reverse, List.map_drop, Lists.L.bigPerm.ras_img])
        (ha'.congr fun p => (e_a p.1.1 _).symm)
        ((by fun_prop : PolyTime fun p => (D p).take ((D p).idxOf (a' p))).congr fun p => by
          rw [List.map_take, e_st, e_i])
        ((by fun_prop : PolyTime fun p => (D p).drop ((D p).idxOf (a' p) + 1)).congr fun p => by
          rw [List.map_drop, e_st, e_i])
        (by fun_prop))
      (by fun_prop))
    hL0
  refine h.congr fun x => ?_
  simp only [Nat.sub_self, List.drop_zero, Lists.L.bigPerm.st, List.take_zero, List.foldl_nil]
  rfl

end PermCert2


/-! ### Termwise operations and interchange -/

section Certs2

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

@[fun_prop, blueprint "uni:lists-bigop-gen-poly-time"
  (statement := /-- The generator of the termwise operation is polynomial-time in the index
    list and the first-order images of the entries, as functions of the datum and the
    index. -/)]
theorem Lists.L.bigOp.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)} {l : α → List ℕ}
    {a b : α → ℕ → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2)) :
    PolyTime fun x => Lists.L.bigOp.gen k (Γ x) (l x) (a x) (b x) := by
  have hla : PolyTime fun x => ((l x).map (a x)).map ofExpr := by
    simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => (l x).map fun i => ofExpr (a x i))
  have hlb : PolyTime fun x => ((l x).map (b x)).map ofExpr := by
    simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => (l x).map fun i => ofExpr (b x i))
  have hpairs : PolyTime fun x => ((l x).map fun i => [a x i, b x i]).map (List.map ofExpr) := by
    simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => (l x).map fun i => [ofExpr (a x i), ofExpr (b x i)])
  have hflat : PolyTime fun x => ((l x).map fun i => [a x i, b x i]).flatten.map ofExpr := by
    simpa [List.map_flatten] using (by fun_prop :
      PolyTime fun x => (((l x).map fun i => [a x i, b x i]).map (List.map ofExpr)).flatten)
  have h1 := Lists.L.bigFlatten.gen_polyTime k hΓ hpairs
  have h2 := Lists.L.bigPerm.gen_polyTime k (bs := fun x => (l x).map (a x) ++ (l x).map (b x))
    hΓ hflat (by simp only [List.map_append]; fun_prop)
  have h3 := Lists.L.bigAppend.gen_polyTime k hΓ hla hlb
  have hΓ' := polyTime_fst (β := ℕ) hΓ
  cases k <;> lcertL [Lists.L.bigOp.gen, Lists.L.bigOp.pack]

@[fun_prop, blueprint "uni:lists-bigcomm-gen-poly-time"
  (statement := /-- The generator of the interchange is polynomial-time in the two index lists
    and the first-order images of the entries, as a function of the datum and the two
    indices. -/)]
theorem Lists.L.bigComm.gen_polyTime (k : Lists.Kind) {Γ : α → List (Atom W)}
    {l₁ l₂ : α → List ℕ} {a : α → ℕ → ℕ → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hl₁ : PolyTime l₁) (hl₂ : PolyTime l₂)
    (ha : PolyTime fun p : α × ℕ × ℕ => ofExpr (a p.1 p.2.1 p.2.2)) :
    PolyTime fun x => Lists.L.bigComm.gen k (Γ x) (l₁ x) (l₂ x) (a x) := by
  have hl₁' := polyTime_fst (β := ℕ) hl₁
  have hl₂' := polyTime_fst (β := ℕ) hl₂
  have ha₁ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (a q.1.1 q.1.2 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) ha (by fun_prop)
  have ha₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (a q.1.1 q.2 q.1.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) ha (by fun_prop)
  have hr₁ : PolyTime fun x =>
      ((l₁ x).map fun i => (l₂ x).map fun j => a x i j).map (List.map ofExpr) := by
    simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => (l₁ x).map fun i => (l₂ x).map fun j => ofExpr (a x i j))
  have hr₂ : PolyTime fun x =>
      ((l₂ x).map fun j => (l₁ x).map fun i => a x i j).map (List.map ofExpr) := by
    simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => (l₂ x).map fun j => (l₁ x).map fun i => ofExpr (a x i j))
  have hf₁ : PolyTime fun x =>
      ((l₁ x).map fun i => (l₂ x).map fun j => a x i j).flatten.map ofExpr := by
    simpa [List.map_flatten] using (by fun_prop : PolyTime fun x =>
      (((l₁ x).map fun i => (l₂ x).map fun j => a x i j).map (List.map ofExpr)).flatten)
  have hf₂ : PolyTime fun x =>
      ((l₂ x).map fun j => (l₁ x).map fun i => a x i j).flatten.map ofExpr := by
    simpa [List.map_flatten] using (by fun_prop : PolyTime fun x =>
      (((l₂ x).map fun j => (l₁ x).map fun i => a x i j).map (List.map ofExpr)).flatten)
  have h1 := Lists.L.bigFlatten.gen_polyTime k hΓ hr₁
  have h2 := Lists.L.bigPerm.gen_polyTime k hΓ hf₁ hf₂
  have h3 := Lists.L.bigFlatten.gen_polyTime k hΓ hr₂
  cases k <;> lcertL [Lists.L.bigComm.gen, Lists.L.bigComm.pack]

end Certs2

end Cert

end TC0SubExp
