import TC0SubExp.Uniform.Arith.SumLawsCount

/-!
# Certificates of the generators of the twin `Arith/SumLawsCount.lean` (stage U3, part Ca)

Every generator of the twin of `ArithImpl/SumLawsCount.lean` with its certificate: a
polynomial-time function of its data, in the model classes of the pilot, in the compositional
form (one hypothesis per argument, no hypothesis about another
generator, `@[fun_prop]`).

* Compositions (`exactCover_cut`, `exactCoverLaw`, `wblockCount_cons_true` / `_false`,
  `wblockCountLaw`, `ofNatAddLaw`, `tallyAdd_case`): one call `bitseq_cert [X.gen, X.pack]`.
* Cases on a number (`thrConsLeft'`, `thrConsWeaken'`): `PolyTime.natCases`. Tests on a binary
  digit of the data (`count_of_iff_ofNat`, `count_iff_ofNat`): the new primitive `testBit`.
* Recursion on a list with values in pairs (`count_thr_append`): the first derivation by
  `PolyTime.listRecAppend`, the second by the new derived scheme `PolyTime.listRecWrapDirect`.
* Search by an equality test (`mapLookup`): `List.filter` and `headD`; equality of formulas
  from the equality test on sequents.
* Powers `2 ^ j`: the capped power `min N (2 ^ k)` is derived from `testBit`. Where the power
  is bounded by the data (`tallyBit`, `tallyValLaw`) the certificate needs nothing more; where
  it is not (`wblockCountPairs`, `wblock`, `count_thr_wblock`, `wblockCountLaw`,
  `tallyAdd_case`, `tallyAddLaw`) it is relative to `PolyTime fun x => 2 ^ b x` (the bound of
  the library statement is polynomial in `2 ^ b`, not in `b`).
* New primitive classes: `PolyTimeNatPrims` (`Nat.testBit` on unary numbers) and
  `PolyTimeEvalPrims U` (the flat evaluation generator `evalGenFlat` at the assignment `false`;
  part E). In a model for formulas both are instances (`Pilot/FormulaModel.lean`).
* Not certified here: `tallyAdd_cover.gen` (since part E the flat generator
  `tallyAddCoverFlat.gen` of `Pilot/FlatTools.lean`); `tallyAddLaw.gen` is certified relative
  to it.
-/

namespace TC0SubExp

open Formula PTK

/-! ### The primitive on numbers that the interface lacks -/

/-- The primitive on unary numbers that the interface classes lack and that the generators of
the counting layer use: the binary digit `Nat.testBit c i` of a number `c` at a position `i`,
both in unary (a test on the data: the generators branch on the digits of a constant). -/
@[blueprint "uni:poly-time-nat-prims"
  (statement := /-- The \emph{primitive on numbers} of a model of polynomial-time computation:
    the binary digit $(c,i)\mapsto\lfloor c/2^i\rfloor\bmod 2$ of a number $c$ at a position $i$,
    both in unary, is polynomial-time. -/)]
class PolyTimeNatPrims [PolyTimeModel] : Prop where
  /-- The binary digit of a number at a position (both in unary). -/
  testBit : PolyTime fun p : ℕ × ℕ => p.1.testBit p.2

/-- The primitive on formulas that the interface classes lack: the flat generator `evalGenFlat`
of the evaluation lemma (`Pilot/FlatTools.lean`) at the constant assignment `false` and the
empty list of variables, as a function of the formula. It is a `flatMap` over the subformula
occurrences, which the list classes do not provide; in a model for formulas it is an instance
(`Pilot/FormulaModel.lean`). -/
@[blueprint "uni:poly-time-eval-prims"
  (statement := /-- The \emph{evaluation primitive} of a model of polynomial-time computation
    over variables $U$ with decidable equality: the generator of the evaluation lemma for the
    constant assignment $\sigma\equiv0$ and the empty list of variables,
    $C\mapsto\mathrm{eval}_\sigma(();C)$, is a polynomial-time function of the formula
    $C$. -/)]
class PolyTimeEvalPrims [PolyTimeModel] (U : Type) [HasCode U] [DecidableEq U] : Prop where
  /-- The generator of the evaluation lemma at the assignment `false`. -/
  evalGen : PolyTime fun C : Formula U => PTK.evalGenFlat (fun _ => false) [] C

section

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

namespace PolyTime

/-- The binary digit of a number (a primitive). -/
@[fun_prop] theorem testBit [PolyTimeNatPrims] {c i : α → ℕ} (hc : PolyTime c)
    (hi : PolyTime i) : PolyTime fun x => (c x).testBit (i x) :=
  PolyTime.comp₂ (f := fun c i : ℕ => c.testBit i) PolyTimeNatPrims.testBit hc hi

end PolyTime

namespace PTK

/-- The flat generator of the evaluation lemma at the assignment `false` (a primitive). -/
@[fun_prop] theorem evalGen_false_polyTime [DecidableEq U] [PolyTimeEvalPrims U]
    {C : α → Formula U} (hC : PolyTime C) :
    PolyTime fun x => evalGenFlat (fun _ => false) [] (C x) :=
  PolyTime.comp PolyTimeEvalPrims.evalGen hC

namespace SumLawsCountCert

/-- A Boolean as a decided proposition. -/
theorem decide_eq_true_polyTime {b : α → Bool} (hb : PolyTime b) :
    PolyTime fun x => decide (b x = true) :=
  hb.congr fun x => by simp

/-- `≤` on unary numbers, from `<`. -/
@[fun_prop] theorem decide_le_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => decide (m x ≤ n x) :=
  (PolyTime.decide_lt (m := m) (n := fun x => n x + 1) hm (by fun_prop)).congr fun x => by
    simp

/-- A conjunction of two decided propositions. -/
@[fun_prop] theorem decide_and_polyTime {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyTime fun x => decide (p x)) (hq : PolyTime fun x => decide (q x)) :
    PolyTime fun x => decide (p x ∧ q x) := by
  have h : PolyTime fun x => bif decide (p x) then decide (q x) else false :=
    PolyTime.cond hp hq (PolyTime.const false)
  exact h.congr fun x => by by_cases h : p x <;> simp [h]

/-- Equality of Booleans. -/
@[fun_prop] theorem decide_boolEq_polyTime {b c : α → Bool} (hb : PolyTime b)
    (hc : PolyTime c) : PolyTime fun x => decide (b x = c x) := by
  have h : PolyTime fun x => bif b x then c x else (bif c x then false else true) := by
    fun_prop
  exact h.congr fun x => by cases b x <;> cases c x <;> rfl

/-- Equality of formulas, from the equality test on sequents. -/
@[fun_prop] theorem decide_formulaEq_polyTime [DecidableEq U] {A B : α → Formula U}
    (hA : PolyTime A) (hB : PolyTime B) : PolyTime fun x => decide (A x = B x) :=
  (SeqCert.decide_eq_polyTime (T := fun x => [A x] ⟹ []) (D := fun x => [B x] ⟹ [])
    (by fun_prop) (by fun_prop)).congr fun x => by simp

/-- Equality of pairs of a formula and a Boolean. -/
@[fun_prop] theorem decide_pairEq_polyTime [DecidableEq U] {P Q : α → Formula U × Bool}
    (hP : PolyTime P) (hQ : PolyTime Q) : PolyTime fun x => decide (P x = Q x) :=
  (decide_and_polyTime (p := fun x => (P x).1 = (Q x).1) (q := fun x => (P x).2 = (Q x).2)
    (by fun_prop) (by fun_prop)).congr fun x => by simp [Prod.ext_iff]

/-- The conjunction "exactly `v`" of a list. -/
@[fun_prop] theorem exact_polyTime {v : α → ℕ} {As : α → List (Formula U)} (hv : PolyTime v)
    (hAs : PolyTime As) : PolyTime fun x => Formula.exact (v x) (As x) := by
  bitseq_cert [Formula.exact]

/-- `List.countP` with a test that may depend on the input. -/
@[fun_prop] theorem countP_polyTime {β : Type} [HasCode β] {p : α → β → Bool}
    {l : α → List β} (hp : PolyTime fun q : α × β => p q.1 q.2) (hl : PolyTime l) :
    PolyTime fun x => (l x).countP (p x) :=
  (PolyTime.length (PolyTime.filter hp hl)).congr fun _ => (List.countP_eq_length_filter).symm

/-- The bit of a constant (`BitSeq.ofNat`): `⊤` or `⊥` by the binary digit. -/
@[fun_prop] theorem ofNat_polyTime [PolyTimeNatPrims] {c i : α → ℕ} (hc : PolyTime c)
    (hi : PolyTime i) :
    PolyTime fun x => (ArithImpl.BitSeq.ofNat (c x) : ArithImpl.BitSeq U) (i x) := by
  bitseq_cert [ArithImpl.BitSeq.ofNat]

/-- A hypothesis `PolyTime fun x => 2 ^ b x` reindexed by a projection (so that `fun_prop`
uses the hypothesis on a power of a datum under a binder). -/
@[fun_prop] theorem pow2_comp_fst {β γ : Type} [HasCode β] [HasCode γ] {b : α → ℕ}
    {g : β → α × γ} (hB : PolyTime fun x => 2 ^ b x) (hg : PolyTime g) :
    PolyTime fun y => 2 ^ b (g y).1 :=
  PolyTime.comp (f := fun x => 2 ^ b x) hB (PolyTime.fst hg)

/-- The chunk of a recursion on a list at a suffix (nothing at the empty suffix). -/
def listChunk {β γ : Type} (F : β → List β → List γ) : List β → List γ
  | [] => []
  | e :: r => F e r

omit [PolyTimeLawModel] in
/-- A recursion on a list that wraps the value on the rest, in closed form. -/
theorem listRecWrap_eq {β γ : Type} {f : List β → List γ} {b : List γ}
    {pre post : β → List β → List γ} (h0 : f [] = b)
    (hs : ∀ e r, f (e :: r) = pre e r ++ f r ++ post e r) (l : List β) :
    f l = l.tails.flatMap (listChunk pre) ++ b ++ l.tails.reverse.flatMap (listChunk post) := by
  induction l with
  | nil => simp [h0, listChunk]
  | cons e r ih => simp [hs, ih, listChunk, List.append_assoc]

omit [PolyTimeLawModel] in
/-- A number below `N` is below `2 ^ k` iff it has no binary digit `1` at a position in
`[k, N)`. -/
theorem lt_two_pow_iff_countP {q k N : ℕ} (hq : q < N) :
    q < 2 ^ k ↔ (List.range N).countP (fun i => decide (k ≤ i) && q.testBit i) < 1 := by
  rw [Nat.lt_one_iff, List.countP_eq_zero]
  constructor
  · intro h i _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Bool.not_eq_true]
    intro hki
    exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos hki))
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hiN : i < N
    · simpa [hi] using h i (List.mem_range.2 hiN)
    · exact Nat.testBit_lt_two_pow ((hq.trans Nat.lt_two_pow_self).trans_le
        (Nat.pow_le_pow_right two_pos (not_lt.1 hiN)))

omit [PolyTimeLawModel] in
theorem countP_range_lt (N m : ℕ) :
    (List.range N).countP (fun q => decide (q < m)) = min N m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : N < m
    · simp [h]
      omega
    · simp [h]
      omega

omit [PolyTimeLawModel] in
/-- The power `2 ^ k` capped at `N`, from the binary digits of the numbers below `N`. -/
theorem pow2Min_eq (N k : ℕ) : min N (2 ^ k) = (List.range N).countP fun q =>
    decide ((List.range N).countP (fun i => decide (k ≤ i) && q.testBit i) < 1) := by
  rw [← countP_range_lt]
  refine List.countP_congr fun q hq => ?_
  simp only [decide_eq_true_eq]
  exact lt_two_pow_iff_countP (List.mem_range.1 hq)

/-- The power `2 ^ k` capped at `N` (both in unary): derived from the binary digit. -/
@[fun_prop] theorem pow2Min_polyTime [PolyTimeNatPrims] {N k : α → ℕ} (hN : PolyTime N)
    (hk : PolyTime k) : PolyTime fun x => min (N x) (2 ^ k x) := by
  have h : PolyTime fun x => (List.range (N x)).countP fun q =>
      decide ((List.range (N x)).countP (fun i => decide (k x ≤ i) && q.testBit i) < 1) := by
    fun_prop
  exact h.congr fun x => (pow2Min_eq _ _).symm

end SumLawsCountCert

open SumLawsCountCert

/-- Recursion on a list, for a list-valued function that wraps the value on the rest:
`f x (e :: r) = pre x e r ++ f x r ++ post x e r`. No size hypothesis is needed. -/
@[blueprint "uni:poly-time-list-rec-wrap-direct"
  (statement := /-- Let $f(x,l)$ be list-valued with $f(x,())=b(x)$ and
    $f(x,(e,r))=\mathrm{pre}(x,e,r)\,f(x,r)\,\mathrm{post}(x,e,r)$ (concatenation), where
    $b$, $\mathrm{pre}$, $\mathrm{post}$ and $l$ are polynomial-time. Then
    $x\mapsto f(x,l(x))$ is polynomial-time: it is the chunks $\mathrm{pre}$ over the
    nonempty suffixes of $l(x)$, the longest first, then $b(x)$, then the chunks
    $\mathrm{post}$, the shortest first. -/)]
theorem _root_.TC0SubExp.PolyTime.listRecWrapDirect {β γ : Type} [HasCode β] [HasCode γ]
    {f : α → List β → List γ} {b : α → List γ} {pre post : α → β → List β → List γ}
    {l : α → List β} (h0 : ∀ x, f x [] = b x)
    (hs : ∀ x e r, f x (e :: r) = pre x e r ++ f x r ++ post x e r) (hb : PolyTime b)
    (hpre : PolyTime fun p : α × β × List β => pre p.1 p.2.1 p.2.2)
    (hpost : PolyTime fun p : α × β × List β => post p.1 p.2.1 p.2.2) (hl : PolyTime l) :
    PolyTime fun x => f x (l x) := by
  have hc : ∀ {F : α → β → List β → List γ},
      (PolyTime fun p : α × β × List β => F p.1 p.2.1 p.2.2) →
      PolyTime fun p : α × List β => listChunk (F p.1) p.2 := fun {F} hF =>
    PolyTime.listCases (F := fun p : α × List β => listChunk (F p.1)) (d := fun _ => [])
      (f := fun p e r => F p.1 e r) (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop)
      (by fun_prop) (PolyTime.comp (g := fun q : (α × List β) × β × List β =>
        (q.1.1, q.2.1, q.2.2)) hF (by fun_prop))
  have h1 := hc hpre
  have h2 := hc hpost
  have h : PolyTime fun x => (l x).tails.flatMap (listChunk (pre x)) ++ b x ++
      (l x).tails.reverse.flatMap (listChunk (post x)) := by fun_prop
  exact h.congr fun x => (listRecWrap_eq (h0 x) (hs x) (l x)).symm

variable {A : α → Formula U} {As : α → List (Formula U)} {j : α → ℕ}

/-- Certificate of `thrConsLeft'.gen` (cases on the index). -/
@[fun_prop] theorem thrConsLeft'.gen_polyTime (hA : PolyTime A) (hAs : PolyTime As)
    (hj : PolyTime j) : PolyTime fun x => thrConsLeft'.gen (A x) (As x) (j x) := by
  refine PolyTime.natCases (F := fun x k => thrConsLeft'.gen (A x) (As x) k) (fun _ => rfl)
    (fun _ _ => rfl) ?_ ?_ hj
  · bitseq_cert [thrConsLeft'.gen]
  · bitseq_cert [thrConsLeft'.gen]

/-- Certificate of `thrConsWeaken'.gen` (cases on the index). -/
@[fun_prop] theorem thrConsWeaken'.gen_polyTime [DecidableEq U] (hA : PolyTime A)
    (hAs : PolyTime As) (hj : PolyTime j) :
    PolyTime fun x => thrConsWeaken'.gen (A x) (As x) (j x) := by
  refine PolyTime.natCases (F := fun x k => thrConsWeaken'.gen (A x) (As x) k) (fun _ => rfl)
    (fun _ _ => rfl) ?_ ?_ hj
  · bitseq_cert [thrConsWeaken'.gen]
  · bitseq_cert [thrConsWeaken'.gen]

end PTK

namespace ArithImpl

variable {As L : α → List (Formula U)} {D : α → Formula U} {v j : α → ℕ}
  {π₁ π₂ πD : α → Derivation U}

/-- Certificate of `exactCover_cut.gen`. -/
@[fun_prop] theorem exactCover_cut.gen_polyTime (hAs : PolyTime As) (hv : PolyTime v)
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => exactCover_cut.gen (As x) (v x) (π₁ x) (π₂ x) := by
  bitseq_cert [exactCover_cut.gen, Formula.exact]

/-- Certificate of `exactCoverLaw.gen`: no hypothesis about the generator `τ` of the
small-tautology lemma (it enters through steps from constant abstract laws). -/
@[fun_prop] theorem exactCoverLaw.gen_polyTime [DecidableEq U] (τ : TautFam)
    (hAs : PolyTime As) : PolyTime fun x => exactCoverLaw.gen τ U (As x) := by
  bitseq_cert [exactCoverLaw.gen, exactCoverLaw.pack, Formula.exact]

/-- Certificate of `wblockCount_cons_true.gen`. -/
@[fun_prop] theorem wblockCount_cons_true.gen_polyTime [DecidableEq U] (hD : PolyTime D)
    (hL : PolyTime L) (hj : PolyTime j) (hπD : PolyTime πD) (h₁ : PolyTime π₁)
    (h₂ : PolyTime π₂) :
    PolyTime fun x => wblockCount_cons_true.gen (D x) (L x) (j x) (πD x) (π₁ x) (π₂ x) := by
  bitseq_cert [wblockCount_cons_true.gen]

/-- Certificate of `wblockCount_cons_false.gen`. -/
@[fun_prop] theorem wblockCount_cons_false.gen_polyTime [DecidableEq U] (hD : PolyTime D)
    (hL : PolyTime L) (hj : PolyTime j) (hπD : PolyTime πD) (h₁ : PolyTime π₁)
    (h₂ : PolyTime π₂) :
    PolyTime fun x => wblockCount_cons_false.gen (D x) (L x) (j x) (πD x) (π₁ x) (π₂ x) := by
  bitseq_cert [wblockCount_cons_false.gen]

end ArithImpl

namespace PTK

variable {F : α → Formula U} {c i : α → ℕ} {πs : α → List (Derivation U)} {π : α → Derivation U}

/-- Certificate of `count_of_iff_ofNat.gen` (a case distinction on a binary digit of the
data). -/
@[fun_prop] theorem count_of_iff_ofNat.gen_polyTime [PolyTimeNatPrims] (hF : PolyTime F)
    (hc : PolyTime c) (hi : PolyTime i) (hπs : PolyTime πs) :
    PolyTime fun x => count_of_iff_ofNat.gen (F x) (c x) (i x) (πs x) := by
  bitseq_cert [count_of_iff_ofNat.gen, ArithImpl.tallyVal_ofNat_true.gen,
    ArithImpl.tallyVal_ofNat_false.gen]

/-- Certificate of `count_iff_ofNat.gen` (a case distinction on a binary digit of the data). -/
@[fun_prop] theorem count_iff_ofNat.gen_polyTime [PolyTimeNatPrims] (hF : PolyTime F)
    (hc : PolyTime c) (hi : PolyTime i) (hπ : PolyTime π) :
    PolyTime fun x => count_iff_ofNat.gen (F x) (c x) (i x) (π x) := by
  bitseq_cert [count_iff_ofNat.gen, ArithImpl.tallyVal_ofNat_true.gen,
    ArithImpl.tallyVal_ofNat_false.gen]

namespace SumLawsCountCert

variable {V : Type}

/-- One step of `count_thr_append.gen` on a list `e :: r`, from the pair `(R₁, R₂)` on `r`. -/
def ctaStep [DecidableEq V] (σ : Formula V × Bool → Derivation V) (As : List (Formula V))
    (v : ℕ) (e : Formula V × Bool) (r : List (Formula V × Bool)) (R₁ R₂ : Derivation V) :
    Derivation V × Derivation V :=
  if e.2 then
    ArithImpl.wblockCount_cons_true.gen e.1 (r.map Prod.fst ++ As) (v + r.countP (·.2)) (σ e)
      R₁ R₂
  else
    ArithImpl.wblockCount_cons_false.gen e.1 (r.map Prod.fst ++ As) (v + r.countP (·.2)) (σ e)
      R₁ R₂

/-- The lines that one step writes in front of the second derivation of the rest. -/
def ctaPre [DecidableEq V] (As : List (Formula V)) (v : ℕ) (e : Formula V × Bool)
    (r : List (Formula V × Bool)) : Derivation V :=
  if e.2 then
    thrConsPred.gen e.1 (r.map Prod.fst ++ As) (v + r.countP (·.2) + 1) ++
      [[thr (v + r.countP (·.2) + 1 + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹
        [thr (v + r.countP (·.2) + 1) (r.map Prod.fst ++ As)]]
  else
    thrConsLeft'.gen e.1 (r.map Prod.fst ++ As) (v + r.countP (·.2) + 1) ++
      [[thr (v + r.countP (·.2) + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹
        [thr (v + r.countP (·.2) + 1) (r.map Prod.fst ++ As), e.1]]

/-- The lines that one step writes after the second derivation of the rest. -/
def ctaPost (σ : Formula V × Bool → Derivation V) (As : List (Formula V)) (v : ℕ)
    (e : Formula V × Bool) (r : List (Formula V × Bool)) : Derivation V :=
  if e.2 then
    [[thr (v + r.countP (·.2) + 1) (r.map Prod.fst ++ As),
        thr (v + r.countP (·.2) + 1 + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹ [],
      [thr (v + r.countP (·.2) + 1 + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹ []]
  else
    [[thr (v + r.countP (·.2) + 1) (r.map Prod.fst ++ As),
        thr (v + r.countP (·.2) + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹ [e.1],
      [thr (v + r.countP (·.2) + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹ [e.1],
      [thr (v + r.countP (·.2) + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹ [e.1]] ++ σ e ++
    [[e.1, thr (v + r.countP (·.2) + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹ [],
      [thr (v + r.countP (·.2) + 1) (e.1 :: (r.map Prod.fst ++ As))] ⟹ []]

omit [PolyTimeLawModel] in
theorem cta_cons [DecidableEq V] (σ : Formula V × Bool → Derivation V) (As : List (Formula V))
    (v : ℕ) (π₁ π₂ : Derivation V) (e : Formula V × Bool) (r : List (Formula V × Bool)) :
    count_thr_append.gen σ As v π₁ π₂ (e :: r) =
      ctaStep σ As v e r (count_thr_append.gen σ As v π₁ π₂ r).1
        (count_thr_append.gen σ As v π₁ π₂ r).2 := by
  obtain ⟨D, τ⟩ := e
  rfl

omit [PolyTimeLawModel] in
theorem ctaStep_fst [DecidableEq V] (σ : Formula V × Bool → Derivation V)
    (As : List (Formula V)) (v : ℕ) (e : Formula V × Bool) (r : List (Formula V × Bool))
    (R₁ R₂ : Derivation V) :
    (ctaStep σ As v e r R₁ R₂).1 = R₁ ++ (ctaStep σ As v e r [] []).1 := by
  unfold ctaStep
  split <;> simp [ArithImpl.wblockCount_cons_true.gen, ArithImpl.wblockCount_cons_false.gen,
    cutLe.gen_eq]

omit [PolyTimeLawModel] in
theorem ctaStep_snd [DecidableEq V] (σ : Formula V × Bool → Derivation V)
    (As : List (Formula V)) (v : ℕ) (e : Formula V × Bool) (r : List (Formula V × Bool))
    (R₁ R₂ : Derivation V) :
    (ctaStep σ As v e r R₁ R₂).2 = ctaPre As v e r ++ R₂ ++ ctaPost σ As v e r := by
  unfold ctaStep ctaPre ctaPost
  split <;> simp [ArithImpl.wblockCount_cons_true.gen, ArithImpl.wblockCount_cons_false.gen,
    cutLe.gen_eq]

end SumLawsCountCert

open SumLawsCountCert

/-- Certificate of `count_thr_append.gen` (a recursion on the list of the formulas with known
truth values: the first derivation is extended at the end, the second is wrapped). -/
@[fun_prop, blueprint "uni:count-thr-append-gen-poly-time"
  (statement := /-- The generator of the count of a list of formulas with known truth values
    (a recursion on the list, with values in pairs of derivations) is polynomial-time in the
    family of the derivations of the literals, the list $\mathbf A$, the index $v$, the two
    derivations of the count of $\mathbf A$ and the list of pairs. -/)]
theorem count_thr_append.gen_polyTime [DecidableEq U] {σ : α → Formula U × Bool → Derivation U}
    {As : α → List (Formula U)} {v : α → ℕ} {π₁ π₂ : α → Derivation U}
    {Ps : α → List (Formula U × Bool)} (hσ : PolyTime fun p : α × (Formula U × Bool) => σ p.1 p.2)
    (hAs : PolyTime As) (hv : PolyTime v) (h₁ : PolyTime π₁) (h₂ : PolyTime π₂)
    (hPs : PolyTime Ps) :
    PolyTime fun x => count_thr_append.gen (σ x) (As x) (v x) (π₁ x) (π₂ x) (Ps x) := by
  have hfst : PolyTime fun x => (count_thr_append.gen (σ x) (As x) (v x) (π₁ x) (π₂ x)
      (Ps x)).1 :=
    PolyTime.listRecAppend
      (f := fun x l => (count_thr_append.gen (σ x) (As x) (v x) (π₁ x) (π₂ x) l).1)
      (b := π₁) (F := fun x e r => (ctaStep (σ x) (As x) (v x) e r [] []).1) (fun _ => rfl)
      (fun x e r => by rw [cta_cons, ctaStep_fst]) h₁ (by bitseq_cert [ctaStep]) hPs
  have hsnd : PolyTime fun x => (count_thr_append.gen (σ x) (As x) (v x) (π₁ x) (π₂ x)
      (Ps x)).2 :=
    PolyTime.listRecWrapDirect
      (f := fun x l => (count_thr_append.gen (σ x) (As x) (v x) (π₁ x) (π₂ x) l).2)
      (b := π₂) (pre := fun x e r => ctaPre (As x) (v x) e r)
      (post := fun x e r => ctaPost (σ x) (As x) (v x) e r) (fun _ => rfl)
      (fun x e r => by rw [cta_cons, ctaStep_snd]) h₂ (by bitseq_cert [ctaPre])
      (by bitseq_cert [ctaPost]) hPs
  exact (PolyTime.prodMk hfst hsnd).congr fun _ => rfl

omit [PolyTimeLawModel] in
/-- `mapLookup.gen` as the first realizer of a filtered list. -/
theorem mapLookup.gen_eq {ι β V : Type} [DecidableEq β] (l : List ι) (f : ι → β)
    (σ : ι → Derivation V) (y : β) :
    mapLookup.gen l f σ y = ((l.filter fun i => decide (f i = y)).map σ).headD [] := by
  rw [mapLookup.gen, ← List.head?_filter, List.headD_eq_head?_getD, List.head?_map]

/-- Certificate of `mapLookup.gen` (a search in a list by an equality test, which `fun_prop`
derives for formulas, Booleans and pairs). -/
@[fun_prop] theorem mapLookup.gen_polyTime {ι β : Type} [HasCode ι] [HasCode β] [DecidableEq β]
    {l : α → List ι} {f : α → ι → β} {σ : α → ι → Derivation U} {y : α → β}
    (hl : PolyTime l) (hf : PolyTime fun p : α × ι => f p.1 p.2)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hy : PolyTime y)
    (heq : PolyTime fun p : β × β => decide (p.1 = p.2)) :
    PolyTime fun x => mapLookup.gen (l x) (f x) (σ x) (y x) := by
  have hp : PolyTime fun q : α × ι => decide (f q.1 q.2 = y q.1) :=
    PolyTime.comp (g := fun q : α × ι => (f q.1 q.2, y q.1)) heq (by fun_prop)
  have h : PolyTime fun x => (((l x).filter fun i => decide (f x i = y x)).map (σ x)).headD [] :=
    PolyTime.headD (PolyTime.map hσ (PolyTime.filter hp hl)) (PolyTime.const _)
  exact h.congr fun x => (mapLookup.gen_eq _ _ _ _).symm

end PTK

namespace ArithImpl

namespace SumLawsCountCert

omit [PolyTimeLawModel] in
/-- A product of unary numbers, as the length of a list. -/
theorem mul_eq_length (m n : ℕ) :
    m * n = ((List.range m).flatMap fun _ => List.range n).length := by
  simp [List.length_flatMap, List.sum_replicate]

omit [PolyTimeLawModel] in
/-- A quotient of unary numbers, as a count. -/
theorem div_eq_countP (m n : ℕ) :
    m / n = (List.range m).countP fun q => decide (0 < n) && decide ((q + 1) * n ≤ m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have e := PTK.SumLawsCountCert.countP_range_lt m (m / n)
    rw [min_eq_right (Nat.div_le_self m n)] at e
    rw [← e]
    refine List.countP_congr fun q _ => ?_
    simp only [hn, decide_true, Bool.true_and, decide_eq_true_eq]
    rw [← Nat.le_div_iff_mul_le hn]
    omega

/-- A product of unary numbers (derived). -/
@[fun_prop] theorem mul_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => m x * n x := by
  have h : PolyTime fun x => ((List.range (m x)).flatMap fun _ => List.range (n x)).length := by
    fun_prop
  exact h.congr fun x => (mul_eq_length _ _).symm

/-- A quotient of unary numbers (derived). -/
@[fun_prop] theorem div_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => m x / n x := by
  have h : PolyTime fun x => (List.range (m x)).countP fun q =>
      decide (0 < n x) && decide ((q + 1) * n x ≤ m x) := by
    fun_prop
  exact h.congr fun x => (div_eq_countP _ _).symm

omit [PolyTimeLawModel] in
/-- The bit `k` of the tally with the power `2 ^ k` capped at the length plus one. -/
theorem tallyBit_eq_cap {V : Type} (As : List (Formula V)) (k : ℕ) :
    tallyBit As k = Formula.or ((List.range ((As.length / min (As.length + 1) (2 ^ k) + 1) / 2)).map
      fun j => Formula.and [thr ((2 * j + 1) * min (As.length + 1) (2 ^ k)) As,
        neg (thr ((2 * j + 2) * min (As.length + 1) (2 ^ k)) As)]) := by
  unfold tallyBit
  by_cases h : 2 ^ k ≤ As.length + 1
  · rw [min_eq_right h]
  · have h0 : As.length / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : As.length / (As.length + 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [min_eq_left (by omega), h0, h1]
    simp

end SumLawsCountCert

open SumLawsCountCert

/-- Certificate of the bits of the tally (the power `2 ^ k` occurs only below the length). -/
@[fun_prop] theorem tallyBit_polyTime [PolyTimeNatPrims] {As : α → List (Formula U)}
    {k : α → ℕ} (hAs : PolyTime As) (hk : PolyTime k) :
    PolyTime fun x => tallyBit (As x) (k x) := by
  have h : PolyTime fun x => Formula.or ((List.range (((As x).length /
      min ((As x).length + 1) (2 ^ k x) + 1) / 2)).map fun j =>
        Formula.and [thr ((2 * j + 1) * min ((As x).length + 1) (2 ^ k x)) (As x),
          neg (thr ((2 * j + 2) * min ((As x).length + 1) (2 ^ k x)) (As x))]) := by
    fun_prop
  exact h.congr fun x => (tallyBit_eq_cap _ _).symm

/-- Certificate of the tally at a position. -/
@[fun_prop] theorem tally_polyTime [PolyTimeNatPrims] {As : α → List (Formula U)}
    {k : α → ℕ} (hAs : PolyTime As) (hk : PolyTime k) :
    PolyTime fun x => tally (As x) (k x) := by
  simp only [tally]
  fun_prop

namespace SumLawsCountCert

/-- The chunk of `tallyValLaw.gen` at the bit `i`, with the power `2 ^ i` replaced by a
parameter `P` (the generator is the `flatMap` of this chunk over `range n` at `P = 2 ^ i`). -/
def tallyValChunk {V : Type} [DecidableEq V] (τ : TautFam) (As : List (Formula V)) (v i P : ℕ) :
    List (Derivation V) :=
  if As.length < v then
    [weakenLe.gen [] [] [tally As i] [(BitSeq.ofNat v : BitSeq V) i]
        (cutAppendLe.gen (thr v As) [] [] [] [] (hypLe.gen ([] ⟹ [thr v As]))
          (thrOfLengthLt.gen As v)),
      weakenLe.gen [] [] [(BitSeq.ofNat v : BitSeq V) i] [tally As i]
        (cutAppendLe.gen (thr v As) [] [] [] [] (hypLe.gen ([] ⟹ [thr v As]))
          (thrOfLengthLt.gen As v))]
  else if v.testBit i = true then
    [weakenLe.gen [] [(BitSeq.ofNat v : BitSeq V) i] [tally As i]
        [(BitSeq.ofNat v : BitSeq V) i]
        (tallyVal_ofNat_true.gen V v i),
      weakenLe.gen [] [tally As i] [(BitSeq.ofNat v : BitSeq V) i] [tally As i]
        (cutAppendLe.gen
          (Formula.and [thr ((2 * (v / P / 2) + 1) * P) As,
            (thr ((2 * (v / P / 2) + 2) * P) As).neg])
          [] [] [] [tallyBit As i]
          ((stepOfAbstract.gen τ (tallyValTrueLaw (var 0) (var 1))
                ![thr ((2 * (v / P / 2) + 1) * P) As, thr ((2 * (v / P / 2) + 2) * P) As]
                [cutAppendLe.gen (thr v As) [] [] [] [thr ((2 * (v / P / 2) + 1) * P) As]
                    (hypLe.gen ([] ⟹ [thr v As]))
                    (thrMono.gen As ((2 * (v / P / 2) + 1) * P) v),
                  cutAppendLe.gen (thr (v + 1) As) [thr ((2 * (v / P / 2) + 2) * P) As] [] []
                    [] (thrMono.gen As (v + 1) ((2 * (v / P / 2) + 2) * P))
                    (hypLe.gen ([thr (v + 1) As] ⟹ []))]).headD [])
          (orIntroLe.gen
            (Formula.and [thr ((2 * (v / P / 2) + 1) * P) As,
            (thr ((2 * (v / P / 2) + 2) * P) As).neg])
            (List.map (fun j => Formula.and [thr ((2 * j + 1) * P) As,
                (thr ((2 * j + 2) * P) As).neg])
              (List.range ((As.length / P + 1) / 2)))))]
  else
    [weakenLe.gen [tally As i] [] [tally As i] [(BitSeq.ofNat v : BitSeq V) i]
        (List.flatMap
            (fun j =>
              if v < (2 * j + 1) * P then
                (stepOfAbstract.gen τ (tallyValFalseLaw (var 0) (var 1))
                      ![thr ((2 * j + 1) * P) As, thr ((2 * j + 2) * P) As]
                      [cutAppendLe.gen (thr (v + 1) As) [thr ((2 * j + 1) * P) As] [] [] []
                          (thrMono.gen As (v + 1) ((2 * j + 1) * P))
                          (hypLe.gen ([thr (v + 1) As] ⟹ []))]).headD []
              else
                (stepOfAbstract.gen τ (tallyValFalseLaw' (var 0) (var 1))
                      ![thr ((2 * j + 1) * P) As, thr ((2 * j + 2) * P) As]
                      [cutAppendLe.gen (thr v As) [] [] [] [thr ((2 * j + 2) * P) As]
                          (hypLe.gen ([] ⟹ [thr v As]))
                          (thrMono.gen As ((2 * j + 2) * P) v)]).headD [])
            (List.range ((As.length / P + 1) / 2)) ++
          [[Formula.or
                  (List.map
                    (fun j => Formula.and [thr ((2 * j + 1) * P) As,
                      (thr ((2 * j + 2) * P) As).neg])
                    (List.range ((As.length / P + 1) / 2)))] ⟹ []]),
      weakenLe.gen [(BitSeq.ofNat v : BitSeq V) i] [] [(BitSeq.ofNat v : BitSeq V) i] [tally As i]
        (tallyVal_ofNat_false.gen V v i)]

omit [PolyTimeLawModel] in
theorem tallyValLaw.gen_eq {V : Type} [DecidableEq V] (τ : TautFam) (As : List (Formula V))
    (v n : ℕ) :
    tallyValLaw.gen τ V As v n = (List.range n).flatMap fun i =>
      tallyValChunk τ As v i (min (As.length + v + 1) (2 ^ i)) := by
  have e : tallyValLaw.gen τ V As v n = (List.range n).flatMap fun i =>
      tallyValChunk τ As v i (2 ^ i) := by
    simp only [tallyValLaw.gen, tallyValLaw.pack, tallyValChunk]
  rw [e]
  refine List.flatMap_congr fun i _ => ?_
  by_cases h : 2 ^ i ≤ As.length + v + 1
  · rw [min_eq_right h]
  · have hv : v.testBit i = false := Nat.testBit_lt_two_pow (by omega)
    have h0 : As.length / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : As.length / min (As.length + v + 1) (2 ^ i) = 0 := by
      rw [min_eq_left (by omega)]
      exact Nat.div_eq_of_lt (by omega)
    simp [tallyValChunk, hv, h0, h1]

end SumLawsCountCert

/-- Certificate of `tallyValLaw.gen` (the power `2 ^ i` of a bit position occurs only where it
is at most the length of the list or the value; no hypothesis about `τ`). -/
@[fun_prop] theorem tallyValLaw.gen_polyTime [PolyTimeNatPrims] [DecidableEq U] (τ : TautFam)
    {As : α → List (Formula U)} {v n : α → ℕ} (hAs : PolyTime As) (hv : PolyTime v)
    (hn : PolyTime n) : PolyTime fun x => tallyValLaw.gen τ U (As x) (v x) (n x) := by
  simp only [SumLawsCountCert.tallyValLaw.gen_eq]
  bitseq_cert [SumLawsCountCert.tallyValChunk, tallyVal_ofNat_true.gen,
    tallyVal_ofNat_false.gen]

/-- Certificate of `wblockCountPairs` (the entry `j` repeated `2 ^ j` times): relative to the
power `2 ^ b` of the block length, which bounds the length of the list. -/
@[fun_prop] theorem wblockCountPairs_polyTime [PolyTimeNatPrims] {X : α → BitSeq U}
    {a b ξ : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a)
    (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x) (hξ : PolyTime ξ) :
    PolyTime fun x => wblockCountPairs (X x) (a x) (b x) (ξ x) := by
  have he : PolyTime fun p : α × ℕ => (X p.1 (a p.1 + p.2), (p.1 |> ξ).testBit p.2) := by
    fun_prop
  have hn : PolyTime fun p : α × ℕ => min (2 ^ b p.1) (2 ^ p.2) :=
    PTK.SumLawsCountCert.pow2Min_polyTime (N := fun p : α × ℕ => 2 ^ b p.1)
      (PolyTime.comp (f := fun x => 2 ^ b x) (g := fun p : α × ℕ => p.1) hB
        (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
  have h : PolyTime fun x => (List.range (b x)).flatMap fun j =>
      (List.range (min (2 ^ b x) (2 ^ j))).map fun _ => (X x (a x + j), (ξ x).testBit j) :=
    PolyTime.flatMap (PolyTime.map (f := fun p _ => (X p.1 (a p.1 + p.2), (ξ p.1).testBit p.2))
      (by fun_prop) (PolyTime.range hn)) (by fun_prop)
  refine h.congr fun x => ?_
  refine List.flatMap_congr fun j hj => ?_
  rw [min_eq_right (Nat.pow_le_pow_right two_pos (List.mem_range.1 hj).le), List.map_const',
    List.length_range]

end ArithImpl

namespace PTK

/-- Certificate of `count_thr_wblock.gen`: relative to the power `2 ^ b` of the block length
(the paired weighted block has `2 ^ b - 1` entries). -/
@[fun_prop] theorem count_thr_wblock.gen_polyTime [PolyTimeNatPrims] [DecidableEq U]
    {X : α → ArithImpl.BitSeq U} {a b ξ v : α → ℕ} {As : α → List (Formula U)}
    {σ : α → ℕ → Derivation U} {π₁ π₂ : α → Derivation U}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a) (hb : PolyTime b)
    (hB : PolyTime fun x => 2 ^ b x) (hξ : PolyTime ξ) (hAs : PolyTime As) (hv : PolyTime v)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => count_thr_wblock.gen (X x) (a x) (b x) (ξ x) (As x) (v x) (σ x) (π₁ x)
      (π₂ x) := by
  bitseq_cert [count_thr_wblock.gen]

end PTK

namespace ArithImpl

/-- Certificate of `wblockCountLaw.gen`: relative to the power `2 ^ b` of the block length, as
for `count_thr_wblock.gen` (the bound of the library statement is polynomial in `2 ^ b`). -/
@[fun_prop] theorem wblockCountLaw.gen_polyTime [PolyTimeNatPrims] [DecidableEq U]
    {X : α → BitSeq U} {a b ξ v : α → ℕ} {As : α → List (Formula U)}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a) (hb : PolyTime b)
    (hB : PolyTime fun x => 2 ^ b x) (hξ : PolyTime ξ) (hAs : PolyTime As)
    (hv : PolyTime v) :
    PolyTime fun x => wblockCountLaw.gen U (X x) (a x) (b x) (ξ x) (As x) (v x) := by
  bitseq_cert [wblockCountLaw.gen, wblockCountLaw.pack]

/-- Certificate of `ofNatAddLaw.gen`, in a model with the evaluation primitive (the bits of
the sum and the carry of two constants are derived by `evalGenFlat`). -/
@[fun_prop] theorem ofNatAddLaw.gen_polyTime [PolyTimeNatPrims] [DecidableEq U]
    [PolyTimeEvalPrims U] {a c n : α → ℕ} (ha : PolyTime a) (hc : PolyTime c)
    (hn : PolyTime n) : PolyTime fun x => ofNatAddLaw.gen U (a x) (c x) (n x) := by
  bitseq_cert [ofNatAddLaw.gen, ofNatAddLaw.pack]

/-- The first `n` bits of a bit sequence, in compositional form. -/
@[fun_prop] theorem take_polyTime {X : α → BitSeq U} {n i : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hn : PolyTime n) (hi : PolyTime i) :
    PolyTime fun x => BitSeq.take (n x) (X x) (i x) := by
  bitseq_cert [BitSeq.take]

/-- Certificate of the weighted block (the bit `j` repeated `2 ^ j` times): relative to the
power `2 ^ b` of the block length. -/
@[fun_prop] theorem wblock_polyTime [PolyTimeNatPrims] {X : α → BitSeq U} {a b : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a) (hb : PolyTime b)
    (hB : PolyTime fun x => 2 ^ b x) : PolyTime fun x => wblock (X x) (a x) (b x) := by
  have hn : PolyTime fun p : α × ℕ => min (2 ^ b p.1) (2 ^ p.2) :=
    PTK.SumLawsCountCert.pow2Min_polyTime (N := fun p : α × ℕ => 2 ^ b p.1)
      (PolyTime.comp (f := fun x => 2 ^ b x) (g := fun p : α × ℕ => p.1) hB
        (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
  have h : PolyTime fun x => (List.range (b x)).flatMap fun j =>
      (List.range (min (2 ^ b x) (2 ^ j))).map fun _ => X x (a x + j) :=
    PolyTime.flatMap (PolyTime.map (f := fun p _ => X p.1 (a p.1 + p.2))
      (by fun_prop) (PolyTime.range hn)) (by fun_prop)
  refine h.congr fun x => ?_
  refine List.flatMap_congr fun j hj => ?_
  rw [min_eq_right (Nat.pow_le_pow_right two_pos (List.mem_range.1 hj).le), List.map_const',
    List.length_range]

omit [PolyTimeLawModel] in
/-- The literals of a minterm, indexed by `range b` instead of `Fin b` (whose type depends on
the data). -/
theorem tallyAddLits_eq {V : Type} (X : BitSeq V) (a b ξ : ℕ) :
    (List.finRange b).map (fun j : Fin b => if ξ.testBit j then X (a + j) else neg (X (a + j))) =
      (List.range b).map fun j => if ξ.testBit j then X (a + j) else neg (X (a + j)) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- Certificate of the minterm of a block value. -/
@[fun_prop] theorem tallyAddMinterm_polyTime [PolyTimeNatPrims] {X : α → BitSeq U}
    {a b ξ : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a)
    (hb : PolyTime b) (hξ : PolyTime ξ) :
    PolyTime fun x => tallyAddMinterm (X x) (a x) (b x) (ξ x) := by
  bitseq_cert [tallyAddMinterm, tallyAddLits_eq]

/-- `uaddCongrLaw.gen` at the carry generator `carryRecGen τ` (the certificate of part A with
its two hypotheses about the carry generator closed). -/
@[fun_prop] theorem uaddCongrLaw.gen_polyTime_rec (τ : TautFam) {X X' Y Y' : α → BitSeq U}
    {n : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2) (hn : PolyTime n) :
    PolyTime fun x => uaddCongrLaw.gen τ (carryRecGen.{0} τ) U (X x) (X' x) (Y x) (Y' x) (n x) :=
  uaddCongrLaw.gen_polyTime τ _ hX hX' hY hY' hn (by fun_prop) (by fun_prop)

/-- Certificate of `tallyAdd_case.gen` at the carry generator `carryRecGen τ`, in a model with
the two primitives: relative to the power `2 ^ b` of the block length (the weighted block has
`2 ^ b - 1` entries); no hypothesis about a generator. -/
@[fun_prop, blueprint "uni:tallyadd-case-gen-poly-time"
  (statement := /-- In every model of polynomial-time computation for the law tools with the
    bit test and the evaluation primitive: the generator of one case $(v,\xi)$ of the addition
    of a block to a tally, at the carry generator $\kappa_\tau$, is a polynomial-time function
    of $(\mathbf A,X,a,b,v,\xi)$, if the bits of $X$ and $2^b$ are polynomial-time in the
    input. -/)]
theorem tallyAdd_case.gen_polyTime [PolyTimeNatPrims] [DecidableEq U] [PolyTimeEvalPrims U]
    (τ : TautFam) {As : α → List (Formula U)} {X : α → BitSeq U} {a b v ξ : α → ℕ}
    (hAs : PolyTime As) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a)
    (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x) (hv : PolyTime v) (hξ : PolyTime ξ) :
    PolyTime fun x =>
      tallyAdd_case.gen τ (carryRecGen.{0} τ) U (As x) (X x) (a x) (b x) (v x) (ξ x) := by
  bitseq_cert [tallyAdd_case.gen, tallyAdd_case.pack, tallyAddLits_eq]

/-- Certificate of `tallyAddLaw.gen` at the carry generator `carryRecGen τ`, **relative to the
derivation of the cover** `tallyAdd_cover.gen X a b` (since part E the flat generator
`tallyAddCoverFlat.gen`, not certified here). The flat
case distinction `byCasesRange₂.gen` needs the primitives on sequents of `Pilot/ByCases.lean`. -/
theorem tallyAddLaw.gen_polyTime [PolyTimeNatPrims] [DecidableEq U] [PolyTimeEvalPrims U]
    [PolyTimeSeqPrims U] (τ : TautFam) {As : α → List (Formula U)} {X : α → BitSeq U} {a b : α → ℕ}
    (hAs : PolyTime As) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a)
    (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x)
    (hcov : PolyTime fun x => tallyAdd_cover.gen (X x) (a x) (b x)) :
    PolyTime fun x => tallyAddLaw.gen τ (carryRecGen.{0} τ) U (As x) (X x) (a x) (b x) := by
  bitseq_cert [tallyAddLaw.gen, tallyAddLaw.pack, tallyAddLits_eq]

end ArithImpl

end

end TC0SubExp
