import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Pilot.FlatTools

/-!
# One interface class for formulas (stage U3, part D)

The certificates of stage U3 assumed primitives that no model class provides, in five ad hoc
`Prop` classes (`PolyTimeSeqPrims`, `PolyTimeNatPrims`, `PolyTimeEvalPrims`,
`PolyTimeFormulaPrims`, `PolyTimeEvalGen`), and three generators are recursions on the tree of
a formula. This file replaces them by **one** class, `PolyTimeFormulaModel`, whose fields are
primitives on sums, formulas, sequents and numbers.

* `Formula.subformulas` (defined in `Pilot/FlatTools.lean`, below the twins): the subformula
  occurrences of a formula in **pre-order** (a node before its arguments). On the machine an
  occurrence starts at every token of the word that is not a closing bracket, so the list is a
  map over the suffixes of the token word. Reversed,
  it lists every occurrence after all occurrences below it: a generator that emits the lines
  of the children and then lines that depend on the node only is a `flatMap` over it.
* `Formula.dest`: the head of a formula as a sum (a variable; the argument of a negation; the
  index and the arguments of a threshold). With the case distinction on sums it gives the case
  distinction on formulas (`PolyTime.formulaCases`).
* The class `PolyTimeFormulaModel` extends `PolyTimeLawModel` and `PolyTimeSubstModel` (the two
  extensions of `PolyTimeListModel` that the certificates use together), and adds the codes of
  sums with their constructors and case distinction, `Formula.dest`, the two sides of a
  sequent, `Formula.subformulas`, the truth value `Formula.eval` under an assignment that may
  depend on the input, and `Nat.testBit` on unary numbers.
* Derived instances: `PolyTimeSeqPrims`, `PolyTimeNatPrims`, `PolyTimeFormulaPrims`, and
  (part E) `PolyTimeEvalGen`, `PolyTimeEvalPrims`. The pilot's evaluation generator
  `PTK.evalGen` is **not** node-local: it leaves out the derivations of the arguments that a
  step of the threshold does not use, and puts the arguments in reverse order. Its restatement
  `PTK.evalGenFlat` (`Pilot/FlatTools.lean`: every node after its arguments, the conclusion of
  each argument repeated in place of its derivation) is certified here
  (`PTK.evalGenFlat_polyTime`), for every assignment; since part E the twins use it, and the
  two classes are about it.
* The congruence generators `substCongr.gen`, `iffSeqsSubstCongr.gen` are restated as `flatMap`s
  over the subformulas (`substCongrFlat.gen`, `iffSeqsSubstCongrFlat.gen`, certified here);
  the definitions and their correctness (the size bound tripled) are in `Arith/LawCalcInd.lean`
  since part E.
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Subformula occurrences and the head of a formula -/

namespace Formula

variable {V : Type u}

/-- The head of a formula, as a sum: a variable, the argument of a negation, or the index and
the arguments of a threshold. -/
@[blueprint "uni:formula-dest"
  (statement := /-- The \emph{head} of a formula: $v$ for a variable $v$, $A$ for $\neg A$, and
    $(j,(A_1,\dots,A_m))$ for $T_j(A_1,\dots,A_m)$, as an element of the sum of the three
    types. -/)]
def dest : Formula V → V ⊕ (Formula V ⊕ (ℕ × List (Formula V)))
  | var v => .inl v
  | neg A => .inr (.inl A)
  | thr j As => .inr (.inr (j, As))

/-- The variable of a variable occurrence (the empty list for other formulas). -/
def varOf : Formula V → List V
  | var v => [v]
  | _ => []

/-- The variable occurrences of a formula are those of its subformula occurrences, in
order. -/
theorem vars_eq_flatMap (C : Formula V) : C.vars = C.subformulas.flatMap varOf := by
  induction C with
  | var v => simp [varOf]
  | neg A ih => simp [varOf, ih]
  | thr j As ih =>
    have h0 : varOf (thr j As) = [] := rfl
    rw [vars_thr, subformulas_thr, List.flatMap_cons, h0, List.nil_append,
      List.flatMap_assoc]
    clear h0 j
    induction As with
    | nil => rfl
    | cons A As ihAs =>
      rw [varsList_cons, List.flatMap_cons, ih A List.mem_cons_self,
        ihAs fun B hB => ih B (List.mem_cons_of_mem _ hB)]

end Formula

/-! ### The class -/

/-- **The interface for formulas.** A model of polynomial-time computation for the law tools
and with substitution, with codes of sums and the primitives on formulas, sequents and numbers
that the generators of the arithmetic package use. Every field is one closure property of the
machine model of `Pilot/BridgeInstance.lean`. -/
@[blueprint "uni:poly-time-formula-model"
  (statement := /-- A \emph{model of polynomial-time computation for formulas} is a model for
    the law tools (taking and dropping the first $n$ elements of a list) and with substitution
    into sequents, which in addition has encodings of sums $\alpha\oplus\beta$ and whose
    predicate is closed under: the two injections into a sum and the case distinction on a sum
    (with branches that may depend on the input); the head of a formula (its variable, the
    argument of a negation, or the index and the arguments of a threshold); the two sides of a
    sequent; the list of the subformula occurrences of a formula in pre-order; the truth value
    of a formula under an assignment that may depend on the input; and the binary digit
    $(c,i)\mapsto\lfloor c/2^i\rfloor\bmod2$ of numbers in unary. -/)]
class PolyTimeFormulaModel extends PolyTimeLawModel, PolyTimeSubstModel where
  /-- The encoding of sums. On the machine: a tag bit and the word of the component. -/
  codeSum : ∀ {α β : Type}, Code α → Code β → Code (α ⊕ β)
  /-- The left injection. On the machine: write the tag. -/
  inl : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {f : α → β},
    P a b f → P a (codeSum b c) (fun x => Sum.inl (f x))
  /-- The right injection. On the machine: write the tag. -/
  inr : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {f : α → γ},
    P a c f → P a (codeSum b c) (fun x => Sum.inr (f x))
  /-- The case distinction on a sum, the branches depending on the input. On the machine: read
  the tag, run one of the two branches on the input and the component. -/
  sumCases : ∀ {α β γ δ : Type} {a : Code α} {b : Code β} {c : Code γ} {d : Code δ}
    {s : α → β ⊕ γ} {f : α → β → δ} {g : α → γ → δ},
    P a (codeSum b c) s → P (codeProd a b) d (fun p => f p.1 p.2) →
      P (codeProd a c) d (fun p => g p.1 p.2) → P a d (fun x => Sum.elim (f x) (g x) (s x))
  /-- The head of a formula. On the machine: read the first token; for a negation drop it; for
  a threshold read the index from it and split the rest of the word (without the closing
  bracket) into the words of the arguments, one pass with a counter of open brackets. -/
  formulaDest : ∀ {W : Type} {w : Code W},
    P (codeFormula w)
      (codeSum w (codeSum (codeFormula w) (codeProd codeNat (codeList (codeFormula w)))))
      Formula.dest
  /-- The two sides of a sequent. On the machine: a sequent is the pair of its sides. -/
  sequentDest : ∀ {W : Type} {w : Code W},
    P (codeSequent w) (codeProd (codeList (codeFormula w)) (codeList (codeFormula w)))
      (fun S => (S.ante, S.succ))
  /-- The subformula occurrences in pre-order. On the machine: for every suffix of the token
  word that does not start with a closing bracket, its shortest prefix that is the word of a
  formula (one pass with a counter of open brackets). -/
  subformulas : ∀ {W : Type} {w : Code W},
    P (codeFormula w) (codeList (codeFormula w)) Formula.subformulas
  /-- The truth value under an assignment that may depend on the input. On the machine: one
  pass over the reversed token word with a stack of truth values (a threshold pops the values
  down to its closing bracket and compares their number of ones with its index). -/
  eval : ∀ {α W : Type} {a : Code α} {w : Code W} {σ : α → W → Bool} {C : α → Formula W},
    P (codeProd a w) codeBool (fun p => σ p.1 p.2) → P a (codeFormula w) C →
      P a codeBool (fun x => (C x).eval (σ x))
  /-- The binary digit of a number at a position, both in unary. On the machine: halve the
  number once for each unit of the position, then read the parity. -/
  testBit : P (codeProd codeNat codeNat) codeBool (fun p => p.1.testBit p.2)

section Model

variable [PolyTimeFormulaModel] {α β γ δ W : Type}

/-- Sums of types with a code have a code. -/
instance [HasCode α] [HasCode β] : HasCode (α ⊕ β) :=
  ⟨PolyTimeFormulaModel.codeSum HasCode.code HasCode.code⟩

namespace PolyTime

variable [HasCode α] [HasCode β] [HasCode γ] [HasCode δ] [HasCode W]

@[fun_prop] theorem inl {f : α → β} (hf : PolyTime f) :
    PolyTime (fun x => (Sum.inl (f x) : β ⊕ γ)) := PolyTimeFormulaModel.inl hf

@[fun_prop] theorem inr {f : α → γ} (hf : PolyTime f) :
    PolyTime (fun x => (Sum.inr (f x) : β ⊕ γ)) := PolyTimeFormulaModel.inr hf

/-- Case distinction on a sum. -/
theorem sumElim {s : α → β ⊕ γ} {f : α → β → δ} {g : α → γ → δ} (hs : PolyTime s)
    (hf : PolyTime fun p : α × β => f p.1 p.2) (hg : PolyTime fun p : α × γ => g p.1 p.2) :
    PolyTime (fun x => Sum.elim (f x) (g x) (s x)) := PolyTimeFormulaModel.sumCases hs hf hg

@[fun_prop] theorem dest {C : α → Formula W} (hC : PolyTime C) :
    PolyTime (fun x => (C x).dest) := comp PolyTimeFormulaModel.formulaDest hC

@[fun_prop] theorem sides {S : α → Sequent W} (hS : PolyTime S) :
    PolyTime (fun x => ((S x).ante, (S x).succ)) := comp PolyTimeFormulaModel.sequentDest hS

@[fun_prop] theorem ante {S : α → Sequent W} (hS : PolyTime S) :
    PolyTime (fun x => (S x).ante) := fst (sides hS)

@[fun_prop] theorem succ {S : α → Sequent W} (hS : PolyTime S) :
    PolyTime (fun x => (S x).succ) := snd (sides hS)

@[fun_prop] theorem subformulas {C : α → Formula W} (hC : PolyTime C) :
    PolyTime (fun x => (C x).subformulas) := comp PolyTimeFormulaModel.subformulas hC

@[fun_prop] theorem eval {σ : α → W → Bool} {C : α → Formula W}
    (hσ : PolyTime fun p : α × W => σ p.1 p.2) (hC : PolyTime C) :
    PolyTime (fun x => (C x).eval (σ x)) := PolyTimeFormulaModel.eval hσ hC

@[fun_prop] theorem testBit' {c i : α → ℕ} (hc : PolyTime c) (hi : PolyTime i) :
    PolyTime (fun x => (c x).testBit (i x)) :=
  comp₂ (f := fun c i : ℕ => c.testBit i) PolyTimeFormulaModel.testBit hc hi

/-- **Case distinction on a formula**, for a function `F` given by its three unfolding
equations (derived from the head of a formula and the case distinction on sums). -/
@[blueprint "uni:poly-time-formula-cases"
  (statement := /-- In a model for formulas: let $F(x,C)$ satisfy $F(x,v)=f_1(x,v)$,
    $F(x,\neg A)=f_2(x,A)$ and $F(x,T_j(\mathbf A))=f_3(x,j,\mathbf A)$ with $f_1,f_2,f_3$
    polynomial-time. If $C$ is polynomial-time, so is $x\mapsto F(x,C(x))$. -/)]
theorem formulaCases {F : α → Formula W → γ} {fv : α → W → γ} {fn : α → Formula W → γ}
    {ft : α → ℕ → List (Formula W) → γ} {C : α → Formula W}
    (hv : ∀ x v, F x (Formula.var v) = fv x v) (hn : ∀ x A, F x (Formula.neg A) = fn x A)
    (ht : ∀ x j As, F x (Formula.thr j As) = ft x j As) (hC : PolyTime C)
    (hfv : PolyTime fun p : α × W => fv p.1 p.2)
    (hfn : PolyTime fun p : α × Formula W => fn p.1 p.2)
    (hft : PolyTime fun p : α × ℕ × List (Formula W) => ft p.1 p.2.1 p.2.2) :
    PolyTime (fun x => F x (C x)) := by
  have hin : PolyTime fun p : α × (Formula W ⊕ ℕ × List (Formula W)) =>
      Sum.elim (fn p.1) (fun q => ft p.1 q.1 q.2) p.2 :=
    sumElim (snd id') (comp (g := fun q : (α × _) × Formula W => (q.1.1, q.2)) hfn
      (by fun_prop)) (comp (g := fun q : (α × _) × (ℕ × List (Formula W)) =>
        (q.1.1, q.2.1, q.2.2)) hft (by fun_prop))
  have h := sumElim (f := fv) (g := fun x r => Sum.elim (fn x) (fun q => ft x q.1 q.2) r)
    (dest hC) hfv hin
  refine h.congr fun x => ?_
  cases hc : C x <;> simp [Formula.dest, hv, hn, ht]

end PolyTime

end Model

/-! ### Tests on sequents in the form of the model -/

namespace Sequent

variable {V : Type u}

/-- The test `isAx` through the sides of the sequent and an equality test on sequents. -/
def isAx' [DecidableEq (Sequent V)] (S : Sequent V) : Bool :=
  decide (S.ante.length = 1) && decide (S.succ.length = 1) &&
    decide ((⟨[S.ante.headD top], [S.succ.headD top]⟩ : Sequent V) =
      ⟨[S.ante.headD top], [S.ante.headD top]⟩)

/-- The index of a threshold is `0` (`false` for other formulas). -/
def thrZeroTest : Formula V → Bool
  | thr j _ => decide (j = 0)
  | _ => false

/-- A threshold whose index exceeds its number of arguments. -/
def botTest : Formula V → Bool
  | thr j As => decide (As.length < j)
  | _ => false

/-- The formula is `thr k []`. -/
def thrNilTest (k : ℕ) : Formula V → Bool
  | thr j As => decide (j = k) && decide (As.length = 0)
  | _ => false

/-- The test `isTop` in the form of the model. -/
def isTop' (S : Sequent V) : Bool :=
  decide (S.ante.length = 0) && decide (S.succ.length = 1) && thrZeroTest (S.succ.headD top)

/-- The test `isBot` in the form of the model. -/
def isBot' (S : Sequent V) : Bool :=
  decide (S.ante.length = 1) && decide (S.succ.length = 0) && botTest (S.ante.headD top)

/-- The test `isAndRNil` in the form of the model. -/
def isAndRNil' (S : Sequent V) : Bool :=
  !decide (S.succ.length = 0) && thrNilTest 0 (S.succ.headD top)

/-- The test `isOrLNil` in the form of the model. -/
def isOrLNil' (S : Sequent V) : Bool :=
  !decide (S.ante.length = 0) && thrNilTest 1 (S.ante.headD top)

theorem isAx'_eq [DecidableEq (Sequent V)] (S : Sequent V) : S.isAx' = S.isAx := by
  rcases S with ⟨_ | ⟨A, _ | ⟨_, _⟩⟩, _ | ⟨B, _ | ⟨_, _⟩⟩⟩ <;> rfl

theorem isTop'_eq (S : Sequent V) : S.isTop' = S.isTop := by
  rcases S with ⟨_ | ⟨_, _⟩, _ | ⟨B, _ | ⟨_, _⟩⟩⟩
  all_goals first
    | rfl
    | (cases B with
        | var => rfl
        | neg => rfl
        | thr j As => cases j <;> rfl)

theorem isBot'_eq (S : Sequent V) : S.isBot' = S.isBot := by
  rcases S with ⟨_ | ⟨A, _ | ⟨_, _⟩⟩, _ | ⟨_, _⟩⟩
  all_goals first
    | rfl
    | (cases A with
        | var => rfl
        | neg => rfl
        | thr j As => simp [isBot', isBot, botTest])

theorem isAndRNil'_eq (S : Sequent V) : S.isAndRNil' = S.isAndRNil := by
  rcases S with ⟨Γ, _ | ⟨B, Δ⟩⟩
  · rfl
  · cases B with
    | var => rfl
    | neg => rfl
    | thr j As =>
      cases j <;> cases As <;> simp [isAndRNil', isAndRNil, thrNilTest]

theorem isOrLNil'_eq (S : Sequent V) : S.isOrLNil' = S.isOrLNil := by
  rcases S with ⟨_ | ⟨A, Γ⟩, Δ⟩
  · rfl
  · cases A with
    | var => rfl
    | neg => rfl
    | thr j As =>
      rcases j with _ | _ | j <;> cases As <;> simp [isOrLNil', isOrLNil, thrNilTest]

end Sequent

/-! ### Boolean helpers (list model) -/

section Helpers

variable [PolyTimeListModel] {α β : Type} [HasCode α] [HasCode β]

namespace PolyTime

@[fun_prop] theorem bor {b c : α → Bool} (hb : PolyTime b) (hc : PolyTime c) :
    PolyTime (fun x => b x || c x) :=
  (cond hb (const true) hc).congr fun x => by cases b x <;> rfl

@[fun_prop] theorem bnot {b : α → Bool} (hb : PolyTime b) : PolyTime (fun x => !b x) :=
  (cond hb (const false) (const true)).congr fun x => by cases b x <;> rfl

/-- `List.headD`. -/
theorem headD' {l : α → List β} {d : α → β} (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime (fun x => (l x).headD (d x)) :=
  listCases (F := fun x l => l.headD (d x)) (d := d) (f := fun _ e _ => e) (fun _ => rfl)
    (fun _ _ _ => rfl) hl hd (by fun_prop)

end PolyTime

end Helpers

/-! ### The five ad hoc classes, derived -/

section Derived

variable [PolyTimeFormulaModel] {α β W : Type}

namespace PolyTime

variable [HasCode α] [HasCode β] [HasCode W]

end PolyTime

namespace Sequent

variable [HasCode W]

theorem thrZeroTest_polyTime : PolyTime fun C : Formula W => thrZeroTest C :=
  PolyTime.formulaCases (fv := fun _ _ => false) (fn := fun _ _ => false)
    (ft := fun _ j _ => decide (j = 0)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    PolyTime.id' (PolyTime.const _) (PolyTime.const _)
    (PolyTime.decide_natEq (PolyTime.fst (PolyTime.snd PolyTime.id')) (PolyTime.const 0))

theorem botTest_polyTime : PolyTime fun C : Formula W => botTest C :=
  PolyTime.formulaCases (fv := fun _ _ => false) (fn := fun _ _ => false)
    (ft := fun _ j As => decide (As.length < j)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) PolyTime.id' (PolyTime.const _) (PolyTime.const _) (by fun_prop)

theorem thrNilTest_polyTime (k : ℕ) : PolyTime fun C : Formula W => thrNilTest k C :=
  PolyTime.formulaCases (fv := fun _ _ => false) (fn := fun _ _ => false)
    (ft := fun _ j As => decide (j = k) && decide (As.length = 0)) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) PolyTime.id' (PolyTime.const _) (PolyTime.const _)
    (PolyTime.band
      (PolyTime.decide_natEq (PolyTime.fst (PolyTime.snd PolyTime.id')) (PolyTime.const k))
      (PolyTime.decide_natEq (PolyTime.length (PolyTime.snd (PolyTime.snd PolyTime.id')))
        (PolyTime.const 0)))

theorem isInitial_polyTime [DecidableEq (Sequent W)] :
    PolyTime fun S : Sequent W => S.isInitial := by
  have hA : PolyTime fun S : Sequent W => S.ante.headD top :=
    PolyTime.headD' (PolyTime.ante PolyTime.id') (PolyTime.const _)
  have hS : PolyTime fun S : Sequent W => S.succ.headD top :=
    PolyTime.headD' (PolyTime.succ PolyTime.id') (PolyTime.const _)
  have hla : ∀ n, PolyTime fun S : Sequent W => decide (S.ante.length = n) := fun n =>
    PolyTime.decide_natEq (PolyTime.length (PolyTime.ante PolyTime.id')) (PolyTime.const n)
  have hls : ∀ n, PolyTime fun S : Sequent W => decide (S.succ.length = n) := fun n =>
    PolyTime.decide_natEq (PolyTime.length (PolyTime.succ PolyTime.id')) (PolyTime.const n)
  have hax : PolyTime fun S : Sequent W => S.isAx' :=
    PolyTime.band (PolyTime.band (hla 1) (hls 1))
      (PTK.SeqCert.decide_eq_polyTime (by fun_prop) (by fun_prop))
  have htop : PolyTime fun S : Sequent W => S.isTop' :=
    PolyTime.band (PolyTime.band (hla 0) (hls 1)) (PolyTime.comp thrZeroTest_polyTime hS)
  have hbot : PolyTime fun S : Sequent W => S.isBot' :=
    PolyTime.band (PolyTime.band (hla 1) (hls 0)) (PolyTime.comp botTest_polyTime hA)
  have hand : PolyTime fun S : Sequent W => S.isAndRNil' :=
    PolyTime.band (PolyTime.bnot (hls 0)) (PolyTime.comp (thrNilTest_polyTime 0) hS)
  have hor : PolyTime fun S : Sequent W => S.isOrLNil' :=
    PolyTime.band (PolyTime.bnot (hla 0)) (PolyTime.comp (thrNilTest_polyTime 1) hA)
  refine (PolyTime.bor (PolyTime.bor (PolyTime.bor (PolyTime.bor hax htop) hbot) hand)
    hor).congr fun S => ?_
  rw [isAx'_eq, isTop'_eq, isBot'_eq, isAndRNil'_eq, isOrLNil'_eq]
  rfl

end Sequent

/-- **Derived**: the primitives on sequents (`Pilot/ByCases.lean`). -/
instance PolyTimeFormulaModel.seqPrims (U : Type) [HasCode U] [DecidableEq (Sequent U)] :
    PTK.PolyTimeSeqPrims U where
  ante := PolyTime.ante PolyTime.id'
  succ := PolyTime.succ PolyTime.id'
  isInitial := Sequent.isInitial_polyTime

/-- **Derived**: the bit test (`Arith/SumLawsCountCert.lean`), a field. -/
instance PolyTimeFormulaModel.natPrims : PolyTimeNatPrims where
  testBit := PolyTimeFormulaModel.testBit

namespace PolyTime

variable [HasCode α] [HasCode W]

theorem varOf : PolyTime fun C : Formula W => C.varOf :=
  formulaCases (fv := fun _ v => [v]) (fn := fun _ _ => []) (ft := fun _ _ _ => [])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) id' (by fun_prop) (const _) (const _)

@[fun_prop] theorem vars {C : α → Formula W} (hC : PolyTime C) :
    PolyTime fun x => (C x).vars := by
  have h : PolyTime fun x => (C x).subformulas.flatMap Formula.varOf :=
    flatMap (comp varOf (snd id')) (subformulas hC)
  exact h.congr fun x => (Formula.vars_eq_flatMap (C x)).symm

@[fun_prop] theorem formulaSubst {W' : Type} [HasCode W'] {θ : α → W → Formula W'}
    {C : α → Formula W} (hθ : PolyTime fun p : α × W => θ p.1 p.2) (hC : PolyTime C) :
    PolyTime fun x => (C x).subst (θ x) := by
  have h : PolyTime fun x => ((([] ⟹ [C x]) : Sequent W).subst (θ x)).succ.headD top :=
    headD' (succ (seqSubst hθ (by fun_prop))) (const _)
  exact h.congr fun x => by simp

end PolyTime

/-- **Derived**: the primitives on formulas (`Arith/LawCalcIndCert.lean`): the variable
occurrences from the subformulas and the head; the truth value is a field; the substitution
into a formula from the substitution into a sequent and its succedent. -/
instance PolyTimeFormulaModel.formulaPrims : PolyTimeFormulaPrims where
  vars := PolyTime.vars PolyTime.id'
  eval := fun hσ hC => PolyTime.eval hσ hC
  subst := fun hθ hC => PolyTime.formulaSubst hθ hC

end Derived

/-! ### A guarded recursion on a list -/

/-- The chunk of a list recursion at a suffix (empty at the empty suffix). -/
def listChunkAt {β γ : Type u} (F : β → List β → List γ) : List β → List γ
  | [] => []
  | e :: r => F e r

section Guard

variable {β γ : Type u}

theorem guard_tails {g : List β → Bool}
    (hmono : ∀ e r, r ≠ [] → g r = true → g (e :: r) = true) :
    ∀ (r : List β) (e : β), ∀ s ∈ r.tails, s ≠ [] → g s = true → g (e :: r) = true
  | [], _, s, hs, hne, _ => absurd (List.mem_singleton.1 hs) hne
  | e' :: r', e, s, hs, hne, hg => by
    rw [List.tails_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hmono e _ hne hg
    · exact hmono e _ (List.cons_ne_nil _ _) (guard_tails hmono r' e' s hs hne hg)

/-- Closed form of a guarded wrap recursion: the chunks `pre` over the suffixes where the
guard holds (a prefix of the suffixes, longest first), the base at the first suffix where it
fails (or at the empty suffix), then the chunks `post`, shortest first. -/
theorem listRecWrapGuard_eq {f : List β → List γ} {b : List β → List γ} {g : List β → Bool}
    {pre post : β → List β → List γ} (h0 : f [] = b [])
    (hs : ∀ e r, f (e :: r) = if g (e :: r) = true then pre e r ++ f r ++ post e r
      else b (e :: r))
    (hmono : ∀ e r, r ≠ [] → g r = true → g (e :: r) = true) (l : List β) :
    f l = (l.tails.filter fun s => !s.isEmpty && g s).flatMap (listChunkAt pre) ++
      b ((l.tails.filter fun s => s.isEmpty || !g s).headD []) ++
      (l.tails.filter fun s => !s.isEmpty && g s).reverse.flatMap (listChunkAt post) := by
  induction l with
  | nil => simp [h0]
  | cons e r ih =>
    rw [hs, List.tails_cons]
    by_cases hg : g (e :: r) = true
    · rw [ite_eq_left_iff.2 (fun h => absurd hg h), ih]
      simp [hg, listChunkAt, List.append_assoc]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hg)]
      have hnil : (r.tails.filter fun s => !s.isEmpty && g s) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs h
        have hne : s ≠ [] := by
          intro h'
          simp [h'] at h
        have hgs : g s = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact h.2
        exact hg (guard_tails hmono r e s hs hne hgs)
      have hg' : g (e :: r) = false := by simpa using hg
      simp [hg', hnil]

end Guard

section GuardCert

variable [PolyTimeListModel] {α β γ : Type} [HasCode α] [HasCode β] [HasCode γ]

/-- `List.isEmpty`. -/
@[fun_prop] theorem PolyTime.isEmpty {l : α → List β} (hl : PolyTime l) :
    PolyTime fun x => (l x).isEmpty :=
  PolyTime.listCases (F := fun _ l => l.isEmpty) (d := fun _ => true)
    (f := fun _ _ _ => false) (fun _ => rfl) (fun _ _ _ => rfl) hl (PolyTime.const _)
    (PolyTime.const _)

/-- **A guarded wrap recursion on a list**: `f (e :: r) = pre ++ f r ++ post` while a guard
holds, the base `b (e :: r)` where it fails; the guard holds on a prefix of the suffixes
(`hmono`). No size hypothesis is needed: every chunk is emitted once. -/
@[blueprint "uni:poly-time-list-rec-wrap-guard"
  (statement := /-- Let $f(x,l)$ be list-valued with $f(x,())=b(x,())$ and
    $f(x,(e,r))=\mathrm{pre}(x,e,r)\,f(x,r)\,\mathrm{post}(x,e,r)$ if $g(x,(e,r))$ holds,
    $f(x,(e,r))=b(x,(e,r))$ otherwise, where $g(x,r)$ implies $g(x,(e,r))$ for $r\ne()$. If
    $b$, $g$, $\mathrm{pre}$, $\mathrm{post}$ and $l$ are polynomial-time, then so is
    $x\mapsto f(x,l(x))$. -/)]
theorem PolyTime.listRecWrapGuard {f : α → List β → List γ} {b : α → List β → List γ}
    {g : α → List β → Bool} {pre post : α → β → List β → List γ} {l : α → List β}
    (h0 : ∀ x, f x [] = b x [])
    (hs : ∀ x e r, f x (e :: r) = if g x (e :: r) = true then pre x e r ++ f x r ++ post x e r
      else b x (e :: r))
    (hmono : ∀ x e r, r ≠ [] → g x r = true → g x (e :: r) = true)
    (hb : PolyTime fun p : α × List β => b p.1 p.2)
    (hg : PolyTime fun p : α × List β => g p.1 p.2)
    (hpre : PolyTime fun p : α × β × List β => pre p.1 p.2.1 p.2.2)
    (hpost : PolyTime fun p : α × β × List β => post p.1 p.2.1 p.2.2) (hl : PolyTime l) :
    PolyTime fun x => f x (l x) := by
  have hc : ∀ {F : α → β → List β → List γ},
      (PolyTime fun p : α × β × List β => F p.1 p.2.1 p.2.2) →
      PolyTime fun p : α × List β => listChunkAt (F p.1) p.2 := fun {F} hF =>
    PolyTime.listCases (F := fun p : α × List β => listChunkAt (F p.1)) (d := fun _ => [])
      (f := fun p e r => F p.1 e r) (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop)
      (by fun_prop) (PolyTime.comp (g := fun q : (α × List β) × β × List β =>
        (q.1.1, q.2.1, q.2.2)) hF (by fun_prop))
  have hg' : PolyTime fun q : α × List β => g q.1 q.2 := hg
  have hact : PolyTime fun x => (l x).tails.filter fun s => !s.isEmpty && g x s :=
    PolyTime.filter (PolyTime.band (PolyTime.bnot (PolyTime.isEmpty (PolyTime.snd
      PolyTime.id'))) hg') (PolyTime.tails hl)
  have hstop : PolyTime fun x =>
      ((l x).tails.filter fun s => s.isEmpty || !g x s).headD [] :=
    PolyTime.headD' (PolyTime.filter (PolyTime.bor (PolyTime.isEmpty (PolyTime.snd
      PolyTime.id')) (PolyTime.bnot hg')) (PolyTime.tails hl)) (PolyTime.const _)
  have h : PolyTime fun x =>
      ((l x).tails.filter fun s => !s.isEmpty && g x s).flatMap (listChunkAt (pre x)) ++
        b x (((l x).tails.filter fun s => s.isEmpty || !g x s).headD []) ++
        ((l x).tails.filter fun s => !s.isEmpty && g x s).reverse.flatMap
          (listChunkAt (post x)) :=
    PolyTime.append (PolyTime.append (PolyTime.flatMap (hc hpre) hact)
      (PolyTime.comp₂ hb PolyTime.id' hstop))
      (PolyTime.flatMap (hc hpost) (PolyTime.reverse hact))
  exact h.congr fun x =>
    (listRecWrapGuard_eq (h0 x) (hs x) (hmono x) (l x)).symm

end GuardCert

/-! ### The evaluation generator: the threshold step with placeholders -/

namespace PTK

section EvalThr

variable {V : Type u} (Λ As : List (Formula V)) (A : Formula V) (i : ℕ)

/-- The first case of a threshold step only appends to the derivation of the rest. -/
theorem evalThrPosTrue.gen_eq (π₁ πA : Derivation V) :
    evalThrPosTrue.gen Λ A As i π₁ πA = π₁ ++ evalThrPosTrue.gen Λ A As i [] πA := by
  simp only [evalThrPosTrue.gen, evalThrPosTrue.pack, cutLe.gen_eq, List.append_assoc,
    List.nil_append]

theorem evalThrPosFalse.gen_eq [DecidableEq V] (π₁ : Derivation V) :
    evalThrPosFalse.gen Λ A As i π₁ = π₁ ++ evalThrPosFalse.gen Λ A As i [] := by
  simp only [evalThrPosFalse.gen, evalThrPosFalse.pack, cutLe.gen_eq, List.append_assoc,
    List.nil_append]

theorem evalThrNegTrue.gen_eq [DecidableEq V] (π₁ : Derivation V) :
    evalThrNegTrue.gen Λ A As i π₁ =
      (evalThrNegTrue.gen Λ A As i []).take ((thrConsPred.gen A As i).length + 1) ++ π₁ ++
        (evalThrNegTrue.gen Λ A As i []).drop ((thrConsPred.gen A As i).length + 1) := by
  simp [evalThrNegTrue.gen, evalThrNegTrue.pack, cutLe.gen_eq, List.take_append,
    List.drop_append, List.take_of_length_le, List.drop_of_length_le]

theorem evalThrNegFalse.gen_eq (π₁ πA : Derivation V) :
    evalThrNegFalse.gen Λ A As i π₁ πA =
      (evalThrNegFalse.gen Λ A As i [] πA).take ((thrConsLeft.gen A As i).length + 1) ++ π₁ ++
        (evalThrNegFalse.gen Λ A As i [] πA).drop ((thrConsLeft.gen A As i).length + 1) := by
  simp [evalThrNegFalse.gen, evalThrNegFalse.pack, cutLe.gen_eq, List.take_append,
    List.drop_append, List.take_of_length_le, List.drop_of_length_le]

end EvalThr

end PTK

/-! ### The threshold step with the derivations of the arguments left out -/

namespace PTK

section EvalThrPh

variable {V : Type u} [DecidableEq V]

/-- The lines of one step of `evalThr.gen` with the derivation of the rest left out and the
conclusion of the argument (one line) in place of its derivation, and the position at which the
derivation of the rest goes. -/
def evalThrCase (σ : V → Bool) (Λ : List (Formula V)) (A : Formula V) (As : List (Formula V))
    (i : ℕ) : Derivation V × ℕ :=
  if eval σ A = true then
    if i ≤ As.countP (eval σ) then (evalThrPosTrue.gen Λ A As i [] [evalConcl σ Λ A], 0)
    else (evalThrNegTrue.gen Λ A As i [], (thrConsPred.gen A As i).length + 1)
  else
    if i + 1 ≤ As.countP (eval σ) then (evalThrPosFalse.gen Λ A As i [], 0)
    else (evalThrNegFalse.gen Λ A As i [] [evalConcl σ Λ A],
      (thrConsLeft.gen A As i).length + 1)

/-- With the arguments' conclusions in place of their derivations, a step of `evalThr.gen` wraps
the recursive call in lines that depend on the step only. -/
theorem evalThr.gen_cons_ph (σ : V → Bool) (Λ : List (Formula V)) (A : Formula V)
    (As : List (Formula V)) (i : ℕ) :
    evalThr.gen σ Λ (A :: As) ((A :: As).map fun B => [evalConcl σ Λ B]) (i + 1) =
      (evalThrCase σ Λ A As i).1.take (evalThrCase σ Λ A As i).2 ++
        evalThr.gen σ Λ As (As.map fun B => [evalConcl σ Λ B])
          (if eval σ A = true then i else i + 1) ++
        (evalThrCase σ Λ A As i).1.drop (evalThrCase σ Λ A As i).2 := by
  rw [List.map_cons, evalThr.gen_cons_succ]
  by_cases hA : eval σ A = true
  · by_cases hi : i ≤ As.countP (eval σ)
    · simp only [evalThrCase, hA, hi, ↓reduceIte, List.take_zero, List.drop_zero,
        List.nil_append]
      exact evalThrPosTrue.gen_eq _ _ _ _ _ _
    · simp only [evalThrCase, hA, hi, ↓reduceIte]
      exact evalThrNegTrue.gen_eq _ _ _ _ _
  · by_cases hi : i + 1 ≤ As.countP (eval σ)
    · simp only [evalThrCase, hA, hi, ↓reduceIte, Bool.false_eq_true, List.take_zero,
        List.drop_zero, List.nil_append]
      exact evalThrPosFalse.gen_eq _ _ _ _ _
    · simp only [evalThrCase, hA, hi, ↓reduceIte, Bool.false_eq_true]
      exact evalThrNegFalse.gen_eq _ _ _ _ _ _

end EvalThrPh

section EvalThrPhCert

variable [PolyTimeFormulaModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

open SumLawsCountCert in
theorem evalThrCase_polyTime {σ : α → W → Bool} {Λ As : α → List (Formula W)}
    {A : α → Formula W} {i : α → ℕ} (hσ : PolyTime fun p : α × W => σ p.1 p.2)
    (hΛ : PolyTime Λ) (hA : PolyTime A) (hAs : PolyTime As) (hi : PolyTime i) :
    PolyTime fun x => evalThrCase (σ x) (Λ x) (A x) (As x) (i x) := by
  unfold evalThrCase evalConcl
  fun_prop

/-- **Certificate of the threshold step of the evaluation** with the conclusions of the
arguments in place of their derivations (a guarded wrap recursion on the list of arguments). -/
theorem evalThr.gen_ph_polyTime {σ : α → W → Bool} {Λ As : α → List (Formula W)}
    {j : α → ℕ} (hσ : PolyTime fun p : α × W => σ p.1 p.2) (hΛ : PolyTime Λ)
    (hAs : PolyTime As) (hj : PolyTime j) :
    PolyTime fun x => evalThr.gen (σ x) (Λ x) (As x)
      ((As x).map fun B => [evalConcl (σ x) (Λ x) B]) (j x) := by
  -- the index at a suffix `s` of the arguments: `j` minus the true arguments before `s`
  let idx : α → List (Formula W) → ℕ := fun x s =>
    j x + s.countP (eval (σ x)) - (As x).countP (eval (σ x))
  refine (PolyTime.listRecWrapGuard
    (f := fun x s => evalThr.gen (σ x) (Λ x) s (s.map fun B => [evalConcl (σ x) (Λ x) B])
      (idx x s))
    (b := fun x s => if idx x s = 0 then evalThrZero.gen (Λ x) s
      else evalThrLt.gen (Λ x) s (idx x s))
    (g := fun x s => decide (0 < idx x s))
    (pre := fun x e r => (evalThrCase (σ x) (Λ x) e r (idx x (e :: r) - 1)).1.take
      (evalThrCase (σ x) (Λ x) e r (idx x (e :: r) - 1)).2)
    (post := fun x e r => (evalThrCase (σ x) (Λ x) e r (idx x (e :: r) - 1)).1.drop
      (evalThrCase (σ x) (Λ x) e r (idx x (e :: r) - 1)).2)
    ?_ ?_ ?_ (by fun_prop) (by fun_prop) ?_ ?_ hAs).congr ?_
  · intro x
    cases idx x [] with
    | zero => simp only [↓reduceIte, List.map_nil]; rfl
    | succ k => simp only [Nat.succ_ne_zero, ↓reduceIte, List.map_nil]; rfl
  · intro x e r
    have hc := List.countP_cons (p := eval (σ x)) (a := e) (l := r)
    cases h : idx x (e :: r) with
    | zero => simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons]; rfl
    | succ i =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte, Nat.add_sub_cancel]
      rw [evalThr.gen_cons_ph]
      congr 3
      simp only [idx] at h ⊢
      split
      · simp only [List.countP_cons, *, ↓reduceIte] at h hc ⊢
        omega
      · simp_all
  · intro x e r _ h
    have hc := List.countP_cons (p := eval (σ x)) (a := e) (l := r)
    simp only [idx, decide_eq_true_eq] at h ⊢
    split at hc <;> omega
  · exact PolyTime.take (PolyTime.snd (evalThrCase_polyTime (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop))) (PolyTime.fst (evalThrCase_polyTime
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
  · exact PolyTime.dropLaw (PolyTime.snd (evalThrCase_polyTime (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop))) (PolyTime.fst (evalThrCase_polyTime
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
  · intro x
    simp only [idx, Nat.add_sub_cancel]

end EvalThrPhCert

end PTK

/-! ### The certificate of the flat evaluation generator (`Pilot/FlatTools.lean`) -/

namespace PTK

section EvalFlatCert

variable [PolyTimeFormulaModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

omit [DecidableEq W] in
@[fun_prop] theorem ofLit_polyTime {v : α → W} {b : α → Bool} (hv : PolyTime v)
    (hb : PolyTime b) : PolyTime fun x => ofLit (v x, b x) := by
  have h : PolyTime fun x => bif b x then var (v x) else neg (var (v x)) := by fun_prop
  exact h.congr fun x => by cases b x <;> rfl

omit [DecidableEq W] in
@[fun_prop] theorem lits_map_polyTime {σ : α → W → Bool} {xs : α → List W}
    (hσ : PolyTime fun p : α × W => σ p.1 p.2) (hxs : PolyTime xs) :
    PolyTime fun x => lits (xs x) ((xs x).map (σ x)) := by
  have h : PolyTime fun x => (xs x).map fun v => ofLit (v, σ x v) := by fun_prop
  exact h.congr fun x => (lits_map _ _).symm

theorem evalNode_polyTime {σ : α → W → Bool} {xs : α → List W}
    (hσ : PolyTime fun p : α × W => σ p.1 p.2) (hxs : PolyTime xs) :
    PolyTime fun p : α × Formula W => evalNode (σ p.1) (xs p.1) p.2 := by
  refine PolyTime.formulaCases (F := fun p B => evalNode (σ p.1) (xs p.1) B)
    (fv := fun p v => evalGen (σ p.1) (xs p.1) (var v))
    (fn := fun p A => if eval (σ p.1) A = true then
      negL.gen A (lits (xs p.1) ((xs p.1).map (σ p.1))) [] []
      else negR.gen A (lits (xs p.1) ((xs p.1).map (σ p.1))) [] [])
    (ft := fun p j As => evalThr.gen (σ p.1) (lits (xs p.1) ((xs p.1).map (σ p.1))) As
      (As.map fun B => [evalConcl (σ p.1) (lits (xs p.1) ((xs p.1).map (σ p.1))) B]) j)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (PolyTime.snd PolyTime.id') ?_ ?_ ?_
  · simp only [evalGen]
    fun_prop
  · fun_prop
  · exact evalThr.gen_ph_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- **Certificate of the restated evaluation generator**, for every assignment (in the form of
the field of `PolyTimeEvalGen`). -/
@[fun_prop, blueprint "uni:eval-gen-flat-poly-time"
  (statement := /-- In a model for formulas, the flat evaluation generator
    $x\mapsto\mathrm{eval}^\flat_{\sigma_x}(\mathbf x_x;C_x)$ is polynomial-time if the
    assignment $(x,v)\mapsto\sigma_x(v)$, the list of variables $\mathbf x_x$ and the formula
    $C_x$ are. -/)]
theorem evalGenFlat_polyTime {σ : α → W → Bool} {xs : α → List W} {C : α → Formula W}
    (hσ : PolyTime fun p : α × W => σ p.1 p.2) (hxs : PolyTime xs) (hC : PolyTime C) :
    PolyTime fun x => evalGenFlat (σ x) (xs x) (C x) :=
  PolyTime.flatMap (evalNode_polyTime hσ hxs) (PolyTime.reverse (PolyTime.subformulas hC))

/-- The restated generator at the assignment `false` and the empty list of variables (the form
of the field of `PolyTimeEvalPrims`). -/
theorem evalGenFlat_false_polyTime :
    PolyTime fun C : Formula W => evalGenFlat (fun _ => false) [] C :=
  evalGenFlat_polyTime (σ := fun (_ : Formula W) (_ : W) => false) (PolyTime.const _)
    (PolyTime.const _) PolyTime.id'

end EvalFlatCert

end PTK

section EvalInstances

variable [PolyTimeFormulaModel]

/-- In a model for formulas, the flat evaluation generator is polynomial-time (the class of
`Arith/LawCalcIndCert.lean`). -/
instance PolyTimeFormulaModel.evalGen : PolyTimeEvalGen where
  evalGen := fun hσ hxs hC => PTK.evalGenFlat_polyTime hσ hxs hC

/-- In a model for formulas, the flat evaluation generator at the assignment `false` is
polynomial-time (the class of `Arith/SumLawsCountCert.lean`). -/
instance PolyTimeFormulaModel.evalPrims (U : Type) [HasCode U] [DecidableEq U] :
    PolyTimeEvalPrims U where
  evalGen := PTK.evalGenFlat_false_polyTime

end EvalInstances

/-! ### The congruence generators, restated as `flatMap`s over the subformulas -/

namespace PTK


section CongrFlatCert

variable [PolyTimeFormulaModel] {α U V : Type} [HasCode α] [HasCode U] [HasCode V]
  [DecidableEq V]

theorem substCongrNode_polyTime {θ θ' : α → U → Formula V} {Γ : α → List (Formula V)}
    {ς₁ ς₂ : α → U → Derivation V} (hθ : PolyTime fun p : α × U => θ p.1 p.2)
    (hθ' : PolyTime fun p : α × U => θ' p.1 p.2) (hΓ : PolyTime Γ)
    (hς₁ : PolyTime fun p : α × U => ς₁ p.1 p.2) (hς₂ : PolyTime fun p : α × U => ς₂ p.1 p.2) :
    PolyTime fun p : α × Formula U =>
      substCongrNode (θ p.1) (θ' p.1) (Γ p.1) (ς₁ p.1) (ς₂ p.1) p.2 := by
  refine PolyTime.formulaCases
    (F := fun p B => substCongrNode (θ p.1) (θ' p.1) (Γ p.1) (ς₁ p.1) (ς₂ p.1) B)
    (fv := fun p v => ς₁ p.1 v ++ ς₂ p.1 v)
    (fn := fun p A => negCongr.gen (A.subst (θ' p.1)) (A.subst (θ p.1)) (Γ p.1)
        [A.subst (θ' p.1) :: Γ p.1 ⟹ [A.subst (θ p.1)]] ++
      negCongr.gen (A.subst (θ p.1)) (A.subst (θ' p.1)) (Γ p.1)
        [A.subst (θ p.1) :: Γ p.1 ⟹ [A.subst (θ' p.1)]])
    (ft := fun p j As =>
      thrCongrMap.gen As (Formula.subst (θ p.1)) (Formula.subst (θ' p.1))
        (fun A => [A.subst (θ p.1) :: Γ p.1 ⟹ [A.subst (θ' p.1)]]) (Γ p.1) j ++
      thrCongrMap.gen As (Formula.subst (θ' p.1)) (Formula.subst (θ p.1))
        (fun A => [A.subst (θ' p.1) :: Γ p.1 ⟹ [A.subst (θ p.1)]]) (Γ p.1) j)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (PolyTime.snd PolyTime.id') ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · exact PolyTime.append
      (thrCongrMap.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop))
      (thrCongrMap.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop))

/-- **Certificate of the restated congruence generator.** -/
@[fun_prop, blueprint "uni:subst-congr-flat-poly-time"
  (statement := /-- In a model for formulas, the flat congruence generator is polynomial-time
    in the two substitutions, the context, the two families of given derivations and the
    formula. -/)]
theorem substCongrFlat.gen_polyTime {θ θ' : α → U → Formula V} {Γ : α → List (Formula V)}
    {ς₁ ς₂ : α → U → Derivation V} {C : α → Formula U}
    (hθ : PolyTime fun p : α × U => θ p.1 p.2) (hθ' : PolyTime fun p : α × U => θ' p.1 p.2)
    (hΓ : PolyTime Γ) (hς₁ : PolyTime fun p : α × U => ς₁ p.1 p.2)
    (hς₂ : PolyTime fun p : α × U => ς₂ p.1 p.2) (hC : PolyTime C) :
    PolyTime fun x => substCongrFlat.gen (θ x) (θ' x) (Γ x) (ς₁ x) (ς₂ x) (C x) := by
  have hL := PolyTime.flatMap
    (f := fun x B => substCongrNode (θ x) (θ' x) (Γ x) (ς₁ x) (ς₂ x) B)
    (substCongrNode_polyTime hθ hθ' hΓ hς₁ hς₂) (PolyTime.reverse (PolyTime.subformulas hC))
  unfold substCongrFlat.gen genRestate
  fun_prop

/-- Certificate of the restatement of `iffSeqsSubstCongr.gen`. -/
@[fun_prop] theorem iffSeqsSubstCongrFlat.gen_polyTime {θ θ' : α → U → Formula V}
    {C : α → Formula U} {ς : α → U → List (Derivation V)}
    (hθ : PolyTime fun p : α × U => θ p.1 p.2) (hθ' : PolyTime fun p : α × U => θ' p.1 p.2)
    (hC : PolyTime C) (hς : PolyTime fun p : α × U => ς p.1 p.2) :
    PolyTime fun x => iffSeqsSubstCongrFlat.gen (θ x) (θ' x) (C x) (ς x) := by
  have h := substCongrFlat.gen_polyTime (Γ := fun _ => []) (ς₁ := fun x v => (ς x v).headD [])
    (ς₂ := fun x v => (ς x v).tail.headD []) hθ hθ' (PolyTime.const _)
    (PolyTime.headD' hς (PolyTime.const _))
    (PolyTime.headD' (PolyTime.tail hς) (PolyTime.const _)) hC
  exact PolyTime.cons (PolyTime.fst h) (PolyTime.cons (PolyTime.snd h) (PolyTime.const _))

end CongrFlatCert

end PTK

end TC0SubExp
