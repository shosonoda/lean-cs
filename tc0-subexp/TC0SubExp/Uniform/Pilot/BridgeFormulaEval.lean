import TC0SubExp.Uniform.Pilot.ModelsLaw

/-!
# Fields of `PolyTimeFormulaModel` on the bridge model: sums, sides, bits, evaluation

Stage U3, part M (agent Mb). The class `PolyTimeFormulaModel` (`Pilot/FormulaModel.lean`) adds
primitives on sums, formulas, sequents and numbers to the law and substitution models. Here the
following fields are proved for the bridge model (`Bridge.model`: `PolyT`, codes `ECode`),
each as a lemma about `PolyT` with the encodings of the codes as instances (the form of the
fields of `Bridge.model`):

| field | lemma | how the machine computes it |
| --- | --- | --- |
| `codeSum` | `Bridge.codeSum` | a tag bit and the word of the component |
| `inl`, `inr` | `Bridge.polyT_inl`, `Bridge.polyT_inr` | write the tag |
| `sumCases` | `Bridge.polyT_sumCases` | read the tag, run one branch |
| `sequentDest` | `Bridge.polyT_sequentDest` | a sequent is the pair of its sides |
| `testBit` | `Bridge.polyT_testBit` | lengths of the unary words in binary, then the bit |
| `eval` | `Bridge.polyT_eval` | one pass over the reversed token word with a stack |

The evaluation reads the token word of the formula from right to left and keeps a stack of
*frames*, each the list of the truth values of the arguments read so far at one open threshold:
a closing bracket opens a frame, a variable puts its value on the top frame, a negation flips
the top value, a threshold `⟨j⟩` removes the top frame and puts on the frame below it whether
at least `j` of the values of the removed frame are true (`Bridge.evalStep`,
`Bridge.foldl_evalStep_toks`). Every step adds at most ten symbols to the word of the stack.
-/

namespace TC0SubExp

open Groundwork Formula

namespace Bridge

/-! ### Sums -/

/-- The code of a sum in the bridge model: the encoding of sums of the port (a tag bit and the
word of the component) with the equality test of sums. -/
@[reducible] def codeSum {α β : Type} (a : ECode α) (b : ECode β) : ECode (α ⊕ β) :=
  letI := a.enc; letI := a.dec; letI := a.eqT; letI := b.enc; letI := b.dec; letI := b.eqT
  ECode.of (α ⊕ β)

section Fields

variable {α β γ δ W : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc W]

/-- Field `inl`. -/
theorem polyT_inl {f : α → β} (hf : PolyT f) : PolyT (fun x => (Sum.inl (f x) : β ⊕ γ)) :=
  PolyT.inl' hf

/-- Field `inr`. -/
theorem polyT_inr {f : α → γ} (hf : PolyT f) : PolyT (fun x => (Sum.inr (f x) : β ⊕ γ)) :=
  PolyT.inr' hf

/-- Field `sumCases`. -/
theorem polyT_sumCases {s : α → β ⊕ γ} {f : α → β → δ} {g : α → γ → δ} (hs : PolyT s)
    (hf : PolyT fun p : α × β => f p.1 p.2) (hg : PolyT fun p : α × γ => g p.1 p.2) :
    PolyT (fun x => Sum.elim (f x) (g x) (s x)) :=
  PolyT.sumElim hs hf hg

/-- Field `sequentDest`. -/
theorem polyT_sequentDest : PolyT (fun S : Sequent W => (S.ante, S.succ)) :=
  polyT_sides PolyT.id'

end Fields

/-! ### The binary digit of a number, both in unary -/

/-- Field `testBit`: both numbers in unary (the code `codeNat` of the bridge model); their
lengths are computed in binary, then the bit is read (`Groundwork.PolyT.testBit`). -/
theorem polyT_testBit :
    @PolyT (ℕ × ℕ) Bool (@instEncProd ℕ ℕ unaryEnc unaryEnc) _
      (fun p => p.1.testBit p.2) := by
  let e : Enc (ℕ × ℕ) := @instEncProd ℕ ℕ unaryEnc unaryEnc
  have h1 : PolyT (fun p : ℕ × ℕ => List.replicate p.1 ()) :=
    unary_iff.1 (@PolyT.fst (ℕ × ℕ) ℕ ℕ e unaryEnc unaryEnc _ PolyT.id')
  have h2 : PolyT (fun p : ℕ × ℕ => List.replicate p.2 ()) :=
    unary_iff.1 (@PolyT.snd (ℕ × ℕ) ℕ ℕ e unaryEnc unaryEnc _ PolyT.id')
  exact (PolyT.testBit (PolyT.length h1) (PolyT.length h2)).congr fun p => by simp

/-! ### Evaluation: one pass over the reversed token word -/

section Eval

variable {W : Type}

/-- One step of the evaluation on a stack of frames, reading the token word from right to left:
a variable puts its value on the top frame; a negation flips the top value of the top frame; a
threshold `⟨j⟩` replaces the top frame by its verdict (at least `j` true values) on the frame
below; a closing bracket opens a new frame. -/
def evalStep (σ : W → Bool) (st : List (List Bool)) (t : Tok W) : List (List Bool) :=
  Sum.elim (fun v => (σ v :: st.headD []) :: st.tail)
    (Sum.elim (fun _ => ((!(st.headD []).headD false) :: (st.headD []).tail) :: st.tail)
      (Sum.elim
        (fun u => (decide (u.length ≤ (st.headD []).countP id) :: st.tail.headD []) ::
          st.tail.tail)
        (fun _ => [] :: st))) t

theorem foldl_evalStep_append (σ : W → Bool) (l l' : List (Tok W)) (st : List (List Bool)) :
    (l ++ l').foldl (evalStep σ) st = l'.foldl (evalStep σ) (l.foldl (evalStep σ) st) :=
  List.foldl_append

mutual
/-- **The invariant of the evaluation.** Reading the reversed token word of a formula puts its
truth value on the top frame. -/
theorem foldl_evalStep_toks (σ : W → Bool) : ∀ (A : Formula W) (F : List Bool)
    (r : List (List Bool)),
    (toks A).reverse.foldl (evalStep σ) (F :: r) = (A.eval σ :: F) :: r
  | .var v, F, r => by simp [toks, evalStep, Formula.eval]
  | .neg A, F, r => by
    rw [toks, List.reverse_cons, foldl_evalStep_append, foldl_evalStep_toks σ A F r]
    simp [evalStep, Formula.eval]
  | .thr j As, F, r => by
    rw [toks, List.reverse_cons, List.reverse_append, foldl_evalStep_append,
      foldl_evalStep_append]
    have h1 : [Tok.close].reverse.foldl (evalStep σ) (F :: r) = [] :: F :: r := by
      simp [evalStep]
    rw [h1, foldl_evalStep_toksL σ As [] (F :: r)]
    simp [evalStep, Formula.eval]
/-- Reading the reversed token word of a list of formulas puts their truth values, in the order
of the list, on the top frame. -/
theorem foldl_evalStep_toksL (σ : W → Bool) : ∀ (As : List (Formula W)) (G : List Bool)
    (r : List (List Bool)),
    (toksL As).reverse.foldl (evalStep σ) (G :: r) = (As.map (Formula.eval σ) ++ G) :: r
  | [], G, r => by simp [toksL]
  | A :: As, G, r => by
    rw [toksL, List.reverse_append, foldl_evalStep_append, foldl_evalStep_toksL σ As G r,
      foldl_evalStep_toks σ A]
    simp
end

/-- The truth value is read off the stack after the pass. -/
theorem eval_eq_foldl (σ : W → Bool) (A : Formula W) :
    A.eval σ = (((toks A).reverse.foldl (evalStep σ) [[]]).headD []).headD false := by
  rw [foldl_evalStep_toks]
  rfl

/-- Every step adds at most ten symbols to the word of the stack. -/
theorem len_evalStep_le (σ : W → Bool) (st : List (List Bool)) (t : Tok W) :
    len (evalStep σ st t) ≤ len st + 10 := by
  rcases t with v | _ | u | _
  · rcases st with _ | ⟨F, r⟩
    · simp [evalStep, len_cons, len_nil, len_bool]
    · simp [evalStep, len_cons, len_bool]; omega
  · rcases st with _ | ⟨_ | ⟨b, F⟩, r⟩
    · simp [evalStep, len_cons, len_nil, len_bool]
    · simp [evalStep, len_cons, len_nil, len_bool]; omega
    · simp [evalStep, len_cons, len_bool]
  · rcases st with _ | ⟨F, _ | ⟨G, r⟩⟩
    · simp [evalStep, len_cons, len_nil, len_bool]
    · simp [evalStep, len_cons, len_nil, len_bool]
    · simp [evalStep, len_cons, len_bool]; omega
  · simp [evalStep, len_cons, len_nil]; omega

variable [Enc W] {α : Type} [Enc α]

/-- The step is polynomial-time if the assignment is. -/
theorem polyT_evalStep {σ : α → W → Bool} (hσ : PolyT fun p : α × W => σ p.1 p.2) :
    PolyT (fun p : α × List (List Bool) × Tok W => evalStep (σ p.1) p.2.1 p.2.2) := by
  have hv : PolyT (fun q : (α × List (List Bool) × Tok W) × W => σ q.1.1 q.2) :=
    PolyT.comp (g := fun q : (α × List (List Bool) × Tok W) × W => (q.1.1, q.2)) hσ
      (by fun_prop)
  unfold evalStep
  fun_prop

/-- **Field `eval`**: the truth value of a formula under an assignment that may depend on the
input is polynomial-time. -/
@[blueprint "uni:bridge-formula-eval"
  (statement := /-- In the bridge model: if $(x,v)\mapsto\sigma_x(v)$ (a truth value) and
    $x\mapsto C_x$ (a formula) are polynomial-time, then so is $x\mapsto\sigma_x(C_x)$. The
    machine makes one pass over the token word of $C_x$ from right to left with a stack of
    frames of truth values: a closing bracket opens a frame, a variable $v$ puts
    $\sigma_x(v)$ on the top frame, a negation flips the top value, and a threshold
    $\langle j\rangle$ replaces the top frame by the value ``at least $j$ of its entries are
    true'' on the frame below. Every step adds a bounded number of symbols to the stack. -/)]
theorem polyT_eval {σ : α → W → Bool} {C : α → Formula W}
    (hσ : PolyT fun p : α × W => σ p.1 p.2) (hC : PolyT C) :
    PolyT (fun x => (C x).eval (σ x)) := by
  have h : PolyT (fun x => (toks (C x)).reverse.foldl (evalStep (σ x)) [[]]) :=
    PolyT.foldl_add (g := fun x st t => evalStep (σ x) st t) (PolyT.reverse (polyT_toks hC))
      (PolyT.const _) (polyT_evalStep hσ)
      ⟨fun _ => 10, PB.const 10, fun x c e _ => len_evalStep_le (σ x) c e⟩
  exact (PolyT.headD (PolyT.headD h (PolyT.const [])) (PolyT.const false)).congr fun x =>
    (eval_eq_foldl (σ x) (C x)).symm

end Eval

end Bridge

end TC0SubExp
