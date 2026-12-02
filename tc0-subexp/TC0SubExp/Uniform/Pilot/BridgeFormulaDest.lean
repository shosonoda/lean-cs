import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Pilot.BridgeInstance

/-!
# The head and the subformulas of a formula on the machine (stage U3, part M, agent Ma)

Two fields of `PolyTimeFormulaModel` (`Pilot/FormulaModel.lean`) at the machine model of
`Pilot/BridgeInstance.lean`, where a formula is its token word in prefix form
(`Bridge.toks`). Both come from one fold over a token word, the **splitter** `Bridge.splitArgs`:
its state is a counter of open brackets (a list of units), the word of the formula being read,
and the list of the words read so far; a word is finished when a variable or a closing bracket
brings the counter back to zero.

* `Bridge.splitArgs_toksL`: on the concatenated words of a list of formulas the splitter
  returns the list of their words.
* `Bridge.prefixFormula_toks`: the first word of the splitter, `Bridge.prefixFormula`, is the
  shortest prefix of a word that is the word of a formula.
* `Bridge.polyT_formulaDest`: `Formula.dest` (head token; the rest for a negation; the index
  and the split of the rest without its closing bracket for a threshold).
* `Bridge.polyT_subformulas`: `Formula.subformulas`, the prefix formula of every suffix of the
  token word that does not begin with a closing bracket.
-/

namespace TC0SubExp

open Groundwork Formula

namespace Bridge

section Splitter

variable {W : Type}

/-- The token is a variable. -/
def isVarT : Tok W → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- The token is the head of a threshold. -/
def isThrT : Tok W → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false))

/-- The token is the closing bracket. -/
def isCloseT : Tok W → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) fun _ => true))

/-- The counter of open brackets after a token: one more after the head of a threshold, one
fewer after a closing bracket. -/
def depthStep (d : List Unit) (t : Tok W) : List Unit :=
  bif isThrT t then () :: d else bif isCloseT t then d.tail else d

/-- The state of the splitter: the counter of open brackets, the word being read, the words
read so far. -/
abbrev SplitState (W : Type) : Type := List Unit × List (Tok W) × List (List (Tok W))

/-- One step of the splitter: append the token to the current word; if it is a variable or a
closing bracket and the counter is back to zero, the current word is finished. -/
def splitStep (s : SplitState W) (t : Tok W) : SplitState W :=
  bif (isVarT t || isCloseT t) && (depthStep s.1 t).isEmpty then
    (depthStep s.1 t, [], s.2.2 ++ [s.2.1 ++ [t]])
  else (depthStep s.1 t, s.2.1 ++ [t], s.2.2)

/-- The splitter: the words of the formulas that a token word is made of, read from the
left. -/
@[blueprint "uni:bridge-split-args"
  (statement := /-- The \emph{splitter} reads a word of tokens from the left with a counter
    of open brackets and cuts it after every variable or closing bracket that brings the
    counter back to zero; it returns the list of the finished pieces. -/)]
def splitArgs (w : List (Tok W)) : List (List (Tok W)) :=
  (w.foldl splitStep (([] : List Unit), ([] : List (Tok W)), ([] : List (List (Tok W))))).2.2

/-- The shortest prefix of a word that is the word of a formula (the first piece of the
splitter). -/
def prefixFormula (w : List (Tok W)) : List (Tok W) := (splitArgs w).headD []

theorem splitStep_acc (s : SplitState W) (t : Tok W) :
    splitStep s t = ((splitStep (s.1, s.2.1, []) t).1, (splitStep (s.1, s.2.1, []) t).2.1,
      s.2.2 ++ (splitStep (s.1, s.2.1, []) t).2.2) := by
  unfold splitStep
  cases (isVarT t || isCloseT t) && (depthStep s.1 t).isEmpty <;> simp

theorem foldl_splitStep_acc (r : List (Tok W)) (d : List Unit) (c : List (Tok W))
    (a : List (List (Tok W))) :
    r.foldl splitStep (d, c, a) = ((r.foldl splitStep (d, c, [])).1,
      (r.foldl splitStep (d, c, [])).2.1, a ++ (r.foldl splitStep (d, c, [])).2.2) := by
  induction r generalizing d c a with
  | nil => simp
  | cons t r ih =>
    rw [List.foldl_cons, List.foldl_cons, splitStep_acc]
    dsimp only
    rw [ih, ih (a := (splitStep (d, c, []) t).2.2)]
    simp

/-- Reading the word of a formula: at counter zero it is finished and stored; at a positive
counter it is appended to the current word. -/
theorem foldl_splitStep_toks (A : Formula W) :
    (∀ c a, (toks A).foldl splitStep ([], c, a) = ([], [], a ++ [c ++ toks A])) ∧
    (∀ u d c a, (toks A).foldl splitStep (u :: d, c, a) = (u :: d, c ++ toks A, a)) := by
  induction A with
  | var v =>
    refine ⟨fun c a => ?_, fun u d c a => ?_⟩ <;> rfl
  | neg A ih =>
    refine ⟨fun c a => ?_, fun u d c a => ?_⟩
    · rw [toks, List.foldl_cons]
      exact (ih.1 _ _).trans (by simp)
    · rw [toks, List.foldl_cons]
      exact (ih.2 _ _ _ _).trans (by simp)
  | thr j As ih =>
    have hL : ∀ u d c a, (toksL As).foldl splitStep (u :: d, c, a) =
        (u :: d, c ++ toksL As, a) := by
      clear j
      induction As with
      | nil => intro u d c a; simp [toksL]
      | cons B Bs ihB =>
        intro u d c a
        rw [toksL, List.foldl_append, (ih B List.mem_cons_self).2,
          ihB fun C hC => ih C (List.mem_cons_of_mem _ hC)]
        simp
    have hT : ∀ (d : List Unit) c a, (toks (thr j As)).foldl splitStep (d, c, a) =
        [Tok.close].foldl splitStep (() :: d, c ++ [.inr (.inr (.inl (List.replicate j ())))] ++
          toksL As, a) := by
      intro d c a
      rw [toks, List.foldl_cons, List.foldl_append]
      exact congrArg (fun s => [Tok.close].foldl splitStep s) (hL _ _ _ _)
    refine ⟨fun c a => ?_, fun u d c a => ?_⟩
    · rw [hT]; simp [toks, splitStep, depthStep, isVarT, isCloseT, isThrT]
    · rw [hT]; simp [toks, splitStep, depthStep, isVarT, isCloseT, isThrT]

theorem foldl_splitStep_toksL (As : List (Formula W)) (a : List (List (Tok W))) :
    (toksL As).foldl splitStep ([], [], a) = ([], [], a ++ As.map toks) := by
  induction As generalizing a with
  | nil => simp [toksL]
  | cons A As ih =>
    rw [toksL, List.foldl_append, (foldl_splitStep_toks A).1, ih]
    simp

/-- **The splitter on the words of a list of formulas** returns their words. -/
@[blueprint "uni:bridge-split-args-toks"
  (statement := /-- On the concatenation $\mathrm{tok}(A_1)\cdots\mathrm{tok}(A_m)$ of the
    token words of formulas, the splitter returns $(\mathrm{tok}(A_1),\dots,
    \mathrm{tok}(A_m))$. -/)]
theorem splitArgs_toksL (As : List (Formula W)) : splitArgs (toksL As) = As.map toks := by
  rw [splitArgs, foldl_splitStep_toksL, List.nil_append]

/-- **The prefix parser.** The shortest prefix of `toks A ++ r` that is the word of a formula
is `toks A`. -/
@[blueprint "uni:bridge-prefix-formula"
  (statement := /-- For every formula $A$ and every word of tokens $r$, the first piece of the
    splitter on $\mathrm{tok}(A)\,r$ is $\mathrm{tok}(A)$. -/)]
theorem prefixFormula_toks (A : Formula W) (r : List (Tok W)) :
    prefixFormula (toks A ++ r) = toks A := by
  rw [prefixFormula, splitArgs, List.foldl_append, (foldl_splitStep_toks A).1,
    foldl_splitStep_acc]
  rfl

/-- A suffix of a token word at which a subformula occurrence starts: it is not empty and does
not begin with a closing bracket. -/
def startsFormula (w : List (Tok W)) : Bool := !w.isEmpty && !isCloseT (w.headD Tok.close)

/-- The words of the subformula occurrences, read off the token word: the prefix formula of
every suffix that does not begin with a closing bracket. -/
def subWords (w : List (Tok W)) : List (List (Tok W)) :=
  (w.tails.filter startsFormula).map prefixFormula

theorem subWords_cons (t : Tok W) (w : List (Tok W)) :
    subWords (t :: w) = (bif isCloseT t then [] else [prefixFormula (t :: w)]) ++ subWords w := by
  unfold subWords
  rw [List.tails_cons, List.filter_cons]
  cases h : isCloseT t <;> simp [startsFormula, h]

/-- The words of the subformula occurrences of a formula, read off its token word followed by
anything. -/
theorem subWords_toks (A : Formula W) (r : List (Tok W)) :
    subWords (toks A ++ r) = A.subformulas.map toks ++ subWords r := by
  induction A generalizing r with
  | var v =>
    have h := prefixFormula_toks (var v) r
    rw [toks, List.singleton_append] at h
    rw [toks, List.singleton_append, subWords_cons, subformulas_var, h]
    rfl
  | neg A ih =>
    have h := prefixFormula_toks (neg A) r
    rw [toks, List.cons_append] at h
    rw [toks, List.cons_append, subWords_cons, ih, subformulas_neg, h]
    rfl
  | thr j As ih =>
    have h := prefixFormula_toks (thr j As) r
    have hL : ∀ r', subWords (toksL As ++ r') =
        (As.flatMap subformulas).map toks ++ subWords r' := by
      clear h
      induction As with
      | nil => intro r'; rfl
      | cons B Bs ihB =>
        intro r'
        rw [toksL, List.append_assoc, ih B List.mem_cons_self,
          ihB fun C hC => ih C (List.mem_cons_of_mem _ hC), List.flatMap_cons, List.map_append,
          List.append_assoc]
    rw [toks, List.cons_append, List.append_assoc, List.singleton_append] at h
    rw [toks, List.cons_append, subWords_cons, List.append_assoc, hL, List.singleton_append,
      subWords_cons, subformulas_thr, h]
    simp [isCloseT, toks]

end Splitter

/-! ### The splitter is polynomial-time -/

section Machine

variable {α W : Type} [Enc α] [Enc W]

@[fun_prop] theorem polyT_isVarT {t : α → Tok W} (ht : PolyT t) :
    PolyT (fun x => isVarT (t x)) := by
  unfold isVarT; fun_prop

@[fun_prop] theorem polyT_isThrT {t : α → Tok W} (ht : PolyT t) :
    PolyT (fun x => isThrT (t x)) := by
  unfold isThrT; fun_prop

@[fun_prop] theorem polyT_isCloseT {t : α → Tok W} (ht : PolyT t) :
    PolyT (fun x => isCloseT (t x)) := by
  unfold isCloseT; fun_prop

@[fun_prop] theorem polyT_depthStep {d : α → List Unit} {t : α → Tok W} (hd : PolyT d)
    (ht : PolyT t) : PolyT (fun x => depthStep (d x) (t x)) := by
  unfold depthStep; fun_prop

@[fun_prop] theorem polyT_splitStep {s : α → SplitState W} {t : α → Tok W} (hs : PolyT s)
    (ht : PolyT t) : PolyT (fun x => splitStep (s x) (t x)) := by
  unfold splitStep; fun_prop

omit [Enc W] in
theorem len_depthStep (d : List Unit) (t : Tok W) : len (depthStep d t) ≤ len d + 4 := by
  unfold depthStep
  cases isThrT t
  · cases isCloseT t
    · simp
    · cases d with
      | nil => simp
      | cons u r => simp only [Bool.cond_false, Bool.cond_true, List.tail_cons, len_cons]; omega
  · simp only [Bool.cond_true, len_cons, len_unit]; omega

/-- Appending one element adds its length and two. -/
theorem len_concat_one {β : Type} [Enc β] (l : List β) (b : β) :
    len (l ++ [b]) = len l + len b + 2 := by
  have h := len_append l [b]
  rw [len_cons, len_nil] at h
  omega

/-- One step of the splitter adds at most the length of the token and a constant. -/
theorem len_splitStep (s : SplitState W) (t : Tok W) :
    len (splitStep s t) ≤ len s + len t + 12 := by
  have hd := len_depthStep s.1 t
  obtain ⟨d, c, a⟩ := s
  unfold splitStep
  cases (isVarT t || isCloseT t) && (depthStep d t).isEmpty
  · simp only [Bool.cond_false, len_pair, len_concat_one] at hd ⊢; omega
  · simp only [Bool.cond_true, len_pair, len_concat_one, len_nil] at hd ⊢
    have := two_le_len_list c
    omega

/-- **The splitter is polynomial-time**: one fold over the word. -/
@[fun_prop] theorem polyT_splitArgs {w : α → List (Tok W)} (hw : PolyT w) :
    PolyT (fun x => splitArgs (w x)) := by
  obtain ⟨-, tw, htw, -, -, hlw⟩ := hw.elim
  have h : PolyT (fun x => (w x).foldl (fun s t => splitStep s t)
      (([] : List Unit), ([] : List (Tok W)), ([] : List (List (Tok W))))) :=
    PolyT.foldl_add (g := fun _ s t => splitStep s t) hw (PolyT.const _) (by fun_prop)
      ⟨fun n => tw n + 12, htw.add (PB.const 12), fun x s t ht => by
        have h1 := len_splitStep s t
        have h2 : len t ≤ len (w x) := len_le_of_mem ht
        have h3 := hlw x
        dsimp only
        omega⟩
  exact PolyT.snd (PolyT.snd h)

@[fun_prop] theorem polyT_prefixFormula {w : α → List (Tok W)} (hw : PolyT w) :
    PolyT (fun x => prefixFormula (w x)) := by
  unfold prefixFormula
  exact PolyT.headD (polyT_splitArgs hw) (PolyT.const [])

@[fun_prop] theorem polyT_startsFormula {w : α → List (Tok W)} (hw : PolyT w) :
    PolyT (fun x => startsFormula (w x)) := by
  unfold startsFormula; fun_prop

omit [Enc W] in
theorem subWords_toks_eq (C : Formula W) : subWords (toks C) = C.subformulas.map toks := by
  have h := subWords_toks C []
  have h0 : subWords ([] : List (Tok W)) = [] := rfl
  rw [List.append_nil] at h
  rw [h, h0, List.append_nil]

/-- **Field `subformulas` of `PolyTimeFormulaModel` on the machine.** The token words of the
subformula occurrences are the prefix formulas of the suffixes of the token word that do not
begin with a closing bracket. -/
@[blueprint "uni:bridge-subformulas"
  (statement := /-- In the bridge model the map $C\mapsto\mathrm{sub}(C)$ (the subformula
    occurrences in pre-order) is polynomial-time: the token word of the $i$-th occurrence is
    the shortest prefix that is the word of a formula of the $i$-th suffix of
    $\mathrm{tok}(C)$ that does not begin with a closing bracket. -/)]
theorem polyT_subformulas : PolyT (Formula.subformulas : Formula W → List (Formula W)) := by
  have hT : PolyT (fun C : Formula W => (toks C).tails) := list_tails (polyT_toks PolyT.id')
  have h : PolyT (fun C : Formula W => subWords (toks C)) :=
    PolyT.map (f := fun _ s => prefixFormula s) (by fun_prop)
      (PolyT.filter (f := fun _ s => startsFormula s) (by fun_prop) hT)
  refine PolyT.of_wd h id (fun _ => rfl) (fun C => ?_)
  rw [id, subWords_toks_eq]
  exact congrArg TM.code (toV_map_toks C.subformulas).symm

/-- The head of a formula, read off its token word: by the first token a variable; the rest
for a negation; the index and the split of the rest without its last token for a threshold. -/
def destW (w : List (Tok W)) : W ⊕ (List (Tok W) ⊕ (List Unit × List (List (Tok W)))) :=
  Sum.elim (fun v => .inl v)
    (fun o => Sum.elim (fun _ => .inr (.inl w.tail))
      (fun o' => Sum.elim (fun u => .inr (.inr (u, splitArgs w.tail.reverse.tail.reverse)))
        (fun _ => .inr (.inl [])) o') o) (w.headD Tok.close)

/-- The head read off the token word is polynomial-time (nested case distinctions). -/
theorem polyT_destW : PolyT (destW : List (Tok W) → _) := by
  unfold destW
  fun_prop

/-- **Field `formulaDest` of `PolyTimeFormulaModel` on the machine** (numbers in unary). -/
@[blueprint "uni:bridge-formula-dest"
  (statement := /-- In the bridge model the head of a formula (its variable, the argument of a
    negation, or the index in unary and the list of the arguments of a threshold) is
    polynomial-time: read the first token; for a threshold split the rest of the token word
    without its closing bracket. -/)]
theorem polyT_formulaDest :
    @PolyT (Formula W) (W ⊕ (Formula W ⊕ (ℕ × List (Formula W)))) _
      (letI : Enc ℕ := unaryEnc; inferInstance) Formula.dest := by
  let : Enc ℕ := unaryEnc
  refine PolyT.of_wd polyT_destW toks (fun _ => rfl) (fun C => ?_)
  cases C with
  | var v => rfl
  | neg A => rfl
  | thr j As =>
    have h : (toksL As ++ [Tok.close]).reverse.tail.reverse = toksL As := by simp
    simp only [destW, toks, List.headD_cons, List.tail_cons, h, splitArgs_toksL]
    exact congrArg TM.code (by
      change TM.V.cons _ (TM.V.cons _ (TM.V.cons _ (Enc.toV As))) =
        TM.V.cons _ (TM.V.cons _ (TM.V.cons _ (Enc.toV (As.map toks))))
      rw [toV_map_toks]
      rfl)

end Machine

end Bridge

end TC0SubExp
