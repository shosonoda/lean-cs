import TC0SubExp.Uniform.Pilot.CertFOModel
import TC0SubExp.Uniform.Pilot.BridgeFormulaInstance
import TC0SubExp.ToTuring.Lib.Int

/-!
# First-order expressions on the machine (stage U4, part P1)

The machine model (`Bridge.formulaModel`) writes a formula as its token word (`Bridge.toks`).
A first-order expression is written as the token word of a formula over the *leaves*
`ℤ ⊕ (List W × List ℤ)` (a constant, or a table term with its variables and its values):
`Bridge.exprFormula` sends a constant and a table term to a variable, and `-a`, `a + b`,
`a * b`, `Σ es`, `Π es` to thresholds with the indices `0, …, 4` over the translated arguments.
This translation is injective, so equality of expressions is equality of token words
(`Bridge.instEqTFExpr`), and the destructor reuses the splitter of `Pilot/BridgeFormulaDest.lean`
(`Bridge.destW`): the head token gives the kind, the splitter the arguments.

* `Bridge.polyT_exprDest`, `Bridge.polyT_exprOfShape`: the fields `exprDest` and `exprOfShape`
  of `PolyTimeCertFOModel` (`Pilot/CertFOModel.lean`) on the machine.
-/

-- The decidable equality of lists of tokens over leaves is a large instance problem.
set_option synthInstance.maxSize 1000

namespace TC0SubExp

open Groundwork Formula CertFO
open Groundwork.PolyT (EqT)

namespace Bridge

/-- The leaves of an expression: a constant, or a table term (variables and values). -/
abbrev ELeaf (W : Type) : Type := ℤ ⊕ (List W × List ℤ)

mutual
/-- The formula over leaves of a first-order expression (the operations become thresholds
with the indices `0` to `4`). -/
def exprFormula {W : Type} : FExpr W → Formula (ELeaf W)
  | .const c => .var (.inl c)
  | .tab xs vals => .var (.inr (xs, vals))
  | .neg a => .thr 0 [exprFormula a]
  | .add a b => .thr 1 [exprFormula a, exprFormula b]
  | .mul a b => .thr 2 [exprFormula a, exprFormula b]
  | .sum es => .thr 3 (exprFormulaL es)
  | .prod es => .thr 4 (exprFormulaL es)
/-- The formulas of a list of expressions. -/
def exprFormulaL {W : Type} : List (FExpr W) → List (Formula (ELeaf W))
  | [] => []
  | e :: es => exprFormula e :: exprFormulaL es
end

variable {W : Type}

theorem exprFormulaL_eq_map (es : List (FExpr W)) : exprFormulaL es = es.map exprFormula := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [exprFormulaL, ih]; rfl

theorem map_inj_of_mem {β γ : Type} {f : β → γ} :
    ∀ {l l' : List β}, (∀ b ∈ l, ∀ b', f b = f b' → b = b') → l.map f = l'.map f → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | b :: l, b' :: l', H, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [H b List.mem_cons_self b' h.1,
      map_inj_of_mem (fun c hc => H c (List.mem_cons_of_mem _ hc)) h.2]

/-- The translation to formulas over leaves is injective. -/
theorem exprFormula_injective : Function.Injective (exprFormula (W := W)) := by
  intro e
  induction e with
  | const c => intro e' h; cases e' <;> simp_all [exprFormula]
  | tab xs vals => intro e' h; cases e' <;> simp_all [exprFormula]
  | neg a ih =>
    intro e' h
    cases e' with
    | neg a' => rw [ih (by simpa [exprFormula] using h)]
    | _ => simp [exprFormula] at h
  | add a b iha ihb =>
    intro e' h
    cases e' with
    | add a' b' =>
      have h' : exprFormula a = exprFormula a' ∧ exprFormula b = exprFormula b' := by
        simpa [exprFormula] using h
      rw [iha h'.1, ihb h'.2]
    | _ => simp [exprFormula] at h
  | mul a b iha ihb =>
    intro e' h
    cases e' with
    | mul a' b' =>
      have h' : exprFormula a = exprFormula a' ∧ exprFormula b = exprFormula b' := by
        simpa [exprFormula] using h
      rw [iha h'.1, ihb h'.2]
    | _ => simp [exprFormula] at h
  | sum es ih =>
    intro e' h
    cases e' with
    | sum es' =>
      have h' : es.map exprFormula = es'.map exprFormula := by
        simpa [exprFormula, exprFormulaL_eq_map] using h
      rw [map_inj_of_mem (fun e he e' h' => ih e he h') h']
    | _ => simp [exprFormula] at h
  | prod es ih =>
    intro e' h
    cases e' with
    | prod es' =>
      have h' : es.map exprFormula = es'.map exprFormula := by
        simpa [exprFormula, exprFormulaL_eq_map] using h
      rw [map_inj_of_mem (fun e he e' h' => ih e he h') h']
    | _ => simp [exprFormula] at h

/-- A first-order expression is encoded as the token word of its formula over leaves. -/
@[blueprint "uni:bridge-enc-fexpr"
  (statement := /-- In the bridge model a first-order expression is encoded as the token word
    of a formula over the leaves ``integer constant, or table term'': constants and table
    terms are variables, $-a$, $a+b$, $a\cdot b$, $\sum$, $\prod$ are thresholds with the
    indices $0,\dots,4$. -/)]
instance instEncFExpr [Enc W] : Enc (FExpr W) := ⟨fun e => Enc.toV (exprFormula e)⟩

section Enc

variable [Enc W]


theorem toV_fexpr (e : FExpr W) : Enc.toV e = Enc.toV (toks (exprFormula e)) := rfl

theorem toV_map_exprFormula (es : List (FExpr W)) :
    Enc.toV (es.map fun e => toks (exprFormula e)) = Enc.toV es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change TM.V.cons (Enc.toV (toks (exprFormula e)))
        (Enc.toV (es.map fun e => toks (exprFormula e))) =
      TM.V.cons (Enc.toV e) (Enc.toV es)
    rw [ih]; rfl

/-- Equality of expressions is equality of token words. -/
instance instEqTFExpr [DecidableEq W] [EqT W] : EqT (FExpr W) := by
  have h1 : PolyT (fun p : FExpr W × FExpr W => toks (exprFormula p.1)) :=
    PolyT.of_wd (PolyT.fst (f := fun p : FExpr W × FExpr W => p) PolyT.id') id (fun _ => rfl)
      (fun _ => rfl)
  have h2 : PolyT (fun p : FExpr W × FExpr W => toks (exprFormula p.2)) :=
    PolyT.of_wd (PolyT.snd (f := fun p : FExpr W × FExpr W => p) PolyT.id') id (fun _ => rfl)
      (fun _ => rfl)
  exact ⟨(PolyT.decide_eq h1 h2).congr fun p =>
    decide_eq_decide.2 ⟨fun h => exprFormula_injective (toks_injective h),
      fun h => by rw [h]⟩⟩

end Enc

/-! ### Shapes over token words -/

/-- The shape of an expression with token words in place of the subexpressions. -/
abbrev TokShape (W : Type) : Type :=
  ℤ ⊕ (List W × List ℤ) ⊕ List (Tok (ELeaf W)) ⊕ (List (Tok (ELeaf W)) × List (Tok (ELeaf W))) ⊕
    (List (Tok (ELeaf W)) × List (Tok (ELeaf W))) ⊕ List (List (Tok (ELeaf W))) ⊕
    List (List (Tok (ELeaf W)))

/-- The token word of an expression. -/
abbrev etoks (e : FExpr W) : List (Tok (ELeaf W)) := toks (exprFormula e)

/-- The shape of an expression with its subexpressions written as token words. -/
def shapeT : FExpr.Shape W → TokShape W
  | .inl c => .inl c
  | .inr (.inl q) => .inr (.inl q)
  | .inr (.inr (.inl a)) => .inr (.inr (.inl (etoks a)))
  | .inr (.inr (.inr (.inl q))) => .inr (.inr (.inr (.inl (etoks q.1, etoks q.2))))
  | .inr (.inr (.inr (.inr (.inl q)))) => .inr (.inr (.inr (.inr (.inl (etoks q.1, etoks q.2)))))
  | .inr (.inr (.inr (.inr (.inr (.inl es))))) =>
    .inr (.inr (.inr (.inr (.inr (.inl (es.map etoks))))))
  | .inr (.inr (.inr (.inr (.inr (.inr es))))) =>
    .inr (.inr (.inr (.inr (.inr (.inr (es.map etoks))))))

theorem wd_shapeT [Enc W] (s : FExpr.Shape W) : wd (shapeT s) = wd s := by
  rcases s with c | q | a | q | q | es | es
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrArg TM.code (by
      change TM.V.cons _ (TM.V.cons _ (TM.V.cons _ (TM.V.cons _ (TM.V.cons _
        (TM.V.cons _ (Enc.toV (es.map etoks))))))) = TM.V.cons _ (TM.V.cons _ (TM.V.cons _
        (TM.V.cons _ (TM.V.cons _ (TM.V.cons _ (Enc.toV es))))))
      rw [toV_map_exprFormula])
  · exact congrArg TM.code (by
      change TM.V.cons _ (TM.V.cons _ (TM.V.cons _ (TM.V.cons _ (TM.V.cons _
        (TM.V.cons _ (Enc.toV (es.map etoks))))))) = TM.V.cons _ (TM.V.cons _ (TM.V.cons _
        (TM.V.cons _ (TM.V.cons _ (TM.V.cons _ (Enc.toV es))))))
      rw [toV_map_exprFormula])

/-- The kind of a threshold token (`0` to `4`) and the token words of its arguments, as a
shape. Only the values at the token words of expressions matter. -/
def argsT (u : List Unit) (ws : List (List (Tok (ELeaf W)))) : TokShape W :=
  bif u.isEmpty then .inr (.inr (.inl (ws.headD []))) else
  bif u.tail.isEmpty then .inr (.inr (.inr (.inl (ws.headD [], ws.tail.headD [])))) else
  bif u.tail.tail.isEmpty then .inr (.inr (.inr (.inr (.inl (ws.headD [], ws.tail.headD []))))) else
  bif u.tail.tail.tail.isEmpty then .inr (.inr (.inr (.inr (.inr (.inl ws))))) else
  .inr (.inr (.inr (.inr (.inr (.inr ws)))))

/-- The shape read off a token word: the head token, then the splitter. -/
def destT (w : List (Tok (ELeaf W))) : TokShape W :=
  Sum.elim (fun v => Sum.elim (fun c => .inl c) (fun q => .inr (.inl q)) v)
    (fun o => Sum.elim (fun _ => .inl 0) (fun p => argsT p.1 p.2) o) (destW w)

theorem destT_etoks (e : FExpr W) : destT (etoks e) = shapeT e.dest := by
  have hs : ∀ (j : ℕ) (As : List (Formula (ELeaf W))),
      destW (toks (.thr j As)) = .inr (.inr (List.replicate j (), As.map toks)) := by
    intro j As
    have h : (toksL As ++ [Tok.close]).reverse.tail.reverse = toksL As := by simp
    simp only [destW, toks, List.headD_cons, List.tail_cons, h, splitArgs_toksL]
    rfl
  cases e with
  | const c => rfl
  | tab xs vals => rfl
  | neg a => simp [destT, etoks, exprFormula, hs, argsT, shapeT, FExpr.dest]
  | add a b => simp [destT, etoks, exprFormula, hs, argsT, shapeT, FExpr.dest]
  | mul a b => simp [destT, etoks, exprFormula, hs, argsT, shapeT, FExpr.dest]
  | sum es =>
    simp [destT, etoks, exprFormula, exprFormulaL_eq_map, hs, argsT, shapeT, FExpr.dest,
      Function.comp_def]
  | prod es =>
    simp [destT, etoks, exprFormula, exprFormulaL_eq_map, hs, argsT, shapeT, FExpr.dest,
      Function.comp_def]

/-- The token of a threshold of index `k` (the kind of an operation). -/
abbrev openT (k : ℕ) : Tok (ELeaf W) := .inr (.inr (.inl (List.replicate k ())))

/-- The token word of the expression of a shape, from the token words of its parts. -/
def mkT (s : TokShape W) : List (Tok (ELeaf W)) :=
  Sum.elim (fun c => [.inl (.inl c)]) (Sum.elim (fun q => [.inl (.inr q)])
    (Sum.elim (fun w => openT 0 :: (w ++ [Tok.close]))
    (Sum.elim (fun q => openT 1 :: (q.1 ++ q.2 ++ [Tok.close]))
    (Sum.elim (fun q => openT 2 :: (q.1 ++ q.2 ++ [Tok.close]))
    (Sum.elim (fun ws => openT 3 :: (ws.flatten ++ [Tok.close]))
      (fun ws => openT 4 :: (ws.flatten ++ [Tok.close]))))))) s

theorem mkT_shapeT (s : FExpr.Shape W) : mkT (shapeT s) = etoks (FExpr.ofShape s) := by
  rcases s with c | q | a | q | q | es | es
  · rfl
  · rfl
  · simp [mkT, shapeT, FExpr.ofShape, etoks, exprFormula, toks, toksL]
  · simp [mkT, shapeT, FExpr.ofShape, etoks, exprFormula, toks, toksL]
  · simp [mkT, shapeT, FExpr.ofShape, etoks, exprFormula, toks, toksL]
  · simp [mkT, shapeT, FExpr.ofShape, etoks, exprFormula, exprFormulaL_eq_map, toks,
      toksL_eq_flatten, Function.comp_def]
  · simp [mkT, shapeT, FExpr.ofShape, etoks, exprFormula, exprFormulaL_eq_map, toks,
      toksL_eq_flatten, Function.comp_def]

/-! ### The two fields on the machine -/

section Machine

variable [Enc W]

theorem polyT_destT : PolyT (destT : List (Tok (ELeaf W)) → TokShape W) := by
  unfold destT argsT
  have h := polyT_destW (W := ELeaf W)
  fun_prop

theorem polyT_mkT : PolyT (mkT : TokShape W → List (Tok (ELeaf W))) := by
  unfold mkT
  fun_prop

/-- **Field `exprDest` on the machine**: the head token and the splitter. -/
@[blueprint "uni:bridge-expr-dest"
  (statement := /-- In the bridge model the shape of a first-order expression (its kind and
    its arguments) is polynomial-time: read the head token of its token word; for an
    operation split the rest without its closing bracket into the words of the arguments. -/)]
theorem polyT_exprDest : PolyT (FExpr.dest : FExpr W → FExpr.Shape W) :=
  PolyT.of_wd polyT_destT etoks (fun _ => rfl) fun e => by
    rw [destT_etoks, wd_shapeT]

/-- **Field `exprOfShape` on the machine**: concatenation of token words. -/
@[blueprint "uni:bridge-expr-of-shape"
  (statement := /-- In the bridge model the expression of a shape is polynomial-time: write
    the token of the kind, the token words of the arguments and the closing bracket. -/)]
theorem polyT_exprOfShape : PolyT (FExpr.ofShape : FExpr.Shape W → FExpr W) :=
  PolyT.of_wd polyT_mkT shapeT (fun s => wd_shapeT s) fun s => by
    rw [mkT_shapeT]
    rfl

end Machine

end Bridge

end TC0SubExp
