import TC0SubExp.Uniform.Pilot.TargetReduction
import TC0SubExp.Uniform.Pilot.BridgeInstance
import TC0SubExp.Proof.Substitution

/-!
# The output word of the uniformity theorem from the words of the bridge (stage U1a, part D)

The certificates of the generators are statements about the encodings of the bridge model
(`Bridge.model`, `BridgeInstance.lean`): a formula is the list of its tokens (`Bridge.toks`),
a sequent a pair of lists, a list of lines a list. The uniformity theorem
(`TC0SubExp/Uniform/Defs.lean`) fixes other words: tokens of four bits, indices in binary. This
file proves that the translation is a **certified polynomial-time function**, token by token:

* `printProof ix π`: the output word of a list of lines over any type `W` of variables with a
  numbering `ix : W → ℕ`, computed from the token words of the bridge (`printTok`: one token of
  the bridge becomes a short word of bits);
* `printProof_eq`: it is the output word (`encProofW ix π`, which for `W = Fin n` and
  `ix = Fin.val` is `encProof π` of the statement: `encProofW_val`);
* `polyT_printProof`: if the numbering is polynomial-time (into numbers in binary), then
  `x ↦ printProof ix (π x)` is polynomial-time whenever `π` is;
* `uniformMainTheorem_of_generator`: **the reduction for a generator in the bridge model.** Let
  `e` and `G` be polynomial-time in the bridge model (`PolyTime`, the interface of the
  certificates), `G` from the input word and a pad to lists of sequents over numbered variables
  (`PTK.Derivation ℕ`, a variable is its index), such that on the word of an unsatisfiable CNF
  `F`, with a pad of `2 ^ e` units, `G` returns the lines of a refutation of `F` of depth at
  most `4546`, and `2 ^ e` is below the two bounds. Then `UniformMainTheorem` holds.

So what remains for the uniformity theorem is the generator `G` itself, as a function of the
**raw input word** (it has to parse the word of the CNF) and the pad, with its certificate in
the abstract model.
-/

namespace TC0SubExp

namespace Uniform

open Groundwork Formula

/-! ### The output word over any type of variables with a numbering -/

section Words

variable {W : Type} (ix : W → ℕ)

mutual
/-- The word of a formula over variables numbered by `ix` (as `encFormula`, which is the case
`W = Fin n`, `ix = Fin.val`). -/
def encFormulaW : Formula W → List Tok
  | .var v => Tok.var :: encNat (ix v)
  | .neg A => Tok.neg :: encFormulaW A
  | .thr j As => Tok.thr :: (encNat j ++ Tok.open :: (encFormulasW As ++ [Tok.close]))
/-- The words of the formulas of a list, one after the other. -/
def encFormulasW : List (Formula W) → List Tok
  | [] => []
  | A :: As => encFormulaW A ++ encFormulasW As
end

/-- The word of a sequent over variables numbered by `ix`. -/
def encSequentW (S : Sequent W) : List Tok :=
  encFormulasW ix S.ante ++ Tok.arrow :: (encFormulasW ix S.succ ++ [Tok.line])

/-- The output word of a list of lines over variables numbered by `ix`. -/
@[blueprint "uni:enc-proof-w"
  (statement := /-- For a type $W$ of variables with a numbering
    $\mathrm{ix}\colon W\to\mathbb N$, the \emph{output word} of a list of sequents over $W$ is
    defined as for $W=\{0,\dots,n-1\}$, the variable $v$ being written as the number
    $\mathrm{ix}(v)$. For the variables $x_0,\dots,x_{n-1}$ of a CNF and
    $\mathrm{ix}(x_i)=i$ it is the output word of the uniformity theorem; it does not change
    when every variable $v$ is replaced by the variable $\mathrm{ix}(v)$ over $\mathbb N$. -/)]
def encProofW (π : PTK.Derivation W) : List Bool := bitsOf (π.flatMap (encSequentW ix))

end Words

mutual
theorem encFormulaW_val {n : ℕ} : ∀ A : Formula (Fin n), encFormulaW Fin.val A = encFormula A
  | .var v => by rw [encFormulaW, encFormula]
  | .neg A => by rw [encFormulaW, encFormula, encFormulaW_val A]
  | .thr j As => by rw [encFormulaW, encFormula, encFormulasW_val As]
theorem encFormulasW_val {n : ℕ} :
    ∀ As : List (Formula (Fin n)), encFormulasW Fin.val As = encFormulas As
  | [] => by rw [encFormulasW, encFormulas]
  | A :: As => by rw [encFormulasW, encFormulas, encFormulaW_val A, encFormulasW_val As]
end

/-- For the variables of a CNF, numbered by their indices, `encProofW` is the output word of the
statement. -/
theorem encProofW_val {n : ℕ} (π : PTK.Derivation (Fin n)) : encProofW Fin.val π = encProof π := by
  have h : encSequentW (Fin.val (n := n)) = encSequent := funext fun S => by
    rw [encSequentW, encSequent, encFormulasW_val, encFormulasW_val]
  rw [encProofW, encProof, h]

section Erase

variable {W : Type} (ix : W → ℕ)

mutual
theorem encFormulaW_subst : ∀ A : Formula W,
    encFormulaW id (A.subst fun v => Formula.var (ix v)) = encFormulaW ix A
  | .var v => by rw [Formula.subst, encFormulaW, encFormulaW]; rfl
  | .neg A => by rw [Formula.subst, encFormulaW, encFormulaW, encFormulaW_subst A]
  | .thr j As => by rw [Formula.subst, encFormulaW, encFormulaW, encFormulasW_subst As]
theorem encFormulasW_subst : ∀ As : List (Formula W),
    encFormulasW id (Formula.substList (fun v => Formula.var (ix v)) As) = encFormulasW ix As
  | [] => by rw [Formula.substList, encFormulasW, encFormulasW]
  | A :: As => by
    rw [Formula.substList, encFormulasW, encFormulasW, encFormulaW_subst A,
      encFormulasW_subst As]
end

theorem encFormulasW_map_subst (As : List (Formula W)) :
    encFormulasW id (As.map (Formula.subst fun v => Formula.var (ix v))) = encFormulasW ix As := by
  induction As with
  | nil => rw [List.map_nil, encFormulasW, encFormulasW]
  | cons A As ih => rw [List.map_cons, encFormulasW, encFormulasW, encFormulaW_subst, ih]

/-- **Erasure of the variables.** Replacing every variable by its number (a variable over `ℕ`)
does not change the output word. -/
theorem encProofW_map_subst (π : PTK.Derivation W) :
    encProofW id (π.map (Sequent.subst fun v => Formula.var (ix v))) = encProofW ix π := by
  have h : ∀ S : Sequent W,
      encSequentW id (S.subst fun v => Formula.var (ix v)) = encSequentW ix S := fun S => by
    rw [encSequentW, encSequentW, Sequent.subst, encFormulasW_map_subst,
      encFormulasW_map_subst]
  rw [encProofW, encProofW, List.flatMap_map]
  simp only [h]

end Erase

/-! ### The printer: from the tokens of the bridge to bits -/

section Print

variable {W : Type} (ix : W → ℕ)

/-- The four bits of a binary digit. -/
def digitBits (b : Bool) : List Bool := bif b then Tok.one.bits else Tok.zero.bits

theorem bitsOf_map_digit (l : List Bool) : bitsOf (l.map Tok.digit) = l.flatMap digitBits := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, bitsOf_cons, List.flatMap_cons, ih]
    cases b <;> rfl

theorem bitsOf_encNat (k : ℕ) :
    bitsOf (encNat k) = (Nat.bits k).flatMap digitBits ++ Tok.stop.bits := by
  rw [encNat, bitsOf_append, bitsOf_map_digit, bitsOf_cons, bitsOf_nil, List.append_nil]

/-- The bits written for one token of the bridge: a variable `v` becomes `var` and the number
`ix v`; the negation sign becomes `neg`; the head of a threshold with index `j` (in unary)
becomes `thr`, the number `j` (in binary) and `open`; the closing bracket becomes `close`. -/
@[blueprint "uni:print-tok"
  (statement := /-- The \emph{printer} maps a token of the bridge to a word of bits: a variable
    $v$ to the bits of \texttt{var} and of the number $\mathrm{ix}(v)$; the negation sign to
    the bits of \texttt{neg}; the head $\langle j\rangle$ of a threshold to the bits of
    \texttt{thr}, of the number $j$ and of \texttt{open}; the closing bracket to the bits of
    \texttt{close}. The word of a formula, of a sequent (with the bits of \texttt{arrow} and
    \texttt{line}) and of a list of lines is obtained by concatenation over the tokens. -/)]
def printTok (t : Bridge.Tok W) : List Bool :=
  t.elim (fun v => Tok.var.bits ++ bitsOf (encNat (ix v)))
    fun s => s.elim (fun _ => Tok.neg.bits)
      fun s' => s'.elim (fun j => Tok.thr.bits ++ (bitsOf (encNat j.length) ++ Tok.open.bits))
        fun _ => Tok.close.bits

mutual
theorem bitsOf_encFormulaW : ∀ A : Formula W,
    bitsOf (encFormulaW ix A) = (Bridge.toks A).flatMap (printTok ix)
  | .var v => by
    rw [encFormulaW, Bridge.toks, bitsOf_cons]
    simp [printTok]
  | .neg A => by
    rw [encFormulaW, Bridge.toks, bitsOf_cons, bitsOf_encFormulaW A, List.flatMap_cons]
    rfl
  | .thr j As => by
    rw [encFormulaW, Bridge.toks, bitsOf_cons, bitsOf_append, bitsOf_cons, bitsOf_append,
      bitsOf_encFormulasW As, List.flatMap_cons, List.flatMap_append]
    simp [printTok]
theorem bitsOf_encFormulasW : ∀ As : List (Formula W),
    bitsOf (encFormulasW ix As) = (Bridge.toksL As).flatMap (printTok ix)
  | [] => by rw [encFormulasW, Bridge.toksL]; rfl
  | A :: As => by
    rw [encFormulasW, Bridge.toksL, bitsOf_append, List.flatMap_append, bitsOf_encFormulaW A,
      bitsOf_encFormulasW As]
end

/-- The bits of a formula: the concatenation over its tokens. -/
def printFormula (A : Formula W) : List Bool := (Bridge.toks A).flatMap (printTok ix)

theorem bitsOf_encFormulasW_eq (As : List (Formula W)) :
    bitsOf (encFormulasW ix As) = As.flatMap (printFormula ix) := by
  induction As with
  | nil => rw [encFormulasW]; rfl
  | cons A As ih =>
    rw [encFormulasW, bitsOf_append, bitsOf_encFormulaW, ih, List.flatMap_cons, printFormula]

/-- The bits of a sequent. -/
def printSequent (S : Sequent W) : List Bool :=
  S.ante.flatMap (printFormula ix) ++
    (Tok.arrow.bits ++ (S.succ.flatMap (printFormula ix) ++ Tok.line.bits))

/-- The output word of a list of lines, computed from the token words of the bridge. -/
def printProof (π : PTK.Derivation W) : List Bool := π.flatMap (printSequent ix)

theorem bitsOf_encSequentW (S : Sequent W) : bitsOf (encSequentW ix S) = printSequent ix S := by
  rw [encSequentW, bitsOf_append, bitsOf_cons, bitsOf_append, bitsOf_encFormulasW_eq,
    bitsOf_encFormulasW_eq, bitsOf_cons, bitsOf_nil, List.append_nil, printSequent]

/-- **The printer writes the output word.** -/
@[blueprint "uni:print-proof-eq"
  (statement := /-- The word that the printer computes from the token words of the bridge is
    the output word of the list of lines. -/)]
theorem printProof_eq (π : PTK.Derivation W) : printProof ix π = encProofW ix π := by
  rw [printProof, encProofW]
  induction π with
  | nil => rfl
  | cons S π ih =>
    rw [List.flatMap_cons, List.flatMap_cons, bitsOf_append, ih, bitsOf_encSequentW]

end Print

/-! ### The certificate of the printer -/

section Cert

variable {α W : Type} [Enc α] [Enc W] {ix : W → ℕ}

/-- The bits of a number in binary are polynomial-time. -/
@[fun_prop] theorem polyT_bitsOf_encNat {f : α → ℕ} (hf : PolyT f) :
    PolyT (fun x => bitsOf (encNat (f x))) := by
  have h : PolyT (fun x => (Nat.bits (f x)).flatMap
      (fun b => bif b then Tok.one.bits else Tok.zero.bits) ++ Tok.stop.bits) := by fun_prop
  exact h.congr fun x => (bitsOf_encNat (f x)).symm

/-- The bits of one token of the bridge are polynomial-time: three case distinctions on a sum
(`PolyT.sumElim`; binder types are given everywhere, otherwise the elaboration does not end). -/
@[fun_prop] theorem polyT_printTok (hix : PolyT ix) {t : α → Bridge.Tok W} (ht : PolyT t) :
    PolyT (fun x => printTok ix (t x)) := by
  have h4 : PolyT (fun q : ((α × (Unit ⊕ (List Unit ⊕ Unit))) × (List Unit ⊕ Unit)) × List Unit =>
      Tok.thr.bits ++ (bitsOf (encNat q.2.length) ++ Tok.open.bits)) :=
    PolyT.append (PolyT.const _) (PolyT.append
      (polyT_bitsOf_encNat (PolyT.length (PolyT.snd PolyT.id'))) (PolyT.const _))
  have h3 := PolyT.sumElim
    (s := fun p : (α × (Unit ⊕ (List Unit ⊕ Unit))) × (List Unit ⊕ Unit) => p.2)
    (f := fun (_ : (α × (Unit ⊕ (List Unit ⊕ Unit))) × (List Unit ⊕ Unit)) (j : List Unit) =>
      Tok.thr.bits ++ (bitsOf (encNat j.length) ++ Tok.open.bits))
    (g := fun (_ : (α × (Unit ⊕ (List Unit ⊕ Unit))) × (List Unit ⊕ Unit)) (_ : Unit) =>
      Tok.close.bits) (PolyT.snd PolyT.id') h4 (PolyT.const _)
  have h2 := PolyT.sumElim (s := fun p : α × (Unit ⊕ (List Unit ⊕ Unit)) => p.2)
    (f := fun (_ : α × (Unit ⊕ (List Unit ⊕ Unit))) (_ : Unit) => Tok.neg.bits)
    (g := fun (_ : α × (Unit ⊕ (List Unit ⊕ Unit))) (s' : List Unit ⊕ Unit) => Sum.elim
      (fun j : List Unit => Tok.thr.bits ++ (bitsOf (encNat j.length) ++ Tok.open.bits))
      (fun _ : Unit => Tok.close.bits) s') (PolyT.snd PolyT.id') (PolyT.const _) h3
  have h1 : PolyT (fun p : α × W => Tok.var.bits ++ bitsOf (encNat (ix p.2))) :=
    PolyT.append (PolyT.const _) (polyT_bitsOf_encNat (hix.comp (PolyT.snd PolyT.id')))
  have h := PolyT.sumElim (s := t)
    (f := fun (_ : α) (v : W) => Tok.var.bits ++ bitsOf (encNat (ix v)))
    (g := fun (_ : α) (s : Unit ⊕ (List Unit ⊕ Unit)) => Sum.elim (fun _ : Unit => Tok.neg.bits)
      (fun s' : List Unit ⊕ Unit => Sum.elim
        (fun j : List Unit => Tok.thr.bits ++ (bitsOf (encNat j.length) ++ Tok.open.bits))
        (fun _ : Unit => Tok.close.bits) s') s) ht h1 h2
  exact h

/-- The bits of a formula are polynomial-time. -/
@[fun_prop] theorem polyT_printFormula (hix : PolyT ix) {A : α → Formula W} (hA : PolyT A) :
    PolyT (fun x => printFormula ix (A x)) :=
  PolyT.flatMap (f := fun _ t => printTok ix t) (polyT_printTok hix (PolyT.snd PolyT.id'))
    (Bridge.polyT_toks hA)

/-- The two sides of a sequent are polynomial-time. -/
theorem polyT_sides {S : α → Sequent W} (hS : PolyT S) :
    PolyT (fun x => ((S x).ante, (S x).succ)) :=
  PolyT.of_wd hS id (fun _ => rfl) (fun _ => rfl)

/-- The bits of a sequent are polynomial-time. -/
@[fun_prop] theorem polyT_printSequent (hix : PolyT ix) {S : α → Sequent W} (hS : PolyT S) :
    PolyT (fun x => printSequent ix (S x)) := by
  have ha : PolyT (fun x => (S x).ante) := PolyT.fst (polyT_sides hS)
  have hs : PolyT (fun x => (S x).succ) := PolyT.snd (polyT_sides hS)
  have h1 : PolyT (fun x => (S x).ante.flatMap (printFormula ix)) :=
    PolyT.flatMap (f := fun _ A => printFormula ix A)
      (polyT_printFormula hix (PolyT.snd PolyT.id')) ha
  have h2 : PolyT (fun x => (S x).succ.flatMap (printFormula ix)) :=
    PolyT.flatMap (f := fun _ A => printFormula ix A)
      (polyT_printFormula hix (PolyT.snd PolyT.id')) hs
  exact PolyT.append h1 (PolyT.append (PolyT.const _) (PolyT.append h2 (PolyT.const _)))

/-- **The printer is polynomial-time**: the output word of a list of lines is a polynomial-time
function of the list (in the encodings of the bridge), if the numbering of the variables is
polynomial-time. -/
@[blueprint "uni:print-proof-poly-time"
  (statement := /-- Let the numbering $\mathrm{ix}$ of the variables be polynomial-time (as a
    map into numbers in binary), and let $x\mapsto\pi_x$ be a polynomial-time map into lists of
    sequents, in the encodings of the bridge (formulas as token words). Then the map from $x$ to
    the output word of $\pi_x$ is polynomial-time. -/)]
theorem polyT_printProof (hix : PolyT ix) {π : α → PTK.Derivation W} (hπ : PolyT π) :
    PolyT (fun x => printProof ix (π x)) :=
  PolyT.flatMap (f := fun _ S => printSequent ix S)
    (polyT_printSequent hix (PolyT.snd PolyT.id')) hπ

/-- A number that is polynomial-time in unary is polynomial-time in binary. -/
theorem polyT_of_unary {n : α → ℕ} (h : @PolyT α ℕ _ Bridge.unaryEnc n) : PolyT n :=
  (PolyT.length (Bridge.unary_iff.1 h)).congr fun _ => List.length_replicate

end Cert

/-! ### The reduction for a generator in the bridge model -/

/-- **From a certified generator in the bridge model to the uniformity theorem.** Let `e` (the
exponent of the pad, a number in unary) and `G` (from the input word and a pad to lists of
sequents over numbered variables) be polynomial-time in the bridge model, and let there be
constants `C₀`, `C` such that for every unsatisfiable CNF `F`, with `x` the input word of `F`:
`G (x, pad of 2 ^ e x units)` is the list of lines of a refutation of `F` of depth at most
`4546`, each variable `xᵢ` written as the variable `i` over `ℕ`, and `2 ^ e x` satisfies both
bounds. Then `UniformMainTheorem` holds. -/
@[blueprint "uni:main-of-generator"
  (statement := /-- Let $e$ (from words of bits to numbers) and $G$ (from pairs (word of bits,
    list of units) to lists of sequents over the variables $0,1,2,\dots$) be polynomial-time in
    the bridge model. Assume that there are $C_0$ and $C$ such that for every unsatisfiable CNF
    $F$ with input word $x$ there is a PTK refutation $\pi$ of $F$ of depth at most $4546$ such
    that $G(x,1^{2^{e(x)}})$ is the list of lines of $\pi$ with $x_i$ renamed to $i$, and
    $2^{e(x)}$ is at most $2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ and at most
    $2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ for every $k$ that bounds the width of $F$. Then the
    uniformity theorem (machine form) holds: the machine is that of the padded form of the
    bridge for $G$ followed by the printer. -/)]
theorem uniformMainTheorem_of_generator {e : List Bool → ℕ}
    {G : List Bool × List Unit → PTK.Derivation ℕ} (he : PolyTime e) (hG : PolyTime G)
    (C₀ : ℕ) (C : ℕ → ℕ)
    (h : ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable → ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
      G (encCNF F, PaddedDescent.pad (e (encCNF F))) =
        π.lines.map (Sequent.subst fun v => Formula.var v.val) ∧
      ((2 ^ e (encCNF F) : ℕ) : ℝ) ≤ sizeBound C₀ F ∧
      ∀ k : ℕ, F.width ≤ k → ((2 ^ e (encCNF F) : ℕ) : ℝ) ≤ widthBound C k F) :
    UniformMainTheorem := by
  /- Step 1: the exponent in binary; the numbering of the variables (a number in unary is
  written in binary). -/
  have he' : PolyT e := polyT_of_unary he
  have hix : @PolyT ℕ ℕ Bridge.unaryEnc inferInstance (id : ℕ → ℕ) :=
    @polyT_of_unary ℕ Bridge.unaryEnc id (@PolyT.id' ℕ Bridge.unaryEnc)
  /- Step 2: the generator followed by the printer is polynomial-time. -/
  have hA : PolyT (fun p : List Bool × List Unit => printProof id (G p)) :=
    @polyT_printProof (List Bool × List Unit) ℕ _ Bridge.unaryEnc id hix G hG
  /- Step 3: the reduction for functions on words. -/
  refine uniformMainTheorem_of_padded he' hA C₀ C fun n F hF => ?_
  obtain ⟨π, hd, hout, hs, hw⟩ := h n F hF
  refine ⟨π, hd, ?_, hs, hw⟩
  rw [hout, printProof_eq, encProofW_map_subst, encProofW_val]

end Uniform

end TC0SubExp
