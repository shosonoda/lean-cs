import TC0SubExp.Uniform.Pilot.ThresholdCert
import TC0SubExp.ToTuring.Lib.List1b
import TC0SubExp.ToTuring.Machine.Word
import TC0SubExp.ToTuring.Machine.PadWord

/-!
# The bridge: the interface `PolyTimeListModel` instantiated by `PolyT` (pilot U0, P5 and P5b)

The certificates of the
generators are proved against the abstract classes `PolyTimeModel` and `PolyTimeListModel`
(`Interface.lean`). Here both are instantiated by the predicate `Groundwork.PolyT` of the ported
layer `ToTuring` (certificates on fragments of Mathlib's multi-stack machines), and certificates
are carried to statements about a real `Turing.FinTM2`. This file is new work of this project
(it is not a port).

## Contents

* `Bridge.unaryEnc`: natural numbers as trees **in unary** (the convention of the interface);
  it is a plain definition, not an instance (the port's instance for `ℕ` is binary).
* `Bridge.toks`: the **token word** of a formula (prefix notation; the token of a threshold
  holds its index in unary, and a bracket closes the list of its arguments: the form of the
  output word of `TC0SubExp/Uniform/Defs.lean`, changed in stage U1a from "index and number of
  arguments"), and its unique readability `Bridge.toks_append_inj`, `Bridge.toks_injective`.
* `Enc (Formula W)` and `Enc (Sequent W)`: a formula is encoded as the list of its tokens, a
  sequent as the pair of its two lists. Nothing is decoded. The constructors are list
  functions (`Bridge.polyT_var`, `polyT_neg`, `polyT_thr`, `polyT_seq`), and equality of
  formulas is equality of lists of tokens: `EqT (Formula W)`, `EqT (Sequent W)` from the port's
  equality tests for sums, pairs and lists.
* `Bridge.ECode`: an encoding together with a polynomial-time equality test. These are the
  codes of the model: the field `upTo` of the interface asks for an equality test on sequents
  over **every** encoded type of variables, which an arbitrary tree encoding does not have
  (two different variables may have the same tree).
* `Bridge.model : PolyTimeListModel`: the instance of the whole interface (24 closure fields).
* `Bridge.negLInv_machine`, `Bridge.thrMono_machine`: for the generators of `negL_inv` (a plain
  composition) and of `thr_mono` (a recursion on a number, a recursion on a list, `upTo`), one
  machine of Mathlib with finite alphabets that, started on the word (in bits) of the data,
  halts with the word of the list of lines within a polynomial number of steps; and this list
  is a derivation within the bounds of the library theorem. The certificates are those of part
  P1 (`PTK.negLInv.gen_polyTime`, `PTK.thrMono_gen_polyTime`), proved for every model.
* `Bridge.padded_machine`: the padded form for the model. If `e` (a number in unary) and `A`
  (from a bit string and a pad to bit strings) are polynomial-time in the model, one machine
  computes `x ↦ A (x, pad of length 2 ^ e x)` within `q (|x| + 2 ^ e x + 1) ^ q` steps
  (`Groundwork.exists_tm_padded_word`). This is the statement that the top level of the
  uniform construction will use.
-/

namespace TC0SubExp

open Groundwork Formula Turing
open Groundwork.PolyT (EqT)

namespace Bridge

/-! ### Numbers in unary -/

/-- Natural numbers as trees in unary: `n` is the tree of a list of `n` units. -/
@[instance_reducible, blueprint "uni:bridge-unary"
  (statement := /-- In the bridge a natural number $n$ that is data of a generator (an index, a
    length) is encoded \emph{in unary}, as the tree of a list of $n$ units; its word has length
    $4n+2$. -/)]
def unaryEnc : Enc ℕ := ⟨fun n => Enc.toV (List.replicate n ())⟩

/-- Equality of numbers in unary is tested in polynomial time. -/
theorem eqT_unary : @EqT ℕ unaryEnc inferInstance := by
  let : Enc ℕ := unaryEnc
  have h : PolyT (fun p : List Unit × List Unit => decide (p.1 = p.2)) := EqT.eq
  exact ⟨PolyT.of_wd h (fun p : ℕ × ℕ => (List.replicate p.1 (), List.replicate p.2 ()))
    (fun _ => rfl) (fun p => congrArg wd (decide_eq_decide.2 (by simp)))⟩

/-! ### The fields of the extension `PolyTimeListModel` that the port provides

Each lemma is a field of the class for the bridge model, with `PolyT` in place of `P` and
`unaryEnc` for the numbers. The field `upTo` is `Bridge.polyT_upTo` below. -/

section ListFields

variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

/-- A number is polynomial-time in the unary encoding iff the list of that many units is
polynomial-time (`Groundwork.Unary`). -/
theorem unary_iff {n : α → ℕ} : @PolyT α ℕ _ unaryEnc n ↔ Unary n := by
  let _ : Enc ℕ := unaryEnc
  exact ⟨fun h => PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl),
    fun h => PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)⟩

/-- Field `cond`. -/
theorem list_cond {c : α → Bool} {f g : α → β} (hc : PolyT c) (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => bif c x then f x else g x) := PolyT.cond' hc hf hg

/-- Field `reverse`. -/
theorem list_reverse {l : α → List β} (hl : PolyT l) : PolyT (fun x => (l x).reverse) :=
  PolyT.reverse hl

/-- Field `map`. -/
theorem list_map {f : α → β → γ} {l : α → List β} (hf : PolyT fun p : α × β => f p.1 p.2)
    (hl : PolyT l) : PolyT (fun x => (l x).map (f x)) := PolyT.map hf hl

/-- Field `flatMap`. -/
theorem list_flatMap {f : α → β → List γ} {l : α → List β}
    (hf : PolyT fun p : α × β => f p.1 p.2) (hl : PolyT l) :
    PolyT (fun x => (l x).flatMap (f x)) := PolyT.flatMap hf hl

/-- Field `listCases`. -/
theorem list_cases {F : α → List β → γ} {d : α → γ} {f : α → β → List β → γ} {l : α → List β}
    (h0 : ∀ x, F x [] = d x) (hs : ∀ x e r, F x (e :: r) = f x e r) (hl : PolyT l)
    (hd : PolyT d) (hf : PolyT fun p : α × β × List β => f p.1 p.2.1 p.2.2) :
    PolyT (fun x => F x (l x)) :=
  (PolyT.listCases hl hd hf).congr fun x => by cases l x <;> simp [h0, hs]

omit [Enc β] in
theorem foldr_tails (l : List β) : l.foldr (fun e c => (e :: c.headD []) :: c) [[]] = l.tails := by
  induction l with
  | nil => rfl
  | cons e r ih => rw [List.foldr_cons, ih]; cases r <;> rfl

theorem len_tails_le (l : List β) : len l.tails ≤ (l.length + 1) * (len l + 2) + 2 := by
  induction l with
  | nil => simp [len_cons, len_nil]
  | cons e r ih =>
    rw [List.tails_cons, len_cons, List.length_cons, Nat.succ_mul]
    have h1 : len r ≤ len (e :: r) := by rw [len_cons]; omega
    have h2 : (r.length + 1) * (len r + 2) ≤ (r.length + 1) * (len (e :: r) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- Field `tails`: a fold from the right; the list of all suffixes has quadratic length. -/
theorem list_tails {l : α → List β} (hl : PolyT l) : PolyT (fun x => (l x).tails) := by
  obtain ⟨_, t, ht, -, -, hlen⟩ := hl.elim
  have h : PolyT (fun x => (l x).foldr (fun e c => (e :: c.headD []) :: c) [[]]) := by
    refine PolyT.foldr (g := fun _ e c => (e :: c.headD []) :: c) hl (by fun_prop) (by fun_prop)
      ⟨fun n => (t n + 1) * (t n + 2) + 2,
        ((ht.add (PB.const 1)).mul (ht.add (PB.const 2))).add (PB.const 2), fun x k => ?_⟩
    rw [foldr_tails]
    change len ((l x).drop k).tails ≤ (t (len x) + 1) * (t (len x) + 2) + 2
    have h1 := len_tails_le ((l x).drop k)
    have h2 : len ((l x).drop k) ≤ len (l x) := len_drop_le _ _
    have h3 := hlen x
    have h4 := length_le_len ((l x).drop k)
    have h5 : (((l x).drop k).length + 1) * (len ((l x).drop k) + 2) ≤
        (t (len x) + 1) * (t (len x) + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact h.congr fun x => foldr_tails _

/-- Field `length` (the length in unary). -/
theorem list_length {l : α → List β} (hl : PolyT l) :
    @PolyT α ℕ _ unaryEnc (fun x => (l x).length) :=
  unary_iff.2 ((PolyT.map (f := fun _ _ => ()) (by fun_prop) hl).congr fun x => by simp)

/-- Field `add`. -/
theorem nat_add {m n : α → ℕ} (hm : @PolyT α ℕ _ unaryEnc m) (hn : @PolyT α ℕ _ unaryEnc n) :
    @PolyT α ℕ _ unaryEnc (fun x => m x + n x) :=
  unary_iff.2 ((PolyT.append (unary_iff.1 hm) (unary_iff.1 hn)).congr fun x => by simp)

theorem foldl_tail_replicate (n m : ℕ) :
    (List.replicate n ()).foldl (fun c _ => c.tail) (List.replicate m ()) =
      List.replicate (m - n) () := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, List.tail_replicate, ih, Nat.sub_sub, Nat.add_comm]

/-- Field `sub`: the list of `m` units loses one unit for each of the `n` units. -/
theorem nat_sub {m n : α → ℕ} (hm : @PolyT α ℕ _ unaryEnc m) (hn : @PolyT α ℕ _ unaryEnc n) :
    @PolyT α ℕ _ unaryEnc (fun x => m x - n x) := by
  have h : PolyT (fun x =>
      (List.replicate (n x) ()).foldl (fun c _ => c.tail) (List.replicate (m x) ())) :=
    PolyT.foldl_add (g := fun _ c _ => c.tail) (unary_iff.1 hn) (unary_iff.1 hm) (by fun_prop)
      ⟨fun _ => 0, PB.const 0, fun x c e _ => by
        cases c with
        | nil => exact Nat.le_add_right _ _
        | cons u r => rw [List.tail_cons, len_cons]; omega⟩
  exact unary_iff.2 (h.congr fun x => foldl_tail_replicate _ _)

/-- Field `natLt`. -/
theorem nat_lt {m n : α → ℕ} (hm : @PolyT α ℕ _ unaryEnc m) (hn : @PolyT α ℕ _ unaryEnc n) :
    PolyT (fun x => decide (m x < n x)) :=
  (PolyT.not' (PolyT.isEmpty (unary_iff.1 (nat_sub hn hm)))).congr fun x => by
    rcases Nat.lt_or_ge (m x) (n x) with h | h
    · obtain ⟨k, hk⟩ : ∃ k, n x - m x = k + 1 := ⟨n x - m x - 1, by omega⟩
      simp [hk, h, List.replicate_succ]
    · have h0 : n x - m x = 0 := by omega
      simp [h0, Nat.not_lt.2 h]

theorem toV_unaryList (L : List ℕ) :
    @Enc.toV (List ℕ) (letI : Enc ℕ := unaryEnc; inferInstance) L =
      Enc.toV (L.map fun k => List.replicate k ()) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    change TM.V.cons _ (@Enc.toV (List ℕ) (letI : Enc ℕ := unaryEnc; inferInstance) L) = _
    rw [ih]; rfl

theorem reverse_tails_replicate (k : ℕ) :
    (List.replicate k ()).tails.reverse =
      (List.range (k + 1)).map fun i => List.replicate i () := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.tails_cons, List.reverse_cons, ih, List.range_succ (n := k + 1),
      List.map_append]
    rfl

theorem tail_tails_replicate (k : ℕ) :
    (List.replicate k ()).tails.tail.reverse = (List.range k).map fun i => List.replicate i () := by
  cases k with
  | zero => rfl
  | succ k => rw [List.replicate_succ, List.tails_cons, List.tail_cons, reverse_tails_replicate]

/-- Field `range`: the list `0, …, n - 1` of numbers in unary is the list of the proper suffixes
of the list of `n` units, the shortest first. -/
theorem nat_range {n : α → ℕ} (hn : @PolyT α ℕ _ unaryEnc n) :
    @PolyT α (List ℕ) _ (letI : Enc ℕ := unaryEnc; inferInstance)
      (fun x => List.range (n x)) := by
  have h : PolyT (fun x => (List.replicate (n x) ()).tails.tail.reverse) :=
    PolyT.reverse (PolyT.tail (list_tails (unary_iff.1 hn)))
  let _ : Enc ℕ := unaryEnc
  refine PolyT.of_wd h id (fun _ => rfl) (fun x => ?_)
  change TM.code (@Enc.toV (List ℕ) (letI : Enc ℕ := unaryEnc; inferInstance)
    (List.range (n x))) = _
  rw [toV_unaryList, ← tail_tails_replicate]
  rfl

end ListFields

/-! ### Formulas as token words -/

/-- The tokens of formulas over `W`: a variable, the negation sign, the head of a threshold
with its index in unary, or the bracket that closes the list of arguments of a threshold. -/
@[blueprint "uni:bridge-tokens"
  (statement := /-- The \emph{tokens} of formulas over $W$ are: a variable $v\in W$; the
    negation sign; the head $\langle j\rangle$ of a threshold with index $j$ (a number in
    unary); the closing bracket. The \emph{token word} of a formula is its prefix notation:
    $\mathrm{tok}(v)=v$, $\mathrm{tok}(\neg A)=\neg\,\mathrm{tok}(A)$,
    $\mathrm{tok}(T_{m,j}(A_1,\dots,A_m))=\langle j\rangle\,\mathrm{tok}(A_1)\cdots
    \mathrm{tok}(A_m)\,)$. Up to the way variables and indices are written, it is the word of
    the formula in the output of the uniformity theorem. -/)]
abbrev Tok (W : Type) : Type := W ⊕ (Unit ⊕ (List Unit ⊕ Unit))

/-- The token that closes the list of arguments of a threshold. -/
abbrev Tok.close {W : Type} : Tok W := .inr (.inr (.inr ()))

mutual
/-- The token word of a formula (prefix notation; the arguments of a threshold are closed by a
bracket). -/
def toks {W : Type} : Formula W → List (Tok W)
  | .var v => [.inl v]
  | .neg A => .inr (.inl ()) :: toks A
  | .thr j As => .inr (.inr (.inl (List.replicate j ()))) :: (toksL As ++ [Tok.close])
/-- The concatenation of the token words of a list of formulas. -/
def toksL {W : Type} : List (Formula W) → List (Tok W)
  | [] => []
  | A :: As => toks A ++ toksL As
end

/-- The token word of a formula does not begin with the closing bracket. -/
theorem toks_ne_close {W : Type} (A : Formula W) (r r' : List (Tok W)) :
    toks A ++ r ≠ Tok.close :: r' := by
  cases A <;> simp [toks]

mutual
/-- **Unique readability.** A token word followed by anything determines the formula and the
rest. -/
@[blueprint "uni:bridge-unique-readability"
  (statement := /-- Token words are uniquely readable: if
    $\mathrm{tok}(A)\,r=\mathrm{tok}(B)\,r'$ for formulas $A$, $B$ and words of tokens $r$,
    $r'$, then $A=B$ and $r=r'$. In particular $\mathrm{tok}$ is injective. -/)]
theorem toks_append_inj {W : Type} : ∀ (A B : Formula W) (r r' : List (Tok W)),
    toks A ++ r = toks B ++ r' → A = B ∧ r = r'
  | .var v, B, r, r' => by
    cases B <;> simp [toks]
  | .neg A, B, r, r' => by
    cases B with
    | neg B =>
      intro h
      have h' : toks A ++ r = toks B ++ r' := by simpa [toks] using h
      obtain ⟨rfl, rfl⟩ := toks_append_inj A B r r' h'
      exact ⟨rfl, rfl⟩
    | _ => simp [toks]
  | .thr j As, B, r, r' => by
    cases B with
    | thr k Bs =>
      intro h
      have h' : j = k ∧ toksL As ++ Tok.close :: r = toksL Bs ++ Tok.close :: r' := by
        simpa [toks] using h
      obtain ⟨rfl, h''⟩ := h'
      obtain ⟨rfl, rfl⟩ := toksL_append_inj As Bs r r' h''
      exact ⟨rfl, rfl⟩
    | _ => simp [toks]
/-- Unique readability for lists of formulas followed by the closing bracket. -/
theorem toksL_append_inj {W : Type} : ∀ (As Bs : List (Formula W)) (r r' : List (Tok W)),
    toksL As ++ Tok.close :: r = toksL Bs ++ Tok.close :: r' → As = Bs ∧ r = r'
  | [], Bs, r, r' => by
    cases Bs with
    | nil => simp [toksL]
    | cons B Bs =>
      intro h
      rw [toksL, toksL, List.nil_append, List.append_assoc] at h
      exact absurd h.symm (toks_ne_close B _ _)
  | A :: As, Bs, r, r' => by
    cases Bs with
    | nil =>
      intro h
      rw [toksL, toksL, List.nil_append, List.append_assoc] at h
      exact absurd h (toks_ne_close A _ _)
    | cons B Bs =>
      intro h
      rw [toksL, toksL, List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, h''⟩ := toks_append_inj A B _ _ h
      obtain ⟨rfl, rfl⟩ := toksL_append_inj As Bs r r' h''
      exact ⟨rfl, rfl⟩
end

/-- The token word determines the formula. -/
theorem toks_injective {W : Type} : Function.Injective (toks (W := W)) := fun A B h =>
  (toks_append_inj A B [] [] (by rw [h])).1

theorem toksL_eq_flatten {W : Type} (As : List (Formula W)) :
    toksL As = (As.map toks).flatten := by
  induction As with
  | nil => rw [toksL]; rfl
  | cons A As ih => rw [toksL, ih]; rfl

/-- Formulas as the lists of their tokens. -/
@[blueprint "uni:bridge-enc-formula"
  (statement := /-- A formula over encoded variables is encoded as the list of its tokens (its
    token word), where a token is a value of the sum type ``variable, or negation sign, or
    number in unary, or closing bracket''. A sequent is encoded as the pair of its antecedent
    and its succedent. -/)]
instance instEncFormula {W : Type} [Enc W] : Enc (Formula W) := ⟨fun A => Enc.toV (toks A)⟩

/-- Sequents as trees: the pair of the antecedent and the succedent. -/
instance instEncSequent {W : Type} [Enc W] : Enc (Sequent W) :=
  ⟨fun S => Enc.toV (S.ante, S.succ)⟩

variable {α W : Type} [Enc α] [Enc W]

theorem wd_formula (A : Formula W) : wd A = wd (toks A) := rfl

theorem wd_seq (Γ Δ : List (Formula W)) : wd (Γ ⟹ Δ) = wd (Γ, Δ) := rfl

theorem toV_map_toks (As : List (Formula W)) : Enc.toV (As.map toks) = Enc.toV As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    change TM.V.cons (Enc.toV (toks A)) (Enc.toV (As.map toks)) =
      TM.V.cons (Enc.toV A) (Enc.toV As)
    rw [ih]; rfl

/-- The token word of a formula is computed by the identity fragment. -/
theorem polyT_toks {A : α → Formula W} (hA : PolyT A) : PolyT (fun x => toks (A x)) :=
  PolyT.of_wd hA id (fun _ => rfl) (fun _ => rfl)

/-- The token word of a list of formulas: flatten the list of the token words. -/
theorem polyT_toksL {As : α → List (Formula W)} (hAs : PolyT As) :
    PolyT (fun x => toksL (As x)) := by
  have h : PolyT (fun x => (As x).map toks) :=
    PolyT.of_wd hAs id (fun _ => rfl) (fun x => congrArg TM.code (toV_map_toks (As x)))
  exact (PolyT.flatten h).congr fun x => (toksL_eq_flatten (As x)).symm

/-! ### The four closure lemmas for formulas and sequents -/

/-- The formula constructor `var` is polynomial-time. -/
theorem polyT_var {v : α → W} (hv : PolyT v) : PolyT (fun x => Formula.var (v x)) := by
  have h : PolyT (fun x => [(Sum.inl (v x) : Tok W)]) :=
    PolyT.cons' (PolyT.inl' hv) (PolyT.const [])
  exact PolyT.of_wd h id (fun _ => rfl) (fun x => by rw [wd_formula, toks]; rfl)

/-- The formula constructor `neg` is polynomial-time. -/
theorem polyT_neg {A : α → Formula W} (hA : PolyT A) : PolyT (fun x => Formula.neg (A x)) := by
  have h : PolyT (fun x => (Sum.inr (Sum.inl ()) : Tok W) :: toks (A x)) :=
    PolyT.cons' (PolyT.const _) (polyT_toks hA)
  exact PolyT.of_wd h id (fun _ => rfl) (fun x => by rw [wd_formula, toks]; rfl)

/-- The formula constructor `thr` is polynomial-time (the index in unary). -/
theorem polyT_thr {j : α → ℕ} {As : α → List (Formula W)} (hj : @PolyT α ℕ _ unaryEnc j)
    (hAs : PolyT As) : PolyT (fun x => Formula.thr (j x) (As x)) := by
  have hj' : PolyT (fun x => List.replicate (j x) ()) := unary_iff.1 hj
  have h : PolyT (fun x => (Sum.inr (Sum.inr (Sum.inl (List.replicate (j x) ()))) : Tok W) ::
      (toksL (As x) ++ [Tok.close])) :=
    PolyT.cons' (PolyT.inr' (PolyT.inr' (PolyT.inl' hj')))
      (PolyT.append (polyT_toksL hAs) (PolyT.const _))
  exact PolyT.of_wd h id (fun _ => rfl) (fun x => by rw [wd_formula, toks]; rfl)

/-- The sequent constructor is polynomial-time. -/
theorem polyT_seq {Γ Δ : α → List (Formula W)} (hΓ : PolyT Γ) (hΔ : PolyT Δ) :
    PolyT (fun x => (Γ x ⟹ Δ x)) :=
  PolyT.of_wd (PolyT.prodMk hΓ hΔ) id (fun _ => rfl) (fun x => wd_seq (Γ x) (Δ x))

/-! ### Equality tests -/

/-- **Equality of formulas is tested in polynomial time**: it is equality of their token words,
which are lists over a sum type. -/
@[blueprint "uni:bridge-eq-formula"
  (statement := /-- If equality on the encoded type $W$ of variables is tested in polynomial
    time, then so is equality of formulas over $W$ (it is equality of the token words, by
    unique readability) and equality of sequents over $W$. -/)]
instance instEqTFormula [DecidableEq W] [EqT W] : EqT (Formula W) := by
  have h1 : PolyT (fun p : Formula W × Formula W => p.1) := PolyT.fst PolyT.id'
  have h2 : PolyT (fun p : Formula W × Formula W => p.2) := PolyT.snd PolyT.id'
  exact ⟨(PolyT.decide_eq (polyT_toks h1) (polyT_toks h2)).congr fun p =>
    decide_eq_decide.2 ⟨fun h => toks_injective h, fun h => congrArg toks h⟩⟩

/-- Equality of sequents is tested in polynomial time (for every decision procedure of
equality: the interface quantifies over it). -/
instance instEqTSequent [DecidableEq W] [EqT W] [DecidableEq (Sequent W)] :
    EqT (Sequent W) := by
  have h1 : PolyT (fun p : Sequent W × Sequent W => (p.1.ante, p.1.succ)) :=
    PolyT.of_wd (PolyT.fst (f := fun p : Sequent W × Sequent W => p) PolyT.id') id
      (fun _ => rfl) (fun _ => rfl)
  have h2 : PolyT (fun p : Sequent W × Sequent W => (p.2.ante, p.2.succ)) :=
    PolyT.of_wd (PolyT.snd (f := fun p : Sequent W × Sequent W => p) PolyT.id') id
      (fun _ => rfl) (fun _ => rfl)
  exact ⟨(PolyT.decide_eq h1 h2).congr fun p => decide_eq_decide.2 (by
    rcases p with ⟨⟨a, b⟩, ⟨c, e⟩⟩; simp)⟩

/-! ### The lines up to the first occurrence of a sequent -/

omit [Enc W] in
theorem upTo_eq_foldr [DecidableEq (Sequent W)] (P : Sequent W) (π : PTK.Derivation W) :
    PTK.Derivation.upTo P π = π.foldr (fun T acc => if T = P then [T] else T :: acc) [] := by
  induction π with
  | nil => rfl
  | cons S π ih => rw [PTK.Derivation.upTo, List.foldr_cons, ih]

theorem len_upTo_le [DecidableEq (Sequent W)] (P : Sequent W) (π : PTK.Derivation W) :
    len (PTK.Derivation.upTo P π) ≤ len π := by
  induction π with
  | nil => exact le_rfl
  | cons S π ih =>
    rw [PTK.Derivation.upTo]
    split_ifs
    · rw [len_cons, len_cons, len_nil]
      have := two_le_len_list π
      omega
    · rw [len_cons, len_cons]
      omega

/-- Field `upTo`: a fold from the right with an equality test on sequents; every intermediate
value is no longer than the list. -/
theorem polyT_upTo [DecidableEq W] [EqT W] [DecidableEq (Sequent W)] {S : α → Sequent W}
    {π : α → PTK.Derivation W} (hS : PolyT S) (hπ : PolyT π) :
    PolyT (fun x => PTK.Derivation.upTo (S x) (π x)) := by
  obtain ⟨_, t, ht, -, -, hlen⟩ := hπ.elim
  have hc : PolyT fun p : α × Sequent W × PTK.Derivation W => decide (p.2.1 = S p.1) :=
    PolyT.decide_eq (by fun_prop) (by fun_prop)
  have hg : PolyT fun p : α × Sequent W × PTK.Derivation W =>
      if p.2.1 = S p.1 then [p.2.1] else p.2.1 :: p.2.2 :=
    PolyT.ite' hc (by fun_prop) (by fun_prop)
  have h : PolyT (fun x => (π x).foldr (fun T acc => if T = S x then [T] else T :: acc) []) :=
    PolyT.foldr (g := fun x T acc => if T = S x then [T] else T :: acc) hπ (PolyT.const [])
      hg ⟨t, ht, fun x k => by
        rw [← upTo_eq_foldr]
        exact ((len_upTo_le _ _).trans (len_drop_le _ _)).trans (hlen x)⟩
  exact h.congr fun x => (upTo_eq_foldr _ _).symm

/-! ### The codes of the model -/

/-- An encoding as trees together with a polynomial-time equality test. -/
@[blueprint "uni:bridge-ecode"
  (statement := /-- A \emph{code} of a type in the bridge model is an encoding of its values as
    trees together with a decision procedure for equality that is computed in polynomial time
    on the words. (An encoding alone need not separate the values; the interface asks for an
    equality test on sequents over every encoded type of variables.) -/)]
structure ECode (α : Type) where
  /-- the encoding as trees -/
  enc : Enc α
  /-- a decision procedure for equality -/
  dec : DecidableEq α
  /-- equality is tested in polynomial time -/
  eqT : @EqT α enc dec

/-- The code made of the instances at hand. -/
@[reducible] def ECode.of (α : Type) [Enc α] [DecidableEq α] [EqT α] : ECode α :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### The instance -/

/-- **The bridge.** The predicate `PolyT` of the layer `ToTuring` (a fragment of a four-stack
machine of Mathlib computes the function within a polynomial number of steps) is a model of
polynomial-time computation with lists in the sense of the interface: codes are tree encodings
with a polynomial-time equality test (`ECode`), numbers are in unary, formulas are their token
words, sequents are pairs. -/
@[blueprint "uni:bridge-model"
  (statement := /-- The certificates of the bridge to Mathlib's Turing machines form a model of
    polynomial-time computation with lists: the codes of a type are the ways to write its
    values as trees with a polynomial-time equality test, the length of a value is the length
    of the word of its tree, and a function is in the class if one fragment of a four-stack
    machine turns the word of $x$ into the word of $f(x)$ within $c(\mathrm{len}(x)+1)^c$ steps
    for a constant $c$, leaving the rest of the stacks alone. Numbers are encoded in unary,
    formulas as their token words. All 24 closure properties of the interface hold. -/)]
instance (priority := low) model : PolyTimeListModel where
  Code := ECode
  len := fun c x => @len _ c.enc x
  P := fun a b f => @PolyT _ _ a.enc b.enc f
  codeUnit := ECode.of Unit
  codeBool := ECode.of Bool
  codeNat := ⟨unaryEnc, inferInstance, eqT_unary⟩
  codeProd := fun {α β} a b =>
    letI := a.enc; letI := a.dec; letI := a.eqT; letI := b.enc; letI := b.dec; letI := b.eqT
    ECode.of (α × β)
  codeList := fun {α} a => letI := a.enc; letI := a.dec; letI := a.eqT; ECode.of (List α)
  codeFormula := fun {W} w => letI := w.enc; letI := w.dec; letI := w.eqT; ECode.of (Formula W)
  codeSequent := fun {W} w => letI := w.enc; letI := w.dec; letI := w.eqT; ECode.of (Sequent W)
  id := fun a => by let := a.enc; exact PolyT.id'
  const := fun a b y => by let := a.enc; let := b.enc; exact PolyT.const y
  comp := fun {_ _ _ a b c _ _} hf hg => by
    let := a.enc; let := b.enc; let := c.enc; exact hf.comp hg
  prodMk := fun {_ _ _ a b c _ _} hf hg => by
    let := a.enc; let := b.enc; let := c.enc; exact hf.prodMk hg
  fst := fun {_ _ _ a b c _} hf => by
    let := a.enc; let := b.enc; let := c.enc; exact PolyT.fst hf
  snd := fun {_ _ _ a b c _} hf => by
    let := a.enc; let := b.enc; let := c.enc; exact PolyT.snd hf
  cons := fun {_ _ a b _ _} hf hl => by let := a.enc; let := b.enc; exact PolyT.cons' hf hl
  append := fun {_ _ a b _ _} h₁ h₂ => by let := a.enc; let := b.enc; exact PolyT.append h₁ h₂
  var := fun {_ _ a w _} hv => by let := a.enc; let := w.enc; exact polyT_var hv
  neg := fun {_ _ a w _} hA => by let := a.enc; let := w.enc; exact polyT_neg hA
  thr := fun {_ _ a w _ _} hj hAs => by let := a.enc; let := w.enc; exact polyT_thr hj hAs
  seq := fun {_ _ a w _ _} hΓ hΔ => by let := a.enc; let := w.enc; exact polyT_seq hΓ hΔ
  cond := fun {_ _ a b _ _ _} hc hf hg => by
    let := a.enc; let := b.enc; exact list_cond hc hf hg
  reverse := fun {_ _ a b _} hl => by let := a.enc; let := b.enc; exact list_reverse hl
  map := fun {_ _ _ a b c _ _} hf hl => by
    let := a.enc; let := b.enc; let := c.enc; exact list_map hf hl
  flatMap := fun {_ _ _ a b c _ _} hf hl => by
    let := a.enc; let := b.enc; let := c.enc; exact list_flatMap hf hl
  tails := fun {_ _ a b _} hl => by let := a.enc; let := b.enc; exact list_tails hl
  listCases := fun {_ _ _ a b c _ _ _ _} h0 hs hl hd hf => by
    let := a.enc; let := b.enc; let := c.enc; exact list_cases h0 hs hl hd hf
  length := fun {_ _ a b _} hl => by let := a.enc; let := b.enc; exact list_length hl
  range := fun {_ a _} hn => by let := a.enc; exact nat_range hn
  add := fun {_ a _ _} hm hn => by let := a.enc; exact nat_add hm hn
  sub := fun {_ a _ _} hm hn => by let := a.enc; exact nat_sub hm hn
  natLt := fun {_ a _ _} hm hn => by let := a.enc; exact nat_lt hm hn
  upTo := @fun _ _ _ a w _ _ hS hπ => by
    let := a.enc; let := w.enc; let := w.dec; have := w.eqT; exact polyT_upTo hS hπ

/-- A type with a tree encoding and a polynomial-time equality test has a code in the bridge
model. -/
@[instance_reducible] def hasCode (W : Type) [Enc W] [DecidableEq W] [EqT W] : HasCode W :=
  ⟨ECode.of W⟩

/-! ### Certificates carried to machines -/

/-- **A Turing machine writes the derivation of `negL_inv`.** For every encoded type `W` of
variables with a polynomial-time equality test there is one machine of Mathlib
(`Turing.FinTM2`) with finite alphabets and a constant `c` such that for every formula `A`,
lists `Γ`, `Δ` and list of lines `π`: started on the word of `(A, Γ, Δ, π)` in bits, the machine
halts with the word of the list of lines `negLInv.gen A Γ Δ π` after at most
`c (len (A, Γ, Δ, π) + 1) ^ c` steps; and if `π` is a derivation of `¬A, Γ ⟹ Δ` of depth `d` and
size `s` from `hyps`, this list is a derivation of `Γ ⟹ A, Δ` within the bounds of
`PTK.Derives.negL_inv`. The certificate is `PTK.negLInv.gen_polyTime` of part P1. -/
@[blueprint "uni:neg-l-inv-machine"
  (statement := /-- For every encoded type of variables (with a polynomial-time equality test)
    there are a multi-stack Turing machine $N$ of Mathlib (`Turing.FinTM2`) with finite
    alphabets and a constant $c$ such that for every formula $A$, all lists of formulas
    $\Gamma$, $\Delta$ and every list of sequents $\pi$ the machine $N$, started on the word of
    $(A,\Gamma,\Delta,\pi)$ in bits, halts with the word of a list of sequents $\rho$ after at
    most $c\,(\ell+1)^c$ steps, where $\ell$ is the length of the word of the input; and
    whenever $\pi$ is a derivation of $\neg A,\Gamma\Rightarrow\Delta$ of depth at most $d$ and
    size at most $s$ from a set of hypotheses, $\rho$ is a derivation of
    $\Gamma\Rightarrow A,\Delta$ from the same hypotheses of depth at most $d$ and size at most
    $s+3\,|\Gamma\Rightarrow A,\Delta|+6\,|A|+5$. -/)]
theorem negLInv_machine (W : Type) [Enc W] [DecidableEq W] [EqT W] :
    ∃ (N : TM2ComputableAux Bool Bool) (c : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (A : Formula W) (Γ Δ : List (Formula W)) (π : PTK.Derivation W),
        Nonempty (TM2OutputsInTime N.tm ((wdBits (A, Γ, Δ, π)).map N.inputAlphabet.invFun)
          (some ((wdBits (PTK.negLInv.gen A Γ Δ π)).map N.outputAlphabet.invFun))
          (c * (len (A, Γ, Δ, π) + 1) ^ c)) ∧
        ∀ (hyps : Set (Sequent W)) (d s : ℕ), PTK.Realizes π hyps d s (neg A :: Γ ⟹ Δ) →
          PTK.Realizes (PTK.negLInv.gen A Γ Δ π) hyps d
            (s + 3 * Sequent.size (Γ ⟹ A :: Δ) + 6 * A.size + 5) (Γ ⟹ A :: Δ) := by
  /- Step 1: the certificate of the generator (part P1, for every model) in the bridge model is
  a certificate `PolyT`. -/
  let : HasCode W := hasCode W
  have h0 : PolyTime (fun p : Formula W × List (Formula W) × List (Formula W) ×
      PTK.Derivation W => PTK.negLInv.gen p.1 p.2.1 p.2.2.1 p.2.2.2) := by fun_prop
  have hcert : PolyT (fun p : Formula W × List (Formula W) × List (Formula W) ×
      PTK.Derivation W => PTK.negLInv.gen p.1 p.2.1 p.2.2.1 p.2.2.2) := h0
  /- Step 2: the machine of the certificate. -/
  obtain ⟨N, c, hfin, hrun⟩ := exists_tm_of_polyT_wd hcert
  /- Step 3: the list of lines is the derivation of the pack. -/
  exact ⟨N, c, hfin, fun A Γ Δ π => ⟨hrun (A, Γ, Δ, π), fun hyps d s h => h.negL_inv⟩⟩

theorem replicate_length_unit (l : List Unit) : List.replicate l.length () = l := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [List.length_cons, List.replicate_succ, ih]

/-- **A Turing machine writes the derivation of `thr_mono`.** For every encoded type `W` of
variables with a polynomial-time equality test there is one machine of Mathlib with finite
alphabets and a constant `c` such that for every list of formulas `As` and all numbers `i`, `j`:
started on the word of `(As, i, j)` in bits, the two numbers in unary (as lists of units), the
machine halts with the word of the list of lines `thrMono.gen As i j` after at most
`c (len (As, i, j) + 1) ^ c` steps; and if `i ≤ j` this list is a derivation of
`T_j(As) ⟹ T_i(As)` within the bounds of `PTK.Derives.thr_mono`. The generator contains a
recursion on a number, a recursion on a list and the cut of a simultaneous derivation after a
sequent (`upTo`); its certificate is `PTK.thrMono_gen_polyTime` of part P1. -/
@[blueprint "uni:thr-mono-machine"
  (statement := /-- For every encoded type of variables (with a polynomial-time equality test)
    there are a multi-stack Turing machine $N$ of Mathlib with finite alphabets and a constant
    $c$ such that for every list of formulas $\mathbf A=(A_1,\dots,A_m)$ and all numbers $i$,
    $j$ the machine $N$, started on the word of $(\mathbf A,i,j)$ in bits (the numbers in
    unary), halts with the word of a list of sequents $\rho$ after at most $c\,(\ell+1)^c$
    steps, where $\ell$ is the length of the word of the input; and if $i\le j$ then $\rho$ is a
    derivation of $T_{m,j}(\mathbf A)\Rightarrow T_{m,i}(\mathbf A)$ of depth at most
    $\mathrm{dp}(\mathbf A)+1$ and size at most $63\,(|\mathbf A|+1)^4$ from any set of
    hypotheses. -/)]
theorem thrMono_machine (W : Type) [Enc W] [DecidableEq W] [EqT W] :
    ∃ (N : TM2ComputableAux Bool Bool) (c : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (As : List (Formula W)) (i j : ℕ),
        Nonempty (TM2OutputsInTime N.tm
          ((wdBits (As, List.replicate i (), List.replicate j ())).map N.inputAlphabet.invFun)
          (some ((wdBits (PTK.thrMono.gen As i j)).map N.outputAlphabet.invFun))
          (c * (len (As, List.replicate i (), List.replicate j ()) + 1) ^ c)) ∧
        ∀ (hyps : Set (Sequent W)), i ≤ j →
          PTK.Realizes (PTK.thrMono.gen As i j) hyps (depthList As + 1)
            (63 * (sizeList As + 1) ^ 4) ([thr j As] ⟹ [thr i As]) := by
  /- Step 1: the certificate of part P1 in the bridge model, the numbers in unary. -/
  let : HasCode W := hasCode W
  have h0 : PolyTime (fun p : List (Formula W) × ℕ × ℕ => PTK.thrMono.gen p.1 p.2.1 p.2.2) :=
    PTK.thrMono_gen_polyTime
  /- Step 2: the same certificate for lists of units in place of the numbers (same words). -/
  have hcert : PolyT (fun q : List (Formula W) × List Unit × List Unit =>
      PTK.thrMono.gen q.1 q.2.1.length q.2.2.length) := by
    let : Enc ℕ := unaryEnc
    have h1 : PolyT (fun p : List (Formula W) × ℕ × ℕ => PTK.thrMono.gen p.1 p.2.1 p.2.2) := h0
    refine PolyT.of_wd h1 (fun q => (q.1, q.2.1.length, q.2.2.length)) (fun q => ?_)
      (fun _ => rfl)
    obtain ⟨As, l, l'⟩ := q
    change wd (As, List.replicate l.length (), List.replicate l'.length ()) = _
    rw [replicate_length_unit, replicate_length_unit]
  /- Step 3: the machine of the certificate; the list of lines is the derivation of the pack. -/
  obtain ⟨N, c, hfin, hrun⟩ := exists_tm_of_polyT_wd hcert
  refine ⟨N, c, hfin, fun As i j => ⟨?_, fun hyps h => PTK.Realizes.thr_mono As h⟩⟩
  have h := hrun (As, List.replicate i (), List.replicate j ())
  simpa only [List.length_replicate] using h

/-! ### The padded form -/

/-- **The padded form of the bridge.** If, in the bridge model, `e` (from bit strings to
numbers, in unary) and `A` (from a bit string and a list of units to bit strings) are
polynomial-time, there are a Turing machine `N` of Mathlib with finite alphabets and a number
`q` such that on every bit string `x` the machine halts with the output
`A (x, the list of 2 ^ e x units)` within `q (|x| + 2 ^ e x + 1) ^ q` steps. -/
@[blueprint "uni:bridge-padded-machine"
  (statement := /-- Let $e$ map words of bits to numbers and let $A$ map pairs (word of bits,
    list of units) to words of bits, both polynomial-time in the bridge model (numbers in
    unary). Then there are a multi-stack Turing machine $N$ of Mathlib with finite alphabets and
    a constant $q$ such that for every word $x$ the machine $N$, started on $x$, halts with
    $A(x,1^{2^{e(x)}})$ on its output stack after at most $q\,(|x|+2^{e(x)}+1)^q$ steps. -/)]
theorem padded_machine {e : List Bool → ℕ} {A : List Bool × List Unit → List Bool}
    (he : PolyTime e) (hA : PolyTime A) :
    ∃ (N : TM2ComputableAux Bool Bool) (q : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ x : List Bool,
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some ((A (x, PaddedDescent.pad (e x))).map N.outputAlphabet.invFun))
          (q * (x.length + 2 ^ e x + 1) ^ q)) := by
  /- The number in unary is a list of units; its length is the number in binary. -/
  have he' : PolyT e :=
    (PolyT.length (unary_iff.1 he)).congr fun x => List.length_replicate
  exact exists_tm_padded_word he' hA

end Bridge

end TC0SubExp
