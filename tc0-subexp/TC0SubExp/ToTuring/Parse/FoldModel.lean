import TC0SubExp.ToTuring.Closure.Fold
import Architect

/-!
# The fold with a state and a size bound, as a closure property of an abstract model

New file of this project (stage U1b, part P; not part of the port). The parser of the input
word (`Parse.lean`, `ParseCert.lean`) needs one closure property that the abstract interface
of the pilot (`PolyTimeModel`, `PolyTimeListModel`) does not have: a left fold whose state is
arbitrary data, under the hypothesis that the word of the state stays polynomially bounded.
(The recursion schemes of the interface only append to a list, so they need no size
hypothesis; a parser and a traversal of a tree keep a state.)

`FoldWithBound Code len P codeProd codeList` states this property as the **single field** of a
class over the five components of a model that it mentions (the codes of a type, the length of
the word of a value, the predicate "computed in polynomial time", the codes of pairs and of
lists). These are fields of the pilot's `PolyTimeModel` with the same names and types, so the
interface can adopt the field as it is.

`FoldWithBound.of_enc` proves the property for every type of codes that carries an encoding
of the port (`Groundwork.Enc`) and whose codes of pairs and lists carry the port's encodings
of pairs and lists; `FoldWithBound.instEnc` is the case of the port's own codes
(`Code := Enc`). The proof is the ported theorem `Groundwork.PolyT.foldl`
(`Closure/Fold.lean`); `PB.mono_bound` is the only other ported lemma used.

`FoldWithStepBound` is the same for the form of the hypothesis that the parser uses (a bound
on what one step adds to the state; the ported theorem `Groundwork.PolyT.foldl_add`).
-/

namespace TC0SubExp

open Groundwork

/-- **A fold with a state and a size bound.** In a model of polynomial-time computation
(`Code`, `len`, `P`, codes of pairs and lists): if the list `l x`, the initial state `s x` and
the step `g x c e` are polynomial-time, and if for some constant `k` the word of the state
after any number `j` of steps has length at most `k (len x + 1) ^ k`, then the left fold
`x ↦ (l x).foldl (g x) (s x)` is polynomial-time. The step sees the input `x`. -/
@[blueprint "uni:fold-with-bound"
  (statement := /-- \emph{Fold with a state and a size bound.} A model of polynomial-time
    computation (codes of types, the length $|x|$ of the word of a value, a predicate on
    functions between encoded types, codes of pairs and of lists) \emph{has folds with a size
    bound} if the following holds. Let $l(x)$ (a list), $s(x)$ (a state) and $g(x,c,e)$ (the
    next state, from the input, a state and an element) be polynomial-time, and let $k$ be a
    constant such that for every input $x$ and every $j$ the state after the first $j$ elements
    of $l(x)$ has a word of length at most $k\,(|x|+1)^k$. Then
    $x\mapsto g(x,\dots g(x,g(x,s(x),e_1),e_2)\dots,e_m)$, where $l(x)=(e_1,\dots,e_m)$, is
    polynomial-time. -/)]
class FoldWithBound (Code : Type → Type) (len : ∀ {α : Type}, Code α → α → ℕ)
    (P : ∀ {α β : Type}, Code α → Code β → (α → β) → Prop)
    (codeProd : ∀ {α β : Type}, Code α → Code β → Code (α × β))
    (codeList : ∀ {α : Type}, Code α → Code (List α)) : Prop where
  /-- A left fold whose state has a polynomially bounded word is polynomial-time. -/
  foldl : ∀ {α γ ε : Type} {a : Code α} {c : Code γ} {e : Code ε} {l : α → List ε} {s : α → γ}
    {g : α → γ → ε → γ}, P a (codeList e) l → P a c s →
    P (codeProd a (codeProd c e)) c (fun p => g p.1 p.2.1 p.2.2) →
    (∃ k : ℕ, ∀ (x : α) (j : ℕ),
      len c (((l x).take j).foldl (g x) (s x)) ≤ k * (len a x + 1) ^ k) →
    P a c (fun x => (l x).foldl (g x) (s x))

/-- **The certificates of the port have folds with a size bound**, for every type of codes
that carries an encoding of the port: `enc` gives the encoding of a code, and the codes of
pairs and of lists carry the port's encodings of pairs and lists (two hypotheses that hold by
`rfl` for the port's own codes and for the codes of the bridge model, which add an equality
test to an encoding). -/
@[blueprint "uni:fold-with-bound-of-enc"
  (statement := /-- The certificates of the bridge to Mathlib's Turing machines have folds
    with a size bound: this holds for every type of codes each of which carries a tree
    encoding, with the length of the word of the tree as length and `PolyT` for the carried
    encodings as predicate, provided the codes of pairs and of lists carry the tree encodings
    of pairs and of lists. -/)]
theorem FoldWithBound.of_enc {Code : Type → Type} (enc : ∀ {α : Type}, Code α → Enc α)
    (codeProd : ∀ {α β : Type}, Code α → Code β → Code (α × β))
    (codeList : ∀ {α : Type}, Code α → Code (List α))
    (hprod : ∀ {α β : Type} (a : Code α) (b : Code β),
      enc (codeProd a b) = @instEncProd α β (enc a) (enc b))
    (hlist : ∀ {α : Type} (a : Code α), enc (codeList a) = @instEncList α (enc a)) :
    FoldWithBound Code (fun c x => @len _ (enc c) x)
      (fun a b f => @PolyT _ _ (enc a) (enc b) f) codeProd codeList where
  foldl := by
    intro α γ ε a c e l s g hl hs hg hB
    rw [hlist] at hl
    rw [hprod, hprod] at hg
    obtain ⟨k, hk⟩ := hB
    let _ : Enc α := enc a
    let _ : Enc γ := enc c
    let _ : Enc ε := enc e
    exact PolyT.foldl hl hs hg ⟨fun n => k * (n + 1) ^ k, (PB.mono_bound k).1, hk⟩

/-- The port's own codes (`Code := Enc`) have folds with a size bound. -/
instance FoldWithBound.instEnc :
    FoldWithBound Enc (fun a x => @len _ a x) (fun a b f => @PolyT _ _ a b f)
      (fun a b => @instEncProd _ _ a b) (fun a => @instEncList _ a) :=
  FoldWithBound.of_enc (fun a => a) _ _ (fun _ _ => rfl) (fun _ => rfl)

/-! ### The form with a bound on each step

The parser uses the fold in a second form, whose size hypothesis is about **one step** only:
every step adds at most a polynomially bounded number of symbols to the word of the state.
In the port it follows from the first form (`PolyT.foldl_add`), because a polynomial-time
function has a polynomially bounded value, which the abstract interface does not say. It is
stated as a class of its own, so that the interface can adopt either form. -/

/-- **A fold with a state and a bound on each step.** As `FoldWithBound`, with the hypothesis
on the states replaced by: for some constant `k`, every step on an element of `l x` adds at
most `k (len x + 1) ^ k` symbols to the word of the state, whatever the state. -/
@[blueprint "uni:fold-with-step-bound"
  (statement := /-- \emph{Fold with a state and a bound on each step.} A model of
    polynomial-time computation \emph{has folds with a step bound} if the following holds. Let
    $l(x)$, $s(x)$ and $g(x,c,e)$ be polynomial-time, and let $k$ be a constant such that
    $|g(x,c,e)|\le|c|+k\,(|x|+1)^k$ for every input $x$, every state $c$ and every element $e$
    of $l(x)$. Then the left fold of $g(x,\cdot,\cdot)$ over $l(x)$ from $s(x)$ is
    polynomial-time as a function of $x$. -/)]
class FoldWithStepBound (Code : Type → Type) (len : ∀ {α : Type}, Code α → α → ℕ)
    (P : ∀ {α β : Type}, Code α → Code β → (α → β) → Prop)
    (codeProd : ∀ {α β : Type}, Code α → Code β → Code (α × β))
    (codeList : ∀ {α : Type}, Code α → Code (List α)) : Prop where
  /-- A left fold whose steps add polynomially many symbols to the state is polynomial-time. -/
  foldl : ∀ {α γ ε : Type} {a : Code α} {c : Code γ} {e : Code ε} {l : α → List ε} {s : α → γ}
    {g : α → γ → ε → γ}, P a (codeList e) l → P a c s →
    P (codeProd a (codeProd c e)) c (fun p => g p.1 p.2.1 p.2.2) →
    (∃ k : ℕ, ∀ (x : α) (y : γ), ∀ z ∈ l x,
      len c (g x y z) ≤ len c y + k * (len a x + 1) ^ k) →
    P a c (fun x => (l x).foldl (g x) (s x))

/-- The certificates of the port have folds with a step bound, for every type of codes that
carries an encoding of the port (hypotheses as in `FoldWithBound.of_enc`). The proof is the
ported theorem `Groundwork.PolyT.foldl_add`. -/
theorem FoldWithStepBound.of_enc {Code : Type → Type} (enc : ∀ {α : Type}, Code α → Enc α)
    (codeProd : ∀ {α β : Type}, Code α → Code β → Code (α × β))
    (codeList : ∀ {α : Type}, Code α → Code (List α))
    (hprod : ∀ {α β : Type} (a : Code α) (b : Code β),
      enc (codeProd a b) = @instEncProd α β (enc a) (enc b))
    (hlist : ∀ {α : Type} (a : Code α), enc (codeList a) = @instEncList α (enc a)) :
    FoldWithStepBound Code (fun c x => @len _ (enc c) x)
      (fun a b f => @PolyT _ _ (enc a) (enc b) f) codeProd codeList where
  foldl := by
    intro α γ ε a c e l s g hl hs hg hB
    rw [hlist] at hl
    rw [hprod, hprod] at hg
    obtain ⟨k, hk⟩ := hB
    let _ : Enc α := enc a
    let _ : Enc γ := enc c
    let _ : Enc ε := enc e
    exact PolyT.foldl_add hl hs hg ⟨fun n => k * (n + 1) ^ k, (PB.mono_bound k).1, hk⟩

/-- The port's own codes (`Code := Enc`) have folds with a step bound. -/
instance FoldWithStepBound.instEnc :
    FoldWithStepBound Enc (fun a x => @len _ a x) (fun a b f => @PolyT _ _ a b f)
      (fun a b => @instEncProd _ _ a b) (fun a => @instEncList _ a) :=
  FoldWithStepBound.of_enc (fun a => a) _ _ (fun _ _ => rfl) (fun _ => rfl)

end TC0SubExp
