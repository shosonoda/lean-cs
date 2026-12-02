import TC0SubExp.Uniform.Pilot.Realizes

/-!
# The interface "computed in polynomial time" (pilot U0 of the uniformity theorem, part P1)

The certificates of the
generators (`Realizes.lean`, the pack files) are proved against an **abstract model**: a class
that lists the closure properties used, as the main theorem of the library was proved against
`ArithPackage`. The intended instance is the predicate `PolyT` of the bridge to Mathlib's
machines (`Turing.FinTM2`); a theorem proved "for every `PolyTimeModel`" has content only
together with such an instance.

## Contents

* `PolyTimeModel` (the core): encodings `Code α` of types, the length `len` of the word of a
  value, the predicate `P` on functions between encoded types, encodings of `Unit`, `Bool`,
  `ℕ`, products, lists, formulas and sequents, and the closure properties: identity, constants,
  composition, pairing and projections, `::`, `++`, the formula constructors and the sequent
  constructor. This is the fragment used by the generators of `Proof/Compose.lean`.
* `PolyTimeListModel` (extension): Boolean case distinction, `List.reverse`, `List.map`,
  `List.flatMap`, `List.tails`, case distinction on a list, `List.length`, `List.range`,
  addition, truncated subtraction and `<` on numbers, and `PTK.Derivation.upTo`. This is what
  the generators of `Proof/Threshold.lean` use in addition.
* `HasCode α`: the type `α` has a chosen encoding; `PolyTime f`: the function `f` between
  encoded types is in the class. `PolyTime` is registered for `fun_prop`, and every closure
  property is a `fun_prop` lemma (`PolyTime.id'`, `PolyTime.comp`, …).
* Derived closure properties: `PolyTime.ite`, `PolyTime.natCases`, and two **recursion
  schemes** for generators defined by structural recursion, in the form of the unfolding
  equations of the generator: `PolyTime.natRecWrap` (`f (k+1) = pre k ++ f k ++ post k`) and
  `PolyTime.listRecAppend` (`f (e :: r) = f r ++ F e r`). They are proved from `flatMap`,
  `range`, `reverse`, `tails`: a generator that only appends lines needs no size hypothesis.

## Conventions that an instance must respect

* Natural numbers are data **in unary** (`List.range n` has `n` elements, so
  `PolyTimeListModel.range` holds only if the word of `n` has length at least about `n`).
  This is the convention of the design note (indices and lengths in unary). A threshold index
  inside a formula may be written in any way by `codeFormula`.
* The model is restricted to `Type` (universe `0`), like the precedent; the generators are
  universe polymorphic and are specialized in the certificates.
* Fields are only added in new classes that extend the existing ones, so that an instance of
  `PolyTimeModel` stays valid.
-/

namespace TC0SubExp

open Formula

/-! ### The core model -/

/-- An abstract model of polynomial-time computation on encoded data: the closure properties
used by the certificates of the non-recursive generators. The intended instance is the
predicate `PolyT` of the bridge to `Turing.FinTM2`. -/
@[blueprint "uni:poly-time-model"
  (statement := /-- A \emph{model of polynomial-time computation} consists of: for every type
    $\alpha$ a type of \emph{encodings} of $\alpha$, with a length $|x|$ of the word of a value
    $x$; a predicate on functions between encoded types (``computed in polynomial time'');
    encodings of the one-point type, the Booleans, the natural numbers (in unary), products,
    lists, formulas and sequents. The predicate is closed under: the identity, constants,
    composition, pairing, the two projections, adding an element in front of a list,
    concatenation of lists, the constructors of formulas (variable, negation, threshold) and the
    constructor of sequents. -/)]
class PolyTimeModel where
  /-- The encodings of a type (how its values are written as words). -/
  Code : Type → Type
  /-- The length of the word of a value. -/
  len : ∀ {α : Type}, Code α → α → ℕ
  /-- The predicate "computed in polynomial time" on functions between encoded types. -/
  P : ∀ {α β : Type}, Code α → Code β → (α → β) → Prop
  /-- The encoding of the one-point type. -/
  codeUnit : Code Unit
  /-- The encoding of the Booleans. -/
  codeBool : Code Bool
  /-- The encoding of the natural numbers (unary, see the module docstring). -/
  codeNat : Code ℕ
  /-- The encoding of pairs. -/
  codeProd : ∀ {α β : Type}, Code α → Code β → Code (α × β)
  /-- The encoding of lists. -/
  codeList : ∀ {α : Type}, Code α → Code (List α)
  /-- The encoding of formulas over encoded variables. -/
  codeFormula : ∀ {W : Type}, Code W → Code (Formula W)
  /-- The encoding of sequents over encoded variables. -/
  codeSequent : ∀ {W : Type}, Code W → Code (Sequent W)
  /-- The identity. -/
  id : ∀ {α : Type} (a : Code α), P a a (fun x => x)
  /-- Constant functions. -/
  const : ∀ {α β : Type} (a : Code α) (b : Code β) (y : β), P a b (fun _ => y)
  /-- Composition. -/
  comp : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {f : β → γ} {g : α → β},
    P b c f → P a b g → P a c (fun x => f (g x))
  /-- Pairing. -/
  prodMk : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {f : α → β} {g : α → γ},
    P a b f → P a c g → P a (codeProd b c) (fun x => (f x, g x))
  /-- First projection. -/
  fst : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {f : α → β × γ},
    P a (codeProd b c) f → P a b (fun x => (f x).1)
  /-- Second projection. -/
  snd : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {f : α → β × γ},
    P a (codeProd b c) f → P a c (fun x => (f x).2)
  /-- An element in front of a list. -/
  cons : ∀ {α β : Type} {a : Code α} {b : Code β} {f : α → β} {l : α → List β},
    P a b f → P a (codeList b) l → P a (codeList b) (fun x => f x :: l x)
  /-- Concatenation of lists. -/
  append : ∀ {α β : Type} {a : Code α} {b : Code β} {l₁ l₂ : α → List β},
    P a (codeList b) l₁ → P a (codeList b) l₂ → P a (codeList b) (fun x => l₁ x ++ l₂ x)
  /-- The formula constructor `var`. -/
  var : ∀ {α W : Type} {a : Code α} {w : Code W} {v : α → W},
    P a w v → P a (codeFormula w) (fun x => Formula.var (v x))
  /-- The formula constructor `neg`. -/
  neg : ∀ {α W : Type} {a : Code α} {w : Code W} {A : α → Formula W},
    P a (codeFormula w) A → P a (codeFormula w) (fun x => Formula.neg (A x))
  /-- The formula constructor `thr` (the index is a number in unary). -/
  thr : ∀ {α W : Type} {a : Code α} {w : Code W} {j : α → ℕ} {As : α → List (Formula W)},
    P a codeNat j → P a (codeList (codeFormula w)) As →
      P a (codeFormula w) (fun x => Formula.thr (j x) (As x))
  /-- The sequent constructor. -/
  seq : ∀ {α W : Type} {a : Code α} {w : Code W} {Γ Δ : α → List (Formula W)},
    P a (codeList (codeFormula w)) Γ → P a (codeList (codeFormula w)) Δ →
      P a (codeSequent w) (fun x => Γ x ⟹ Δ x)

/-- The type `α` has a chosen encoding in the model. -/
@[blueprint "uni:has-code"
  (statement := /-- A type \emph{has a code} in a model of polynomial-time computation if one of
    its encodings is chosen. The one-point type, the Booleans, the natural numbers, products,
    lists, formulas and sequents of types with a code have a code. -/)]
class HasCode [PolyTimeModel] (α : Type) where
  /-- The chosen encoding. -/
  code : PolyTimeModel.Code α

section Core

variable [PolyTimeModel] {α β γ δ W : Type}

instance : HasCode Unit := ⟨PolyTimeModel.codeUnit⟩
instance : HasCode Bool := ⟨PolyTimeModel.codeBool⟩
instance : HasCode ℕ := ⟨PolyTimeModel.codeNat⟩
instance [HasCode α] [HasCode β] : HasCode (α × β) :=
  ⟨PolyTimeModel.codeProd HasCode.code HasCode.code⟩
instance [HasCode α] : HasCode (List α) := ⟨PolyTimeModel.codeList HasCode.code⟩
instance [HasCode W] : HasCode (Formula W) := ⟨PolyTimeModel.codeFormula HasCode.code⟩
instance [HasCode W] : HasCode (Sequent W) := ⟨PolyTimeModel.codeSequent HasCode.code⟩

/-- The length of the word of a value in the chosen encoding. -/
def codeLen [HasCode α] (x : α) : ℕ := PolyTimeModel.len HasCode.code x

/-- The function `f` between encoded types is computed in polynomial time, in the abstract
model. -/
@[fun_prop, blueprint "uni:poly-time"
  (statement := /-- A function $f\colon\alpha\to\beta$ between types with a code is
    \emph{polynomial-time} (in a model of polynomial-time computation) if it satisfies the
    predicate of the model for the chosen encodings. -/)]
def PolyTime [HasCode α] [HasCode β] (f : α → β) : Prop :=
  PolyTimeModel.P (HasCode.code (α := α)) (HasCode.code (α := β)) f

namespace PolyTime

variable [HasCode α] [HasCode β] [HasCode γ] [HasCode δ] [HasCode W]

/-- `PolyTime` passes to a function with the same values. -/
theorem congr {f g : α → β} (h : PolyTime f) (e : ∀ x, f x = g x) : PolyTime g := by
  obtain rfl : f = g := funext e
  exact h

@[fun_prop] theorem id' : PolyTime (fun x : α => x) := PolyTimeModel.id _

@[fun_prop] theorem const (b : β) : PolyTime (fun _ : α => b) := PolyTimeModel.const _ _ b

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => f (g x)) := PolyTimeModel.comp hf hg

@[fun_prop] theorem prodMk {f : α → β} {g : α → γ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => (f x, g x)) := PolyTimeModel.prodMk hf hg

@[fun_prop] theorem fst {f : α → β × γ} (hf : PolyTime f) : PolyTime (fun x => (f x).1) :=
  PolyTimeModel.fst hf

@[fun_prop] theorem snd {f : α → β × γ} (hf : PolyTime f) : PolyTime (fun x => (f x).2) :=
  PolyTimeModel.snd hf

@[fun_prop] theorem cons {f : α → β} {l : α → List β} (hf : PolyTime f) (hl : PolyTime l) :
    PolyTime (fun x => f x :: l x) := PolyTimeModel.cons hf hl

@[fun_prop] theorem append {l₁ l₂ : α → List β} (h₁ : PolyTime l₁) (h₂ : PolyTime l₂) :
    PolyTime (fun x => l₁ x ++ l₂ x) := PolyTimeModel.append h₁ h₂

@[fun_prop] theorem var {v : α → W} (hv : PolyTime v) : PolyTime (fun x => Formula.var (v x)) :=
  PolyTimeModel.var hv

@[fun_prop] theorem neg {A : α → Formula W} (hA : PolyTime A) :
    PolyTime (fun x => Formula.neg (A x)) := PolyTimeModel.neg hA

@[fun_prop] theorem thr {j : α → ℕ} {As : α → List (Formula W)} (hj : PolyTime j)
    (hAs : PolyTime As) : PolyTime (fun x => Formula.thr (j x) (As x)) :=
  PolyTimeModel.thr hj hAs

@[fun_prop] theorem seq {Γ Δ : α → List (Formula W)} (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime (fun x => (Γ x ⟹ Δ x)) := PolyTimeModel.seq hΓ hΔ

/-- A function of two arguments applied to two polynomial-time functions. -/
theorem comp₂ {f : α → β → γ} {a : δ → α} {b : δ → β}
    (hf : PolyTime fun p : α × β => f p.1 p.2) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime (fun x => f (a x) (b x)) :=
  comp (g := fun x => (a x, b x)) hf (prodMk ha hb)

end PolyTime

end Core

/-! ### The extension: case distinctions, list functions, unary numbers -/

/-- A model of polynomial-time computation with the list functions, the functions on unary
numbers and the case distinctions used by the certificates of generators that iterate over a
list of indices. -/
@[blueprint "uni:poly-time-list-model"
  (statement := /-- A \emph{model of polynomial-time computation with lists} is a model whose
    predicate is also closed under: case distinction on a Boolean; reversal of a list; mapping a
    function over a list and concatenating the results of a function over a list (the function
    may depend on the input); the list of all suffixes of a list; case distinction on a list
    (empty, or a first element and a rest); the length of a list; the list $0,\dots,n-1$;
    addition, truncated subtraction and comparison of natural numbers (in unary); and the
    truncation $\pi{\restriction}P$ of a list of lines. -/)]
class PolyTimeListModel extends PolyTimeModel where
  /-- Case distinction on a Boolean. -/
  cond : ∀ {α β : Type} {a : Code α} {b : Code β} {c : α → Bool} {f g : α → β},
    P a codeBool c → P a b f → P a b g → P a b (fun x => bif c x then f x else g x)
  /-- Reversal of a list. -/
  reverse : ∀ {α β : Type} {a : Code α} {b : Code β} {l : α → List β},
    P a (codeList b) l → P a (codeList b) (fun x => (l x).reverse)
  /-- Mapping a function, which may depend on the input, over a list. -/
  map : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {f : α → β → γ}
    {l : α → List β}, P (codeProd a b) c (fun p => f p.1 p.2) → P a (codeList b) l →
      P a (codeList c) (fun x => (l x).map (f x))
  /-- Concatenating the values of a function, which may depend on the input, over a list. -/
  flatMap : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {f : α → β → List γ}
    {l : α → List β}, P (codeProd a b) (codeList c) (fun p => f p.1 p.2) → P a (codeList b) l →
      P a (codeList c) (fun x => (l x).flatMap (f x))
  /-- The list of all suffixes of a list. -/
  tails : ∀ {α β : Type} {a : Code α} {b : Code β} {l : α → List β},
    P a (codeList b) l → P a (codeList (codeList b)) (fun x => (l x).tails)
  /-- Case distinction on a list, for a function `F` given by its two unfolding equations. -/
  listCases : ∀ {α β γ : Type} {a : Code α} {b : Code β} {c : Code γ} {F : α → List β → γ}
    {d : α → γ} {f : α → β → List β → γ} {l : α → List β},
    (∀ x, F x [] = d x) → (∀ x e r, F x (e :: r) = f x e r) → P a (codeList b) l → P a c d →
      P (codeProd a (codeProd b (codeList b))) c (fun p => f p.1 p.2.1 p.2.2) →
      P a c (fun x => F x (l x))
  /-- The length of a list (a number in unary). -/
  length : ∀ {α β : Type} {a : Code α} {b : Code β} {l : α → List β},
    P a (codeList b) l → P a codeNat (fun x => (l x).length)
  /-- The list `0, …, n - 1` of a number in unary. -/
  range : ∀ {α : Type} {a : Code α} {n : α → ℕ},
    P a codeNat n → P a (codeList codeNat) (fun x => List.range (n x))
  /-- Addition of numbers in unary. -/
  add : ∀ {α : Type} {a : Code α} {m n : α → ℕ},
    P a codeNat m → P a codeNat n → P a codeNat (fun x => m x + n x)
  /-- Truncated subtraction of numbers in unary. -/
  sub : ∀ {α : Type} {a : Code α} {m n : α → ℕ},
    P a codeNat m → P a codeNat n → P a codeNat (fun x => m x - n x)
  /-- Comparison of numbers in unary. -/
  natLt : ∀ {α : Type} {a : Code α} {m n : α → ℕ},
    P a codeNat m → P a codeNat n → P a codeBool (fun x => decide (m x < n x))
  /-- The lines of a derivation up to the first occurrence of a sequent
  (`PTK.Derivation.upTo`; an equality test on sequents). -/
  upTo : ∀ {α W : Type} [DecidableEq (Sequent W)] {a : Code α} {w : Code W}
    {S : α → Sequent W} {π : α → PTK.Derivation W},
    P a (codeSequent w) S → P a (codeList (codeSequent w)) π →
      P a (codeList (codeSequent w)) (fun x => PTK.Derivation.upTo (S x) (π x))

section Lists

variable [PolyTimeListModel] {α β γ δ W : Type}

namespace PolyTime

variable [HasCode α] [HasCode β] [HasCode γ] [HasCode δ] [HasCode W]

@[fun_prop] theorem cond {c : α → Bool} {f g : α → β} (hc : PolyTime c) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (fun x => bif c x then f x else g x) :=
  PolyTimeListModel.cond hc hf hg

/-- Case distinction on a decidable proposition whose Boolean value is polynomial-time. -/
@[fun_prop] theorem ite {c : α → Prop} [DecidablePred c] {f g : α → β}
    (hc : PolyTime fun x => decide (c x)) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => if c x then f x else g x) :=
  (cond hc hf hg).congr fun x => by by_cases h : c x <;> simp [h]

@[fun_prop] theorem reverse {l : α → List β} (hl : PolyTime l) :
    PolyTime (fun x => (l x).reverse) := PolyTimeListModel.reverse hl

@[fun_prop] theorem map {f : α → β → γ} {l : α → List β}
    (hf : PolyTime fun p : α × β => f p.1 p.2) (hl : PolyTime l) :
    PolyTime (fun x => (l x).map (f x)) := PolyTimeListModel.map hf hl

@[fun_prop] theorem flatMap {f : α → β → List γ} {l : α → List β}
    (hf : PolyTime fun p : α × β => f p.1 p.2) (hl : PolyTime l) :
    PolyTime (fun x => (l x).flatMap (f x)) := PolyTimeListModel.flatMap hf hl

@[fun_prop] theorem tails {l : α → List β} (hl : PolyTime l) :
    PolyTime (fun x => (l x).tails) := PolyTimeListModel.tails hl

/-- Case distinction on a list, for a function `F` given by its two unfolding equations. -/
theorem listCases {F : α → List β → γ} {d : α → γ} {f : α → β → List β → γ} {l : α → List β}
    (h0 : ∀ x, F x [] = d x) (hs : ∀ x e r, F x (e :: r) = f x e r) (hl : PolyTime l)
    (hd : PolyTime d) (hf : PolyTime fun p : α × β × List β => f p.1 p.2.1 p.2.2) :
    PolyTime (fun x => F x (l x)) := PolyTimeListModel.listCases h0 hs hl hd hf

@[fun_prop] theorem length {l : α → List β} (hl : PolyTime l) :
    PolyTime (fun x => (l x).length) := PolyTimeListModel.length hl

@[fun_prop] theorem range {n : α → ℕ} (hn : PolyTime n) :
    PolyTime (fun x => List.range (n x)) := PolyTimeListModel.range hn

@[fun_prop] theorem add {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime (fun x => m x + n x) := PolyTimeListModel.add hm hn

@[fun_prop] theorem sub {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime (fun x => m x - n x) := PolyTimeListModel.sub hm hn

@[fun_prop] theorem decide_lt {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime (fun x => decide (m x < n x)) := PolyTimeListModel.natLt hm hn

@[fun_prop] theorem upTo [DecidableEq (Sequent W)] {S : α → Sequent W}
    {π : α → PTK.Derivation W} (hS : PolyTime S) (hπ : PolyTime π) :
    PolyTime (fun x => PTK.Derivation.upTo (S x) (π x)) := PolyTimeListModel.upTo hS hπ

/-! ### Derived closure properties: case distinction on a number, recursion schemes -/

/-- Case distinction on a number, for a function `F` given by its two unfolding equations. -/
@[blueprint "uni:poly-time-nat-cases"
  (statement := /-- Let $F(x,k)$ satisfy $F(x,0)=b(x)$ and $F(x,k+1)=g(x,k)$ with $b$, $g$ and
    $n$ polynomial-time. Then $x\mapsto F(x,n(x))$ is polynomial-time. -/)]
theorem natCases {F : α → ℕ → γ} {b : α → γ} {g : α → ℕ → γ} {n : α → ℕ}
    (h0 : ∀ x, F x 0 = b x) (hs : ∀ x k, F x (k + 1) = g x k) (hb : PolyTime b)
    (hg : PolyTime fun p : α × ℕ => g p.1 p.2) (hn : PolyTime n) :
    PolyTime (fun x => F x (n x)) := by
  have h : PolyTime (fun x => if 0 < n x then g x (n x - 1) else b x) :=
    ite (by fun_prop) (comp₂ hg id' (by fun_prop)) hb
  refine h.congr fun x => ?_
  rcases Nat.eq_zero_or_pos (n x) with h0' | hpos
  · simp [h0', h0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hpos)
    simp [hk, hs]

/-- Recursion on a number in unary, for a list-valued function that wraps the previous value:
`f x (k + 1) = pre x k ++ f x k ++ post x k`. No size hypothesis is needed. -/
@[blueprint "uni:poly-time-nat-rec-wrap"
  (statement := /-- Let $f(x,k)$ be list-valued with $f(x,0)=b(x)$ and
    $f(x,k+1)=\mathrm{pre}(x,k)\,f(x,k)\,\mathrm{post}(x,k)$ (concatenation), where $b$,
    $\mathrm{pre}$, $\mathrm{post}$ and $n$ are polynomial-time ($n$ in unary). Then
    $x\mapsto f(x,n(x))$ is polynomial-time: it is the concatenation of the
    $\mathrm{pre}(x,k)$ for $k=n-1,\dots,0$, of $b(x)$ and of the $\mathrm{post}(x,k)$ for
    $k=0,\dots,n-1$. -/)]
theorem natRecWrap {f : α → ℕ → List γ} {b : α → List γ} {pre post : α → ℕ → List γ}
    {n : α → ℕ} (h0 : ∀ x, f x 0 = b x)
    (hs : ∀ x k, f x (k + 1) = pre x k ++ f x k ++ post x k) (hb : PolyTime b)
    (hpre : PolyTime fun p : α × ℕ => pre p.1 p.2)
    (hpost : PolyTime fun p : α × ℕ => post p.1 p.2) (hn : PolyTime n) :
    PolyTime (fun x => f x (n x)) := by
  have key : ∀ x k, f x k =
      (List.range k).reverse.flatMap (pre x) ++ b x ++ (List.range k).flatMap (post x) := by
    intro x k
    induction k with
    | zero => simp [h0]
    | succ k ih => simp [hs, ih, List.range_succ, List.append_assoc]
  have h : PolyTime (fun x => (List.range (n x)).reverse.flatMap (pre x) ++ b x ++
      (List.range (n x)).flatMap (post x)) := by fun_prop
  exact h.congr fun x => (key x (n x)).symm

/-- The chunk of a list recursion at a suffix of the list. -/
private def chunkAt (F : α → β → List β → List γ) (x : α) : List β → List γ
  | [] => []
  | e :: r => F x e r

/-- Recursion on a list, for a list-valued function that appends a chunk computed from the
first element and the rest: `f x (e :: r) = f x r ++ F x e r`. No size hypothesis is needed. -/
@[blueprint "uni:poly-time-list-rec-append"
  (statement := /-- Let $f(x,l)$ be list-valued with $f(x,())=b(x)$ and
    $f(x,(e,r))=f(x,r)\,F(x,e,r)$ (concatenation), where $b$, $F$ and $l$ are polynomial-time.
    Then $x\mapsto f(x,l(x))$ is polynomial-time: it is $b(x)$ followed by the chunks
    $F(x,e,r)$ over the nonempty suffixes $(e,r)$ of $l(x)$, the shortest first. -/)]
theorem listRecAppend {f : α → List β → List γ} {b : α → List γ} {F : α → β → List β → List γ}
    {l : α → List β} (h0 : ∀ x, f x [] = b x) (hs : ∀ x e r, f x (e :: r) = f x r ++ F x e r)
    (hb : PolyTime b) (hF : PolyTime fun p : α × β × List β => F p.1 p.2.1 p.2.2)
    (hl : PolyTime l) : PolyTime (fun x => f x (l x)) := by
  have key : ∀ x r, f x r = b x ++ r.tails.reverse.flatMap (chunkAt F x) := by
    intro x r
    induction r with
    | nil => simp [h0, chunkAt]
    | cons e r ih => simp [hs, ih, chunkAt, List.append_assoc]
  have hc : PolyTime (fun p : α × List β => chunkAt F p.1 p.2) :=
    listCases (F := fun p : α × List β => chunkAt F p.1) (d := fun _ => [])
      (f := fun p e r => F p.1 e r) (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop)
      (by fun_prop) (comp (g := fun q : (α × List β) × β × List β => (q.1.1, q.2.1, q.2.2)) hF
        (by fun_prop))
  have h : PolyTime (fun x => b x ++ (l x).tails.reverse.flatMap (chunkAt F x)) := by fun_prop
  exact h.congr fun x => (key x (l x)).symm

end PolyTime

end Lists

end TC0SubExp

/-! ### The standard certificate tactic -/

namespace TC0SubExp

/-- `gen_cert [X.gen, X.pack]` proves the certificate of a generator: it unfolds the given
definitions (the named generator and its pack) and the rule generators of `Realizes.lean`, and
closes the goal by `fun_prop`, which uses the closure properties of the model and the
certificates of the generators that the pack calls. -/
macro "gen_cert" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ts,*, PTK.genHyp, PTK.genRule₀, PTK.genRule₁, PTK.genRule₂,
      PTK.genRestate, PTK.Rule.conclusion]; fun_prop))

end TC0SubExp
