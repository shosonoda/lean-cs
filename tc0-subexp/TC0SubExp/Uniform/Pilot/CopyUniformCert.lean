import TC0SubExp.Uniform.Pilot.CopyUniform
import TC0SubExp.Uniform.Pilot.CopyCert

/-!
# The certificate of the erased copy reduction (stage U1a, part C)

`PTK.ofCopyN_polyTime`: in a model of polynomial-time computation with substitution, the erased
generator of the copy reduction, `(G, π) ↦ PTK.ofCopyN G π`, is polynomial-time as a function
of the raw CNF **and** the lines. This is one certificate for one function between fixed types;
the certificate `ofCopy.gen_polyTime` of the pilot was stated for a fixed CNF.

The certificates of the data of the reduction, which the pilot assumed (`CNF.pathLinks`,
`CNF.occVar`), are proved here for their list twins. No field is added to the interface: the
closure properties below are derived in `PolyTimeListModel`.

* `PolyTime.band`, `PolyTime.decide_natEq`: conjunction of Booleans, equality of numbers (from
  the case distinction and the comparison);
* `PolyTime.drop`, `PolyTime.headD`, `PolyTime.getD`: access to a list by an index in unary.
  `l.drop i` is the concatenation of those suffixes `t` of `l` with `|t| + i = |l|` (there is
  at most one), so it is a `flatMap` over `List.tails`;
* `PolyTime.flatten`;
* `pathLinksN_polyTime`, `RawCNF.occVar_polyTime`, `RawCNF.numLits_polyTime`.

Variables are numbers and are encoded like every number of the interface (in unary).
-/

namespace TC0SubExp

open Formula

/-! ### A list lemma: `drop` from `tails` -/

/-- `l.drop i` is the concatenation of the suffixes `t` of `l` with `t.length + i = l.length`
(at most one suffix). -/
theorem List.drop_eq_flatMap_tails {β : Type*} (l : List β) (i : ℕ) :
    l.drop i = l.tails.flatMap fun t => if t.length + i = l.length then t else [] := by
  induction l generalizing i with
  | nil => cases i <;> simp
  | cons a l ih =>
    have hlen : ∀ t ∈ l.tails, t.length ≤ l.length := fun t ht =>
      ((List.mem_tails _ _).1 ht).length_le
    cases i with
    | zero =>
      have h0 : (l.tails.flatMap fun t => if t.length + 0 = (a :: l).length then t else []) =
          [] := by
        refine List.flatMap_eq_nil_iff.2 fun t ht => ?_
        have hne : ¬ (t.length + 0 = (a :: l).length) := by
          have := hlen t ht
          simp only [List.length_cons]
          omega
        simp only [hne, ↓reduceIte]
      rw [List.tails_cons, List.flatMap_cons, h0]
      simp
    | succ j =>
      have hj : (l.tails.flatMap fun t => if t.length + (j + 1) = (a :: l).length then t else [])
          = l.tails.flatMap fun t => if t.length + j = l.length then t else [] :=
        List.flatMap_congr fun t _ => by
          simp only [List.length_cons]
          exact if_congr (by omega) rfl rfl
      rw [List.tails_cons, List.flatMap_cons, hj, ← ih j]
      simp

namespace PolyTime

section Lists

variable [PolyTimeListModel] {α β : Type} [HasCode α] [HasCode β]

/-- Conjunction of Booleans (derived from the case distinction). -/
@[fun_prop] theorem band {a b : α → Bool} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime (fun x => a x && b x) :=
  (cond ha hb (const false)).congr fun x => by cases a x <;> rfl

/-- Equality of numbers in unary (derived from the comparison). -/
@[fun_prop, blueprint "uni:poly-time-nat-eq"
  (statement := /-- In a model with lists: if $x\mapsto m_x$ and $x\mapsto n_x$ (numbers in
    unary) are polynomial-time, then so is the truth value of $m_x=n_x$. -/)]
theorem decide_natEq {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime (fun x => decide (m x = n x)) := by
  have h : PolyTime (fun x => bif decide (m x < n x) then false else
      bif decide (n x < m x) then false else true) := by fun_prop
  refine h.congr fun x => ?_
  by_cases h1 : m x < n x
  · simp [h1, Nat.ne_of_lt h1]
  · by_cases h2 : n x < m x
    · simp [h1, h2, Nat.ne_of_gt h2]
    · simp [Nat.le_antisymm (Nat.not_lt.1 h2) (Nat.not_lt.1 h1)]

/-- `List.drop` with an index in unary (derived: a `flatMap` over the suffixes). -/
@[fun_prop, blueprint "uni:poly-time-drop"
  (statement := /-- In a model with lists: if $x\mapsto l_x$ (a list) and $x\mapsto i_x$ (a
    number in unary) are polynomial-time, then so is $x\mapsto$ the list $l_x$ without its
    first $i_x$ elements: it is the concatenation of the suffixes $t$ of $l_x$ with
    $|t|+i_x=|l_x|$. -/)]
theorem drop {l : α → List β} {i : α → ℕ} (hl : PolyTime l) (hi : PolyTime i) :
    PolyTime (fun x => (l x).drop (i x)) := by
  have h : PolyTime (fun x => (l x).tails.flatMap fun t =>
      if t.length + i x = (l x).length then t else []) := by fun_prop
  exact h.congr fun x => (List.drop_eq_flatMap_tails (l x) (i x)).symm

/-- The first element of a list, with a default value (derived from the case distinction on a
list). -/
@[fun_prop] theorem headD {l : α → List β} {d : α → β} (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime (fun x => (l x).headD (d x)) :=
  listCases (F := fun x l => l.headD (d x)) (d := d) (f := fun _ e _ => e) (fun _ => rfl)
    (fun _ _ _ => rfl) hl hd (by fun_prop)

/-- Access to a list by an index in unary, with a default value. -/
@[fun_prop, blueprint "uni:poly-time-getd"
  (statement := /-- In a model with lists: if $x\mapsto l_x$ (a list), $x\mapsto i_x$ (a number
    in unary) and $x\mapsto d_x$ are polynomial-time, then so is $x\mapsto$ the $i_x$-th element
    of $l_x$ ($d_x$ if there is none). -/)]
theorem getD {l : α → List β} {i : α → ℕ} {d : α → β} (hl : PolyTime l) (hi : PolyTime i)
    (hd : PolyTime d) : PolyTime (fun x => (l x).getD (i x) (d x)) := by
  have h : PolyTime (fun x => ((l x).drop (i x)).headD (d x)) := by fun_prop
  refine h.congr fun x => ?_
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

/-- Concatenation of a list of lists. -/
@[fun_prop] theorem flatten {L : α → List (List β)} (hL : PolyTime L) :
    PolyTime (fun x => (L x).flatten) := by
  have h : PolyTime (fun x => (L x).flatMap fun l => l) := by fun_prop
  exact h.congr fun x => by rw [List.flatMap_id']

end Lists

end PolyTime

/-! ### The certificates of the erased data -/

section Data

variable [PolyTimeListModel] {α : Type} [HasCode α]

/-- Certificate of the test of a link. -/
@[fun_prop] theorem linkTestN_polyTime {f : α → ℕ → ℕ} {pq : α → ℕ × ℕ}
    (hf : PolyTime fun p : α × ℕ => f p.1 p.2) (hpq : PolyTime pq) :
    PolyTime (fun x => linkTestN (f x) (pq x)) := by
  simp only [linkTestN]
  fun_prop

/-- Certificate of the list twin of the links: polynomial-time in the bound `m` (in unary) and
the map `f`, given as a function of the input and a number. -/
@[fun_prop, blueprint "uni:path-links-n-poly-time"
  (statement := /-- In a model with lists: if $x\mapsto m_x$ (in unary) and
    $(x,p)\mapsto f_x(p)$ are polynomial-time, then so is the list of the links of $f_x$ below
    $m_x$. -/)]
theorem pathLinksN_polyTime {m : α → ℕ} {f : α → ℕ → ℕ} (hm : PolyTime m)
    (hf : PolyTime fun p : α × ℕ => f p.1 p.2) :
    PolyTime (fun x => pathLinksN (m x) (f x)) := by
  simp only [pathLinksN]
  fun_prop

/-- Certificate of the number of literal occurrences of a raw CNF. -/
@[fun_prop] theorem RawCNF.numLits_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => (G x).numLits) := by
  simp only [RawCNF.numLits]
  fun_prop

/-- Certificate of the variable of an occurrence of a raw CNF. -/
@[fun_prop, blueprint "uni:raw-occ-var-poly-time"
  (statement := /-- In a model with lists: if $x\mapsto G_x$ (a raw CNF) and $x\mapsto p_x$ (a
    number in unary) are polynomial-time, then so is the variable of the $p_x$-th literal
    occurrence of $G_x$. -/)]
theorem RawCNF.occVar_polyTime {G : α → RawCNF} {p : α → ℕ} (hG : PolyTime G)
    (hp : PolyTime p) : PolyTime (fun x => (G x).occVar (p x)) := by
  simp only [RawCNF.occVar]
  fun_prop

end Data

namespace PTK

/-! ### The certificates of the erased generators -/

section Cert

variable [PolyTimeSubstModel] {α : Type} [HasCode α]

/-- Certificate of the erased generator of the identification of variables: polynomial-time in
the bound, the map of variables and the lines. No hypothesis on the links is left. -/
@[fun_prop] theorem ofEquateN_polyTime {m : α → ℕ} {f : α → ℕ → ℕ} {π : α → Derivation ℕ}
    (hm : PolyTime m) (hf : PolyTime fun p : α × ℕ => f p.1 p.2) (hπ : PolyTime π) :
    PolyTime (fun x => ofEquateN (m x) (f x) (π x)) := by
  simp only [ofEquateN]
  fun_prop

/-- **The certificate of the copy reduction, uniform in the formula**: the erased generator is
polynomial-time as a function of the raw CNF and the lines. -/
@[fun_prop, blueprint "uni:of-copy-n-poly-time"
  (statement := /-- \emph{Certificate of the copy reduction, uniform in the formula.} In a
    model of polynomial-time computation with substitution: if the raw CNF $G_x$ and the list
    of lines $\pi_x$ (with numbers as variables) are polynomial-time functions of the input
    $x$, then so is the value of the erased generator of the copy reduction on $G_x$ and
    $\pi_x$. In particular $(G,\pi)\mapsto$ that value is polynomial-time. -/)]
theorem ofCopyN_polyTime {G : α → RawCNF} {π : α → Derivation ℕ} (hG : PolyTime G)
    (hπ : PolyTime π) : PolyTime (fun x => ofCopyN (G x) (π x)) := by
  simp only [ofCopyN]
  fun_prop

/-- The erased generator of the copy reduction as one function of the pair (raw CNF, lines). -/
theorem ofCopyN_polyTime_pair :
    PolyTime (fun x : RawCNF × Derivation ℕ => ofCopyN x.1 x.2) :=
  ofCopyN_polyTime (by fun_prop) (by fun_prop)

end Cert

end PTK

end TC0SubExp
