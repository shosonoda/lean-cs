import TC0SubExp.Uniform.Pilot.CertFOModel
import TC0SubExp.ToTuring.Parse.FoldModel
import TC0SubExp.Uniform.Side.ElimList

/-!
# The certificate of the integer elimination

The first certificate of an algorithm with a loop over binary integers: the fraction-free
Bareiss–Jordan elimination on lists (`ElimList.lean`) and the integer kernel vector are
polynomial-time in the abstract model for first-order certificates, extended by two classes
of primitives whose machine instances are proved in `Pilot/BridgeIntDiv.lean`.

* `PolyTimeBoundedFold`: the left fold with a state and a size bound (`FoldWithBound` of
  `ToTuring/Parse/FoldModel.lean`, over the components of the model) and the **size laws** of
  the codes of numbers (unary), pairs and lists: upper bounds of the length of a word by the
  lengths of its parts, lower bounds of the length of a word by its parts. The size laws are
  what turns a semantic invariant of a loop (entries bounded by a number) into the hypothesis
  of the fold (the word of the state is polynomially bounded).
* `PolyTimeIntDiv`: the integer division `Int.ediv` and the size laws of the code of integers
  (the length of the word of `z` is between the bit length of `|z|` and a constant times it).
* `PolyTime.foldlBound`: the fold in the form used by the certificates (with `codeLen`).
* `elimL_polyTime`: the elimination on lists; `kerVecL_polyTime`: the kernel vector on lists.
-/

namespace TC0SubExp

open Uniform.Side Cslib.LinearAlgebra

/-! ## The classes of primitives -/

@[blueprint "uni:poly-time-bounded-fold"
  (statement := /-- A model of polynomial-time computation \emph{has bounded folds} if it has
    folds with a size bound (Definition `uni:fold-with-bound`) and its codes satisfy the size
    laws: for a constant $c$, the word of a number $n$ (in unary) has length between $n$ and
    $c(n+1)$; the word of a pair $(x,y)$ has length at least that of $x$ and that of $y$ and at
    most $|x|+|y|+c$; the word of a list $l$ has length at least the length of $l$ and that of
    each element, and at most $(\mathrm{length}(l)+1)(L+c)$ if every element has length at
    most $L$. -/)]
class PolyTimeBoundedFold [PolyTimeModel] : Prop where
  /-- Left folds whose state has a polynomially bounded word are polynomial-time. -/
  fold : FoldWithBound PolyTimeModel.Code PolyTimeModel.len PolyTimeModel.P
    PolyTimeModel.codeProd PolyTimeModel.codeList
  /-- The word of a number in unary is at most linear in the number. -/
  len_nat : ∃ c : ℕ, ∀ n : ℕ, PolyTimeModel.len PolyTimeModel.codeNat n ≤ c * (n + 1)
  /-- The word of a number in unary is at least as long as the number. -/
  le_len_nat : ∀ n : ℕ, n ≤ PolyTimeModel.len PolyTimeModel.codeNat n
  /-- The word of a pair is at most the two words and a constant. -/
  len_prod : ∃ c : ℕ, ∀ {α β : Type} (a : PolyTimeModel.Code α) (b : PolyTimeModel.Code β)
    (x : α) (y : β), PolyTimeModel.len (PolyTimeModel.codeProd a b) (x, y) ≤
      PolyTimeModel.len a x + PolyTimeModel.len b y + c
  /-- The word of a pair is at least as long as each component. -/
  le_len_prod : ∀ {α β : Type} (a : PolyTimeModel.Code α) (b : PolyTimeModel.Code β)
    (x : α) (y : β), PolyTimeModel.len a x ≤ PolyTimeModel.len (PolyTimeModel.codeProd a b) (x, y) ∧
      PolyTimeModel.len b y ≤ PolyTimeModel.len (PolyTimeModel.codeProd a b) (x, y)
  /-- The word of a list is at most its length times the bound of its elements, plus
  constants. -/
  len_list : ∃ c : ℕ, ∀ {α : Type} (a : PolyTimeModel.Code α) (l : List α) (L : ℕ),
    (∀ e ∈ l, PolyTimeModel.len a e ≤ L) →
      PolyTimeModel.len (PolyTimeModel.codeList a) l ≤ (l.length + 1) * (L + c)
  /-- The word of a list is at least as long as the list and as each element. -/
  le_len_list : ∀ {α : Type} (a : PolyTimeModel.Code α) (l : List α),
    l.length ≤ PolyTimeModel.len (PolyTimeModel.codeList a) l ∧
      ∀ e ∈ l, PolyTimeModel.len a e ≤ PolyTimeModel.len (PolyTimeModel.codeList a) l

@[blueprint "uni:poly-time-int-div"
  (statement := /-- A model for first-order certificates \emph{has integer division} if the
    quotient $(a,b)\mapsto\lfloor a/b\rfloor$ (Euclidean division of integers, $0$ for $b=0$)
    is polynomial-time and, for a constant $c$, the word of an integer $z$ has length between
    the number of binary digits of $|z|$ and $c$ times that number plus $c$. -/)]
class PolyTimeIntDiv [PolyTimeCertFOModel] : Prop where
  /-- Euclidean division of integers. -/
  intDiv : PolyTimeModel.P (PolyTimeModel.codeProd PolyTimeCertFOCodes.codeInt
    PolyTimeCertFOCodes.codeInt) PolyTimeCertFOCodes.codeInt (fun p : ℤ × ℤ => p.1 / p.2)
  /-- The word of an integer is at most linear in its bit length. -/
  len_int : ∃ c : ℕ, ∀ z : ℤ,
    PolyTimeModel.len PolyTimeCertFOCodes.codeInt z ≤ c * (z.natAbs.size + 1)
  /-- The word of an integer is at least as long as its bit length. -/
  size_le_len_int : ∀ z : ℤ, z.natAbs.size ≤ PolyTimeModel.len PolyTimeCertFOCodes.codeInt z

/-! ## Derived forms -/

section Derived

variable {α β γ ε : Type}

namespace PolyTime

/-- **The fold with a size bound**, in the form of the certificates: if the list, the start
and the step are polynomial-time and the word of the state after any number of steps is
polynomially bounded in the word of the input, the fold is polynomial-time. -/
@[blueprint "uni:poly-time-foldl-bound"
  (statement := /-- In a model with bounded folds: let $l(x)$, $s(x)$ and $g(x,c,e)$ be
    polynomial-time and $k$ a constant such that the state after the first $j$ elements of
    $l(x)$ has a word of length at most $k(|x|+1)^k$, for all $x$ and $j$. Then
    $x\mapsto$ the left fold of $g(x,\cdot,\cdot)$ over $l(x)$ from $s(x)$ is
    polynomial-time. -/)]
theorem foldlBound [PolyTimeModel] [PolyTimeBoundedFold] [HasCode α] [HasCode γ] [HasCode ε]
    {l : α → List ε} {s : α → γ} {g : α → γ → ε → γ} (hl : PolyTime l) (hs : PolyTime s)
    (hg : PolyTime fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    (hB : ∃ k : ℕ, ∀ (x : α) (j : ℕ),
      codeLen (((l x).take j).foldl (g x) (s x)) ≤ k * (codeLen x + 1) ^ k) :
    PolyTime fun x => (l x).foldl (g x) (s x) :=
  PolyTimeBoundedFold.fold.foldl hl hs hg hB

@[fun_prop, blueprint "uni:poly-time-int-div-fn"
  (statement := /-- In a model with integer division, the quotient of two polynomial-time
    integer-valued functions is polynomial-time. -/)]
theorem intDiv [PolyTimeCertFOModel] [PolyTimeIntDiv] [HasCode α] {a b : α → ℤ}
    (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x / b x :=
  comp (f := fun p : ℤ × ℤ => p.1 / p.2) PolyTimeIntDiv.intDiv (prodMk ha hb)

@[fun_prop, blueprint "uni:poly-time-int-sub"
  (statement := /-- The difference of two polynomial-time integer-valued functions is
    polynomial-time. -/)]
theorem intSub [PolyTimeCertFOModel] [HasCode α] {a b : α → ℤ}
    (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x - b x :=
  (intAdd ha (intNeg hb)).congr fun _ => (Int.sub_eq_add_neg).symm

end PolyTime

/-! ### The size laws in terms of `codeLen` -/

section Laws

variable [PolyTimeModel] [PolyTimeBoundedFold]

@[blueprint "uni:code-len-nat-le"
  (statement := /-- In a model with bounded folds the word of a number $n$ has length at most
    $c(n+1)$. -/)]
theorem codeLen_nat_le : ∃ c : ℕ, ∀ n : ℕ, codeLen n ≤ c * (n + 1) :=
  PolyTimeBoundedFold.len_nat

@[blueprint "uni:le-code-len-nat"
  (statement := /-- In a model with bounded folds a number is at most the length of its word. -/)]
theorem le_codeLen_nat (n : ℕ) : n ≤ codeLen n := PolyTimeBoundedFold.le_len_nat n

@[blueprint "uni:code-len-prod-le"
  (statement := /-- In a model with bounded folds the word of a pair has length at most the sum of
    the lengths of its components plus a constant. -/)]
theorem codeLen_prod_le : ∃ c : ℕ, ∀ {α β : Type} [HasCode α] [HasCode β] (x : α) (y : β),
    codeLen (x, y) ≤ codeLen x + codeLen y + c := by
  obtain ⟨c, hc⟩ := PolyTimeBoundedFold.len_prod
  exact ⟨c, fun x y => hc _ _ x y⟩

@[blueprint "uni:code-len-fst-le"
  (statement := /-- The word of a pair is at least as long as its first component. -/)]
theorem codeLen_fst_le [HasCode α] [HasCode β] (x : α) (y : β) : codeLen x ≤ codeLen (x, y) :=
  (PolyTimeBoundedFold.le_len_prod _ _ x y).1

@[blueprint "uni:code-len-snd-le"
  (statement := /-- The word of a pair is at least as long as its second component. -/)]
theorem codeLen_snd_le [HasCode α] [HasCode β] (x : α) (y : β) : codeLen y ≤ codeLen (x, y) :=
  (PolyTimeBoundedFold.le_len_prod _ _ x y).2

@[blueprint "uni:code-len-list-le"
  (statement := /-- The word of a list whose elements have words of length at most $L$ has length
    at most $(\mathrm{length}+1)(L+c)$. -/)]
theorem codeLen_list_le : ∃ c : ℕ, ∀ {α : Type} [HasCode α] (l : List α) (L : ℕ),
    (∀ e ∈ l, codeLen e ≤ L) → codeLen l ≤ (l.length + 1) * (L + c) := by
  obtain ⟨c, hc⟩ := PolyTimeBoundedFold.len_list
  exact ⟨c, fun l L h => hc _ l L h⟩

@[blueprint "uni:length-le-code-len"
  (statement := /-- A list is at most as long as its word. -/)]
theorem length_le_codeLen [HasCode α] (l : List α) : l.length ≤ codeLen l :=
  (PolyTimeBoundedFold.le_len_list _ l).1

@[blueprint "uni:code-len-le-of-mem"
  (statement := /-- The word of an element of a list is at most as long as the word of the
    list. -/)]
theorem codeLen_le_of_mem [HasCode α] {l : List α} {e : α} (h : e ∈ l) :
    codeLen e ≤ codeLen l :=
  (PolyTimeBoundedFold.le_len_list _ l).2 e h

end Laws

@[blueprint "uni:code-len-int-le"
  (statement := /-- In a model with integer division the word of an integer $z$ has length at most
    $c(|z|+1)$, where $|z|$ is the bit length of its absolute value. -/)]
theorem codeLen_int_le [PolyTimeCertFOModel] [PolyTimeIntDiv] :
    ∃ c : ℕ, ∀ z : ℤ, codeLen z ≤ c * (z.natAbs.size + 1) :=
  PolyTimeIntDiv.len_int

@[blueprint "uni:size-le-code-len-int"
  (statement := /-- The bit length of the absolute value of an integer is at most the length of its
    word. -/)]
theorem size_le_codeLen_int [PolyTimeCertFOModel] [PolyTimeIntDiv] (z : ℤ) :
    z.natAbs.size ≤ codeLen z :=
  PolyTimeIntDiv.size_le_len_int z

end Derived

/-! ## The step of the elimination -/

/-- The column step on the list of its candidate pivot rows. -/
@[blueprint "uni:side-step-case"
  (statement := /-- The column step on the list of candidate pivot rows: the state itself for
    the empty list, the pivot step at the first candidate otherwise. -/)]
def stepCase (m n : ℕ) (s : ElimSt) (c : ℕ) : List ℕ → ElimSt
  | [] => s
  | p :: _ => (pivotTab m n s p c, entryL s.1 p c, s.2.2.1 ++ [p], s.2.2.2 ++ [c])

@[blueprint "uni:side-step-l-eq-step-case"
  (statement := /-- The column step is the step on the list of its candidate pivot rows. -/)]
theorem stepL_eq_stepCase (m n : ℕ) (s : ElimSt) (c : ℕ) :
    stepL m n s c = stepCase m n s c (pivCands m s c) := by
  unfold stepL stepCase; rfl

section Step

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:poly-time-entry-l"
  (statement := /-- Reading the entry $(i,j)$ of a list of rows is polynomial-time. -/)]
theorem entryL' {rows : α → List (List ℤ)} {i j : α → ℕ} (hr : PolyTime rows)
    (hi : PolyTime i) (hj : PolyTime j) : PolyTime fun x => entryL (rows x) (i x) (j x) := by
  unfold entryL; fun_prop

omit [PolyTimeIntDiv] in
@[blueprint "uni:poly-time-tab-l"
  (statement := /-- If $(x,i,j)\mapsto g_x(i,j)$, $m$ and $n$ are polynomial-time, so is the
    $m(x)\times n(x)$ list of rows of $g_x$. -/)]
theorem tabL' {m n : α → ℕ} {g : α → ℕ → ℕ → ℤ} (hm : PolyTime m) (hn : PolyTime n)
    (hg : PolyTime fun p : α × ℕ × ℕ => g p.1 p.2.1 p.2.2) :
    PolyTime fun x => tabL (m x) (n x) (g x) := by
  unfold tabL
  refine map (f := fun x i => (List.range (n x)).map fun j => g x i j) ?_ (range hm)
  refine map (f := fun (q : α × ℕ) j => g q.1 q.2 j) ?_ (range (comp hn (fst id')))
  exact comp (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.1.2, r.2)) hg (by fun_prop)

omit [PolyTimeIntDiv] in
@[blueprint "uni:poly-time-piv-cands"
  (statement := /-- The candidate pivot rows are polynomial-time. -/)]
theorem pivCands' {m : α → ℕ} {s : α → ElimSt} {c : α → ℕ} (hm : PolyTime m)
    (hs : PolyTime s) (hc : PolyTime c) : PolyTime fun x => pivCands (m x) (s x) (c x) := by
  unfold pivCands; fun_prop

@[blueprint "uni:poly-time-pivot-tab"
  (statement := /-- The table after a pivot step is polynomial-time (integer products, differences
    and exact quotients). -/)]
theorem pivotTab' {m n : α → ℕ} {s : α → ElimSt} {p c : α → ℕ} (hm : PolyTime m)
    (hn : PolyTime n) (hs : PolyTime s) (hp : PolyTime p) (hc : PolyTime c) :
    PolyTime fun x => pivotTab (m x) (n x) (s x) (p x) (c x) := by
  unfold pivotTab
  exact tabL' hm hn (by fun_prop)

end PolyTime

@[blueprint "uni:side-step-l-poly-time"
  (statement := /-- The column step of the elimination on tuples is polynomial-time (in a
    model for first-order certificates with integer division). -/)]
theorem stepL_polyTime :
    PolyTime fun q : (ℕ × ℕ × List (List ℤ)) × ElimSt × ℕ =>
      stepL q.1.1 q.1.2.1 q.2.1 q.2.2 := by
  have h := PolyTime.listCases
    (F := fun q : (ℕ × ℕ × List (List ℤ)) × ElimSt × ℕ =>
      stepCase q.1.1 q.1.2.1 q.2.1 q.2.2)
    (d := fun q => q.2.1)
    (f := fun q p _ => (pivotTab q.1.1 q.1.2.1 q.2.1 p q.2.2, entryL q.2.1.1 p q.2.2,
      q.2.1.2.2.1 ++ [p], q.2.1.2.2.2 ++ [q.2.2]))
    (l := fun q => pivCands q.1.1 q.2.1 q.2.2) (fun _ => rfl) (fun _ _ _ => rfl)
    (PolyTime.pivCands' (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop)
    (by
      refine PolyTime.prodMk (PolyTime.pivotTab' (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop)) ?_
      fun_prop)
  exact h.congr fun q => (stepL_eq_stepCase _ _ _ _).symm

end Step

/-! ## The size invariant in words -/

@[blueprint "uni:lc-poly4-le"
  (statement := /-- An explicit polynomial in $Q\ge1$ of degree $4$ is at most
    $(12c_I+4c_L+2c_N+3c_P)\,Q^4$. -/)]
theorem poly4_le (Q cI cL cN cP : ℕ) (hQ : 1 ≤ Q) :
    Q * (Q * (cI * (6 * Q ^ 2) + cL) + cL) + (cI * (6 * Q ^ 2) + (Q * (cN * Q + cL) +
      Q * (cN * Q + cL) + cP) + cP) + cP ≤
      (12 * cI + 4 * cL + 2 * cN + 3 * cP) * Q ^ 4 := by
  have h1 : Q ≤ Q ^ 4 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 4 := Nat.pow_le_pow_right hQ (by norm_num)
  have h2 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ (by norm_num)
  have h0 : 1 ≤ Q ^ 4 := Nat.one_le_pow _ _ hQ
  have e : Q * (Q * (cI * (6 * Q ^ 2) + cL) + cL) + (cI * (6 * Q ^ 2) + (Q * (cN * Q + cL) +
      Q * (cN * Q + cL) + cP) + cP) + cP =
      6 * cI * Q ^ 4 + cL * Q ^ 2 + cL * Q + 6 * cI * Q ^ 2 + 2 * cN * Q ^ 2 + 2 * cL * Q +
        3 * cP := by ring
  rw [e]
  have := Nat.mul_le_mul_left cL h2
  have := Nat.mul_le_mul_left cL h1
  have := Nat.mul_le_mul_left (6 * cI) h2
  have := Nat.mul_le_mul_left (2 * cN) h2
  have := Nat.mul_le_mul_left (2 * cL) h1
  have := Nat.mul_le_mul_left (3 * cP) h0
  nlinarith

@[blueprint "uni:lc-size-le-self"
  (statement := /-- $|a|\le a$ for the bit length $|a|$ of a natural number $a$. -/)]
theorem size_le_self' (a : ℕ) : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self

@[blueprint "uni:lc-size-two-pow-succ"
  (statement := /-- The bit length of $2^L+1$ is at most $L+2$. -/)]
theorem size_two_pow_succ_le (L : ℕ) : (2 ^ L + 1).size ≤ L + 2 := by
  rw [Nat.size_le, pow_succ, pow_succ]
  have := Nat.one_le_two_pow (n := L)
  omega

@[blueprint "uni:lc-abs-le-two-pow"
  (statement := /-- An integer whose absolute value has at most $L$ binary digits is at most $2^L$
    in absolute value. -/)]
theorem abs_le_two_pow_of_size_le {e : ℤ} {L : ℕ} (h : e.natAbs.size ≤ L) :
    |e| ≤ ((2 ^ L : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) h)).le

section Bound

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]

@[blueprint "uni:side-elim-l-code-len"
  (statement := /-- \textbf{The size invariant in words.} In a model for first-order
    certificates with integer division and bounded folds there is a constant $k$ such that for
    every input $x=(m,n,\mathit{rows})$ and every $j$, the state of the elimination on tuples
    after the first $j$ columns has a word of length at most $k(|x|+1)^k$. -/)]
theorem elimL_prefix_codeLen_le : ∃ k : ℕ, ∀ (x : ℕ × ℕ × List (List ℤ)) (j : ℕ),
    codeLen (((List.range x.2.1).take j).foldl (stepL x.1 x.2.1)
      (normRows x.1 x.2.1 x.2.2, 1, [], [])) ≤ k * (codeLen x + 1) ^ k := by
  obtain ⟨cI, hcI⟩ := codeLen_int_le
  obtain ⟨cL, hcL⟩ := codeLen_list_le
  obtain ⟨cN, hcN⟩ := codeLen_nat_le
  obtain ⟨cP, hcP⟩ := codeLen_prod_le
  set K := 12 * cI + 4 * cL + 2 * cN + 3 * cP
  refine ⟨K + 4, fun x j => ?_⟩
  obtain ⟨m, n, rows⟩ := x
  simp only
  set L := codeLen (m, n, rows) with hL
  set Q := L + 1 with hQ
  /- Step 1: the dimensions and the entries of the input are bounded by its word. -/
  have hmL : m ≤ L := (le_codeLen_nat m).trans (codeLen_fst_le m (n, rows))
  have hnL : n ≤ L := (le_codeLen_nat n).trans
    ((codeLen_fst_le n rows).trans (codeLen_snd_le m (n, rows)))
  have hrows : codeLen rows ≤ L := (codeLen_snd_le n rows).trans (codeLen_snd_le m (n, rows))
  have hB : ∀ r ∈ rows, ∀ e ∈ r, |e| ≤ ((2 ^ L : ℕ) : ℤ) := fun r hr e he =>
    abs_le_two_pow_of_size_le ((size_le_codeLen_int e).trans
      ((codeLen_le_of_mem he).trans ((codeLen_le_of_mem hr).trans hrows)))
  /- Step 2: the semantic invariant of the port. -/
  obtain ⟨htl, htr, hdet, hpr, hprl, hpc, hpcl⟩ := elimL_prefix_bound m n rows hB j
  set st := ((List.range n).take j).foldl (stepL m n) (normRows m n rows, 1, [], [])
  set E := stageEntryBound m n (2 ^ L)
  /- Step 3: the bit length of the entry bound. -/
  have hsE : E.size + 1 ≤ 6 * Q ^ 2 := by
    have h1 := size_stageEntryBound_le m n (2 ^ L)
    have h2 := size_le_self' (min m n + 1)
    have h3 := size_two_pow_succ_le L
    have h4 : min m n ≤ L := (min_le_left _ _).trans hmL
    have h5 : (min m n + 1) * ((min m n + 1).size + (2 ^ L + 1).size) ≤ Q * (2 * Q + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  /- Step 4: the words of the parts of the state. -/
  have hInt : ∀ z : ℤ, |z| ≤ (E : ℤ) → codeLen z ≤ cI * (6 * Q ^ 2) := fun z hz => by
    have : z.natAbs ≤ E := by rw [Int.abs_eq_natAbs] at hz; exact_mod_cast hz
    exact (hcI z).trans (Nat.mul_le_mul_left _ ((Nat.add_le_add_right
      (Nat.size_le_size this) 1).trans hsE))
  have hRow : ∀ r ∈ st.1, codeLen r ≤ Q * (cI * (6 * Q ^ 2) + cL) := fun r hr => by
    have := hcL r _ fun e he => hInt e ((htr r hr).2 e he)
    exact this.trans (Nat.mul_le_mul_right _ (by rw [(htr r hr).1]; omega))
  have hTab : codeLen st.1 ≤ Q * (Q * (cI * (6 * Q ^ 2) + cL) + cL) :=
    (hcL st.1 _ hRow).trans (Nat.mul_le_mul_right _ (by omega))
  have hPr : codeLen st.2.2.1 ≤ Q * (cN * Q + cL) :=
    (hcL _ _ fun p hp => (hcN p).trans (Nat.mul_le_mul_left _ (by have := hpr p hp; omega))).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hPc : codeLen st.2.2.2 ≤ Q * (cN * Q + cL) :=
    (hcL _ _ fun p hp => (hcN p).trans (Nat.mul_le_mul_left _ (by have := hpc p hp; omega))).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hDet : codeLen st.2.1 ≤ cI * (6 * Q ^ 2) := hInt _ hdet
  /- Step 5: the word of the state, and the polynomial. -/
  have hst : codeLen st ≤ Q * (Q * (cI * (6 * Q ^ 2) + cL) + cL) + (cI * (6 * Q ^ 2) +
      (Q * (cN * Q + cL) + Q * (cN * Q + cL) + cP) + cP) + cP := by
    have e0 : codeLen st = codeLen (st.1, st.2.1, st.2.2.1, st.2.2.2) := rfl
    have e1 := hcP st.1 (st.2.1, st.2.2.1, st.2.2.2)
    have e2 := hcP st.2.1 (st.2.2.1, st.2.2.2)
    have e3 := hcP st.2.2.1 st.2.2.2
    omega
  have hQ1 : 1 ≤ Q := by omega
  calc codeLen st ≤ K * Q ^ 4 := hst.trans (poly4_le Q cI cL cN cP hQ1)
    _ ≤ (K + 4) * Q ^ (K + 4) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hQ1 (by omega))

/-! ## The certificates -/

@[blueprint "uni:side-elim-l-poly-time"
  (statement := /-- \textbf{The integer elimination is polynomial-time.} In a model for
    first-order certificates with integer division and bounded folds, the elimination on tuples
    $(m,n,\mathit{rows})\mapsto\mathrm{elimL}(m,n,\mathit{rows})$ is polynomial-time ($m,n$ in
    unary, the entries in binary). On a well-formed table it is the elimination of the port
    (`uni:side-elim-l-eq-wf`). -/)]
theorem elimL_polyTime :
    PolyTime fun x : ℕ × ℕ × List (List ℤ) => elimL x.1 x.2.1 x.2.2 := by
  unfold elimL
  refine PolyTime.foldlBound (l := fun x : ℕ × ℕ × List (List ℤ) => List.range x.2.1)
    (s := fun x => (normRows x.1 x.2.1 x.2.2, 1, [], [])) (g := fun x => stepL x.1 x.2.1)
    (by fun_prop) ?_ stepL_polyTime elimL_prefix_codeLen_le
  refine PolyTime.prodMk ?_ (by fun_prop)
  unfold normRows
  exact PolyTime.tabL' (by fun_prop) (by fun_prop) (by fun_prop)

end Bound

/-! ## The kernel vector -/

/-- The kernel vector on the list of free columns. -/
@[blueprint "uni:side-ker-case"
  (statement := /-- The kernel vector on the list of free columns: the zero list for the empty
    list, the vector of the state at the first free column otherwise. -/)]
def kerCase (n : ℕ) (s : ElimSt) : List ℕ → List ℤ
  | [] => List.replicate n 0
  | j :: _ => kerVecOfStL n s j

@[blueprint "uni:side-ker-vec-l-eq-ker-case"
  (statement := /-- The kernel vector on lists is the kernel vector on the list of free columns of
    the final state. -/)]
theorem kerVecL_eq_kerCase (m n : ℕ) (rows : List (List ℤ)) :
    kerVecL m n rows = kerCase n (elimL m n rows) (freeColL n (elimL m n rows).2.2.2) := by
  unfold kerVecL kerCase; rfl

section Kernel

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:poly-time-replicate"
  (statement := /-- The list of $n(x)$ copies of $b(x)$ is polynomial-time. -/)]
theorem replicate' {n : α → ℕ} {b : α → ℤ} (hn : PolyTime n) (hb : PolyTime b) :
    PolyTime fun x => List.replicate (n x) (b x) :=
  (map (f := fun x _ => b x) (by fun_prop) (range hn)).congr fun x => by
    simp [List.map_const']

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:poly-time-piv-row-of"
  (statement := /-- The pivot row of a pivot column is polynomial-time. -/)]
theorem pivRowOf' {pr pc : α → List ℕ} {c : α → ℕ} (hr : PolyTime pr) (hc' : PolyTime pc)
    (hc : PolyTime c) : PolyTime fun x => pivRowOf (pr x) (pc x) (c x) := by
  unfold pivRowOf
  have hz : PolyTime fun x => (pr x).zip (pc x) :=
    (zipWithFO (f := fun _ (a b : ℕ) => (a, b)) (by fun_prop) hr hc').congr fun _ => rfl
  have hf : PolyTime fun x => (pr x).zip (pc x) |>.filter fun q => decide (q.2 = c x) :=
    filter (p := fun x (q : ℕ × ℕ) => decide (q.2 = c x)) (by fun_prop) (by fun_prop)
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:poly-time-ker-vec-of-st-l"
  (statement := /-- The kernel vector of a state at a column is polynomial-time. -/)]
theorem kerVecOfStL' {n : α → ℕ} {s : α → ElimSt} {j : α → ℕ} (hn : PolyTime n)
    (hs : PolyTime s) (hj : PolyTime j) : PolyTime fun x => kerVecOfStL (n x) (s x) (j x) := by
  unfold kerVecOfStL
  refine map (f := fun x c => if c = j x then (s x).2.1 else if c ∈ (s x).2.2.2 then
    -entryL (s x).1 (pivRowOf (s x).2.2.1 (s x).2.2.2 c) (j x) else 0) ?_ (range hn)
  refine ite (by fun_prop) (by fun_prop) (ite (by fun_prop) ?_ (by fun_prop))
  exact intNeg (entryL' (by fun_prop) (pivRowOf' (by fun_prop) (by fun_prop) (by fun_prop))
    (by fun_prop))

end PolyTime

@[blueprint "uni:side-ker-vec-l-poly-time"
  (statement := /-- \textbf{The integer kernel vector is polynomial-time.} In a model for
    first-order certificates with integer division and bounded folds,
    $(m,n,\mathit{rows})\mapsto\mathrm{kerVecL}(m,n,\mathit{rows})$ is polynomial-time; for an
    integer matrix $A\in\mathbb Z^{r\times c}$ it is the list of the entries of
    $\mathrm{kerVecZ}(A)$ (`uni:side-ker-vec-l-eq`). -/)]
theorem kerVecL_polyTime :
    PolyTime fun x : ℕ × ℕ × List (List ℤ) => kerVecL x.1 x.2.1 x.2.2 := by
  have he := elimL_polyTime
  have h := PolyTime.listCases
    (F := fun x : ℕ × ℕ × List (List ℤ) => kerCase x.2.1 (elimL x.1 x.2.1 x.2.2))
    (d := fun x => List.replicate x.2.1 0)
    (f := fun x j _ => kerVecOfStL x.2.1 (elimL x.1 x.2.1 x.2.2) j)
    (l := fun x => freeColL x.2.1 (elimL x.1 x.2.1 x.2.2).2.2.2) (fun _ => rfl)
    (fun _ _ _ => rfl) (by unfold freeColL; fun_prop)
    (PolyTime.replicate' (by fun_prop) (by fun_prop))
    (PolyTime.kerVecOfStL' (by fun_prop) (PolyTime.comp he (by fun_prop)) (by fun_prop))
  exact h.congr fun x => (kerVecL_eq_kerCase _ _ _).symm

end Kernel

end TC0SubExp
