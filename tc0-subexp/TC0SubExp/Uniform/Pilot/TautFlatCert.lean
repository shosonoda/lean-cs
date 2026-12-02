import TC0SubExp.Uniform.Pilot.FormulaModel

/-!
# The certificate of the flat tautology generator (stage U4, part TA)

The flat small-tautology generator `tautNodupGenFlat xs Γ Δ` (`Pilot/FlatTools.lean`) is the
case split `caseSplit.gen` on the variables `xs`, a recursion on a full binary tree, with the
derivation `ofEvalEqTrueFlat.gen` of one assignment at every leaf. This file gives it a closed
form and certifies it **relative to the number `2 ^ q` of assignments in unary**:

* `caseSplit.gen_closed`: the case split is a `flatMap` over the leaves `k < 2 ^ q`; the leaf
  `k` has the assignment `bitsAt k 0 q` (the value of `x_i` is `!k.testBit i`), and after it
  come the lines `tailLines Γ Δ xs k 0` of the inner nodes that the leaf closes (one closing
  line for every trailing one bit of `k`, then one negation line at the first zero bit).
* `tautNodupGenFlat_closed`: the same for the generator, with the assignment `assignAt`.
* `tautNodupGenFlat_polyTime`: in every `PolyTimeFormulaModel`, for polynomial-time data
  `xs`, `Γ`, `Δ` with `ξ ↦ 2 ^ (xs ξ).length` polynomial-time, the generator is
  polynomial-time. No new class and no other hypothesis.

The positions of a list are read with `List.drop` (a field of the law model) over
`List.range`, since the formula model has no `zip`.
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

/-! ### Closed forms -/

section Closed

variable {V : Type u}

/-- The assignment of the leaf `k`, read from the bit `s`: `n` values, the `j`-th is
`!k.testBit (s + j)`. -/
@[blueprint "uni:bits-at"
  (statement := /-- For numbers $k,s,n$, the list $(\neg\mathrm{bit}_{s+j}(k))_{j<n}$ of
    truth values. -/)]
def bitsAt (k s n : ℕ) : List Bool := (List.range n).map fun j => !k.testBit (s + j)

/-- The variables of `l` paired with the values `bitsAt k s l.length`, position by position,
read with `List.drop`. -/
@[blueprint "uni:pairs-at"
  (statement := /-- For a list $(x_0,\dots,x_{n-1})$ and numbers $k,s$, the list of the pairs
    $(x_i,\neg\mathrm{bit}_{s+i}(k))$, $i<n$, where $x_i$ is the head of the list with its
    first $i$ entries dropped. -/)]
def pairsAt (k s : ℕ) (l : List V) : List (V × Bool) :=
  (List.range l.length).flatMap fun i =>
    listChunkAt (fun e _ => [(e, !k.testBit (s + i))]) (l.drop i)

@[blueprint "uni:bits-at-succ"
  (statement := /-- $\mathrm{bits}(k,s,n+1)=(\neg\mathrm{bit}_s(k),\mathrm{bits}(k,s+1,n))$. -/)]
theorem bitsAt_succ (k s n : ℕ) : bitsAt k s (n + 1) = (!k.testBit s) :: bitsAt k (s + 1) n := by
  simp only [bitsAt, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [Nat.add_right_comm, Nat.add_assoc]

@[blueprint "uni:pairs-at-cons"
  (statement := /-- The pairs of $(x,\mathbf x)$ from the bit $s$ are $(x,\neg\mathrm{bit}_s(k))$
    followed by the pairs of $\mathbf x$ from the bit $s+1$. -/)]
theorem pairsAt_cons (k s : ℕ) (x : V) (l : List V) :
    pairsAt k s (x :: l) = (x, !k.testBit s) :: pairsAt k (s + 1) l := by
  simp only [pairsAt, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map, List.drop_zero, listChunkAt, Nat.add_zero, List.drop_succ_cons,
    List.singleton_append]
  congr 1
  refine List.flatMap_congr fun j _ => ?_
  rw [Nat.add_right_comm, Nat.add_assoc]

@[blueprint "uni:pairs-at-nil"
  (statement := /-- The empty list has no pairs. -/)]
theorem pairsAt_nil (k s : ℕ) : pairsAt k s ([] : List V) = [] := rfl

/-- The literals of the leaf assignment. -/
@[blueprint "uni:lits-bits-at"
  (statement := /-- $\lambda_{\mathbf x,\mathrm{bits}(k,s,|\mathbf x|)}$ is the list of the
    literals of the pairs of $\mathbf x$ from the bit $s$. -/)]
theorem lits_bitsAt (k s : ℕ) (l : List V) :
    lits l (bitsAt k s l.length) = (pairsAt k s l).map ofLit := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, bitsAt_succ, pairsAt_cons, List.map_cons, ← ih]
    rfl

/-- A shift of the leaf by one bit. -/
@[blueprint "uni:pairs-at-shift"
  (statement := /-- The pairs of $\mathbf x$ for $m$ from the bit $s+1$ are those for
    $\lfloor m/2\rfloor$ from the bit $s$. -/)]
theorem pairsAt_shift (m s : ℕ) (l : List V) : pairsAt m (s + 1) l = pairsAt (m / 2) s l := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [pairsAt_cons, pairsAt_cons, ih, Nat.testBit_succ]

@[blueprint "uni:bits-at-shift"
  (statement := /-- $\mathrm{bits}(m,s+1,n)=\mathrm{bits}(\lfloor m/2\rfloor,s,n)$. -/)]
theorem bitsAt_shift (m s n : ℕ) : bitsAt m (s + 1) n = bitsAt (m / 2) s n := by
  simp only [bitsAt]
  refine List.map_congr_left fun j _ => ?_
  rw [Nat.add_right_comm, Nat.testBit_succ]

/-- `k` has the bits `s, …, s + i - 1` set. -/
@[blueprint "uni:all-ones"
  (statement := /-- $\mathrm{ones}(k,s,i)$: the bits $s,\dots,s+i-1$ of $k$ are $1$. -/)]
def allOnes (k s i : ℕ) : Bool := (List.range i).all fun j => k.testBit (s + j)

@[blueprint "uni:all-ones-succ"
  (statement := /-- $\mathrm{ones}(k,s,i+1)=\mathrm{bit}_s(k)\wedge\mathrm{ones}(k,s+1,i)$. -/)]
theorem allOnes_succ (k s i : ℕ) : allOnes k s (i + 1) = (k.testBit s && allOnes k (s + 1) i) := by
  simp only [allOnes, List.range_succ_eq_map, List.all_cons, List.all_map, Nat.add_zero]
  congr 1
  refine List.all_congr rfl fun j => ?_
  simp only [Function.comp_apply]
  rw [Nat.add_right_comm, Nat.add_assoc]

@[blueprint "uni:all-ones-zero"
  (statement := /-- $\mathrm{ones}(k,s,0)$ holds. -/)]
theorem allOnes_zero (k s : ℕ) : allOnes k s 0 = true := rfl

variable (Γ Δ : List (Formula V))

/-- The line of the inner node on the variable `x` (followed by the variables `rest`) that the
leaf `k` closes, the bit of `x` being `t`: the conclusion of the node if the bit is one (the leaf
is in the second branch), the negation line otherwise. -/
@[blueprint "uni:tail-line"
  (statement := /-- For a variable $x$, a list $\mathbf r$, numbers $k,t$ and a sequent
    $\Gamma\Rightarrow\Delta$: with $\lambda$ the literals of the pairs of $\mathbf r$ for $k$
    from the bit $t+1$, the sequent $\lambda,\Gamma\Rightarrow\Delta$ if $\mathrm{bit}_t(k)=1$,
    and $\lambda,\Gamma\Rightarrow\neg x,\Delta$ otherwise. -/)]
def tailLine (x : V) (rest : List V) (k t : ℕ) : Sequent V :=
  bif k.testBit t then (pairsAt k (t + 1) rest).map ofLit ++ Γ ⟹ Δ
  else (pairsAt k (t + 1) rest).map ofLit ++ Γ ⟹ neg (var x) :: Δ

/-- The lines of the case split written after the leaf `k`: one for every position `i` whose
lower bits (from `s`) are all one, while the bit `s + i` is one; then one negation line. -/
@[blueprint "uni:tail-lines"
  (statement := /-- For a list $(x_0,\dots,x_{n-1})$ of variables and numbers $k,s$: the
    concatenation over $i<n$ with $\mathrm{ones}(k,s,i)$ of the line of the node on $x_i$
    (followed by $x_{i+1},\dots,x_{n-1}$) for $k$ and the bit $s+i$. -/)]
def tailLines (l : List V) (k s : ℕ) : List (Sequent V) :=
  (List.range l.length).flatMap fun i =>
    bif allOnes k s i then listChunkAt (fun x rest => [tailLine Γ Δ x rest k (s + i)]) (l.drop i)
    else []

@[blueprint "uni:tail-lines-nil"
  (statement := /-- No lines after a leaf of the case split on no variables. -/)]
theorem tailLines_nil (k s : ℕ) : tailLines Γ Δ ([] : List V) k s = [] := rfl

@[blueprint "uni:tail-lines-cons"
  (statement := /-- After the leaf $k$, the case split on $(x,\mathbf x)$ from the bit $s$
    writes the line of the node on $x$, followed, if $\mathrm{bit}_s(k)=1$, by the lines of the
    case split on $\mathbf x$ from the bit $s+1$. -/)]
theorem tailLines_cons (x : V) (l : List V) (k s : ℕ) :
    tailLines Γ Δ (x :: l) k s = tailLine Γ Δ x l k s ::
      bif k.testBit s then tailLines Γ Δ l k (s + 1) else [] := by
  simp only [tailLines, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map, allOnes_zero, Bool.cond_true, List.drop_zero, listChunkAt, Nat.add_zero,
    List.drop_succ_cons, allOnes_succ, List.singleton_append]
  congr 1
  cases k.testBit s with
  | false => simp
  | true =>
    simp only [Bool.true_and, Bool.cond_true]
    refine List.flatMap_congr fun j _ => ?_
    rw [Nat.add_right_comm, Nat.add_assoc]

@[blueprint "uni:tail-line-shift"
  (statement := /-- The line of a node for $m$ at the bit $t+1$ is the line for
    $\lfloor m/2\rfloor$ at the bit $t$. -/)]
theorem tailLine_shift (x : V) (rest : List V) (m t : ℕ) :
    tailLine Γ Δ x rest m (t + 1) = tailLine Γ Δ x rest (m / 2) t := by
  simp only [tailLine, Nat.testBit_succ, pairsAt_shift]

@[blueprint "uni:tail-lines-shift"
  (statement := /-- The lines after the leaf $m$ from the bit $s+1$ are those after the leaf
    $\lfloor m/2\rfloor$ from the bit $s$. -/)]
theorem tailLines_shift (l : List V) (m s : ℕ) :
    tailLines Γ Δ l m (s + 1) = tailLines Γ Δ l (m / 2) s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [tailLines_cons, tailLines_cons, ih, tailLine_shift, Nat.testBit_succ]

/-- The numbers below `2 n`, in pairs. -/
@[blueprint "uni:range-mul-two-pairs"
  (statement := /-- $(0,\dots,2n-1)$ is the concatenation of the pairs $(2k,2k+1)$,
    $k<n$. -/)]
theorem range_mul_two_pairs (n : ℕ) :
    List.range (n * 2) = (List.range n).flatMap fun k => [2 * k, 2 * k + 1] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * 2 = n * 2 + 1 + 1 by ring, List.range_succ, List.range_succ, ih,
      List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [Nat.mul_comm n 2]

/-- **The case split in closed form**: a `flatMap` over the leaves `k < 2 ^ q`, the leaf `k`
with the assignment `bitsAt k 0 q`, followed by the lines of the nodes that it closes. -/
@[blueprint "uni:case-split-closed"
  (statement := /-- For a list $\mathbf x$ of $q$ variables and a family $\varsigma$:
    $\mathrm{split}(\mathbf x,\varsigma)$ is the concatenation over $k<2^q$ of
    $\varsigma(\mathrm{bits}(k,0,q))$ followed by the lines after the leaf $k$ from the
    bit $0$. -/)]
theorem caseSplit.gen_closed (xs : List V) (ς : List Bool → Derivation V) :
    caseSplit.gen Γ Δ xs ς = (List.range (2 ^ xs.length)).flatMap fun k =>
      ς (bitsAt k 0 xs.length) ++ tailLines Γ Δ xs k 0 := by
  induction xs generalizing ς with
  | nil => simp [caseSplit.gen_nil, bitsAt, tailLines_nil]
  | cons x xs ih =>
    rw [caseSplit.gen_cons, ih, List.length_cons, pow_succ, range_mul_two_pairs, List.flatMap_assoc]
    refine List.flatMap_congr fun k _ => ?_
    have h0 : (2 * k).testBit 0 = false := by simp [Nat.testBit_zero]
    have h1 : (2 * k + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    have e0 : 2 * k / 2 = k := by omega
    have e1 : (2 * k + 1) / 2 = k := by omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bitsAt_succ, bitsAt_shift,
      tailLines_cons, tailLines_shift, tailLine, h0, h1, e0, e1, pairsAt_shift, Bool.cond_false,
      Bool.cond_true, Bool.not_false, Bool.not_true, byCases.gen_eq, lits_bitsAt,
      List.append_assoc, List.cons_append, List.nil_append,
      Nat.zero_add]

end Closed

section ClosedTaut

variable {V : Type u} [DecidableEq V]

/-- The assignment of the leaf `k` of the case split on `xs`: the value of the first pair whose
variable is `v` (`false` if there is none). -/
@[blueprint "uni:assign-at"
  (statement := /-- The assignment $\sigma_{\mathbf x,k}$ of the leaf $k$: the value of the
    first pair $(v,b)$ of $\mathbf x$ for $k$ from the bit $0$, and $0$ for a variable outside
    $\mathbf x$. -/)]
def assignAt (xs : List V) (k : ℕ) (v : V) : Bool :=
  (((pairsAt k 0 xs).filter fun e => decide (e.1 = v)).map Prod.snd).headD false

/-- The assignment of `assignOf` from the pairs. -/
@[blueprint "uni:assign-of-bits-at"
  (statement := /-- $\sigma_{\mathbf x,\mathrm{bits}(k,s,|\mathbf x|)}(v)$ is the value of the
    first pair $(v,b)$ of $\mathbf x$ for $k$ from the bit $s$, and $0$ if there is none. -/)]
theorem assignOf_bitsAt (k s : ℕ) (l : List V) (v : V) :
    assignOf l (bitsAt k s l.length) v =
      (((pairsAt k s l).filter fun e => decide (e.1 = v)).map Prod.snd).headD false := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, bitsAt_succ, pairsAt_cons, assignOf, List.filter_cons]
    by_cases hv : v = x
    · subst hv
      simp
    · rw [Function.update_of_ne hv, ih]
      have : decide (x = v) = false := by simpa using fun h => hv h.symm
      simp [this]

@[blueprint "uni:assign-of-eq-assign-at"
  (statement := /-- $\sigma_{\mathbf x,\mathrm{bits}(k,0,q)}=\sigma_{\mathbf x,k}$. -/)]
theorem assignOf_eq_assignAt (xs : List V) (k : ℕ) :
    assignOf xs (bitsAt k 0 xs.length) = assignAt xs k :=
  funext fun v => assignOf_bitsAt k 0 xs v

/-- **The flat tautology generator in closed form**: a `flatMap` over the `2 ^ q` leaves. -/
@[blueprint "uni:taut-nodup-gen-flat-closed"
  (statement := /-- The flat generator of the small-tautology lemma on $q$ variables
    $\mathbf x$ is the concatenation over $k<2^q$ of the derivation of one assignment under
    $\sigma_{\mathbf x,k}$ followed by the lines after the leaf $k$. -/)]
theorem tautNodupGenFlat_closed (xs : List V) (Γ Δ : List (Formula V)) :
    tautNodupGenFlat xs Γ Δ = (List.range (2 ^ xs.length)).flatMap fun k =>
      ofEvalEqTrueFlat.gen (assignAt xs k) xs Γ Δ ++ tailLines Γ Δ xs k 0 := by
  rw [tautNodupGenFlat, caseSplit.gen_closed]
  simp only [assignOf_eq_assignAt]

/-- `ofEvalEqTrueFlat.gen` through the head of a filter (instead of `find?`). -/
@[blueprint "uni:of-eval-eq-true-flat-filter"
  (statement := /-- The flat derivation of one assignment, with the two searches written as
    the heads of two filtered lists. -/)]
theorem ofEvalEqTrueFlat.gen_eq_filter (σ : V → Bool) (xs : List V) (Γ Δ : List (Formula V)) :
    ofEvalEqTrueFlat.gen σ xs Γ Δ =
      match Γ.filter (fun A => !A.eval σ) with
      | A :: _ =>
        weakenLe.gen (A :: lits xs (xs.map σ)) [] (lits xs (xs.map σ) ++ Γ) Δ
          (evalGenFlat σ xs A)
      | [] =>
        match Δ.filter (fun B => B.eval σ) with
        | B :: _ =>
          weakenLe.gen (lits xs (xs.map σ)) [B] (lits xs (xs.map σ) ++ Γ) Δ
            (evalGenFlat σ xs B)
        | [] => [] := by
  rw [ofEvalEqTrueFlat.gen, ← List.head?_filter, ← List.head?_filter]
  cases Γ.filter (fun A => !A.eval σ) <;> cases Δ.filter (fun B => B.eval σ) <;> rfl

end ClosedTaut

/-! ### Certificates -/

section Cert

variable [PolyTimeFormulaModel] {α β γ W : Type} [HasCode α] [HasCode β] [HasCode γ]
  [HasCode W]

/-- A chunk of a list recursion at a list that may depend on the input. -/
@[blueprint "uni:list-chunk-at-input-poly-time"
  (statement := /-- If $(x,e,r)\mapsto F_x(e,r)$ and $x\mapsto l_x$ are polynomial-time, so is
    $x\mapsto F_x(e,r)$ for $l_x=(e,r)$ (the empty list for $l_x=()$). -/)]
theorem listChunkAt_input_polyTime {F : α → β → List β → List γ} {l : α → List β}
    (hF : PolyTime fun p : α × β × List β => F p.1 p.2.1 p.2.2) (hl : PolyTime l) :
    PolyTime fun x => listChunkAt (F x) (l x) :=
  PolyTime.listCases (F := fun x => listChunkAt (F x)) (d := fun _ => [])
    (f := fun x e r => F x e r) (fun _ => rfl) (fun _ _ _ => rfl) hl (PolyTime.const _) hF

/-- The pairs of a leaf. -/
@[fun_prop, blueprint "uni:pairs-at-poly-time"
  (statement := /-- $x\mapsto$ the pairs of $\mathbf x_x$ for $k_x$ from the bit $s_x$ is
    polynomial-time if $\mathbf x$, $k$, $s$ are ($k$, $s$ in unary). -/)]
theorem pairsAt_polyTime {k s : α → ℕ} {l : α → List W} (hk : PolyTime k)
    (hs : PolyTime s) (hl : PolyTime l) : PolyTime fun x => pairsAt (k x) (s x) (l x) := by
  unfold pairsAt
  refine PolyTime.flatMap ?_ (by fun_prop)
  exact listChunkAt_input_polyTime (F := fun p : α × ℕ => fun e (_ : List W) =>
    [(e, !(k p.1).testBit (s p.1 + p.2))]) (by fun_prop) (by fun_prop)

/-- The test that a block of bits is all one. -/
@[fun_prop, blueprint "uni:all-ones-poly-time"
  (statement := /-- $x\mapsto\mathrm{ones}(k_x,s_x,i_x)$ is polynomial-time if $k,s,i$ are
    (in unary). -/)]
theorem allOnes_polyTime {k s i : α → ℕ} (hk : PolyTime k) (hs : PolyTime s)
    (hi : PolyTime i) : PolyTime fun x => allOnes (k x) (s x) (i x) := by
  have h : PolyTime fun x =>
      decide ((((List.range (i x)).filter fun j => (k x).testBit (s x + j))).length = i x) :=
    LawCalcIndCert.decide_natEq_polyTime (by fun_prop) hi
  refine h.congr fun x => ?_
  simp only [allOnes]
  have e := List.length_filter_eq_length_iff (l := List.range (i x))
    (p := fun j => (k x).testBit (s x + j))
  rw [List.length_range] at e
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true, e]

/-- The line of one node. -/
@[fun_prop, blueprint "uni:tail-line-poly-time"
  (statement := /-- The line of a node closed by a leaf is polynomial-time in its data. -/)]
theorem tailLine_polyTime {Γ Δ : α → List (Formula W)} {x : α → W}
    {rest : α → List W} {k t : α → ℕ} (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hx : PolyTime x)
    (hr : PolyTime rest) (hk : PolyTime k) (ht : PolyTime t) :
    PolyTime fun y => tailLine (Γ y) (Δ y) (x y) (rest y) (k y) (t y) := by
  unfold tailLine
  fun_prop

/-- The lines after a leaf. -/
@[blueprint "uni:tail-lines-poly-time"
  (statement := /-- The lines after the leaf $k_x$ of the case split on $\mathbf x_x$ from the
    bit $s_x$ are polynomial-time in $\Gamma_x,\Delta_x,\mathbf x_x,k_x,s_x$. -/)]
theorem tailLines_polyTime {Γ Δ : α → List (Formula W)} {l : α → List W} {k s : α → ℕ}
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hl : PolyTime l) (hk : PolyTime k)
    (hs : PolyTime s) : PolyTime fun y => tailLines (Γ y) (Δ y) (l y) (k y) (s y) := by
  unfold tailLines
  refine PolyTime.flatMap ?_ (by fun_prop)
  refine PolyTime.cond (by fun_prop) ?_ (PolyTime.const _)
  exact listChunkAt_input_polyTime (F := fun p : α × ℕ => fun e r =>
    [tailLine (Γ p.1) (Δ p.1) e r (k p.1) (s p.1 + p.2)]) (by fun_prop) (by fun_prop)

variable [DecidableEq W]

/-- The assignment of a leaf. -/
@[blueprint "uni:assign-at-poly-time"
  (statement := /-- $(x,v)\mapsto\sigma_{\mathbf x_x,k_x}(v)$ is polynomial-time if
    $\mathbf x$ and $k$ are (variables with an equality test). -/)]
theorem assignAt_polyTime {xs : α → List W} {k : α → ℕ} (hxs : PolyTime xs)
    (hk : PolyTime k) : PolyTime fun p : α × W => assignAt (xs p.1) (k p.1) p.2 := by
  unfold assignAt
  refine PolyTime.headD' (PolyTime.map (by fun_prop) (PolyTime.filter ?_ (by fun_prop)))
    (PolyTime.const _)
  exact LawCalcIndCert.decide_varEq_polyTime (by fun_prop) (by fun_prop)

/-- **Certificate of the derivation of one assignment** (`ofEvalEqTrueFlat.gen`), for an
assignment that may depend on the input. -/
@[blueprint "uni:of-eval-eq-true-flat-poly-time"
  (statement := /-- In a model for formulas, $x\mapsto$ the flat derivation of
    $\lambda_{\sigma_x},\Gamma_x\Rightarrow\Delta_x$ under $\sigma_x$ (the evaluation of the
    first false formula of $\Gamma_x$ or the first true formula of $\Delta_x$, then one
    weakening) is polynomial-time if $(x,v)\mapsto\sigma_x(v)$, $\mathbf x_x$, $\Gamma_x$ and
    $\Delta_x$ are. -/)]
theorem ofEvalEqTrueFlat.gen_polyTime {σ : α → W → Bool} {xs : α → List W}
    {Γ Δ : α → List (Formula W)} (hσ : PolyTime fun p : α × W => σ p.1 p.2)
    (hxs : PolyTime xs) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun x => ofEvalEqTrueFlat.gen (σ x) (xs x) (Γ x) (Δ x) := by
  have hσ' : ∀ {δ : Type} [HasCode δ], PolyTime fun q : (α × δ) × W => σ q.1.1 q.2 :=
    fun {δ} _ => PolyTime.comp (g := fun q : (α × δ) × W => (q.1.1, q.2)) hσ (by fun_prop)
  have hsec : PolyTime fun x =>
      match (Δ x).filter (fun B => B.eval (σ x)) with
      | B :: _ =>
        weakenLe.gen (lits (xs x) ((xs x).map (σ x))) [B]
          (lits (xs x) ((xs x).map (σ x)) ++ Γ x) (Δ x) (evalGenFlat (σ x) (xs x) B)
      | [] => [] := by
    refine PolyTime.listCases (F := fun x l => match l with
        | B :: _ =>
          weakenLe.gen (lits (xs x) ((xs x).map (σ x))) [B]
            (lits (xs x) ((xs x).map (σ x)) ++ Γ x) (Δ x) (evalGenFlat (σ x) (xs x) B)
        | [] => []) (d := fun _ => [])
      (f := fun x B _ => weakenLe.gen (lits (xs x) ((xs x).map (σ x))) [B]
        (lits (xs x) ((xs x).map (σ x)) ++ Γ x) (Δ x) (evalGenFlat (σ x) (xs x) B))
      (fun _ => rfl) (fun _ _ _ => rfl) (PolyTime.filter (p := fun x B => B.eval (σ x))
        (PolyTime.eval (σ := fun q : α × Formula W => σ q.1) (C := fun q => q.2) hσ'
          (PolyTime.snd PolyTime.id')) hΔ)
      (PolyTime.const _) ?_
    exact weakenLe.gen_polyTime (by fun_prop) (by fun_prop)
      (evalGenFlat_polyTime hσ' (by fun_prop) (by fun_prop))
  have h := PolyTime.listCases
    (F := fun x l => match l with
      | A :: _ =>
        weakenLe.gen (A :: lits (xs x) ((xs x).map (σ x))) [] (lits (xs x) ((xs x).map (σ x))
          ++ Γ x) (Δ x) (evalGenFlat (σ x) (xs x) A)
      | [] =>
        match (Δ x).filter (fun B => B.eval (σ x)) with
        | B :: _ =>
          weakenLe.gen (lits (xs x) ((xs x).map (σ x))) [B]
            (lits (xs x) ((xs x).map (σ x)) ++ Γ x) (Δ x) (evalGenFlat (σ x) (xs x) B)
        | [] => [])
    (f := fun x A _ => weakenLe.gen (A :: lits (xs x) ((xs x).map (σ x))) []
      (lits (xs x) ((xs x).map (σ x)) ++ Γ x) (Δ x) (evalGenFlat (σ x) (xs x) A))
    (fun _ => rfl) (fun _ _ _ => rfl)
    (PolyTime.filter (p := fun x A => !A.eval (σ x)) (PolyTime.bnot
      (PolyTime.eval (σ := fun q : α × Formula W => σ q.1) (C := fun q => q.2) hσ'
        (PolyTime.snd PolyTime.id'))) hΓ) hsec
    (weakenLe.gen_polyTime (by fun_prop) (by fun_prop)
      (evalGenFlat_polyTime hσ' (by fun_prop) (by fun_prop)))
  exact h.congr fun x => (ofEvalEqTrueFlat.gen_eq_filter _ _ _ _).symm

/-- **Certificate of the flat tautology generator**, relative to the number of assignments in
unary. -/
@[fun_prop, blueprint "uni:taut-nodup-gen-flat-poly-time"
  (statement := /-- In a model for formulas (variables with an equality test): if
    $x\mapsto\mathbf x_x$, $x\mapsto\Gamma_x$, $x\mapsto\Delta_x$ and
    $x\mapsto2^{|\mathbf x_x|}$ (in unary) are polynomial-time, then so is the flat generator
    $x\mapsto\mathrm{taut}^\flat(\mathbf x_x;\Gamma_x;\Delta_x)$ of the small-tautology lemma
    (the case split on $\mathbf x_x$ with the flat derivation of each assignment). -/)]
theorem tautNodupGenFlat_polyTime {xs : α → List W} {Γ Δ : α → List (Formula W)}
    (hxs : PolyTime xs) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hN : PolyTime fun x => 2 ^ (xs x).length) :
    PolyTime fun x => tautNodupGenFlat (xs x) (Γ x) (Δ x) := by
  have h : PolyTime fun x => (List.range (2 ^ (xs x).length)).flatMap fun k =>
      ofEvalEqTrueFlat.gen (assignAt (xs x) k) (xs x) (Γ x) (Δ x) ++
        tailLines (Γ x) (Δ x) (xs x) k 0 := by
    refine PolyTime.flatMap (PolyTime.append ?_ ?_) (PolyTime.range hN)
    · exact ofEvalEqTrueFlat.gen_polyTime
        (assignAt_polyTime (xs := fun p : α × ℕ => xs p.1) (k := fun p => p.2) (by fun_prop)
          (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact tailLines_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (PolyTime.const _)
  exact h.congr fun x => (tautNodupGenFlat_closed _ _ _).symm

end Cert

end PTK

end TC0SubExp
