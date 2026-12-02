import TC0SubExp.Proof.Compose

/-!
# Case split on finitely many variables (generic fact G4)

Theorem module on the definitions of `TC0SubExp.Defs.PTK`.

* `Formula.lits xs a`: for a list `xs` of variables and a list `a` of Booleans, the list of the
  literals fixing `xs[i]` to `a[i]` (`var x` for `true`, `neg (var x)` for `false`), in the order
  of `xs`. It is `Formula.ofClause (xs.zip a)`.
* `assignments q`: the list of all `2 ^ q` Boolean lists of length `q`.
* `PTK.Derives.by_cases`: from `A, Γ ⟹ Δ` and `¬A, Γ ⟹ Δ` derive `Γ ⟹ Δ` (negation right, then
  cut on `¬A`), with additive size and no new depth.
* `PTK.Derives.caseSplit` (main theorem): if for every `a` of length `q = xs.length` there is a
  derivation of `lits xs a, Γ ⟹ Δ` of depth `≤ d` and size `≤ s a`, then `Γ ⟹ Δ` has a derivation
  of depth `≤ d` and size `≤ ∑ a, s a + caseSplitOverhead q |Γ ⟹ Δ|`.
* `caseSplitOverhead q N = ∑_{k<q} 2^k (4k + 2N + 2)`, with the closed form
  `caseSplitOverhead q N + 6 * 2^q + 2N = 2^q (4q + 2N) + 6` (`caseSplitOverhead_closed`) and the
  bound `caseSplitOverhead q N ≤ 4 * 2^q * (q + N)` (`caseSplitOverhead_le`).
* `PTK.Derives.caseSplit_le`, `PTK.Derives.caseSplit_uniform`: the same with the clean bounds.

The depth does not grow: for `q ≥ 1` the literals `¬x` already occur in the given derivations.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Literal lists of an assignment -/

namespace Formula

variable {V : Type u}

/-- The literals fixing the variables `xs` to the Boolean values `a`, as formulas, in the order
of `xs`: `var x` if the value is `true` and `neg (var x)` if it is `false`. The two lists are
zipped, so entries beyond the shorter list are ignored. -/
@[blueprint "def:ptk-lits"
  (statement := /-- For a list $x_1,\dots,x_q$ of variables and $a\in\{0,1\}^q$ (a list of
    Booleans), $\lambda_a$ is the list of literals $\ell_1,\dots,\ell_q$ with $\ell_i=x_i$ if
    $a_i=1$ and $\ell_i=\neg x_i$ if $a_i=0$: the literals fixing $x_i$ to $a_i$. (If the two
    lists have different lengths, the longer one is truncated.) -/)]
def lits (xs : List V) (a : List Bool) : List (Formula V) := ofClause (xs.zip a)

@[simp, blueprint "aux:ptk-lits-nil"
  (statement := /-- For the empty list of variables, $\lambda_a$ is the empty list. -/)]
theorem lits_nil (a : List Bool) : lits ([] : List V) a = [] := rfl

@[simp, blueprint "aux:ptk-lits-cons-nil"
  (statement := /-- For the empty list of Boolean values, $\lambda_a$ is the empty list. -/)]
theorem lits_cons_nil (x : V) (xs : List V) : lits (x :: xs) [] = [] := rfl

@[simp, blueprint "aux:ptk-lits-cons"
  (statement := /-- $\lambda_{(b,a)}$ for the variables $x,x_1,\dots,x_q$ is the literal of
    $(x,b)$ followed by $\lambda_a$ for $x_1,\dots,x_q$. -/)]
theorem lits_cons_cons (x : V) (xs : List V) (b : Bool) (a : List Bool) :
    lits (x :: xs) (b :: a) = ofLit (x, b) :: lits xs a := rfl

-- HINT: induction on `xs` generalizing `a`: `induction xs generalizing a with`. `nil`: `simp`.
-- `cons x xs ih`: `cases a with | nil => simp | cons b a => ...`; in the last case
-- `have := ih a`, then `cases b <;> simp [ofLit] <;> omega` (`lits_cons_cons`, `sizeList_cons`,
-- `size_neg`, `size_var` are simp lemmas; a literal has size 1 or 2).
@[blueprint "aux:ptk-lits-size"
  (statement := /-- The list $\lambda_a$ of literals for $q$ variables has size at most $2q$
    (a literal $x$ has size $1$, a literal $\neg x$ has size $2$). -/)]
theorem sizeList_lits_le (xs : List V) (a : List Bool) : sizeList (lits xs a) ≤ 2 * xs.length := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | nil => simp
    | cons b a =>
      have := ih a
      cases b <;> simp [ofLit] <;> omega

-- HINT: `rw [depthList_le_iff]`; `intro A hA`; unfold `lits`, `ofClause` in `hA` and
-- `obtain ⟨⟨x, b⟩, -, rfl⟩ := List.mem_map.1 hA`; then `cases b <;> simp [ofLit]`.
@[blueprint "aux:ptk-lits-depth"
  (statement := /-- Every literal of $\lambda_a$ has depth at most $1$ (negation counts). -/)]
theorem depthList_lits_le (xs : List V) (a : List Bool) : depthList (lits xs a) ≤ 1 := by
  rw [depthList_le_iff]
  intro A hA
  unfold lits ofClause at hA
  obtain ⟨⟨x, b⟩, -, rfl⟩ := List.mem_map.1 hA
  cases b <;> simp [ofLit]

end Formula

/-! ### The list of all assignments -/

/-- The list of all Boolean lists of length `q` (`2 ^ q` lists, without repetition): those
starting with `true` first, then those starting with `false`. -/
@[blueprint "def:ptk-assignments"
  (statement := /-- The list of all $a\in\{0,1\}^q$ (Boolean lists of length $q$), defined by
    recursion on $q$: the empty list for $q=0$; for $q+1$, all $(1,a)$ followed by all $(0,a)$,
    $a\in\{0,1\}^q$. Sums $\sum_{a\in\{0,1\}^q}s(a)$ are sums over this list. -/)]
def assignments : ℕ → List (List Bool)
  | 0 => [[]]
  | q + 1 => (assignments q).map (fun a => true :: a) ++ (assignments q).map (fun a => false :: a)

@[simp, blueprint "aux:ptk-assignments-zero"
  (statement := /-- The only Boolean list of length $0$ is the empty list. -/)]
theorem assignments_zero : assignments 0 = [[]] := rfl

@[blueprint "aux:ptk-assignments-succ"
  (statement := /-- The Boolean lists of length $q+1$ are the lists $(1,a)$ and $(0,a)$ with $a$
    of length $q$. -/)]
theorem assignments_succ (q : ℕ) :
    assignments (q + 1) =
      (assignments q).map (fun a => true :: a) ++ (assignments q).map (fun a => false :: a) :=
  rfl

-- HINT: induction on `q` generalizing `a`. `zero`: `simp [List.length_eq_zero_iff]` (after
-- `assignments_zero`, the goal is `a = [] ↔ a.length = 0`). `succ q ih`: `rw [assignments_succ]`,
-- then `cases a with | nil => simp | cons b a => cases b <;> simp [ih]`.
@[blueprint "aux:ptk-assignments-mem"
  (statement := /-- A Boolean list occurs in the list of all assignments of length $q$ iff its
    length is $q$. -/)]
theorem mem_assignments_iff {q : ℕ} {a : List Bool} : a ∈ assignments q ↔ a.length = q := by
  induction q generalizing a with
  | zero =>
    rw [assignments_zero]
    simp [List.length_eq_zero_iff]
  | succ q ih =>
    rw [assignments_succ]
    simp only [List.mem_append, List.mem_map]
    cases a with
    | nil => simp
    | cons b a =>
      cases b <;> simp [ih]

-- HINT: induction on `q`: `zero` is `rfl` (or `simp`); in the `succ` case
-- `rw [assignments_succ, List.length_append, List.length_map, List.length_map, ih, pow_succ]` and
-- `omega`.
@[blueprint "aux:ptk-assignments-length"
  (statement := /-- There are $2^q$ Boolean lists of length $q$. -/)]
theorem length_assignments (q : ℕ) : (assignments q).length = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [assignments_succ, List.length_append, List.length_map, List.length_map, ih, pow_succ]
    omega

-- HINT: `rw [assignments_succ, List.map_append, List.sum_append, List.map_map, List.map_map]`,
-- then `rfl` (the compositions `s ∘ fun a => true :: a` are the functions on the right).
@[blueprint "aux:ptk-assignments-sum-succ"
  (statement := /-- $\sum_{a\in\{0,1\}^{q+1}}s(a)=\sum_{a\in\{0,1\}^q}s(1,a)+
    \sum_{a\in\{0,1\}^q}s(0,a)$. -/)]
theorem sum_map_assignments_succ (q : ℕ) (s : List Bool → ℕ) :
    ((assignments (q + 1)).map s).sum =
      ((assignments q).map fun a => s (true :: a)).sum +
        ((assignments q).map fun a => s (false :: a)).sum := by
  rw [assignments_succ, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

-- HINT: `List.sum_le_length_nsmul : (∀ x ∈ l, x ≤ n) → l.sum ≤ l.length • n` applied to the list
-- `(assignments q).map s`; its length is `2 ^ q` by `List.length_map` and `length_assignments`,
-- its entries are `s a` with `a ∈ assignments q` (`List.mem_map`), and
-- `mem_assignments_iff.1` gives `a.length = q`. `smul_eq_mul` turns `•` into `*`.
@[blueprint "aux:ptk-assignments-sum-le"
  (statement := /-- If $s(a)\le B$ for every $a\in\{0,1\}^q$, then
    $\sum_{a\in\{0,1\}^q}s(a)\le2^q\cdot B$. -/)]
theorem sum_map_assignments_le {q B : ℕ} {s : List Bool → ℕ}
    (h : ∀ a : List Bool, a.length = q → s a ≤ B) :
    ((assignments q).map s).sum ≤ 2 ^ q * B := by
  have hle : ∀ x ∈ (assignments q).map s, x ≤ B := by
    intro x hx
    obtain ⟨a, ha, heq⟩ := List.mem_map.1 hx
    rw [← heq]
    exact h a (mem_assignments_iff.1 ha)
  calc ((assignments q).map s).sum
      ≤ ((assignments q).map s).length • B :=
        List.sum_le_length_nsmul ((assignments q).map s) B hle
    _ = 2 ^ q * B := by rw [List.length_map, length_assignments, smul_eq_mul]

-- HINT: induction on `l`: `nil` by `simp`; in the `cons` case
-- `simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]` and
-- `omega`.
@[blueprint "aux:ptk-sum-add-const"
  (statement := /-- For a finite list $L$ and $f,g\colon L\to\mathbb N$, $c\in\mathbb N$:
    $\sum_{a\in L}(f(a)+g(a)+c)=\sum_{a\in L}f(a)+\sum_{a\in L}g(a)+|L|\cdot c$. -/)]
theorem sum_map_add_add_const {α : Type*} (l : List α) (f g : α → ℕ) (c : ℕ) :
    (l.map fun a => f a + g a + c).sum = (l.map f).sum + (l.map g).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

/-! ### The overhead of a case split -/

/-- The additive overhead of the case split on `q` variables for a sequent of size `N`:
`∑_{k<q} 2^k * (4k + 2N + 2)`. Eliminating the variable number `k` (counted from the end of the
list) costs, for each of the `2^k` assignments of the remaining variables, two lines of total
size at most `4k + 2N + 2`. -/
@[blueprint "def:ptk-casesplit-overhead"
  (statement := /-- The \emph{overhead of a case split} on $q$ variables for a sequent of size
    $N$ is $\mathrm{ov}(q,N):=\sum_{k<q}2^k(4k+2N+2)$, i.e. $\mathrm{ov}(0,N)=0$ and
    $\mathrm{ov}(q+1,N)=2^q(4q+2N+2)+\mathrm{ov}(q,N)$. -/)]
def caseSplitOverhead : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, N => 2 ^ q * (4 * q + 2 * N + 2) + caseSplitOverhead q N

@[simp, blueprint "aux:ptk-casesplit-overhead-zero"
  (statement := /-- $\mathrm{ov}(0,N)=0$. -/)]
theorem caseSplitOverhead_zero (N : ℕ) : caseSplitOverhead 0 N = 0 := rfl

@[blueprint "aux:ptk-casesplit-overhead-succ"
  (statement := /-- $\mathrm{ov}(q+1,N)=2^q(4q+2N+2)+\mathrm{ov}(q,N)$. -/)]
theorem caseSplitOverhead_succ (q N : ℕ) :
    caseSplitOverhead (q + 1) N = 2 ^ q * (4 * q + 2 * N + 2) + caseSplitOverhead q N := rfl

-- HINT: induction on `q`. `zero`: `simp` leaves `6 + 2 * N = 2 * N + 6`, closed by `omega`.
-- `succ q ih`: `rw [caseSplitOverhead_succ, pow_succ]`; then `ring_nf at ih ⊢` makes both sides
-- linear in the monomials `2 ^ q`, `2 ^ q * q`, `2 ^ q * N`, `N`, `caseSplitOverhead q N`, and
-- `omega` closes the goal.
@[blueprint "aux:ptk-casesplit-overhead-closed"
  (statement := /-- Closed form of the overhead (written without subtraction):
    $\mathrm{ov}(q,N)+6\cdot2^q+2N=2^q(4q+2N)+6$, i.e.
    $\mathrm{ov}(q,N)=2^q(4q+2N-6)+6-2N$. -/)]
theorem caseSplitOverhead_closed (q N : ℕ) :
    caseSplitOverhead q N + 6 * 2 ^ q + 2 * N = 2 ^ q * (4 * q + 2 * N) + 6 := by
  induction q with
  | zero => simp; omega
  | succ q ih =>
    rw [caseSplitOverhead_succ, pow_succ]
    ring_nf at ih ⊢
    omega

-- HINT: `have h := caseSplitOverhead_closed q N`, `have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow`;
-- the claim follows from `h` since `6 ≤ 6 * 2 ^ q` and `4 * q + 2 * N ≤ 4 * (q + N)`:
-- `nlinarith [h, hp, Nat.zero_le (2 ^ q * N)]` (or `ring_nf at h ⊢` first, then `nlinarith`).
@[blueprint "aux:ptk-casesplit-overhead-le"
  (statement := /-- $\mathrm{ov}(q,N)\le4\cdot2^q\cdot(q+N)$. -/)]
theorem caseSplitOverhead_le (q N : ℕ) : caseSplitOverhead q N ≤ 4 * 2 ^ q * (q + N) := by
  have h := caseSplitOverhead_closed q N
  have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  nlinarith [h, hp, Nat.zero_le (2 ^ q * N), Nat.zero_le (2 ^ q * q)]

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ} {A : Formula V}
  {Γ Δ : List (Formula V)}

/-! ### Case split on one formula -/

@[blueprint "lem:ptk-by-cases"
  (statement := /-- \emph{Case split on a formula.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\neg A,\Gamma\Rightarrow\Delta$, then
    $\mathsf{PTK}[d,\ s_1+s_2+2\,|\Gamma\Rightarrow\Delta|+|A|+1]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. -/)]
theorem Derives.by_cases (h₁ : Derives hyps d s₁ (A :: Γ ⟹ Δ))
    (h₂ : Derives hyps d s₂ (neg A :: Γ ⟹ Δ)) :
    Derives hyps d (s₁ + s₂ + 2 * Sequent.size (Γ ⟹ Δ) + A.size + 1) (Γ ⟹ Δ) := by
  /-- Negation right on the first premise gives $\Gamma\Rightarrow\neg A,\Delta$ (a line of size
  $|\Gamma\Rightarrow\Delta|+|A|+1$); cut on $\neg A$ with the second premise (a line of size
  $|\Gamma\Rightarrow\Delta|$). The formula $\neg A$ occurs in the second premise, so the depth
  does not grow. -/
  have hA := h₂.depth_le
  rw [Sequent.depth_cons_ante (neg A) Γ Δ, depth_neg] at hA
  have h₁' : Derives hyps d (s₁ + Sequent.size (Γ ⟹ neg A :: Δ)) (Γ ⟹ neg A :: Δ) :=
    h₁.negR.mono_bounds (by omega) le_rfl
  refine (h₁'.cut h₂).mono_bounds le_rfl ?_
  rw [Sequent.size_cons_succ (neg A) Γ Δ, size_neg]
  omega

/-! ### Case split on a list of variables -/

-- HINT: `have := sizeList_lits_le xs a`; then `simp only [Sequent.size_mk, sizeList_append]` and
-- `omega`.
@[blueprint "aux:ptk-casesplit-node-size"
  (statement := /-- For $q$ variables and $a\in\{0,1\}^q$:
    $|\lambda_a,\Gamma\Rightarrow\Delta|\le2q+|\Gamma\Rightarrow\Delta|$. -/)]
theorem size_lits_append_le (xs : List V) (a : List Bool) (Γ Δ : List (Formula V)) :
    Sequent.size (lits xs a ++ Γ ⟹ Δ) ≤ 2 * xs.length + Sequent.size (Γ ⟹ Δ) := by
  have h := sizeList_lits_le xs a
  simp only [Sequent.size_mk, sizeList_append] at *
  omega

@[blueprint "lem:ptk-casesplit"
  (statement := /-- \emph{Case split (G4).} Let $x_1,\dots,x_q$ be a list of variables and, for
    $a\in\{0,1\}^q$, let $\lambda_a$ be the list of literals fixing $x_i$ to $a_i$. If
    $\mathsf{PTK}[d,s_a]\vdash_{\mathcal H}\lambda_a,\Gamma\Rightarrow\Delta$ for every
    $a\in\{0,1\}^q$, then
    \[
      \mathsf{PTK}\Bigl[d,\ \sum_{a\in\{0,1\}^q}s_a+\mathrm{ov}(q,|\Gamma\Rightarrow\Delta|)\Bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow\Delta ,\qquad
      \mathrm{ov}(q,N)=\sum_{k<q}2^k(4k+2N+2)\le4\cdot2^q(q+N).
    \]
    The depth does not grow. -/)]
theorem Derives.caseSplit (xs : List V) (s : List Bool → ℕ)
    (h : ∀ a : List Bool, a.length = xs.length → Derives hyps d (s a) (lits xs a ++ Γ ⟹ Δ)) :
    Derives hyps d
      (((assignments xs.length).map s).sum +
        caseSplitOverhead xs.length (Sequent.size (Γ ⟹ Δ))) (Γ ⟹ Δ) := by
  /-- Induction on the list of variables, for all families $(s_a)$. -/
  induction xs generalizing s with
  | nil =>
    /-- $q=0$: the only assignment is the empty one, and $\lambda_a$ is empty. -/
    have h0 : Derives hyps d (s []) (Γ ⟹ Δ) := h [] rfl
    simpa using h0
  | cons x xs ih =>
    /-- $q+1$ variables $x,x_1,\dots,x_q$: for every $a\in\{0,1\}^q$ the two derivations for
    $(1,a)$ and $(0,a)$ end in $x,\lambda_a,\Gamma\Rightarrow\Delta$ and
    $\neg x,\lambda_a,\Gamma\Rightarrow\Delta$; a case split on $x$ gives
    $\lambda_a,\Gamma\Rightarrow\Delta$ with two more lines, of total size at most
    $4q+2|\Gamma\Rightarrow\Delta|+2$. -/
    have key : ∀ a : List Bool, a.length = xs.length →
        Derives hyps d
          (s (true :: a) + s (false :: a) + (4 * xs.length + 2 * Sequent.size (Γ ⟹ Δ) + 2))
          (lits xs a ++ Γ ⟹ Δ) := by
      intro a ha
      have ht : Derives hyps d (s (true :: a)) (var x :: (lits xs a ++ Γ) ⟹ Δ) :=
        h (true :: a) (by simp [ha])
      have hf : Derives hyps d (s (false :: a)) (neg (var x) :: (lits xs a ++ Γ) ⟹ Δ) :=
        h (false :: a) (by simp [ha])
      have hsz := size_lits_append_le xs a Γ Δ
      refine (ht.by_cases hf).mono_bounds le_rfl ?_
      rw [size_var]
      omega
    /-- Apply the induction hypothesis to $x_1,\dots,x_q$ and add up the sizes. -/
    refine (ih _ key).mono_bounds le_rfl (le_of_eq ?_)
    rw [List.length_cons, sum_map_add_add_const, length_assignments, sum_map_assignments_succ,
      caseSplitOverhead_succ]
    omega

@[blueprint "lem:ptk-casesplit-le"
  (statement := /-- \emph{Case split, clean bound.} Under the hypotheses of the case split on
    $q$ variables,
    $\mathsf{PTK}\bigl[d,\ \sum_{a\in\{0,1\}^q}s_a+4\cdot2^q\cdot(q+|\Gamma\Rightarrow\Delta|)\bigr]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.caseSplit_le (xs : List V) (s : List Bool → ℕ)
    (h : ∀ a : List Bool, a.length = xs.length → Derives hyps d (s a) (lits xs a ++ Γ ⟹ Δ)) :
    Derives hyps d
      (((assignments xs.length).map s).sum +
        4 * 2 ^ xs.length * (xs.length + Sequent.size (Γ ⟹ Δ))) (Γ ⟹ Δ) :=
  (Derives.caseSplit xs s h).mono_bounds le_rfl
    (Nat.add_le_add_left (caseSplitOverhead_le _ _) _)

@[blueprint "lem:ptk-casesplit-uniform"
  (statement := /-- \emph{Case split, uniform size.} If
    $\mathsf{PTK}[d,s_0]\vdash_{\mathcal H}\lambda_a,\Gamma\Rightarrow\Delta$ for every
    $a\in\{0,1\}^q$, then
    $\mathsf{PTK}\bigl[d,\ 2^q\cdot(s_0+4\,(q+|\Gamma\Rightarrow\Delta|))\bigr]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.caseSplit_uniform (xs : List V) {s₀ : ℕ}
    (h : ∀ a : List Bool, a.length = xs.length → Derives hyps d s₀ (lits xs a ++ Γ ⟹ Δ)) :
    Derives hyps d (2 ^ xs.length * (s₀ + 4 * (xs.length + Sequent.size (Γ ⟹ Δ)))) (Γ ⟹ Δ) := by
  have hsum : ((assignments xs.length).map fun _ => s₀).sum ≤ 2 ^ xs.length * s₀ :=
    sum_map_assignments_le fun _ _ => le_rfl
  refine (Derives.caseSplit_le xs (fun _ => s₀) h).mono_bounds le_rfl ?_
  calc ((assignments xs.length).map fun _ => s₀).sum +
        4 * 2 ^ xs.length * (xs.length + Sequent.size (Γ ⟹ Δ))
      ≤ 2 ^ xs.length * s₀ + 4 * 2 ^ xs.length * (xs.length + Sequent.size (Γ ⟹ Δ)) :=
        Nat.add_le_add_right hsum _
    _ = 2 ^ xs.length * (s₀ + 4 * (xs.length + Sequent.size (Γ ⟹ Δ))) := by ring

end PTK

end TC0SubExp
