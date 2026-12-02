import TC0SubExp.Cert.Examples

/-!
# The certified arithmetic calculus: derived rules for sums and products over lists

Theorem module. The derived rules about iterated sums and products that the certified layer
(`TC0SubExp/Certified/`) needs (the rules of priority P0), each as a theorem about
`Cert.Derives` under an arbitrary context `Γ` and for an arbitrary set of hypotheses `H`, with
an explicit cost and an explicit operation depth. No rule or axiom is added to the calculus.

## Organisation

The calculus has two commutative monoid structures, `(add, sum, 0)` and `(mul, prod, 1)`, with
the same axioms (commutativity, associativity, unit, the recurrence for a list with one more
entry, congruence). `Cert.Lists.Kind` names them, and the rules that only use these axioms are
proved once, for a kind `k`, with a size budget `W` (`Cert.Lists.big_append`, `big_insert`,
`big_perm`, `big_flatten`, `big_op`, `big_unit`, `big_comm`). The rules are then stated for
sums and for products in the namespace `Cert.Derives`, with the budget made explicit.
`Cert.Lists.weaken` adds a context to a judgement derived without one (it is how the rules of
`Cert.Example` are used under a context).

## The rules (namespace `Cert.Derives`)

Below `d` bounds the operation depth of the entries of the lists (of `a`, `b` for the ring
rules), `od(J)` is the operation depth of the derived judgement, and "needs `d + i`" means
that the derivation exists as soon as `d + i ≤ c`. `n`, `m` are lengths, `N` the total size of
the lists and of the context.

| Rule | Judgement | needs | `od(J)` | Cost |
|---|---|---|---|---|
| `closed_eq`, `closed_eval` | `a = b`, closed and true | `od(J)` | `od(J)` | `2(|a|+|b|)+|Γ|+4` |
| `tab_const` | `tab xs f = k`, `f` constant | `0` | `0` | `(2^|xs|+1)(|tab|+|k|+2)+|Γ|` |
| `sum_nil`, `prod_nil` | `∑[] = 0`, `∏[] = 1` | `1` | `1` | `|Γ|+12` |
| `sum_singleton`, `prod_singleton` | `∑[a] = a` | `d+2` | `d+1` | `200 N` |
| `sum_pair`, `prod_pair` | `∑[a,b] = a+b` | `d+2` | `d+1` | `400 N` |
| `sum_cons`, `prod_cons` | `∑(a::bs) = a+∑bs` | `d+3` | `d+2` | `1000(n+1)N` |
| `sum_append`, `prod_append` | `∑(as++bs) = ∑as+∑bs` | `d+3` | `d+2` | `400(n+1)N` |
| `sum_flatten`, `sum_flatMap`, `prod_…` | `∑ᵢ∑(lᵢ) = ∑(flatten)` | `d+3` | `d+2` | `700(n+m+1)N` |
| `sum_perm`, `prod_perm` | `∑as = ∑bs`, `as ~ bs` | `d+3` | `d+1` | `600(m+1)²N` |
| `sum_add`, `prod_mul_prod` | `∑(aᵢ+bᵢ) = ∑aᵢ+∑bᵢ` | `d+3` | `d+2` | `9000(n+1)²N` |
| `sum_zero`, `prod_one` | `∑aᵢ = 0` from `aᵢ = 0` | `d+1` | `d+1` | `∑tᵢ+80(n+1)N` |
| `sum_comm`, `prod_comm` | `∑ᵢ∑ⱼaᵢⱼ = ∑ⱼ∑ᵢaᵢⱼ` | `d+3` | `d+2` | `2500((m+1)(n+1))²N` |
| `zero_add`, `one_mul` | `0+a = a`, `1·a = a` | `d+1` | `d+1` | `50 N` |
| `neg_add_cancel` | `-b+b = 0` | `d+2` | `d+2` | `100 N` |
| `sub_eq_zero_of_eq` | `a = b ⊢ a-b = 0` | `d+2` | `d+2` | `s+100 N` |
| `eq_of_sub_eq_zero` | `a-b = 0 ⊢ a = b` | `d+3` | premise `d+2` | `s+700 N` |
| `eq_neg_of_add_eq_zero` | `a+b = 0 ⊢ b = -a` | `d+3` | premise `d+1` | `s+700 N` |
| `eq_sub_of_add_eq`, `add_eq_of_eq_sub` | `a+b = d' ⊣⊢ a = d'-b` | `d+3` | `d+2` | `s+700 N` |
| `mul_zero`, `zero_mul` | `a·0 = 0` | `d+4` | `d+1` | `4200 N` |
| `mul_neg`, `neg_mul` | `a·(-b) = -(a·b)` | `d+4` | `d+2` | `6300 N` |
| `eq_of_const_mul_eq` | `k·a = k·b ⊢ a = b`, `k ≠ 0` | `d+3` | premise `d+1` | `s+2000 N` |
| `mul_sum`, `sum_mul`, `sum_const_mul`, … | `a·∑bⱼ = ∑a·bⱼ` | `d+4` | `d+2` | `6100(n+1)N` |
| `sum_neg` | `∑(-aᵢ) = -∑aᵢ` | `d+4` | `d+2` | `10000(n+1)²N` |

The statements give the precise depth conditions (for the ring rules they are finer than
`d + i`) and the precise form of `N`. Entrywise congruence of sums and products is
`Derives.congr_sum_map`, `Derives.congr_prod_map` of `TC0SubExp.Cert.Derived`.

## Why the increments are what they are

* Any reassociation involving an iterated operation has a line `(⨀ es ⊙ a) ⊙ b`, of operation
  depth `d + 3` for entries of depth `d`: this is the `+1` of `sum_append`, `sum_flatten` and
  the `+2` of `sum_perm` (whose identity has depth `d + 1` only).
* `sum_add` is derived through the flat list `(a₁, b₁, a₂, b₂, …)` and a permutation, at depth
  `d + 3` and quadratic cost. The direct induction has linear cost but needs the
  rearrangement `(x + y) + (z + w) = (x + z) + (y + w)` with `x`, `y` iterated sums, which has
  a line of depth `d + 4`. `sum_comm` is derived in the same way from the flat list of all
  entries.
* The additive cancellations (`mul_zero`, `mul_neg`, `sum_neg`, uniqueness of the negative)
  need `y + (x + (-x))`, three operations above `x`.
* `eq_of_const_mul_eq` does not use `mul_neg`: `k * (b + (-b)) = k * 0 = 0` is closed after one
  congruence, which keeps the derivation at depth `d + 3`.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

namespace Lists

variable {V : Type u}

/-! ### Bookkeeping: sizes and operation depths of lists -/

@[blueprint "aux:cert-lists-size-perm"
  (statement := /-- Two lists of expressions that are permutations of each other have the same
    total size. -/)]
theorem sizeList_perm {as bs : List (Expr V)} (h : as.Perm bs) : sizeList as = sizeList bs := by
  rw [sizeList_eq_sum, sizeList_eq_sum]
  exact (h.map _).sum_eq

@[blueprint "aux:cert-lists-depth-perm"
  (statement := /-- Two lists of expressions that are permutations of each other have the same
    largest operation depth. -/)]
theorem opDepthList_perm {as bs : List (Expr V)} (h : as.Perm bs) :
    opDepthList as = opDepthList bs :=
  le_antisymm
    (opDepthList_le_iff.2 fun e he => opDepthList_le_iff.1 le_rfl e (h.mem_iff.1 he))
    (opDepthList_le_iff.2 fun e he => opDepthList_le_iff.1 le_rfl e (h.mem_iff.2 he))

@[blueprint "aux:cert-lists-depth-mem"
  (statement := /-- An entry of a list of expressions has at most the largest operation depth
    of the list. -/)]
theorem opDepth_le_opDepthList {e : Expr V} {es : List (Expr V)} (h : e ∈ es) :
    e.opDepth ≤ opDepthList es :=
  opDepthList_le_iff.1 le_rfl e h

@[blueprint "aux:cert-lists-size-map-const"
  (statement := /-- The total size of a list of $n$ copies of an expression $e$ is
    $n\,|e|$. -/)]
theorem sizeList_map_const {ι : Type*} (l : List ι) (e : Expr V) :
    sizeList (l.map fun _ => e) = l.length * e.size := by
  induction l with
  | nil => simp [sizeList]
  | cons i l ih =>
    simp only [List.map_cons, sizeList, ih, List.length_cons]
    ring

@[blueprint "aux:cert-lists-depth-map-const"
  (statement := /-- A list of copies of an integer constant has largest operation depth
    $0$. -/)]
theorem opDepthList_map_const {ι : Type*} (l : List ι) (z : ℤ) :
    opDepthList (l.map fun _ => (const z : Expr V)) = 0 := by
  refine Nat.le_zero.1 (opDepthList_le_iff.2 fun e he => ?_)
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  simp [opDepth]

@[blueprint "aux:cert-lists-vars-nil"
  (statement := /-- A list of expressions has no variable occurrence iff none of its entries
    has one. -/)]
theorem varsList_eq_nil_iff {es : List (Expr V)} :
    varsList es = [] ↔ ∀ e ∈ es, e.vars = [] := by
  induction es with
  | nil => simp [varsList]
  | cons e es ih => simp [varsList, ih]

/-- The value of an expression without variables does not depend on the assignment. -/
@[blueprint "aux:cert-lists-eval-closed"
  (statement := /-- A \emph{closed} expression (one without variable occurrences: all its
    table terms are tables on no variables) has the same value under all assignments. -/)]
theorem eval_eq_of_vars_eq_nil (σ τ : V → Bool) (e : Expr V) (h : e.vars = []) :
    e.eval σ = e.eval τ := by
  induction e with
  | const c => rfl
  | tab xs f =>
    simp only [vars] at h
    subst h
    rfl
  | neg a ih =>
    simp only [vars] at h
    simp only [eval, ih h]
  | add a b iha ihb =>
    simp only [vars, List.append_eq_nil_iff] at h
    simp only [eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [vars, List.append_eq_nil_iff] at h
    simp only [eval, iha h.1, ihb h.2]
  | sum es ih =>
    simp only [vars] at h
    have h' := varsList_eq_nil_iff.1 h
    simp only [eval, evalList_eq_map]
    rw [List.map_congr_left fun e he => ih e he (h' e he)]
  | prod es ih =>
    simp only [vars] at h
    have h' := varsList_eq_nil_iff.1 h
    simp only [eval, evalList_eq_map]
    rw [List.map_congr_left fun e he => ih e he (h' e he)]

/-! ### The two monoid structures of the calculus -/

/-- The two commutative monoid structures of the calculus: `plus` is `(add, sum, 0)` and
`times` is `(mul, prod, 1)`. -/
@[blueprint "aux:cert-lists-kind"
  (statement := /-- The calculus has two commutative monoid structures on expressions, with
    the same axioms: the \emph{additive} one $(+,\sum,\underline0)$ and the
    \emph{multiplicative} one $(\cdot,\prod,\underline1)$. A \emph{kind} $k$ is one of the
    two; $\odot_k$ denotes its binary operation, $\bigodot_k$ its iterated operation and
    $\underline{u_k}$ its unit. -/)]
inductive Kind : Type
  /-- The additive structure `(add, sum, 0)`. -/
  | plus
  /-- The multiplicative structure `(mul, prod, 1)`. -/
  | times

namespace Kind

/-- The binary operation of a kind. -/
@[blueprint "aux:cert-lists-kind-op"
  (statement := /-- The binary operation $a\odot_kb$ of a kind: $a+b$ or $a\cdot b$. -/)]
def op : Kind → Expr V → Expr V → Expr V
  | plus => add
  | times => mul

/-- The iterated operation of a kind. -/
@[blueprint "aux:cert-lists-kind-big"
  (statement := /-- The iterated operation $\bigodot_k(e_1,\dots,e_m)$ of a kind:
    $\sum(e_1,\dots,e_m)$ or $\prod(e_1,\dots,e_m)$. -/)]
def big : Kind → List (Expr V) → Expr V
  | plus => sum
  | times => prod

/-- The unit of a kind, as an integer. -/
@[blueprint "aux:cert-lists-kind-unit"
  (statement := /-- The unit $u_k$ of a kind: $0$ or $1$. -/)]
def unit : Kind → ℤ
  | plus => 0
  | times => 1

@[blueprint "aux:cert-lists-kind-size-op"
  (statement := /-- $|a\odot_kb|=|a|+|b|+1$. -/)]
theorem size_op (k : Kind) (a b : Expr V) : (k.op a b).size = a.size + b.size + 1 := by
  cases k <;> simp only [op, Expr.size]

@[blueprint "aux:cert-lists-kind-size-big"
  (statement := /-- $|\bigodot_k(e_1,\dots,e_m)|=1+\sum_i|e_i|$. -/)]
theorem size_big (k : Kind) (es : List (Expr V)) : (k.big es).size = sizeList es + 1 := by
  cases k <;> simp only [big, Expr.size]

@[blueprint "aux:cert-lists-kind-depth-op"
  (statement := /-- $\mathrm{od}(a\odot_kb)=\max(\mathrm{od}(a),\mathrm{od}(b))+1$. -/)]
theorem opDepth_op (k : Kind) (a b : Expr V) :
    (k.op a b).opDepth = max a.opDepth b.opDepth + 1 := by
  cases k <;> simp only [op, Expr.opDepth]

@[blueprint "aux:cert-lists-kind-depth-big"
  (statement := /-- $\mathrm{od}(\bigodot_k(e_1,\dots,e_m))=\max_i\mathrm{od}(e_i)+1$. -/)]
theorem opDepth_big (k : Kind) (es : List (Expr V)) :
    (k.big es).opDepth = opDepthList es + 1 := by
  cases k <;> simp only [big, Expr.opDepth]

@[blueprint "aux:cert-lists-kind-size-unit"
  (statement := /-- The unit of a kind has at most one binary digit, so
    $|\underline{u_k}|\le3$. -/)]
theorem size_unit_le (k : Kind) : k.unit.natAbs.size ≤ 1 := by
  cases k <;> simp [unit]

end Kind

@[blueprint "aux:cert-lists-size-map-big"
  (statement := /-- For a list of lists $(l_i)_{i\le m}$ of expressions, the total size of the
    list of the $\bigodot_k(l_i)$ is the total size of the concatenation plus $m$. -/)]
theorem sizeList_map_big (k : Kind) (ls : List (List (Expr V))) :
    sizeList (ls.map k.big) = sizeList ls.flatten + ls.length := by
  induction ls with
  | nil => simp [sizeList]
  | cons l ls ih =>
    simp only [List.map_cons, sizeList, ih, List.flatten_cons, sizeList_append, Kind.size_big,
      List.length_cons]
    omega

@[blueprint "aux:cert-lists-depth-map-big"
  (statement := /-- For a list of lists $(l_i)_i$ of expressions, the $\bigodot_k(l_i)$ have
    operation depth at most one more than the entries of the concatenation. -/)]
theorem opDepthList_map_big_le (k : Kind) (ls : List (List (Expr V))) :
    opDepthList (ls.map k.big) ≤ opDepthList ls.flatten + 1 := by
  refine opDepthList_le_iff.2 fun e he => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  have h : opDepthList l ≤ opDepthList ls.flatten :=
    opDepthList_le_iff.2 fun e he =>
      opDepth_le_opDepthList (List.mem_flatten.2 ⟨l, hl, he⟩)
  rw [Kind.opDepth_big]
  omega

@[blueprint "aux:cert-lists-size-map-op"
  (statement := /-- $\sum_{i\in l}|a_i\odot_kb_i|=\sum_i|a_i|+\sum_i|b_i|+|l|$. -/)]
theorem sizeList_map_op (k : Kind) {ι : Type*} (l : List ι) (a b : ι → Expr V) :
    sizeList (l.map fun i => k.op (a i) (b i)) =
      sizeList (l.map a) + sizeList (l.map b) + l.length := by
  induction l with
  | nil => simp [sizeList]
  | cons i l ih =>
    simp only [List.map_cons, sizeList, ih, Kind.size_op, List.length_cons]
    omega

@[blueprint "aux:cert-lists-depth-map-op"
  (statement := /-- The expressions $a_i\odot_kb_i$, $i\in l$, have operation depth at most
    one more than the $a_i$ and $b_i$. -/)]
theorem opDepthList_map_op_le (k : Kind) {ι : Type*} (l : List ι) (a b : ι → Expr V) :
    opDepthList (l.map fun i => k.op (a i) (b i)) ≤
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 := by
  refine opDepthList_le_iff.2 fun e he => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have h1 := opDepth_le_opDepthList (List.mem_map_of_mem (f := a) hi)
  have h2 := opDepth_le_opDepthList (List.mem_map_of_mem (f := b) hi)
  rw [Kind.opDepth_op]
  omega

@[blueprint "aux:cert-lists-perm-pairs"
  (statement := /-- The list $(a_1,b_1,a_2,b_2,\dots)$ is a permutation of
    $(a_1,a_2,\dots,b_1,b_2,\dots)$. -/)]
theorem perm_flatten_pairs {α ι : Type*} (l : List ι) (a b : ι → α) :
    (l.map fun i => [a i, b i]).flatten.Perm (l.map a ++ l.map b) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
    exact List.Perm.cons _ ((ih.cons _).trans List.perm_middle.symm)

@[blueprint "aux:cert-lists-perm-transpose"
  (statement := /-- For a rectangular family $(a_{ij})_{i\in l_1,j\in l_2}$, the row-by-row
    enumeration is a permutation of the column-by-column enumeration. -/)]
theorem perm_flatten_transpose {α ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → α) :
    (l₁.map fun i => l₂.map fun j => a i j).flatten.Perm
      (l₂.map fun j => l₁.map fun i => a i j).flatten := by
  induction l₁ with
  | nil =>
    simp
  | cons i l₁ ih =>
    have h : (l₂.map fun j => a i j :: l₁.map fun i => a i j).flatten.Perm
        (l₂.map (fun j => a i j) ++ (l₂.map fun j => l₁.map fun i => a i j).flatten) := by
      clear ih
      induction l₂ with
      | nil => simp
      | cons j l₂ ih =>
        simp only [List.map_cons, List.flatten_cons, List.cons_append]
        refine List.Perm.cons _ ?_
        refine ((List.Perm.append_left _ ih).trans ?_)
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
    simp only [List.map_cons, List.flatten_cons]
    exact (List.Perm.append_left _ ih).trans h.symm

@[blueprint "aux:cert-lists-length-transpose"
  (statement := /-- The enumeration of a rectangular family indexed by $l_1\times l_2$ has
    $|l_1|\,|l_2|$ entries. -/)]
theorem length_flatten_rect {α ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → α) :
    (l₁.map fun i => l₂.map fun j => a i j).flatten.length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons i l₁ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map, ih,
      List.length_cons]
    ring

end Lists

/-- Closes side goals on operation depths. -/
local macro "depth_tac" : tactic =>
  `(tactic| ((try simp only [Atom.depthList, Atom.depth, Expr.opDepth, Expr.opDepthList,
      Expr.opDepthList_append, Lists.Kind.opDepth_op, Lists.Kind.opDepth_big, List.map_append,
      List.map_cons, List.map_nil] at *); omega))

/-- Closes side goals on costs that are linear in the sizes. -/
local macro "cost_tac" : tactic =>
  `(tactic| ((try simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
      Atom.size, Expr.size, Expr.sizeList, Expr.sizeList_append, Lists.Kind.size_op,
      Lists.Kind.size_big, List.length_append, List.length_cons, List.length_nil,
      List.map_append, List.map_cons, List.map_nil, Int.natAbs_zero,
      Nat.size_zero] at *); omega))

namespace Lists

variable {V : Type u}

section Rules

variable {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)}

/-! ### Weakening and closed evaluation -/

/-- A context may be added to a derived judgement without antecedent atoms. -/
@[blueprint "aux:cert-lists-weaken"
  (statement := /-- \emph{Weakening.} From
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\ \Rightarrow\Delta$, if the atoms of $\Gamma$ have
    operation depth $\le c$:
    $\mathsf{Cert}[c,\ s+\mathrm{wt}(\Gamma\Rightarrow\Delta)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$ (one structural rule). -/)]
theorem weaken {s : ℕ} {Δ : List (Atom V)} (h : Derives H c s ([] ⟹ᶜ Δ))
    (hΓ : Atom.depthList Γ ≤ c) : Derives H c (s + (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) :=
  Derives.struct h (List.nil_subset Γ) (List.Subset.refl Δ)
    (Judgement.depth_le_iff.2
      ⟨Atom.depthList_le_iff.1 hΓ, (Judgement.depth_le_iff.1 h.depth_le).2⟩)

end Rules

end Lists

namespace Derives

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)}

/-- A true equality between closed expressions, under a context: one truth-table axiom on no
variables. -/
@[blueprint "aux:cert-lists-closed-eq"
  (statement := /-- \emph{Closed evaluation.} Let $a$, $b$ be closed expressions (no variable
    occurrence) with the same value, of operation depth $\le c$. Then
    $\mathsf{Cert}[c,\ 2(|a|+|b|)+|\Gamma|+4]\vdash_{\mathcal H}\Gamma\Rightarrow a=b$: a
    truth-table axiom on the empty list of variables (cost $2^0$ times its weight) and a
    weakening. No operation depth is added. (Paper: ``the resulting constants are checked by
    explicit integer computation''.) -/)]
theorem closed_eq (a b : Expr V) (ha : a.vars = []) (hb : b.vars = [])
    (hval : ∀ σ : V → Bool, a.eval σ = b.eval σ) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth ≤ c) :
    Derives H c (2 * (a.size + b.size) + Atom.sizeList Γ + 4) (Γ ⟹ᶜ [.eq a b]) := by
  have h := Derives.tt_eq (H := H) (c := c) [] a b (by simp [ha]) (by simp [hb]) hval hc
  refine (Lists.weaken h hΓ).mono_cost ?_
  simp only [List.length_nil, pow_zero, one_mul, Judgement.weight_mk, Atom.sizeList_cons,
    Atom.sizeList_nil, Atom.size]
  omega

/-- A closed expression equals the constant of its value. -/
@[blueprint "aux:cert-lists-closed-eval"
  (statement := /-- Let $a$ be a closed expression of operation depth $\le c$ and $v$ its
    value (under one, hence under every assignment). Then
    $\mathsf{Cert}[c,\ 2(|a|+|\underline v|)+|\Gamma|+4]\vdash_{\mathcal H}
    \Gamma\Rightarrow a=\underline v$. -/)]
theorem closed_eval (a : Expr V) (ha : a.vars = []) (σ₀ : V → Bool)
    (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth ≤ c) :
    Derives H c (2 * (a.size + (const (a.eval σ₀) : Expr V).size) + Atom.sizeList Γ + 4)
      (Γ ⟹ᶜ [.eq a (const (a.eval σ₀))]) :=
  closed_eq a (const (a.eval σ₀)) ha rfl
    (fun σ => Lists.eval_eq_of_vars_eq_nil σ σ₀ a ha) hΓ (by simp [opDepth, hc])

/-- A table term whose table is constant equals the constant: one truth-table axiom on the
variables of the table. -/
@[blueprint "aux:cert-lists-tab-const"
  (statement := /-- \emph{Constant tables.} Let $\mathrm{Tab}_f(\mathbf x)$ be a table term on
    $q$ variables with $f(a)=k$ for all $a\in\{0,1\}^q$. Then, with
    $N=|\mathrm{Tab}_f(\mathbf x)|+|\underline k|+2$,
    $\mathsf{Cert}[c,\ (2^q+1)\,N+|\Gamma|]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Tab}_f(\mathbf x)=\underline k$ for every $c$: a truth-table axiom
    on $\mathbf x$ and a weakening. Since $|\mathrm{Tab}_f(\mathbf x)|\ge2^q$, the cost is at
    most quadratic in the size of the judgement. (Used for the tables of a restricted
    representation whose variables are all fixed, and for the root level of the descent.) -/)]
theorem tab_const (xs : List V) (f : List Bool → ℤ) (k : ℤ)
    (hf : ∀ a : List Bool, a.length = xs.length → f a = k) (hΓ : Atom.depthList Γ ≤ c) :
    Derives H c
      ((2 ^ xs.length + 1) * ((tab xs f).size + (const k : Expr V).size + 2) + Atom.sizeList Γ)
      (Γ ⟹ᶜ [.eq (tab xs f) (const k)]) := by
  have h := Derives.tt_eq (H := H) (c := c) xs (tab xs f) (const k) (by simp [vars])
    (by simp [vars]) (fun σ => by simp only [eval]; exact hf _ (by simp)) (by simp [opDepth])
  refine (Lists.weaken h hΓ).mono_cost ?_
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size]
  have h1 : (2 ^ xs.length + 1) * ((tab xs f).size + (const k : Expr V).size + 2) =
      2 ^ xs.length * ((tab xs f).size + (const k : Expr V).size + 2) +
        ((tab xs f).size + (const k : Expr V).size + 2) := by ring
  omega

end Derives

namespace Lists

variable {V : Type u}

section Rules

variable {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)}

/-! ### The axioms of a kind -/

@[blueprint "aux:cert-lists-congr-op"
  (statement := /-- \emph{Congruence of $\odot_k$.} From
    $\mathsf{Cert}[c,s_1]\vdash\Gamma\Rightarrow a=a'$ and
    $\mathsf{Cert}[c,s_2]\vdash\Gamma\Rightarrow b=b'$, if the four expressions have operation
    depth $<c$:
    $\mathsf{Cert}[c,\ s_1+s_2+12(|a|+|a'|+|b|+|b'|)+6|\Gamma|+36]\vdash
    \Gamma\Rightarrow a\odot_kb=a'\odot_kb'$. -/)]
theorem congr_op (k : Kind) {s₁ s₂ : ℕ} {a a' b b' : Expr V}
    (h₁ : Derives H c s₁ (Γ ⟹ᶜ [.eq a a'])) (h₂ : Derives H c s₂ (Γ ⟹ᶜ [.eq b b']))
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    Derives H c
      (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
      (Γ ⟹ᶜ [.eq (k.op a b) (k.op a' b')]) := by
  cases k
  · exact Derives.congr_add h₁ h₂ hc
  · exact Derives.congr_mul h₁ h₂ hc

@[blueprint "aux:cert-lists-congr-big"
  (statement := /-- \emph{Congruence of $\bigodot_k$.} Let $l$ be a list of $m$ indices and
    $\mathsf{Cert}[c,t_j]\vdash\Gamma\Rightarrow a_j=b_j$ for every $j\in l$, with all
    $a_j,b_j$ of operation depth $<c$. Then, with $A=\sum_j|a_j|$ and $B=\sum_j|b_j|$,
    $\mathsf{Cert}[c,\ \sum_jt_j+(2m+2)(2(A+B)+|\Gamma|+m+4)]\vdash
    \Gamma\Rightarrow\bigodot_k(a_j)_{j\in l}=\bigodot_k(b_j)_{j\in l}$. -/)]
theorem congr_big_map (k : Kind) {ι : Type*} (l : List ι) (a b : ι → Expr V) (t : ι → ℕ)
    (h : ∀ j ∈ l, Derives H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)]))
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    Derives H c ((l.map t).sum + (2 * l.length + 2) *
        (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
      (Γ ⟹ᶜ [.eq (k.big (l.map a)) (k.big (l.map b))]) := by
  cases k
  · exact Derives.congr_sum_map l a b t h hΓ hc
  · exact Derives.congr_prod_map l a b t h hΓ hc

@[blueprint "aux:cert-lists-op-comm"
  (statement := /-- For $a$, $b$ of operation depth $<c$:
    $\mathsf{Cert}[c,\ 4(|a|+|b|)+2|\Gamma|+8]\vdash\Gamma\Rightarrow a\odot_kb=b\odot_ka$. -/)]
theorem op_comm (k : Kind) (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 1 ≤ c) :
    Derives H c (4 * (a.size + b.size) + 2 * Atom.sizeList Γ + 8)
      (Γ ⟹ᶜ [.eq (k.op a b) (k.op b a)]) := by
  cases k
  · exact (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.addComm a b) rfl rfl hΓ
      (by depth_tac)).mono_cost (by cost_tac)
  · exact (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm a b) rfl rfl hΓ
      (by depth_tac)).mono_cost (by cost_tac)

@[blueprint "aux:cert-lists-op-assoc"
  (statement := /-- For $a$, $b$, $d$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 4(|a|+|b|+|d|)+2|\Gamma|+12]\vdash
    \Gamma\Rightarrow(a\odot_kb)\odot_kd=a\odot_k(b\odot_kd)$. -/)]
theorem op_assoc (k : Kind) (a b d : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (max a.opDepth b.opDepth) d.opDepth + 2 ≤ c) :
    Derives H c (4 * (a.size + b.size + d.size) + 2 * Atom.sizeList Γ + 12)
      (Γ ⟹ᶜ [.eq (k.op (k.op a b) d) (k.op a (k.op b d))]) := by
  cases k
  · exact (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc a b d) rfl rfl hΓ
      (by depth_tac)).mono_cost (by cost_tac)
  · exact (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc a b d) rfl rfl hΓ
      (by depth_tac)).mono_cost (by cost_tac)

@[blueprint "aux:cert-lists-op-unit"
  (statement := /-- For $a$ of operation depth $<c$:
    $\mathsf{Cert}[c,\ 4|a|+2|\Gamma|+12]\vdash\Gamma\Rightarrow a\odot_k\underline{u_k}=a$. -/)]
theorem op_unit (k : Kind) (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 1 ≤ c) :
    Derives H c (4 * a.size + 2 * Atom.sizeList Γ + 12)
      (Γ ⟹ᶜ [.eq (k.op a (const k.unit)) a]) := by
  cases k
  · exact (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero a) rfl rfl hΓ
      (by depth_tac)).mono_cost (by simp [Atom.size, Expr.size]; omega)
  · exact (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulOne a) rfl rfl hΓ
      (by depth_tac)).mono_cost (by simp [Atom.size, Expr.size]; omega)

@[blueprint "aux:cert-lists-big-snoc"
  (statement := /-- For a list $\mathbf e$ and an expression $e$ of operation depth
    $\le c-2$:
    $\mathsf{Cert}[c,\ 4(|\mathbf e|+|e|)+2|\Gamma|+10]\vdash
    \Gamma\Rightarrow\bigodot_k(\mathbf e,e)=\bigodot_k(\mathbf e)\odot_ke$ (the recurrence
    axiom). -/)]
theorem big_snoc (k : Kind) (es : List (Expr V)) (e : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList es) e.opDepth + 2 ≤ c) :
    Derives H c (4 * (sizeList es + e.size) + 2 * Atom.sizeList Γ + 10)
      (Γ ⟹ᶜ [.eq (k.big (es ++ [e])) (k.op (k.big es) e)]) := by
  cases k
  · exact (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.sumSnoc es e) rfl rfl hΓ
      (by depth_tac)).mono_cost (by cost_tac)
  · exact (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.prodSnoc es e) rfl rfl hΓ
      (by depth_tac)).mono_cost (by cost_tac)

@[blueprint "aux:cert-lists-big-nil"
  (statement := /-- For $c\ge1$:
    $\mathsf{Cert}[c,\ |\Gamma|+12]\vdash\Gamma\Rightarrow\bigodot_k()=\underline{u_k}$ (the
    empty sum is $\underline0$, the empty product is $\underline1$): a closed evaluation. -/)]
theorem big_nil (k : Kind) (hΓ : Atom.depthList Γ ≤ c) (hc : 1 ≤ c) :
    Derives H c (Atom.sizeList Γ + 12) (Γ ⟹ᶜ [.eq (k.big []) (const k.unit)]) := by
  have hu := k.size_unit_le
  refine (Derives.closed_eq (H := H) (c := c) (Γ := Γ) (k.big []) (const k.unit)
    (by cases k <;> simp [Kind.big, vars, varsList]) rfl
    (fun σ => by cases k <;> simp [Kind.big, Kind.unit, eval, evalList]) hΓ
    (by depth_tac)).mono_cost ?_
  cost_tac

/-! ### Units, singletons, concatenation -/

@[blueprint "aux:cert-lists-unit-op"
  (statement := /-- For $a$ of operation depth $<c$:
    $\mathsf{Cert}[c,\ 50(|a|+|\Gamma|+4)]\vdash\Gamma\Rightarrow\underline{u_k}\odot_ka=a$
    (commutativity and the unit axiom). -/)]
theorem unit_op (k : Kind) (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 1 ≤ c) :
    Derives H c (50 * (a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.op (const k.unit) a) a]) := by
  have hu := k.size_unit_le
  have u1 := op_comm (H := H) (c := c) (Γ := Γ) k (const k.unit) a hΓ (by depth_tac)
  have u2 := op_unit (H := H) (c := c) (Γ := Γ) k a hΓ hc
  refine (Derives.eq_trans u1 u2).mono_cost ?_
  cost_tac

@[blueprint "aux:cert-lists-big-singleton"
  (statement := /-- For $a$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 200(|a|+|\Gamma|+3)]\vdash\Gamma\Rightarrow\bigodot_k(a)=a$.
    Derivation: $\bigodot_k(a)=\bigodot_k()\odot_ka=\underline{u_k}\odot_ka=a$. -/)]
theorem big_singleton (k : Kind) (a : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : a.opDepth + 2 ≤ c) :
    Derives H c (200 * (a.size + Atom.sizeList Γ + 3)) (Γ ⟹ᶜ [.eq (k.big [a]) a]) := by
  have hu := k.size_unit_le
  have s1 := big_snoc (H := H) (c := c) (Γ := Γ) k [] a hΓ (by depth_tac)
  have s2 := congr_op k (big_nil (H := H) (c := c) (Γ := Γ) k hΓ (by omega))
    (Derives.eq_refl (H := H) a hΓ (by omega)) (by depth_tac)
  have s3 := unit_op (H := H) (c := c) (Γ := Γ) k a hΓ (by omega)
  refine (Derives.eq_trans (Derives.eq_trans s1 s2) s3).mono_cost ?_
  cost_tac

@[blueprint "aux:cert-lists-big-pair"
  (statement := /-- For $a$, $b$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 400(|a|+|b|+|\Gamma|+3)]\vdash\Gamma\Rightarrow
    \bigodot_k(a,b)=a\odot_kb$. -/)]
theorem big_pair (k : Kind) (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 2 ≤ c) :
    Derives H c (400 * (a.size + b.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (k.big [a, b]) (k.op a b)]) := by
  have p1 := big_snoc (H := H) (c := c) (Γ := Γ) k [a] b hΓ (by depth_tac)
  have p2 := congr_op k (big_singleton (H := H) (c := c) (Γ := Γ) k a hΓ (by omega))
    (Derives.eq_refl (H := H) b hΓ (by omega)) (by depth_tac)
  refine (Derives.eq_trans p1 p2).mono_cost ?_
  cost_tac

/-- Concatenation: `big (as ++ bs) = op (big as) (big bs)`, by an unrolled induction on the
second list. -/
@[blueprint "aux:cert-lists-big-append"
  (statement := /-- \emph{Concatenation.} Let $\mathbf a$, $\mathbf b=(b_1,\dots,b_n)$ be
    lists of expressions of operation depth $\le c-3$ and
    $W\ge|\mathbf a|+|\mathbf b|+|\Gamma|+4$. Then
    $\mathsf{Cert}[c,\ 400(n+1)W]\vdash\Gamma\Rightarrow
    \bigodot_k(\mathbf a,\mathbf b)=\bigodot_k(\mathbf a)\odot_k\bigodot_k(\mathbf b)$.
    Induction on $n$, unrolled: the step is the recurrence axiom on both sides and
    associativity, $\bigodot_k(\mathbf a,\mathbf b,b)=(\bigodot_k\mathbf a\odot_k
    \bigodot_k\mathbf b)\odot_kb=\bigodot_k\mathbf a\odot_k(\bigodot_k\mathbf b\odot_kb)$;
    the associativity line has operation depth one more than the identity. -/)]
theorem big_append (k : Kind) (as bs : List (Expr V)) {W : ℕ}
    (hW : sizeList as + sizeList bs + Atom.sizeList Γ + 4 ≤ W) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList as) (opDepthList bs) + 3 ≤ c) :
    Derives H c (400 * (bs.length + 1) * W)
      (Γ ⟹ᶜ [.eq (k.big (as ++ bs)) (k.op (k.big as) (k.big bs))]) := by
  have hu := k.size_unit_le
  induction bs using List.reverseRecOn with
  | nil =>
    have b1 := Derives.eq_symm (op_unit (H := H) (c := c) (Γ := Γ) k (k.big as) hΓ
      (by depth_tac))
    have b2 := congr_op k (Derives.eq_refl (H := H) (k.big as) hΓ (by depth_tac))
      (Derives.eq_symm (big_nil (H := H) (c := c) (Γ := Γ) k hΓ (by omega))) (by depth_tac)
    rw [List.append_nil]
    refine (Derives.eq_trans b1 b2).mono_cost ?_
    cost_tac
  | append_singleton bs b ih =>
    have hW' : sizeList as + sizeList bs + Atom.sizeList Γ + 4 ≤ W := by
      simp only [sizeList_append] at hW
      omega
    have ih' := ih hW' (by depth_tac)
    have g1 := big_snoc (H := H) (c := c) (Γ := Γ) k (as ++ bs) b hΓ (by depth_tac)
    have g2 := congr_op k ih' (Derives.eq_refl (H := H) b hΓ (by depth_tac)) (by depth_tac)
    have g3 := op_assoc (H := H) (c := c) (Γ := Γ) k (k.big as) (k.big bs) b hΓ (by depth_tac)
    have g4 := congr_op k (Derives.eq_refl (H := H) (k.big as) hΓ (by depth_tac))
      (Derives.eq_symm (big_snoc (H := H) (c := c) (Γ := Γ) k bs b hΓ (by depth_tac)))
      (by depth_tac)
    have g5 := Derives.eq_trans (Derives.eq_trans (Derives.eq_trans g1 g2) g3) g4
    rw [← List.append_assoc]
    refine g5.mono_cost ?_
    have hlen : 400 * ((bs ++ [b]).length + 1) * W = 400 * (bs.length + 1) * W + 400 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      ring
    rw [hlen]
    cost_tac

@[blueprint "aux:cert-lists-big-cons"
  (statement := /-- For an expression $a$ and a list $\mathbf b$ of $n$ expressions, of
    operation depth $\le c-3$:
    $\mathsf{Cert}[c,\ 1000(n+1)(|a|+|\mathbf b|+|\Gamma|+4)]\vdash\Gamma\Rightarrow
    \bigodot_k(a,\mathbf b)=a\odot_k\bigodot_k(\mathbf b)$ (concatenation with a
    singleton). -/)]
theorem big_cons (k : Kind) (a : Expr V) (bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth (opDepthList bs) + 3 ≤ c) :
    Derives H c (1000 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.big (a :: bs)) (k.op a (k.big bs))]) := by
  have c1 := big_append (H := H) (c := c) (Γ := Γ) k [a] bs
    (W := a.size + sizeList bs + Atom.sizeList Γ + 4) (by simp [sizeList]) hΓ (by depth_tac)
  have c2 := congr_op k (big_singleton (H := H) (c := c) (Γ := Γ) k a hΓ (by omega))
    (Derives.eq_refl (H := H) (k.big bs) hΓ (by depth_tac)) (by depth_tac)
  refine (Derives.eq_trans c1 c2).mono_cost ?_
  have h1 : 1000 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4) =
      400 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4) +
        600 * ((bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4)) := by ring
  have h2 : a.size + sizeList bs + Atom.sizeList Γ + 4 ≤
      (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4) :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [h1]
  simp only [List.singleton_append] at *
  cost_tac

/-! ### Permutations -/

@[blueprint "aux:cert-lists-op-right-comm"
  (statement := /-- For $x$, $a$, $b$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 150(|x|+|a|+|b|+|\Gamma|+3)]\vdash\Gamma\Rightarrow
    (x\odot_ka)\odot_kb=(x\odot_kb)\odot_ka$ (associativity, commutativity of the last two
    operands, associativity). -/)]
theorem op_right_comm (k : Kind) (x a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (max x.opDepth a.opDepth) b.opDepth + 2 ≤ c) :
    Derives H c (150 * (x.size + a.size + b.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (k.op (k.op x a) b) (k.op (k.op x b) a)]) := by
  have r1 := op_assoc (H := H) (c := c) (Γ := Γ) k x a b hΓ hc
  have r2 := congr_op k (Derives.eq_refl (H := H) x hΓ (by omega))
    (op_comm (H := H) (c := c) (Γ := Γ) k a b hΓ (by omega)) (by depth_tac)
  have r3 := Derives.eq_symm (op_assoc (H := H) (c := c) (Γ := Γ) k x b a hΓ (by omega))
  refine (Derives.eq_trans (Derives.eq_trans r1 r2) r3).mono_cost ?_
  cost_tac

/-- An entry in the middle of a list is moved out: `big (as ++ a :: bs) = op (big (as ++ bs)) a`,
by an unrolled induction on `bs`. -/
@[blueprint "aux:cert-lists-big-insert"
  (statement := /-- Let $\mathbf a$, $\mathbf b=(b_1,\dots,b_n)$ be lists and $a$ an
    expression, all of operation depth $\le c-3$, and
    $W\ge|\mathbf a|+|a|+|\mathbf b|+|\Gamma|+4$. Then
    $\mathsf{Cert}[c,\ 500(n+1)W]\vdash\Gamma\Rightarrow
    \bigodot_k(\mathbf a,a,\mathbf b)=\bigodot_k(\mathbf a,\mathbf b)\odot_ka$.
    Induction on $n$, unrolled: $\bigodot_k(\mathbf a,a,\mathbf b,b)=
    (\bigodot_k(\mathbf a,\mathbf b)\odot_ka)\odot_kb=
    (\bigodot_k(\mathbf a,\mathbf b)\odot_kb)\odot_ka$. -/)]
theorem big_insert (k : Kind) (as : List (Expr V)) (a : Expr V) (bs : List (Expr V)) {W : ℕ}
    (hW : sizeList as + a.size + sizeList bs + Atom.sizeList Γ + 4 ≤ W)
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList as) (max a.opDepth (opDepthList bs)) + 3 ≤ c) :
    Derives H c (500 * (bs.length + 1) * W)
      (Γ ⟹ᶜ [.eq (k.big (as ++ a :: bs)) (k.op (k.big (as ++ bs)) a)]) := by
  induction bs using List.reverseRecOn with
  | nil =>
    have b1 := big_snoc (H := H) (c := c) (Γ := Γ) k as a hΓ (by depth_tac)
    rw [List.append_nil]
    refine b1.mono_cost ?_
    cost_tac
  | append_singleton bs b ih =>
    have hW' : sizeList as + a.size + sizeList bs + Atom.sizeList Γ + 4 ≤ W := by
      simp only [sizeList_append] at hW
      omega
    have ih' := ih hW' (by depth_tac)
    have g1 := big_snoc (H := H) (c := c) (Γ := Γ) k (as ++ a :: bs) b hΓ (by depth_tac)
    have g2 := congr_op k ih' (Derives.eq_refl (H := H) b hΓ (by depth_tac)) (by depth_tac)
    have g3 := op_right_comm (H := H) (c := c) (Γ := Γ) k (k.big (as ++ bs)) a b hΓ
      (by depth_tac)
    have g4 := congr_op k
      (Derives.eq_symm (big_snoc (H := H) (c := c) (Γ := Γ) k (as ++ bs) b hΓ (by depth_tac)))
      (Derives.eq_refl (H := H) a hΓ (by depth_tac)) (by depth_tac)
    have g5 := Derives.eq_trans (Derives.eq_trans (Derives.eq_trans g1 g2) g3) g4
    have e1 : as ++ a :: (bs ++ [b]) = (as ++ a :: bs) ++ [b] := by simp
    have e2 : as ++ (bs ++ [b]) = (as ++ bs) ++ [b] := by simp
    rw [e1, e2]
    refine g5.mono_cost ?_
    have hlen : 500 * ((bs ++ [b]).length + 1) * W = 500 * (bs.length + 1) * W + 500 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      ring
    rw [hlen]
    clear e1 e2
    cost_tac

/-- Invariance under permutations, by induction on the first list: its last entry is moved out
of the second list by `big_insert`. -/
@[blueprint "aux:cert-lists-big-perm"
  (statement := /-- \emph{Permutation.} Let $\mathbf a=(a_1,\dots,a_m)$ be a list of
    expressions of operation depth $\le c-3$, $\mathbf b$ a permutation of $\mathbf a$, and
    $W\ge|\mathbf a|+|\Gamma|+4$. Then
    $\mathsf{Cert}[c,\ 600(m+1)^2W]\vdash\Gamma\Rightarrow
    \bigodot_k(\mathbf a)=\bigodot_k(\mathbf b)$.
    Induction on $m$: if $\mathbf a=(\mathbf a',a)$ then $\mathbf b=(\mathbf b_1,a,\mathbf b_2)$
    with $(\mathbf b_1,\mathbf b_2)$ a permutation of $\mathbf a'$, and
    $\bigodot_k(\mathbf a',a)=\bigodot_k(\mathbf a')\odot_ka=
    \bigodot_k(\mathbf b_1,\mathbf b_2)\odot_ka=\bigodot_k(\mathbf b_1,a,\mathbf b_2)$. Each of
    the $m$ steps costs $O(mW)$. The lines have operation depth two more than the identity
    (three nested operations $(\bigodot\odot a)\odot b$). -/)]
theorem big_perm (k : Kind) {as bs : List (Expr V)} (hp : as.Perm bs) {W : ℕ}
    (hW : sizeList as + Atom.sizeList Γ + 4 ≤ W) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList as + 3 ≤ c) :
    Derives H c (600 * (as.length + 1) ^ 2 * W) (Γ ⟹ᶜ [.eq (k.big as) (k.big bs)]) := by
  induction as using List.reverseRecOn generalizing bs with
  | nil =>
    obtain rfl : bs = [] := List.nil_perm.1 hp
    exact (Derives.eq_refl (H := H) (k.big []) hΓ (by depth_tac)).mono_cost (by cost_tac)
  | append_singleton as a ih =>
    have ha : a ∈ bs := hp.subset (by simp)
    obtain ⟨bs₁, bs₂, rfl⟩ := List.append_of_mem ha
    have hp' : as.Perm (bs₁ ++ bs₂) :=
      (((List.perm_append_singleton a as).symm.trans hp).trans List.perm_middle).cons_inv
    have hsz := sizeList_perm hp'
    have hdp := opDepthList_perm hp'
    have hl := hp'.length_eq
    have hW' : sizeList as + Atom.sizeList Γ + 4 ≤ W := by
      simp only [sizeList_append] at hW
      omega
    have ih' := ih hp' hW' (by depth_tac)
    have g1 := big_snoc (H := H) (c := c) (Γ := Γ) k as a hΓ (by depth_tac)
    have g2 := congr_op k ih' (Derives.eq_refl (H := H) a hΓ (by depth_tac)) (by depth_tac)
    have g3 := Derives.eq_symm (big_insert (H := H) (c := c) (Γ := Γ) k bs₁ a bs₂ (W := W)
      (by cost_tac) hΓ (by depth_tac))
    refine (Derives.eq_trans (Derives.eq_trans g1 g2) g3).mono_cost ?_
    have hlen : 600 * ((as ++ [a]).length + 1) ^ 2 * W =
        600 * (as.length + 1) ^ 2 * W + 1200 * ((as.length + 1) * W) + 600 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      ring
    have h2 : 500 * (bs₂.length + 1) * W ≤ 500 * ((as.length + 1) * W) := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
      simp only [List.length_append] at hl
      omega
    have h3 : W ≤ (as.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    rw [hlen]
    clear hp hp' ha ih
    cost_tac

/-! ### Flattening -/

/-- Flattening of a list of lists: `big (ls.map big) = big ls.flatten`, by an unrolled
induction on the outer list and `big_append`. -/
@[blueprint "aux:cert-lists-big-flatten"
  (statement := /-- \emph{Grouping and flattening.} Let $(l_i)_{i\le m}$ be a list of lists of
    expressions of operation depth $\le c-3$, with $n$ entries in total, and
    $W\ge\sum_i|l_i|+m+|\Gamma|+4$. Then
    $\mathsf{Cert}[c,\ 700(n+m+1)W]\vdash\Gamma\Rightarrow
    \bigodot_k\bigl(\bigodot_k(l_1),\dots,\bigodot_k(l_m)\bigr)=\bigodot_k(l_1,\dots,l_m)$.
    Induction on $m$, unrolled: the recurrence axiom for the outer operation and the
    concatenation rule. -/)]
theorem big_flatten (k : Kind) (ls : List (List (Expr V))) {W : ℕ}
    (hW : sizeList ls.flatten + ls.length + Atom.sizeList Γ + 4 ≤ W)
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList ls.flatten + 3 ≤ c) :
    Derives H c (700 * (ls.flatten.length + ls.length + 1) * W)
      (Γ ⟹ᶜ [.eq (k.big (ls.map k.big)) (k.big ls.flatten)]) := by
  induction ls using List.reverseRecOn with
  | nil =>
    simp only [List.flatten_nil, List.map_nil, List.length_nil] at hW hc ⊢
    exact (Derives.eq_refl (H := H) (k.big []) hΓ (by depth_tac)).mono_cost (by cost_tac)
  | append_singleton ls l ih =>
    have hlen : 700 * ((ls ++ [l]).flatten.length + (ls ++ [l]).length + 1) * W =
        700 * (ls.flatten.length + ls.length + 1) * W + 700 * ((l.length + 1) * W) := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_cons, List.length_nil]
      ring
    rw [hlen]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil, List.map_append, List.map_cons,
      List.map_nil, sizeList_append, opDepthList_append] at hW hc ⊢
    have hsz := sizeList_map_big k ls
    have hdp := opDepthList_map_big_le k ls
    have ih' := ih (by omega) (by omega)
    have g1 := big_snoc (H := H) (c := c) (Γ := Γ) k (ls.map k.big) (k.big l) hΓ
      (by depth_tac)
    have g2 := congr_op k ih' (Derives.eq_refl (H := H) (k.big l) hΓ (by depth_tac))
      (by depth_tac)
    have g3 := Derives.eq_symm (big_append (H := H) (c := c) (Γ := Γ) k ls.flatten l (W := W)
      (by omega) hΓ (by omega))
    refine (Derives.eq_trans (Derives.eq_trans g1 g2) g3).mono_cost ?_
    have h2 : 400 * (l.length + 1) * W = 400 * ((l.length + 1) * W) := by ring
    have h3 : W ≤ (l.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    clear ih
    cost_tac

@[blueprint "aux:cert-lists-big-flatmap"
  (statement := /-- \emph{Grouping and flattening, indexed form.} Let $l$ be a list of $m$
    indices and $(f_i)_{i\in l}$ lists of expressions of operation depth $\le c-3$, with $n$
    entries in total and total size $S$. Then
    $\mathsf{Cert}[c,\ 700(n+m+1)(S+m+|\Gamma|+4)]\vdash\Gamma\Rightarrow
    \bigodot_k\bigl(\bigodot_k(f_i)\bigr)_{i\in l}=\bigodot_k(f_i)_{i\in l}$, the right side
    being the operation over the concatenation of the lists $f_i$. -/)]
theorem big_flatMap (k : Kind) {ι : Type*} (l : List ι) (f : ι → List (Expr V))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    Derives H c (700 * ((l.flatMap f).length + l.length + 1) *
        (sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.big (l.map fun i => k.big (f i))) (k.big (l.flatMap f))]) := by
  have h := big_flatten (H := H) (c := c) (Γ := Γ) k (l.map f)
    (W := sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4)
    (by rw [List.flatMap_def, List.length_map]) hΓ (by rw [← List.flatMap_def]; exact hc)
  rw [List.map_map, ← List.flatMap_def, List.length_map] at h
  exact h

/-! ### Termwise operations -/

/-- Termwise operation: `big (aᵢ ⊙ bᵢ) = big (aᵢ) ⊙ big (bᵢ)`, through the list
`(a₁, b₁, a₂, b₂, …)`. -/
@[blueprint "aux:cert-lists-big-op"
  (statement := /-- \emph{Termwise operation.} Let $l$ be a list of $n$ indices,
    $(a_i)_{i\in l}$, $(b_i)_{i\in l}$ expressions of operation depth $\le c-3$ and
    $W\ge\sum_i|a_i|+\sum_i|b_i|+|\Gamma|+4$. Then
    $\mathsf{Cert}[c,\ 9000(n+1)^2W]\vdash\Gamma\Rightarrow
    \bigodot_k(a_i\odot_kb_i)_{i\in l}=\bigodot_k(a_i)_{i\in l}\odot_k\bigodot_k(b_i)_{i\in l}$.
    Derivation: $a_i\odot_kb_i=\bigodot_k(a_i,b_i)$ in every entry, flattening, the
    permutation of $(a_1,b_1,a_2,b_2,\dots)$ to $(a_1,a_2,\dots,b_1,b_2,\dots)$, and the
    concatenation rule. All lines have operation depth at most one more than the identity;
    the direct induction would need two more (a rearrangement of four operands). -/)]
theorem big_op (k : Kind) {ι : Type*} (l : List ι) (a b : ι → Expr V) {W : ℕ}
    (hW : sizeList (l.map a) + sizeList (l.map b) + Atom.sizeList Γ + 4 ≤ W)
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c) :
    Derives H c (9000 * (l.length + 1) ^ 2 * W)
      (Γ ⟹ᶜ [.eq (k.big (l.map fun i => k.op (a i) (b i)))
        (k.op (k.big (l.map a)) (k.big (l.map b)))]) := by
  have hp := perm_flatten_pairs l a b
  have hsz := sizeList_perm hp
  have hdp := opDepthList_perm hp
  have hl := hp.length_eq
  have hmap : (l.map fun i => [a i, b i]).map k.big = l.map fun i => k.big [a i, b i] := by
    rw [List.map_map]
    rfl
  have hsz2 := sizeList_map_big k (l.map fun i => [a i, b i])
  have hdp2 := opDepthList_map_big_le k (l.map fun i => [a i, b i])
  rw [hmap] at hsz2 hdp2
  have hsz3 := sizeList_map_op k l a b
  have hdp3 := opDepthList_map_op_le k l a b
  have hla := length_le_sizeList (l.map a)
  simp only [sizeList_append, opDepthList_append, List.length_append, List.length_map]
    at hsz hdp hl hsz2 hla
  -- (1) every `a i ⊙ b i` is `big [a i, b i]`
  have t1 := congr_big_map (H := H) (c := c) (Γ := Γ) k l (fun i => k.op (a i) (b i))
    (fun i => k.big [a i, b i]) (fun _ => 416 * W)
    (fun i hi => by
      have h1 := opDepth_le_opDepthList (List.mem_map_of_mem (f := a) hi)
      have h2 := opDepth_le_opDepthList (List.mem_map_of_mem (f := b) hi)
      have h3 := size_le_sizeList (List.mem_map_of_mem (f := a) hi)
      have h4 := size_le_sizeList (List.mem_map_of_mem (f := b) hi)
      refine (Derives.eq_symm (big_pair (H := H) (c := c) (Γ := Γ) k (a i) (b i) hΓ
        (by omega))).mono_cost ?_
      clear hp
      cost_tac)
    hΓ (by omega)
  -- (2) flatten the list of pairs
  have t2 := big_flatten (H := H) (c := c) (Γ := Γ) k (l.map fun i => [a i, b i])
    (W := 2 * W) (by simp only [List.length_map]; omega) hΓ (by omega)
  rw [hmap] at t2
  -- (3) permute
  have t3 := big_perm (H := H) (c := c) (Γ := Γ) k hp (W := W) (by omega) hΓ (by omega)
  -- (4) split
  have t4 := big_append (H := H) (c := c) (Γ := Γ) k (l.map a) (l.map b) (W := W) hW hΓ hc
  refine (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans t1 t2) t3) t4).mono_cost ?_
  obtain ⟨n, hn⟩ : ∃ n, n = l.length := ⟨_, rfl⟩
  have e1 : (l.map fun _ => 416 * W).sum = 416 * (n * W) := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, hn]
    ring
  have e2 : (2 * l.length + 2) * (2 * (sizeList (l.map fun i => k.op (a i) (b i)) +
      sizeList (l.map fun i => k.big [a i, b i])) + Atom.sizeList Γ + l.length + 4) ≤
        (2 * n + 2) * (9 * W) := by
    rw [hn]
    exact Nat.mul_le_mul_left _ (by omega)
  have e3 : 700 * ((l.map fun i => [a i, b i]).flatten.length +
      (l.map fun i => [a i, b i]).length + 1) * (2 * W) = 1400 * ((3 * n + 1) * W) := by
    rw [hl, List.length_map, hn]
    ring
  have e4 : 600 * ((l.map fun i => [a i, b i]).flatten.length + 1) ^ 2 * W =
      600 * ((2 * n + 1) ^ 2 * W) := by
    rw [hl, hn]
    ring
  have e5 : 400 * ((l.map b).length + 1) * W = 400 * ((n + 1) * W) := by
    rw [List.length_map, hn]
    ring
  rw [e1, e3, e4, e5, ← hn]
  have e6 : 12 * ((k.big (l.map fun i => k.op (a i) (b i))).size +
      (k.big (l.map fun i => k.big [a i, b i])).size +
        (k.big (l.map fun i => [a i, b i]).flatten).size) + 6 * Atom.sizeList Γ + 24 ≤
          100 * W := by
    cost_tac
  have e7 : 12 * ((k.big (l.map fun i => k.op (a i) (b i))).size +
      (k.big (l.map fun i => [a i, b i]).flatten).size +
        (k.big (l.map a ++ l.map b)).size) + 6 * Atom.sizeList Γ + 24 ≤ 100 * W := by
    cost_tac
  have e8 : 12 * ((k.big (l.map fun i => k.op (a i) (b i))).size +
      (k.big (l.map a ++ l.map b)).size +
        (k.op (k.big (l.map a)) (k.big (l.map b))).size) + 6 * Atom.sizeList Γ + 24 ≤
          100 * W := by
    cost_tac
  nlinarith [e2, e6, e7, e8, Nat.zero_le (n * W), Nat.zero_le (n * n * W)]

@[blueprint "aux:cert-lists-size-map-unit"
  (statement := /-- A list of $n$ copies of the unit $\underline{u_k}$ has total size at most
    $3n$. -/)]
theorem sizeList_map_unit_le (k : Kind) {ι : Type*} (l : List ι) :
    sizeList (l.map fun _ => (const k.unit : Expr V)) ≤ 3 * l.length := by
  have hu := k.size_unit_le
  rw [sizeList_map_const, Nat.mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  simp only [Expr.size]
  omega

/-- An iterated operation all of whose entries are (provably) the unit is the unit. -/
@[blueprint "aux:cert-lists-big-unit"
  (statement := /-- \emph{All entries are the unit.} Let $l$ be a list of $n$ indices and
    $\mathsf{Cert}[c,t_j]\vdash\Gamma\Rightarrow a_j=\underline{u_k}$ for every $j\in l$, with
    all $a_j$ of operation depth $<c$. Then, with $A=\sum_j|a_j|$,
    $\mathsf{Cert}[c,\ \sum_jt_j+80(n+1)(A+|\Gamma|+4)]\vdash
    \Gamma\Rightarrow\bigodot_k(a_j)_{j\in l}=\underline{u_k}$: congruence, and the closed
    evaluation $\bigodot_k(\underline{u_k},\dots,\underline{u_k})=\underline{u_k}$. No
    operation depth is added. -/)]
theorem big_unit (k : Kind) {ι : Type*} (l : List ι) (a : ι → Expr V) (t : ι → ℕ)
    (h : ∀ j ∈ l, Derives H c (t j) (Γ ⟹ᶜ [.eq (a j) (const k.unit)]))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.map a) + 1 ≤ c) :
    Derives H c ((l.map t).sum +
        80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.big (l.map a)) (const k.unit)]) := by
  have hu := k.size_unit_le
  have hd0 := opDepthList_map_const (V := V) l k.unit
  have hs0 := sizeList_map_unit_le (V := V) k l
  have hla := length_le_sizeList (l.map a)
  rw [List.length_map] at hla
  have u1 := congr_big_map (H := H) (c := c) (Γ := Γ) k l a (fun _ => const k.unit) t h hΓ
    (by omega)
  have u2 := Derives.closed_eq (H := H) (c := c) (Γ := Γ)
    (k.big (l.map fun _ => (const k.unit : Expr V))) (const k.unit)
    (by cases k <;> simp [Kind.big, vars, varsList_eq_nil_iff]) rfl
    (fun σ => by cases k <;> simp [Kind.big, Kind.unit, eval]) hΓ (by depth_tac)
  refine (Derives.eq_trans u1 u2).mono_cost ?_
  have e2 : (2 * l.length + 2) * (2 * (sizeList (l.map a) +
      sizeList (l.map fun _ => (const k.unit : Expr V))) + Atom.sizeList Γ + l.length + 4) ≤
        (2 * l.length + 2) * (9 * (sizeList (l.map a) + Atom.sizeList Γ + 4)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e3 : 80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4) =
      (2 * l.length + 2) * (9 * (sizeList (l.map a) + Atom.sizeList Γ + 4)) +
        62 * ((l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4)) := by ring
  have e4 : sizeList (l.map a) + Atom.sizeList Γ + 4 ≤
      (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4) :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [e3]
  cost_tac

/-! ### Interchange of two iterated operations -/

/-- Interchange: `big_i big_j a i j = big_j big_i a i j` for a family indexed by two lists. -/
@[blueprint "aux:cert-lists-big-comm"
  (statement := /-- \emph{Interchange.} Let $l_1$, $l_2$ be lists of $m$ and $n$ indices and
    $(a_{ij})_{i\in l_1,j\in l_2}$ expressions of operation depth $\le d$, $d+3\le c$. Let
    $N$ be the total size of the list of the inner expressions $\bigodot_k(a_{ij})_{j\in l_2}$,
    $i\in l_1$. Then
    $\mathsf{Cert}[c,\ 2500((m+1)(n+1))^2(N+n+|\Gamma|+4)]\vdash\Gamma\Rightarrow
    \bigodot_k\bigl(\bigodot_k(a_{ij})_{j\in l_2}\bigr)_{i\in l_1}=
    \bigodot_k\bigl(\bigodot_k(a_{ij})_{i\in l_1}\bigr)_{j\in l_2}$.
    Derivation: flatten both sides and permute the flat list of the $mn$ entries. The lines
    have operation depth $\le d+3$, one more than the identity. -/)]
theorem big_comm (k : Kind) {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V)
    {d : ℕ} (hd : ∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c)
    (hc : d + 3 ≤ c) :
    Derives H c (2500 * ((l₁.length + 1) * (l₂.length + 1)) ^ 2 *
        (sizeList (l₁.map fun i => k.big (l₂.map fun j => a i j)) + l₂.length +
          Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.big (l₁.map fun i => k.big (l₂.map fun j => a i j)))
        (k.big (l₂.map fun j => k.big (l₁.map fun i => a i j)))]) := by
  have hp := perm_flatten_transpose l₁ l₂ a
  have hsz := sizeList_perm hp
  have hdp := opDepthList_perm hp
  have hl1 := length_flatten_rect l₁ l₂ a
  have hl2 := length_flatten_rect l₂ l₁ fun j i => a i j
  rw [Nat.mul_comm] at hl2
  have hm1 : (l₁.map fun i => l₂.map fun j => a i j).map k.big =
      l₁.map fun i => k.big (l₂.map fun j => a i j) := by
    rw [List.map_map]
    rfl
  have hm2 : (l₂.map fun j => l₁.map fun i => a i j).map k.big =
      l₂.map fun j => k.big (l₁.map fun i => a i j) := by
    rw [List.map_map]
    rfl
  have hs1 := sizeList_map_big k (l₁.map fun i => l₂.map fun j => a i j)
  have hs2 := sizeList_map_big k (l₂.map fun j => l₁.map fun i => a i j)
  rw [hm1, List.length_map] at hs1
  rw [hm2, List.length_map] at hs2
  have hd1 : opDepthList (l₁.map fun i => l₂.map fun j => a i j).flatten ≤ d := by
    refine opDepthList_le_iff.2 fun e he => ?_
    obtain ⟨r, hr, he⟩ := List.mem_flatten.1 he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact hd i hi j hj
  obtain ⟨W, hW⟩ : ∃ W, W = sizeList (l₁.map fun i => k.big (l₂.map fun j => a i j)) +
      l₂.length + Atom.sizeList Γ + 4 := ⟨_, rfl⟩
  rw [← hW]
  have c1 := big_flatten (H := H) (c := c) (Γ := Γ) k (l₁.map fun i => l₂.map fun j => a i j)
    (W := W) (by simp only [List.length_map]; omega) hΓ (by omega)
  have c2 := big_perm (H := H) (c := c) (Γ := Γ) k hp (W := W) (by omega) hΓ (by omega)
  have c3 := Derives.eq_symm (big_flatten (H := H) (c := c) (Γ := Γ) k
    (l₂.map fun j => l₁.map fun i => a i j) (W := W) (by simp only [List.length_map]; omega)
    hΓ (by omega))
  rw [hm1] at c1
  rw [hm2] at c3
  refine (Derives.eq_trans (Derives.eq_trans c1 c2) c3).mono_cost ?_
  obtain ⟨P, hP⟩ : ∃ P, P = (l₁.length + 1) * (l₂.length + 1) := ⟨_, rfl⟩
  rw [← hP]
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP1 : l₁.length * l₂.length + l₁.length + l₂.length + 1 = P := by rw [hP]; ring
  have hPW : P * W ≤ P ^ 2 * W := by
    rw [pow_two, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hP0
  have hW1 : W ≤ P * W := Nat.le_mul_of_pos_left _ hP0
  have k1 : 700 * ((l₁.map fun i => l₂.map fun j => a i j).flatten.length +
      (l₁.map fun i => l₂.map fun j => a i j).length + 1) * W ≤ 700 * (P * W) := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
    rw [hl1, List.length_map]
    omega
  have k2 : 600 * ((l₁.map fun i => l₂.map fun j => a i j).flatten.length + 1) ^ 2 * W ≤
      600 * (P ^ 2 * W) := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ 2))
    rw [hl1]
    omega
  have k3 : 700 * ((l₂.map fun j => l₁.map fun i => a i j).flatten.length +
      (l₂.map fun j => l₁.map fun i => a i j).length + 1) * W ≤ 700 * (P * W) := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
    rw [hl2, List.length_map]
    omega
  have e : 2500 * P ^ 2 * W = 2500 * (P ^ 2 * W) := Nat.mul_assoc _ _ _
  rw [e]
  clear hp hd
  cost_tac

end Rules

@[blueprint "aux:cert-lists-size-map-neg"
  (statement := /-- $\sum_{i\in l}|-a_i|=\sum_i|a_i|+|l|$. -/)]
theorem sizeList_map_neg {ι : Type*} (l : List ι) (a : ι → Expr V) :
    sizeList (l.map fun i => neg (a i)) = sizeList (l.map a) + l.length := by
  induction l with
  | nil => simp [sizeList]
  | cons i l ih =>
    simp only [List.map_cons, sizeList, ih, Expr.size, List.length_cons]
    omega

@[blueprint "aux:cert-lists-depth-map-neg"
  (statement := /-- The expressions $-a_i$, $i\in l$, have operation depth at most one more
    than the $a_i$. -/)]
theorem opDepthList_map_neg_le {ι : Type*} (l : List ι) (a : ι → Expr V) :
    opDepthList (l.map fun i => neg (a i)) ≤ opDepthList (l.map a) + 1 := by
  refine opDepthList_le_iff.2 fun e he => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have h1 := opDepth_le_opDepthList (List.mem_map_of_mem (f := a) hi)
  simp only [Expr.opDepth]
  omega

@[blueprint "aux:cert-lists-size-map-add-neg"
  (statement := /-- $\sum_{i\in l}|a_i+(-a_i)|=2\sum_i|a_i|+2|l|$. -/)]
theorem sizeList_map_add_neg {ι : Type*} (l : List ι) (a : ι → Expr V) :
    sizeList (l.map fun i => add (a i) (neg (a i))) = 2 * sizeList (l.map a) + 2 * l.length := by
  induction l with
  | nil => simp [sizeList]
  | cons i l ih =>
    simp only [List.map_cons, sizeList, ih, Expr.size, List.length_cons]
    omega

@[blueprint "aux:cert-lists-depth-map-add-neg"
  (statement := /-- The expressions $a_i+(-a_i)$, $i\in l$, have operation depth at most two
    more than the $a_i$. -/)]
theorem opDepthList_map_add_neg_le {ι : Type*} (l : List ι) (a : ι → Expr V) :
    opDepthList (l.map fun i => add (a i) (neg (a i))) ≤ opDepthList (l.map a) + 2 := by
  refine opDepthList_le_iff.2 fun e he => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have h1 := opDepth_le_opDepthList (List.mem_map_of_mem (f := a) hi)
  simp only [Expr.opDepth]
  omega

end Lists

namespace Derives

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)}

/-! ### Sums and products of lists: empty list, singletons, concatenation -/

/-- The empty sum is `0`. -/
@[blueprint "aux:cert-lists-sum-nil"
  (statement := /-- For $c\ge1$:
    $\mathsf{Cert}[c,\ |\Gamma|+12]\vdash\Gamma\Rightarrow\sum()=\underline0$ (closed
    evaluation). -/)]
theorem sum_nil (hΓ : Atom.depthList Γ ≤ c) (hc : 1 ≤ c) :
    Derives H c (Atom.sizeList Γ + 12) (Γ ⟹ᶜ [.eq (sum []) (const 0)]) :=
  Lists.big_nil .plus hΓ hc

/-- The empty product is `1`. -/
@[blueprint "aux:cert-lists-prod-nil"
  (statement := /-- For $c\ge1$:
    $\mathsf{Cert}[c,\ |\Gamma|+12]\vdash\Gamma\Rightarrow\prod()=\underline1$ (closed
    evaluation). -/)]
theorem prod_nil (hΓ : Atom.depthList Γ ≤ c) (hc : 1 ≤ c) :
    Derives H c (Atom.sizeList Γ + 12) (Γ ⟹ᶜ [.eq (prod []) (const 1)]) :=
  Lists.big_nil .times hΓ hc

/-- `0 + a = a`. -/
@[blueprint "aux:cert-lists-zero-add"
  (statement := /-- For $a$ of operation depth $<c$:
    $\mathsf{Cert}[c,\ 50(|a|+|\Gamma|+4)]\vdash\Gamma\Rightarrow\underline0+a=a$. -/)]
theorem zero_add (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 1 ≤ c) :
    Derives H c (50 * (a.size + Atom.sizeList Γ + 4)) (Γ ⟹ᶜ [.eq (add (const 0) a) a]) :=
  Lists.unit_op .plus a hΓ hc

/-- `1 * a = a`. -/
@[blueprint "aux:cert-lists-one-mul"
  (statement := /-- For $a$ of operation depth $<c$:
    $\mathsf{Cert}[c,\ 50(|a|+|\Gamma|+4)]\vdash\Gamma\Rightarrow\underline1\cdot a=a$. -/)]
theorem one_mul (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 1 ≤ c) :
    Derives H c (50 * (a.size + Atom.sizeList Γ + 4)) (Γ ⟹ᶜ [.eq (mul (const 1) a) a]) :=
  Lists.unit_op .times a hΓ hc

/-- The sum of a singleton. -/
@[blueprint "aux:cert-lists-sum-singleton"
  (statement := /-- For $a$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 200(|a|+|\Gamma|+3)]\vdash\Gamma\Rightarrow\sum(a)=a$. The line
    $\sum()+a$ has operation depth $\max(1,\mathrm{od}(a))+1$, at most one more than the
    identity. -/)]
theorem sum_singleton (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 2 ≤ c) :
    Derives H c (200 * (a.size + Atom.sizeList Γ + 3)) (Γ ⟹ᶜ [.eq (sum [a]) a]) :=
  Lists.big_singleton .plus a hΓ hc

/-- The product of a singleton. -/
@[blueprint "aux:cert-lists-prod-singleton"
  (statement := /-- For $a$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 200(|a|+|\Gamma|+3)]\vdash\Gamma\Rightarrow\prod(a)=a$. -/)]
theorem prod_singleton (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 2 ≤ c) :
    Derives H c (200 * (a.size + Atom.sizeList Γ + 3)) (Γ ⟹ᶜ [.eq (prod [a]) a]) :=
  Lists.big_singleton .times a hΓ hc

/-- The sum of a pair. -/
@[blueprint "aux:cert-lists-sum-pair"
  (statement := /-- For $a$, $b$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 400(|a|+|b|+|\Gamma|+3)]\vdash\Gamma\Rightarrow\sum(a,b)=a+b$. -/)]
theorem sum_pair (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 2 ≤ c) :
    Derives H c (400 * (a.size + b.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (sum [a, b]) (add a b)]) :=
  Lists.big_pair .plus a b hΓ hc

/-- The product of a pair. -/
@[blueprint "aux:cert-lists-prod-pair"
  (statement := /-- For $a$, $b$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 400(|a|+|b|+|\Gamma|+3)]\vdash\Gamma\Rightarrow
    \prod(a,b)=a\cdot b$. -/)]
theorem prod_pair (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 2 ≤ c) :
    Derives H c (400 * (a.size + b.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (prod [a, b]) (mul a b)]) :=
  Lists.big_pair .times a b hΓ hc

/-- The first entry of a sum. -/
@[blueprint "aux:cert-lists-sum-cons"
  (statement := /-- For an expression $a$ and a list $\mathbf b$ of $n$ expressions, of
    operation depth $\le c-3$:
    $\mathsf{Cert}[c,\ 1000(n+1)(|a|+|\mathbf b|+|\Gamma|+4)]\vdash\Gamma\Rightarrow
    \sum(a,\mathbf b)=a+\sum(\mathbf b)$. (The recurrence axiom of the calculus adds an entry
    at the end; this is the recurrence at the front.) -/)]
theorem sum_cons (a : Expr V) (bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth (opDepthList bs) + 3 ≤ c) :
    Derives H c (1000 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (a :: bs)) (add a (sum bs))]) :=
  Lists.big_cons .plus a bs hΓ hc

/-- The first entry of a product. -/
@[blueprint "aux:cert-lists-prod-cons"
  (statement := /-- For an expression $a$ and a list $\mathbf b$ of $n$ expressions, of
    operation depth $\le c-3$:
    $\mathsf{Cert}[c,\ 1000(n+1)(|a|+|\mathbf b|+|\Gamma|+4)]\vdash\Gamma\Rightarrow
    \prod(a,\mathbf b)=a\cdot\prod(\mathbf b)$. -/)]
theorem prod_cons (a : Expr V) (bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth (opDepthList bs) + 3 ≤ c) :
    Derives H c (1000 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (a :: bs)) (mul a (prod bs))]) :=
  Lists.big_cons .times a bs hΓ hc

/-- The sum of a concatenation. -/
@[blueprint "aux:cert-lists-sum-append"
  (statement := /-- \emph{Sum of a concatenation.} Let $\mathbf a$ and
    $\mathbf b=(b_1,\dots,b_n)$ be lists of expressions of operation depth $\le d$, and
    $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 400(n+1)(|\mathbf a|+|\mathbf b|+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \sum(\mathbf a,\mathbf b)=\sum(\mathbf a)+\sum(\mathbf b).$$
    The identity has operation depth $d+2$; the derivation has one line of depth $d+3$
    (associativity for $(\sum\mathbf a+\sum\mathbf b')+b$). -/)]
theorem sum_append (as bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList as) (opDepthList bs) + 3 ≤ c) :
    Derives H c (400 * (bs.length + 1) * (sizeList as + sizeList bs + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (as ++ bs)) (add (sum as) (sum bs))]) :=
  Lists.big_append .plus as bs le_rfl hΓ hc

/-- The product of a concatenation. -/
@[blueprint "aux:cert-lists-prod-append"
  (statement := /-- \emph{Product of a concatenation.} Let $\mathbf a$ and
    $\mathbf b=(b_1,\dots,b_n)$ be lists of expressions of operation depth $\le d$, and
    $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 400(n+1)(|\mathbf a|+|\mathbf b|+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \prod(\mathbf a,\mathbf b)=\prod(\mathbf a)\cdot\prod(\mathbf b).$$ -/)]
theorem prod_append (as bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList as) (opDepthList bs) + 3 ≤ c) :
    Derives H c (400 * (bs.length + 1) * (sizeList as + sizeList bs + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (as ++ bs)) (mul (prod as) (prod bs))]) :=
  Lists.big_append .times as bs le_rfl hΓ hc

/-! ### Grouping and flattening -/

/-- A sum of sums is the sum of the concatenation. -/
@[blueprint "lem:groupflatten"
  (statement := /-- \textbf{Grouping and flattening of sums.} Let $(l_i)_{i\le m}$ be a list
    of lists of expressions of operation depth $\le d$, with $n$ entries in total and total
    size $S$, and $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 700(n+m+1)(S+m+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \sum\bigl(\sum(l_1),\dots,\sum(l_m)\bigr)=\sum(l_1,\dots,l_m).$$
    The identity has operation depth $d+2$ and the derivation $d+3$. Read from right to left
    it groups a flat sum. (Paper: the regrouping of flat sums and products by orbit, by
    physical block and by tuple, e.g. in Lemmas \texttt{lem:orb}, \texttt{lem:terminal} and
    \texttt{lem:lift}.) -/)]
theorem sum_flatten (ls : List (List (Expr V))) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList ls.flatten + 3 ≤ c) :
    Derives H c (700 * (ls.flatten.length + ls.length + 1) *
        (sizeList ls.flatten + ls.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (ls.map sum)) (sum ls.flatten)]) :=
  Lists.big_flatten .plus ls le_rfl hΓ hc

/-- A product of products is the product of the concatenation. -/
@[blueprint "aux:cert-lists-prod-flatten"
  (statement := /-- \textbf{Grouping and flattening of products.} Under the hypotheses of the
    rule for sums,
    $$\mathsf{Cert}[c,\ 700(n+m+1)(S+m+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \prod\bigl(\prod(l_1),\dots,\prod(l_m)\bigr)=\prod(l_1,\dots,l_m).$$ -/)]
theorem prod_flatten (ls : List (List (Expr V))) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList ls.flatten + 3 ≤ c) :
    Derives H c (700 * (ls.flatten.length + ls.length + 1) *
        (sizeList ls.flatten + ls.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (ls.map prod)) (prod ls.flatten)]) :=
  Lists.big_flatten .times ls le_rfl hΓ hc

/-- A sum of sums over an index list is the sum over the concatenation. -/
@[blueprint "aux:cert-lists-sum-flatmap"
  (statement := /-- \emph{Indexed form of the flattening of sums.} Let $l$ be a list of $m$
    indices and $(f_i)_{i\in l}$ lists of expressions of operation depth $\le c-3$, with $n$
    entries in total and total size $S$. Then
    $\mathsf{Cert}[c,\ 700(n+m+1)(S+m+|\Gamma|+4)]\vdash\Gamma\Rightarrow
    \sum\bigl(\sum(f_i)\bigr)_{i\in l}=\sum(f_i)_{i\in l}$, the right side being the sum of
    the concatenation of the lists $f_i$ (\texttt{List.flatMap}). -/)]
theorem sum_flatMap {ι : Type*} (l : List ι) (f : ι → List (Expr V))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    Derives H c (700 * ((l.flatMap f).length + l.length + 1) *
        (sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => sum (f i))) (sum (l.flatMap f))]) :=
  Lists.big_flatMap .plus l f hΓ hc

/-- A product of products over an index list is the product over the concatenation. -/
@[blueprint "aux:cert-lists-prod-flatmap"
  (statement := /-- \emph{Indexed form of the flattening of products.} Under the hypotheses of
    the rule for sums,
    $\mathsf{Cert}[c,\ 700(n+m+1)(S+m+|\Gamma|+4)]\vdash\Gamma\Rightarrow
    \prod\bigl(\prod(f_i)\bigr)_{i\in l}=\prod(f_i)_{i\in l}$. -/)]
theorem prod_flatMap {ι : Type*} (l : List ι) (f : ι → List (Expr V))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    Derives H c (700 * ((l.flatMap f).length + l.length + 1) *
        (sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (l.map fun i => prod (f i))) (prod (l.flatMap f))]) :=
  Lists.big_flatMap .times l f hΓ hc

/-! ### Permutations -/

/-- Sums of two lists that are permutations of each other are equal. -/
@[blueprint "aux:cert-lists-sum-perm"
  (statement := /-- \textbf{Reindexing of a sum.} Let $\mathbf a$ be a list of $m$ expressions
    of operation depth $\le d$, $\mathbf b$ a permutation of $\mathbf a$, and $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 600(m+1)^2(|\mathbf a|+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \sum(\mathbf a)=\sum(\mathbf b).$$
    The identity has operation depth $d+1$, the derivation $d+3$. In particular a sum over an
    index list may be reindexed along a bijection, and the enumeration of a finite index type
    may be changed. The cost is quadratic in $m$: each of the $m$ entries is moved through
    the list. -/)]
theorem sum_perm {as bs : List (Expr V)} (hp : as.Perm bs) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList as + 3 ≤ c) :
    Derives H c (600 * (as.length + 1) ^ 2 * (sizeList as + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum as) (sum bs)]) :=
  Lists.big_perm .plus hp le_rfl hΓ hc

/-- Products of two lists that are permutations of each other are equal. -/
@[blueprint "aux:cert-lists-prod-perm"
  (statement := /-- \textbf{Reindexing of a product.} Under the hypotheses of the rule for
    sums,
    $$\mathsf{Cert}[c,\ 600(m+1)^2(|\mathbf a|+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \prod(\mathbf a)=\prod(\mathbf b).$$ -/)]
theorem prod_perm {as bs : List (Expr V)} (hp : as.Perm bs) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList as + 3 ≤ c) :
    Derives H c (600 * (as.length + 1) ^ 2 * (sizeList as + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod as) (prod bs)]) :=
  Lists.big_perm .times hp le_rfl hΓ hc

/-! ### Termwise operations -/

/-- The sum of termwise sums. -/
@[blueprint "aux:cert-lists-sum-add"
  (statement := /-- \textbf{Sum of termwise sums.} Let $l$ be a list of $n$ indices and
    $(a_i)_{i\in l}$, $(b_i)_{i\in l}$ expressions of operation depth $\le d$, $c\ge d+3$,
    $A=\sum_i|a_i|$, $B=\sum_i|b_i|$. Then
    $$\mathsf{Cert}[c,\ 9000(n+1)^2(A+B+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \sum(a_i+b_i)_{i\in l}=\sum(a_i)_{i\in l}+\sum(b_i)_{i\in l}.$$
    The identity has operation depth $d+2$, the derivation $d+3$. -/)]
theorem sum_add {ι : Type*} (l : List ι) (a b : ι → Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c) :
    Derives H c (9000 * (l.length + 1) ^ 2 *
        (sizeList (l.map a) + sizeList (l.map b) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => add (a i) (b i)))
        (add (sum (l.map a)) (sum (l.map b)))]) :=
  Lists.big_op .plus l a b le_rfl hΓ hc

/-- The product of termwise products. -/
@[blueprint "aux:cert-lists-prod-mul-prod"
  (statement := /-- \textbf{Product of termwise products.} Under the hypotheses of the rule
    for sums,
    $$\mathsf{Cert}[c,\ 9000(n+1)^2(A+B+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \prod(a_i\cdot b_i)_{i\in l}=\prod(a_i)_{i\in l}\cdot\prod(b_i)_{i\in l}.$$ -/)]
theorem prod_mul_prod {ι : Type*} (l : List ι) (a b : ι → Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c) :
    Derives H c (9000 * (l.length + 1) ^ 2 *
        (sizeList (l.map a) + sizeList (l.map b) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (l.map fun i => mul (a i) (b i)))
        (mul (prod (l.map a)) (prod (l.map b)))]) :=
  Lists.big_op .times l a b le_rfl hΓ hc

/-- A sum all of whose entries are (provably) zero is zero. -/
@[blueprint "aux:cert-lists-sum-zero"
  (statement := /-- \textbf{A sum of zeros.} Let $l$ be a list of $n$ indices and
    $\mathsf{Cert}[c,t_j]\vdash\Gamma\Rightarrow a_j=\underline0$ for every $j\in l$, with all
    $a_j$ of operation depth $<c$, and $A=\sum_j|a_j|$. Then
    $$\mathsf{Cert}[c,\ \sum_jt_j+80(n+1)(A+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum(a_j)_{j\in l}=\underline0.$$
    No operation depth is added. -/)]
theorem sum_zero {ι : Type*} (l : List ι) (a : ι → Expr V) (t : ι → ℕ)
    (h : ∀ j ∈ l, Derives H c (t j) (Γ ⟹ᶜ [.eq (a j) (const 0)]))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.map a) + 1 ≤ c) :
    Derives H c ((l.map t).sum +
        80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map a)) (const 0)]) :=
  Lists.big_unit .plus l a t h hΓ hc

/-- A product all of whose entries are (provably) one is one. -/
@[blueprint "aux:cert-lists-prod-one"
  (statement := /-- \textbf{A product of ones.} Let $l$ be a list of $n$ indices and
    $\mathsf{Cert}[c,t_j]\vdash\Gamma\Rightarrow a_j=\underline1$ for every $j\in l$, with all
    $a_j$ of operation depth $<c$, and $A=\sum_j|a_j|$. Then
    $$\mathsf{Cert}[c,\ \sum_jt_j+80(n+1)(A+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\prod(a_j)_{j\in l}=\underline1.$$ -/)]
theorem prod_one {ι : Type*} (l : List ι) (a : ι → Expr V) (t : ι → ℕ)
    (h : ∀ j ∈ l, Derives H c (t j) (Γ ⟹ᶜ [.eq (a j) (const 1)]))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.map a) + 1 ≤ c) :
    Derives H c ((l.map t).sum +
        80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (l.map a)) (const 1)]) :=
  Lists.big_unit .times l a t h hΓ hc

/-! ### Interchange of two sums -/

/-- Interchange of two sums over two index lists. -/
@[blueprint "aux:cert-lists-sum-comm"
  (statement := /-- \textbf{Interchange of two sums.} Let $l_1$, $l_2$ be lists of $m$ and
    $n$ indices and $(a_{ij})_{i\in l_1,j\in l_2}$ expressions of operation depth $\le d$,
    $c\ge d+3$. Let $N$ be the total size of the list of the inner sums
    $\sum(a_{ij})_{j\in l_2}$, $i\in l_1$. Then
    $$\mathsf{Cert}[c,\ 2500((m+1)(n+1))^2(N+n+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \sum\Bigl(\sum(a_{ij})_{j\in l_2}\Bigr)_{i\in l_1}=
      \sum\Bigl(\sum(a_{ij})_{i\in l_1}\Bigr)_{j\in l_2}.$$
    The identity has operation depth $d+2$, the derivation $d+3$. (Paper: the exchanges of
    sums in $\Delta f=(u^TB)(Mv)$ and in the adjacent-level identity of Lemma
    \texttt{lem:lift}.) -/)]
theorem sum_comm {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) {d : ℕ}
    (hd : ∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c)
    (hc : d + 3 ≤ c) :
    Derives H c (2500 * ((l₁.length + 1) * (l₂.length + 1)) ^ 2 *
        (sizeList (l₁.map fun i => sum (l₂.map fun j => a i j)) + l₂.length +
          Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l₁.map fun i => sum (l₂.map fun j => a i j)))
        (sum (l₂.map fun j => sum (l₁.map fun i => a i j)))]) :=
  Lists.big_comm .plus l₁ l₂ a hd hΓ hc

/-- Interchange of two products over two index lists. -/
@[blueprint "aux:cert-lists-prod-comm"
  (statement := /-- \textbf{Interchange of two products.} Under the hypotheses of the rule for
    sums, with $N$ the total size of the list of the inner products,
    $$\mathsf{Cert}[c,\ 2500((m+1)(n+1))^2(N+n+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \prod\Bigl(\prod(a_{ij})_{j\in l_2}\Bigr)_{i\in l_1}=
      \prod\Bigl(\prod(a_{ij})_{i\in l_1}\Bigr)_{j\in l_2}.$$ -/)]
theorem prod_comm {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) {d : ℕ}
    (hd : ∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c)
    (hc : d + 3 ≤ c) :
    Derives H c (2500 * ((l₁.length + 1) * (l₂.length + 1)) ^ 2 *
        (sizeList (l₁.map fun i => prod (l₂.map fun j => a i j)) + l₂.length +
          Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (l₁.map fun i => prod (l₂.map fun j => a i j)))
        (prod (l₂.map fun j => prod (l₁.map fun i => a i j)))]) :=
  Lists.big_comm .times l₁ l₂ a hd hΓ hc

/-! ### Ring consequences under a context -/

/-- `-b + b = 0`. -/
@[blueprint "aux:cert-lists-neg-add-cancel"
  (statement := /-- For $b$ of operation depth $\le c-2$:
    $\mathsf{Cert}[c,\ 100(|b|+|\Gamma|+2)]\vdash\Gamma\Rightarrow(-b)+b=\underline0$. -/)]
theorem neg_add_cancel (b : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : b.opDepth + 2 ≤ c) :
    Derives H c (100 * (b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (add (neg b) b) (const 0)]) := by
  have f1 := ax_ctx (H := H) (c := c) (Γ := Γ) (.addComm (neg b) b) rfl rfl hΓ (by depth_tac)
  have f2 := ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)
  refine (eq_trans f1 f2).mono_cost ?_
  cost_tac

/-- `a = b ⊢ a - b = 0`. -/
@[blueprint "aux:cert-lists-sub-eq-zero"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a=b$, if
    $\max(\mathrm{od}(a)+1,\mathrm{od}(b)+2)\le c$:
    $\mathsf{Cert}[c,\ s+100(|a|+|b|+|\Gamma|+2)]\vdash\Gamma\Rightarrow a+(-b)=\underline0$
    (congruence and $b+(-b)=\underline0$; the lines have the operation depth of the
    conclusion, at most $\mathrm{od}(b)+2$). -/)]
theorem sub_eq_zero_of_eq {s : ℕ} {a b : Expr V} (h : Derives H c s (Γ ⟹ᶜ [.eq a b]))
    (hc : max (a.opDepth + 1) (b.opDepth + 2) ≤ c) :
    Derives H c (s + 100 * (a.size + b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (add a (neg b)) (const 0)]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h
  have e1 := congr_add h (eq_refl (H := H) (neg b) hΓ (by depth_tac)) (by depth_tac)
  have e2 := ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)
  refine (eq_trans e1 e2).mono_cost ?_
  cost_tac

/-- `a - b = 0 ⊢ a = b`. -/
@[blueprint "aux:cert-lists-eq-of-sub-eq-zero"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a+(-b)=\underline0$, if
    $\max(\mathrm{od}(a)+2,\mathrm{od}(b)+3)\le c$:
    $\mathsf{Cert}[c,\ s+700(|a|+|b|+|\Gamma|+2)]\vdash\Gamma\Rightarrow a=b$. Derivation:
    $a=a+\underline0=a+((-b)+b)=(a+(-b))+b=\underline0+b=b$; the lines have operation depth at
    most one more than the premise. -/)]
theorem eq_of_sub_eq_zero {s : ℕ} {a b : Expr V}
    (h : Derives H c s (Γ ⟹ᶜ [.eq (add a (neg b)) (const 0)]))
    (hc : max (a.opDepth + 2) (b.opDepth + 3) ≤ c) :
    Derives H c (s + 700 * (a.size + b.size + Atom.sizeList Γ + 2)) (Γ ⟹ᶜ [.eq a b]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h
  have q1 := eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero a) rfl rfl hΓ
    (by depth_tac))
  have q2 := congr_add (eq_refl (H := H) a hΓ (by depth_tac))
    (eq_symm (neg_add_cancel (H := H) (c := c) (Γ := Γ) b hΓ (by depth_tac))) (by depth_tac)
  have q3 := eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc a (neg b) b) rfl rfl hΓ
    (by depth_tac))
  have q4 := congr_add h (eq_refl (H := H) b hΓ (by depth_tac)) (by depth_tac)
  have q5 := zero_add (H := H) (c := c) (Γ := Γ) b hΓ (by depth_tac)
  refine (eq_trans (eq_trans (eq_trans (eq_trans q1 q2) q3) q4) q5).mono_cost ?_
  cost_tac

/-- Uniqueness of the negative: `a + b = 0 ⊢ b = -a`. -/
@[blueprint "aux:cert-lists-eq-neg-of-add-eq-zero"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a+b=\underline0$, if
    $\max(\mathrm{od}(a)+3,\mathrm{od}(b)+2)\le c$:
    $\mathsf{Cert}[c,\ s+700(|a|+|b|+|\Gamma|+2)]\vdash\Gamma\Rightarrow b=-a$. Derivation:
    $b=b+\underline0=b+(a+(-a))=(b+a)+(-a)=\underline0+(-a)=-a$. -/)]
theorem eq_neg_of_add_eq_zero {s : ℕ} {a b : Expr V}
    (h : Derives H c s (Γ ⟹ᶜ [.eq (add a b) (const 0)]))
    (hc : max (a.opDepth + 3) (b.opDepth + 2) ≤ c) :
    Derives H c (s + 700 * (a.size + b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq b (neg a)]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h
  have q1 := eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero b) rfl rfl hΓ
    (by depth_tac))
  have q2 := congr_add (eq_refl (H := H) b hΓ (by depth_tac))
    (eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg a) rfl rfl hΓ (by depth_tac)))
    (by depth_tac)
  have q3 := eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc b a (neg a)) rfl rfl hΓ
    (by depth_tac))
  have q4 := congr_add
    (eq_trans (ax_ctx (H := H) (c := c) (Γ := Γ) (.addComm b a) rfl rfl hΓ (by depth_tac)) h)
    (eq_refl (H := H) (neg a) hΓ (by depth_tac)) (by depth_tac)
  have q5 := zero_add (H := H) (c := c) (Γ := Γ) (neg a) hΓ (by depth_tac)
  refine (eq_trans (eq_trans (eq_trans (eq_trans q1 q2) q3) q4) q5).mono_cost ?_
  cost_tac

/-- A summand is moved to the other side: `a + b = d ⊢ a = d - b`. -/
@[blueprint "aux:cert-lists-eq-sub-of-add-eq"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a+b=d$, if
    $\max(\mathrm{od}(a)+2,\mathrm{od}(b)+3,\mathrm{od}(d)+1)\le c$:
    $\mathsf{Cert}[c,\ s+700(|a|+|b|+|d|+|\Gamma|+2)]\vdash\Gamma\Rightarrow a=d+(-b)$.
    Derivation: $a=a+\underline0=a+(b+(-b))=(a+b)+(-b)=d+(-b)$. -/)]
theorem eq_sub_of_add_eq {s : ℕ} {a b d : Expr V}
    (h : Derives H c s (Γ ⟹ᶜ [.eq (add a b) d]))
    (hc : max (max (a.opDepth + 2) (b.opDepth + 3)) (d.opDepth + 1) ≤ c) :
    Derives H c (s + 700 * (a.size + b.size + d.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq a (add d (neg b))]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h
  have q1 := eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero a) rfl rfl hΓ
    (by depth_tac))
  have q2 := congr_add (eq_refl (H := H) a hΓ (by depth_tac))
    (eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)))
    (by depth_tac)
  have q3 := eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc a b (neg b)) rfl rfl hΓ
    (by depth_tac))
  have q4 := congr_add h (eq_refl (H := H) (neg b) hΓ (by depth_tac)) (by depth_tac)
  refine (eq_trans (eq_trans (eq_trans q1 q2) q3) q4).mono_cost ?_
  cost_tac

/-- A summand is moved back: `a = d - b ⊢ a + b = d`. -/
@[blueprint "aux:cert-lists-add-eq-of-eq-sub"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a=d+(-b)$, if
    $\max(\mathrm{od}(a)+1,\mathrm{od}(b)+3,\mathrm{od}(d)+2)\le c$:
    $\mathsf{Cert}[c,\ s+700(|a|+|b|+|d|+|\Gamma|+2)]\vdash\Gamma\Rightarrow a+b=d$.
    Derivation: $a+b=(d+(-b))+b=d+((-b)+b)=d+\underline0=d$. -/)]
theorem add_eq_of_eq_sub {s : ℕ} {a b d : Expr V}
    (h : Derives H c s (Γ ⟹ᶜ [.eq a (add d (neg b))]))
    (hc : max (max (a.opDepth + 1) (b.opDepth + 3)) (d.opDepth + 2) ≤ c) :
    Derives H c (s + 700 * (a.size + b.size + d.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (add a b) d]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h
  have q1 := congr_add h (eq_refl (H := H) b hΓ (by depth_tac)) (by depth_tac)
  have q2 := ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc d (neg b) b) rfl rfl hΓ
    (by depth_tac)
  have q3 := congr_add (eq_refl (H := H) d hΓ (by depth_tac))
    (neg_add_cancel (H := H) (c := c) (Γ := Γ) b hΓ (by depth_tac)) (by depth_tac)
  have q4 := ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero d) rfl rfl hΓ (by depth_tac)
  refine (eq_trans (eq_trans (eq_trans q1 q2) q3) q4).mono_cost ?_
  cost_tac

/-- `a * 0 = 0` under a context. -/
@[blueprint "aux:cert-lists-mul-zero"
  (statement := /-- For $a$ of operation depth $\le c-4$:
    $\mathsf{Cert}[c,\ 4010(|a|+|\Gamma|+1)]\vdash\Gamma\Rightarrow a\cdot\underline0=
    \underline0$ (the rule of the examples, weakened). The derivation cancels
    $a\cdot\underline0$ additively, which needs three operations above
    $a\cdot\underline0$. -/)]
theorem mul_zero (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 4 ≤ c) :
    Derives H c (4010 * (a.size + Atom.sizeList Γ + 1))
      (Γ ⟹ᶜ [.eq (mul a (const 0)) (const 0)]) := by
  refine (Lists.weaken (Example.mul_zero (H := H) (c := c) a hc) hΓ).mono_cost ?_
  cost_tac

/-- `0 * a = 0` under a context. -/
@[blueprint "aux:cert-lists-zero-mul"
  (statement := /-- For $a$ of operation depth $\le c-4$:
    $\mathsf{Cert}[c,\ 4200(|a|+|\Gamma|+1)]\vdash\Gamma\Rightarrow\underline0\cdot a=
    \underline0$. -/)]
theorem zero_mul (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 4 ≤ c) :
    Derives H c (4200 * (a.size + Atom.sizeList Γ + 1))
      (Γ ⟹ᶜ [.eq (mul (const 0) a) (const 0)]) := by
  have ha := a.size_pos
  have z1 := ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm (const 0) a) rfl rfl hΓ
    (by depth_tac)
  have z2 := mul_zero (H := H) (c := c) (Γ := Γ) a hΓ hc
  refine (eq_trans z1 z2).mono_cost ?_
  cost_tac

/-- `a * (-b) = -(a * b)`. -/
@[blueprint "aux:cert-lists-mul-neg"
  (statement := /-- For $a$, $b$ of operation depth $\le c-4$:
    $\mathsf{Cert}[c,\ 6000(|a|+|b|+|\Gamma|+2)]\vdash\Gamma\Rightarrow
    a\cdot(-b)=-(a\cdot b)$. Derivation: $a\cdot b+a\cdot(-b)=a\cdot(b+(-b))=
    a\cdot\underline0=\underline0$, and the uniqueness of the negative. The identity has
    operation depth $\max(\mathrm{od}(a),\mathrm{od}(b))+2$, the derivation two more. -/)]
theorem mul_neg (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 4 ≤ c) :
    Derives H c (6000 * (a.size + b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (mul a (neg b)) (neg (mul a b))]) := by
  have m1 := eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAdd a b (neg b)) rfl rfl hΓ
    (by depth_tac))
  have m2 := congr_mul (eq_refl (H := H) a hΓ (by depth_tac))
    (ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)) (by depth_tac)
  have m3 := mul_zero (H := H) (c := c) (Γ := Γ) a hΓ (by depth_tac)
  have m4 := eq_neg_of_add_eq_zero (eq_trans (eq_trans m1 m2) m3) (by depth_tac)
  refine m4.mono_cost ?_
  cost_tac

/-- `(-a) * b = -(a * b)`. -/
@[blueprint "aux:cert-lists-neg-mul"
  (statement := /-- For $a$, $b$ of operation depth $\le c-4$:
    $\mathsf{Cert}[c,\ 6300(|a|+|b|+|\Gamma|+2)]\vdash\Gamma\Rightarrow
    (-a)\cdot b=-(a\cdot b)$ (commutativity twice and the rule for $b\cdot(-a)$). -/)]
theorem neg_mul (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 4 ≤ c) :
    Derives H c (6300 * (a.size + b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (mul (neg a) b) (neg (mul a b))]) := by
  have n1 := ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm (neg a) b) rfl rfl hΓ (by depth_tac)
  have n2 := mul_neg (H := H) (c := c) (Γ := Γ) b a hΓ (by depth_tac)
  have n3 := congr_neg
    (ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm b a) rfl rfl hΓ (by depth_tac)) (by depth_tac)
  refine (eq_trans (eq_trans n1 n2) n3).mono_cost ?_
  cost_tac

/-! ### Cancellation of a nonzero constant -/

/-- Cancellation of a nonzero constant factor: `k * a = k * b ⊢ a = b` for `k ≠ 0`. -/
@[blueprint "aux:cert-lists-cancel-const"
  (statement := /-- \textbf{Cancellation of a nonzero constant in an equality.} For an integer
    $k\ne0$ and expressions $a$, $b$ of operation depth $\le d$, $c\ge d+3$: from
    $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow\underline k\cdot a=\underline k\cdot b$,
    $$\mathsf{Cert}[c,\ s+2000(|a|+|b|+|\underline k|+|\Gamma|+2)]\vdash
      \Gamma\Rightarrow a=b.$$
    Derivation: $\underline k\cdot(a+(-b))=\underline k\cdot a+\underline k\cdot(-b)=
    \underline k\cdot b+\underline k\cdot(-b)=\underline k\cdot(b+(-b))=
    \underline k\cdot\underline0=\underline0$ (the last step is a closed evaluation), hence
    $a+(-b)=\underline0$ by the cancellation of a nonzero constant in a product equal to
    zero, and $a=b$. The premise has operation depth $d+1$, the derivation $d+3$. (Paper:
    ``cancel the nonzero $\Delta_L$'', Theorems \texttt{thm:common} and \texttt{thm:two}.) -/)]
theorem eq_of_const_mul_eq {s : ℕ} {k : ℤ} (hk : k ≠ 0) {a b : Expr V}
    (h : Derives H c s (Γ ⟹ᶜ [.eq (mul (const k) a) (mul (const k) b)]))
    (hc : max a.opDepth b.opDepth + 3 ≤ c) :
    Derives H c (s + 2000 * (a.size + b.size + (const k : Expr V).size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq a b]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h
  have z1 := ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAdd (const k) a (neg b)) rfl rfl hΓ
    (by depth_tac)
  have z2 := congr_add h (eq_refl (H := H) (mul (const k) (neg b)) hΓ (by depth_tac))
    (by depth_tac)
  have z3 := eq_symm (ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAdd (const k) b (neg b)) rfl rfl
    hΓ (by depth_tac))
  have z4 := congr_mul (eq_refl (H := H) (const k) hΓ (by depth_tac))
    (ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)) (by depth_tac)
  have z5 := closed_eq (H := H) (c := c) (Γ := Γ) (mul (const k) (const 0)) (const 0)
    (by simp [vars]) rfl (fun σ => by simp [eval]) hΓ (by depth_tac)
  have z6 := eq_trans (eq_trans (eq_trans (eq_trans z1 z2) z3) z4) z5
  have z7 := eq_zero_of_const_mul hk z6
  have z8 := eq_of_sub_eq_zero z7 (by depth_tac)
  refine z8.mono_cost ?_
  cost_tac

/-! ### Distributivity over sums, negatives of sums -/

/-- Left distributivity over a sum, under a context. -/
@[blueprint "aux:cert-lists-mul-sum"
  (statement := /-- \emph{Scalar distributivity under a context.} Let $a$ and
    $b_1,\dots,b_n$ be expressions of operation depth $\le d$, $c\ge d+4$. Then
    $$\mathsf{Cert}[c,\ 5002(n+1)(\textstyle\sum_j|b_j|+n(|a|+1)+|a|+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow a\cdot\sum(b_1,\dots,b_n)=\sum(a\cdot b_1,\dots,a\cdot b_n)$$
    (the rule of the examples, weakened). The identity has operation depth $d+2$; the
    derivation has depth $d+3$ in its steps and $\mathrm{od}(a)+4$ in its base case
    $a\cdot\underline0=\underline0$. -/)]
theorem mul_sum (a : Expr V) (bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth (opDepthList bs) + 4 ≤ c) :
    Derives H c (5002 * (bs.length + 1) *
        (sizeList bs + bs.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))]) := by
  obtain ⟨W, hW⟩ : ∃ W, W = sizeList bs + bs.length * (a.size + 1) + a.size +
      Atom.sizeList Γ + 4 := ⟨_, rfl⟩
  rw [← hW]
  have h := Example.mul_sum (H := H) (c := c) a bs (W := W) (by omega) hc
  refine (Lists.weaken h hΓ).mono_cost ?_
  have h1 := Example.sizeList_map_mul_left a bs
  have h2 : 5002 * (bs.length + 1) * W =
      5000 * (bs.length + 1) * W + 2 * ((bs.length + 1) * W) := by ring
  have h3 : W ≤ (bs.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  rw [h2]
  cost_tac

/-- Right distributivity over a sum, under a context. -/
@[blueprint "aux:cert-lists-sum-mul"
  (statement := /-- Let $a_1,\dots,a_m$ and $b$ be expressions of operation depth $\le d$,
    $c\ge d+4$. Then
    $$\mathsf{Cert}[c,\ 6002(m+1)(\textstyle\sum_i|a_i|+m(|b|+1)+|b|+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum(a_1,\dots,a_m)\cdot b=\sum(a_1\cdot b,\dots,a_m\cdot b)$$
    (the rule of the examples, weakened). -/)]
theorem sum_mul (as : List (Expr V)) (b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max b.opDepth (opDepthList as) + 4 ≤ c) :
    Derives H c (6002 * (as.length + 1) *
        (sizeList as + as.length * (b.size + 1) + b.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))]) := by
  obtain ⟨W, hW⟩ : ∃ W, W = sizeList as + as.length * (b.size + 1) + b.size +
      Atom.sizeList Γ + 4 := ⟨_, rfl⟩
  rw [← hW]
  have h := Example.sum_mul (H := H) (c := c) as b (W := W) (by omega) hc
  refine (Lists.weaken h hΓ).mono_cost ?_
  have h1 := Example.sizeList_map_mul_right b as
  have h2 : 6002 * (as.length + 1) * W =
      6000 * (as.length + 1) * W + 2 * ((as.length + 1) * W) := by ring
  have h3 : W ≤ (as.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  rw [h2]
  cost_tac

/-- A common left factor is taken out of a sum over an index list. -/
@[blueprint "aux:cert-lists-sum-const-mul"
  (statement := /-- \emph{A common left factor of a sum.} Let $l$ be a list of $n$ indices,
    $a$ and $(b_i)_{i\in l}$ expressions of operation depth $\le d$, $c\ge d+4$. Then
    $$\mathsf{Cert}[c,\ 5100(n+1)(\textstyle\sum_i|b_i|+n(|a|+1)+|a|+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum(a\cdot b_i)_{i\in l}=a\cdot\sum(b_i)_{i\in l}.$$ -/)]
theorem sum_const_mul {ι : Type*} (l : List ι) (a : Expr V) (b : ι → Expr V)
    (hΓ : Atom.depthList Γ ≤ c) (hc : max a.opDepth (opDepthList (l.map b)) + 4 ≤ c) :
    Derives H c (5100 * (l.length + 1) *
        (sizeList (l.map b) + l.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => mul a (b i))) (mul a (sum (l.map b)))]) := by
  have e : (l.map b).map (mul a) = l.map fun i => mul a (b i) := by
    rw [List.map_map]
    rfl
  have h := eq_symm (mul_sum (H := H) (c := c) (Γ := Γ) a (l.map b) hΓ hc)
  have h1 := Example.sizeList_map_mul_left a (l.map b)
  rw [List.length_map] at h h1
  rw [← e]
  refine h.mono_cost ?_
  obtain ⟨W, hW⟩ : ∃ W, W = sizeList (l.map b) + l.length * (a.size + 1) + a.size +
      Atom.sizeList Γ + 4 := ⟨_, rfl⟩
  rw [← hW]
  have h2 : 5100 * (l.length + 1) * W =
      5002 * (l.length + 1) * W + 98 * ((l.length + 1) * W) := by ring
  have h3 : W ≤ (l.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  rw [h2]
  clear e
  cost_tac

/-- A common right factor is taken out of a sum over an index list. -/
@[blueprint "aux:cert-lists-sum-mul-const"
  (statement := /-- \emph{A common right factor of a sum.} Let $l$ be a list of $n$ indices,
    $a$ and $(b_i)_{i\in l}$ expressions of operation depth $\le d$, $c\ge d+4$. Then
    $$\mathsf{Cert}[c,\ 6100(n+1)(\textstyle\sum_i|b_i|+n(|a|+1)+|a|+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum(b_i\cdot a)_{i\in l}=\Bigl(\sum(b_i)_{i\in l}\Bigr)\cdot a.$$ -/)]
theorem sum_mul_const {ι : Type*} (l : List ι) (b : ι → Expr V) (a : Expr V)
    (hΓ : Atom.depthList Γ ≤ c) (hc : max a.opDepth (opDepthList (l.map b)) + 4 ≤ c) :
    Derives H c (6100 * (l.length + 1) *
        (sizeList (l.map b) + l.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => mul (b i) a)) (mul (sum (l.map b)) a)]) := by
  have e : ((l.map b).map fun x => mul x a) = l.map fun i => mul (b i) a := by
    rw [List.map_map]
    rfl
  have h := eq_symm (sum_mul (H := H) (c := c) (Γ := Γ) (l.map b) a hΓ hc)
  have h1 := Example.sizeList_map_mul_right a (l.map b)
  rw [List.length_map] at h h1
  rw [← e]
  refine h.mono_cost ?_
  obtain ⟨W, hW⟩ : ∃ W, W = sizeList (l.map b) + l.length * (a.size + 1) + a.size +
      Atom.sizeList Γ + 4 := ⟨_, rfl⟩
  rw [← hW]
  have h2 : 6100 * (l.length + 1) * W =
      6002 * (l.length + 1) * W + 98 * ((l.length + 1) * W) := by ring
  have h3 : W ≤ (l.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  rw [h2]
  clear e
  cost_tac

/-- The sum of the negatives is the negative of the sum. -/
@[blueprint "aux:cert-lists-sum-neg"
  (statement := /-- \textbf{Sum of negatives.} Let $l$ be a list of $n$ indices and
    $(a_i)_{i\in l}$ expressions of operation depth $\le d$, $c\ge d+4$, $A=\sum_i|a_i|$.
    Then
    $$\mathsf{Cert}[c,\ 10000(n+1)^2(3A+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      \sum(-a_i)_{i\in l}=-\sum(a_i)_{i\in l}.$$
    Derivation: $\sum(a_i)+\sum(-a_i)=\sum(a_i+(-a_i))=\underline0$ by the rule for termwise
    sums and the rule for a sum of zeros, then the uniqueness of the negative. The identity
    has operation depth $d+2$, the derivation $d+4$. -/)]
theorem sum_neg {ι : Type*} (l : List ι) (a : ι → Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList (l.map a) + 4 ≤ c) :
    Derives H c (10000 * (l.length + 1) ^ 2 * (3 * sizeList (l.map a) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => neg (a i))) (neg (sum (l.map a)))]) := by
  have hs1 := Lists.sizeList_map_neg l a
  have hd1 := Lists.opDepthList_map_neg_le l a
  have hs2 := Lists.sizeList_map_add_neg l a
  have hd2 := Lists.opDepthList_map_add_neg_le l a
  have hla := length_le_sizeList (l.map a)
  rw [List.length_map] at hla
  obtain ⟨W, hW⟩ : ∃ W, W = 3 * sizeList (l.map a) + Atom.sizeList Γ + 4 := ⟨_, rfl⟩
  rw [← hW]
  -- `∑ (aᵢ + (-aᵢ)) = ∑ aᵢ + ∑ (-aᵢ)`
  have n1 := Lists.big_op (H := H) (c := c) (Γ := Γ) .plus l a (fun i => neg (a i)) (W := W)
    (by omega) hΓ (by omega)
  -- `∑ (aᵢ + (-aᵢ)) = 0`
  have n2 := sum_zero (H := H) (c := c) (Γ := Γ) l (fun i => add (a i) (neg (a i)))
    (fun _ => 4 * W)
    (fun i hi => by
      have h1 := Lists.opDepth_le_opDepthList (List.mem_map_of_mem (f := a) hi)
      have h3 := size_le_sizeList (List.mem_map_of_mem (f := a) hi)
      refine (ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg (a i)) rfl rfl hΓ
        (by depth_tac)).mono_cost ?_
      cost_tac)
    hΓ (by omega)
  have n3 := eq_trans (eq_symm n1) n2
  have n4 := eq_neg_of_add_eq_zero n3 (by depth_tac)
  refine n4.mono_cost ?_
  obtain ⟨n, hn⟩ : ∃ n, n = l.length := ⟨_, rfl⟩
  have e1 : (l.map fun _ => 4 * W).sum = 4 * (n * W) := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, hn]
    ring
  have e2 : 80 * (l.length + 1) * (sizeList (l.map fun i => add (a i) (neg (a i))) +
      Atom.sizeList Γ + 4) ≤ 160 * ((n + 1) * W) := by
    have : 160 * ((n + 1) * W) = 80 * (l.length + 1) * (2 * W) := by rw [hn]; ring
    rw [this]
    exact Nat.mul_le_mul_left _ (by omega)
  have e3 : 9000 * (l.length + 1) ^ 2 * W = 9000 * ((n + 1) ^ 2 * W) := by rw [hn]; ring
  have e4 : 10000 * (l.length + 1) ^ 2 * W = 10000 * ((n + 1) ^ 2 * W) := by rw [hn]; ring
  have hX1 : W ≤ (n + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hX2 : (n + 1) * W ≤ (n + 1) ^ 2 * W := by
    rw [pow_two, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hX3 : n * W ≤ (n + 1) * W := Nat.mul_le_mul_right _ (by omega)
  rw [e1, e4]
  simp only [Lists.Kind.op, Lists.Kind.big] at *
  rw [e3]
  cost_tac

end Derives

end Cert

end TC0SubExp
