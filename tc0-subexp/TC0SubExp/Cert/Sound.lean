import TC0SubExp.Cert.Defs

/-!
# The certified arithmetic calculus: basic facts and soundness

Theorem module for `TC0SubExp.Cert.Defs`.

* `Expr.induction`: structural induction on expressions (the type is nested through `List`).
* Unfolding facts: `Expr.evalList_eq_map`, `Expr.restrictList_eq_map`, `Expr.sizeList_eq_sum`,
  `Expr.sizeList_append`, `Expr.opDepthList_le_iff`, `Expr.opDepthList_append`,
  `Atom.sizeList_cons`, `Atom.sizeList_append`, `Atom.depthList_le_iff`,
  `Judgement.depth_le_iff`, `Judgement.weight_mk`.
* **Widths bound the values**: `Expr.natAbs_eval_lt : |e.eval σ| < 2 ^ e.width` for every
  assignment (the "exact bounded integer interface": no expression can overflow its width), and
  `Expr.one_le_width`.
* **Length budget**: `Expr.width_le_size_pow : e.width ≤ e.size ^ (e.opDepth + 1)` (label
  `lem:cert-lengthbudget`, the calculus form of the paper's `lem:lengthbudget`): for bounded
  operation depth the widths are polynomial in the sizes, so the cost of a derivation need not
  charge bit lengths separately.
* `Expr.eval_restrict`: the value of a restriction is the value under the overridden
  assignment.
* **Soundness**: every axiom is valid (`Axiom.valid`), and a judgement derived from hypotheses
  that hold under `σ` holds under `σ` (`Derives.sound`, label `thm:cert-sound`); in particular
  a judgement derived without hypotheses is valid (`Derives.valid`).
-/

namespace TC0SubExp

namespace Cert

universe u

namespace Expr

variable {V : Type u}

/-! ### Induction -/

mutual
/-- Structural induction on expressions. -/
@[elab_as_elim, induction_eliminator, blueprint "aux:cert-expr-induction"
  (statement := /-- \emph{Induction on expressions.} A property holds for all integer
    expressions as soon as it holds for constants and table terms, is preserved by $-$, $+$,
    $\cdot$, and holds for $\sum(\mathbf e)$ and $\prod(\mathbf e)$ whenever it holds for all
    entries of the list $\mathbf e$. -/)]
theorem induction {motive : Expr V → Prop} (const : ∀ c, motive (const c))
    (tab : ∀ xs f, motive (tab xs f)) (neg : ∀ a, motive a → motive (neg a))
    (add : ∀ a b, motive a → motive b → motive (add a b))
    (mul : ∀ a b, motive a → motive b → motive (mul a b))
    (sum : ∀ es, (∀ e ∈ es, motive e) → motive (sum es))
    (prod : ∀ es, (∀ e ∈ es, motive e) → motive (prod es)) : ∀ e, motive e
  | .const c => const c
  | .tab xs f => tab xs f
  | .neg a => neg a (induction const tab neg add mul sum prod a)
  | .add a b => add a b (induction const tab neg add mul sum prod a)
      (induction const tab neg add mul sum prod b)
  | .mul a b => mul a b (induction const tab neg add mul sum prod a)
      (induction const tab neg add mul sum prod b)
  | .sum es => sum es (induction_list const tab neg add mul sum prod es)
  | .prod es => prod es (induction_list const tab neg add mul sum prod es)
/-- Companion of `Expr.induction` for lists of expressions. -/
@[blueprint "aux:cert-expr-induction-list"
  (statement := /-- Companion of the induction principle: under the same hypotheses the
    property holds for every entry of every list of expressions. -/)]
theorem induction_list {motive : Expr V → Prop} (const : ∀ c, motive (const c))
    (tab : ∀ xs f, motive (tab xs f)) (neg : ∀ a, motive a → motive (neg a))
    (add : ∀ a b, motive a → motive b → motive (add a b))
    (mul : ∀ a b, motive a → motive b → motive (mul a b))
    (sum : ∀ es, (∀ e ∈ es, motive e) → motive (sum es))
    (prod : ∀ es, (∀ e ∈ es, motive e) → motive (prod es)) :
    ∀ es : List (Expr V), ∀ e ∈ es, motive e
  | [] => fun _ h => absurd h List.not_mem_nil
  | e' :: es => fun e h =>
    (List.mem_cons.1 h).elim
      (fun he => he ▸ induction const tab neg add mul sum prod e')
      (induction_list const tab neg add mul sum prod es e)
end

/-! ### Unfolding facts -/

@[simp, blueprint "aux:cert-evallist-map"
  (statement := /-- The list of the values of a list of expressions is the list of the values
    of its entries. -/)]
theorem evalList_eq_map (σ : V → Bool) (es : List (Expr V)) :
    evalList σ es = es.map (eval σ) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [evalList, ih]

@[simp, blueprint "aux:cert-restrictlist-map"
  (statement := /-- The restriction of a list of expressions is the list of the restrictions
    of its entries. -/)]
theorem restrictList_eq_map (ρ : V → Option Bool) (es : List (Expr V)) :
    restrictList ρ es = es.map (restrict ρ) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [restrictList, ih]

@[blueprint "aux:cert-sizelist-sum"
  (statement := /-- The total size of a list of expressions is the sum of the sizes of its
    entries. -/)]
theorem sizeList_eq_sum (es : List (Expr V)) : sizeList es = (es.map size).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [sizeList, ih]

@[simp, blueprint "aux:cert-sizelist-append"
  (statement := /-- The total size of a concatenation of two lists of expressions is the sum
    of their total sizes. -/)]
theorem sizeList_append (es es' : List (Expr V)) :
    sizeList (es ++ es') = sizeList es + sizeList es' := by
  simp [sizeList_eq_sum]

@[blueprint "aux:cert-size-le-sizelist"
  (statement := /-- An entry of a list of expressions is at most as large as the list. -/)]
theorem size_le_sizeList {e : Expr V} {es : List (Expr V)} (h : e ∈ es) :
    e.size ≤ sizeList es := by
  rw [sizeList_eq_sum]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)

@[blueprint "aux:cert-size-pos"
  (statement := /-- Every expression has size at least $1$. -/)]
theorem size_pos (e : Expr V) : 0 < e.size := by
  cases e <;> simp [size]

@[blueprint "aux:cert-opdepthlist-le"
  (statement := /-- The largest operation depth of a list is at most $c$ iff every entry has
    operation depth at most $c$. -/)]
theorem opDepthList_le_iff {es : List (Expr V)} {c : ℕ} :
    opDepthList es ≤ c ↔ ∀ e ∈ es, e.opDepth ≤ c := by
  induction es with
  | nil => simp [opDepthList]
  | cons e es ih => simp [opDepthList, ih]

@[simp, blueprint "aux:cert-opdepthlist-append"
  (statement := /-- The largest operation depth of a concatenation is the maximum of the two
    largest operation depths. -/)]
theorem opDepthList_append (es es' : List (Expr V)) :
    opDepthList (es ++ es') = max (opDepthList es) (opDepthList es') := by
  induction es with
  | nil => simp [opDepthList]
  | cons e es ih => simp [opDepthList, ih, max_assoc]

/-! ### Widths bound the values -/

@[blueprint "aux:cert-one-le-widthlist"
  (statement := /-- The common width of a list of expressions is at least $1$ and at least the
    width of every entry. -/)]
theorem widthList_bounds (es : List (Expr V)) :
    1 ≤ widthList es ∧ ∀ e ∈ es, e.width ≤ widthList es := by
  induction es with
  | nil => simp [widthList]
  | cons e es ih =>
    refine ⟨le_trans ih.1 (by simp [widthList]), ?_⟩
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | h
    · simp [widthList]
    · exact le_trans (ih.2 e' h) (by simp [widthList])

@[blueprint "aux:cert-one-le-width"
  (statement := /-- Every expression has width at least $1$. -/)]
theorem one_le_width (e : Expr V) : 1 ≤ e.width := by
  cases e with
  | const c => simp [width]
  | tab xs f => simp [width]
  | neg a => simpa [width] using one_le_width a
  | add a b => simp [width]
  | mul a b =>
    have := one_le_width a
    simp only [width]
    have h : a.width ≤ max a.width b.width := le_max_left _ _
    omega
  | sum es => simp only [width]; have := (widthList_bounds es).1; omega
  | prod es => simp [width]

@[blueprint "aux:cert-natabs-tab"
  (statement := /-- Every entry of a truth table on $q$ variables is smaller in absolute value
    than $2^{w(f)}$: $|f(\sigma x_1,\dots,\sigma x_q)|<2^{w(f)}$. -/)]
theorem natAbs_tab_lt (xs : List V) (f : List Bool → ℤ) (σ : V → Bool) :
    (f (xs.map σ)).natAbs < 2 ^ tabWidth xs.length f := by
  have h : xs.map σ = List.ofFn (fun i : Fin xs.length => σ (xs.get i)) := by
    apply List.ext_getElem <;> simp
  rw [h]
  have hle := Finset.le_sup
    (f := fun a : Fin xs.length → Bool => (f (List.ofFn a)).natAbs.size)
    (Finset.mem_univ (fun i : Fin xs.length => σ (xs.get i)))
  exact Nat.size_le.1 hle

@[blueprint "aux:cert-natabs-list-sum"
  (statement := /-- If $|x_i|<2^B$ for the $m$ entries of a list of integers, then
    $|\sum_ix_i|<2^{B+\lceil\log_2(m+1)\rceil}$. -/)]
theorem natAbs_list_sum_lt (l : List ℤ) (B : ℕ) (h : ∀ x ∈ l, x.natAbs < 2 ^ B) :
    l.sum.natAbs < 2 ^ (B + Nat.clog 2 (l.length + 1)) := by
  have key : ∀ l : List ℤ, (∀ x ∈ l, x.natAbs < 2 ^ B) →
      l.sum.natAbs + l.length ≤ l.length * 2 ^ B := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hs := ih (fun y hy => hl y (by simp [hy]))
      have hadd := Int.natAbs_add_le x l.sum
      simp only [List.sum_cons, List.length_cons]
      have : (l.length + 1) * 2 ^ B = l.length * 2 ^ B + 2 ^ B := by ring
      omega
  have h1 := key l h
  have h2 : l.length + 1 ≤ 2 ^ Nat.clog 2 (l.length + 1) := Nat.le_pow_clog (by norm_num) _
  have h3 : 0 < 2 ^ B := by positivity
  calc l.sum.natAbs < (l.length + 1) * 2 ^ B := by nlinarith
    _ ≤ 2 ^ Nat.clog 2 (l.length + 1) * 2 ^ B := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (B + Nat.clog 2 (l.length + 1)) := by rw [pow_add, mul_comm]

@[blueprint "aux:cert-natabs-list-prod"
  (statement := /-- If $|x_i|<2^B$ for the $m$ entries of a list of integers, then
    $|\prod_ix_i|<2^{mB+1}$. -/)]
theorem natAbs_list_prod_lt (l : List ℤ) (B : ℕ) (h : ∀ x ∈ l, x.natAbs < 2 ^ B) :
    l.prod.natAbs < 2 ^ (l.length * B + 1) := by
  have key : ∀ l : List ℤ, (∀ x ∈ l, x.natAbs < 2 ^ B) →
      l.prod.natAbs ≤ 2 ^ (l.length * B) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hs := ih (fun y hy => hl y (by simp [hy]))
      simp only [List.prod_cons, List.length_cons, Int.natAbs_mul]
      calc x.natAbs * l.prod.natAbs ≤ 2 ^ B * 2 ^ (l.length * B) :=
            Nat.mul_le_mul hx.le hs
        _ = 2 ^ ((l.length + 1) * B) := by rw [← pow_add]; congr 1; ring
  exact lt_of_le_of_lt (key l h) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

/-- **Widths bound the values**: under every assignment the absolute value of an expression is
smaller than `2 ^ width`. -/
@[blueprint "thm:cert-width"
  (statement := /-- \textbf{Widths bound the values.} For every integer expression $e$ and
    every assignment $\sigma$: $|\mathrm{eval}_\sigma(e)|<2^{w(e)}$. Hence a sign bit and
    $w(e)$ magnitude bits represent the value of $e$ exactly, for all inputs: no expression of
    the calculus overflows, and no side condition on the values is ever needed. (Paper: Lemma
    \texttt{lem:lengthbudget} and the ``sufficient padded lengths for arbitrary values at the
    abstract interface''.) -/)]
theorem natAbs_eval_lt (σ : V → Bool) (e : Expr V) : (e.eval σ).natAbs < 2 ^ e.width := by
  induction e with
  | const c =>
    simp only [eval, width]
    exact lt_of_lt_of_le (Nat.lt_size_self _)
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  | tab xs f =>
    simp only [eval, width]
    exact lt_of_lt_of_le (natAbs_tab_lt xs f σ)
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  | neg a ih => simpa [eval, width] using ih
  | add a b iha ihb =>
    simp only [eval, width]
    have ha : (a.eval σ).natAbs < 2 ^ max a.width b.width :=
      lt_of_lt_of_le iha (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have hb : (b.eval σ).natAbs < 2 ^ max a.width b.width :=
      lt_of_lt_of_le ihb (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    have hadd := Int.natAbs_add_le (a.eval σ) (b.eval σ)
    rw [pow_succ]
    omega
  | mul a b iha ihb =>
    simp only [eval, width]
    have ha : (a.eval σ).natAbs < 2 ^ max a.width b.width :=
      lt_of_lt_of_le iha (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have hb : (b.eval σ).natAbs < 2 ^ max a.width b.width :=
      lt_of_lt_of_le ihb (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    rw [Int.natAbs_mul, two_mul, pow_add]
    exact Nat.mul_lt_mul'' ha hb
  | sum es ih =>
    simp only [eval, width, evalList_eq_map]
    have h := natAbs_list_sum_lt (es.map (eval σ)) (widthList es) (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact lt_of_lt_of_le (ih e he)
        (Nat.pow_le_pow_right (by norm_num) ((widthList_bounds es).2 e he)))
    simpa using h
  | prod es ih =>
    simp only [eval, width, evalList_eq_map]
    have h := natAbs_list_prod_lt (es.map (eval σ)) (widthList es) (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact lt_of_lt_of_le (ih e he)
        (Nat.pow_le_pow_right (by norm_num) ((widthList_bounds es).2 e he)))
    simpa using h

/-! ### Length budget: widths are polynomial in the size -/

@[blueprint "aux:cert-length-le-sizelist"
  (statement := /-- A list of $m$ expressions has total size at least $m$. -/)]
theorem length_le_sizeList (es : List (Expr V)) : es.length ≤ sizeList es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := size_pos e
    simp only [List.length_cons, sizeList]
    omega

@[blueprint "aux:cert-pow-succ"
  (statement := /-- For natural numbers and $n\ge1$: $x^n+1\le(x+1)^n$. -/)]
theorem pow_succ_le_succ_pow (x : ℕ) {n : ℕ} (hn : 1 ≤ n) : x ^ n + 1 ≤ (x + 1) ^ n :=
  Nat.pow_lt_pow_left (Nat.lt_succ_self x) (by omega)

@[blueprint "aux:cert-width-le-of-mem"
  (statement := /-- If every entry $e$ of a list $\mathbf e$ satisfies
    $w(e)\le|e|^{\mathrm{od}(e)+1}$, then every entry satisfies
    $w(e)\le|\mathbf e|^{d+1}$, where $|\mathbf e|$ is the total size and $d$ the largest
    operation depth of the list. -/)]
theorem width_le_of_mem {es : List (Expr V)}
    (ih : ∀ e ∈ es, e.width ≤ e.size ^ (e.opDepth + 1)) :
    ∀ e ∈ es, e.width ≤ sizeList es ^ (opDepthList es + 1) := fun e he =>
  le_trans (ih e he) (le_trans (Nat.pow_le_pow_left (size_le_sizeList he) _)
    (Nat.pow_le_pow_right (lt_of_lt_of_le (size_pos e) (size_le_sizeList he))
      (Nat.succ_le_succ (opDepthList_le_iff.1 le_rfl e he))))

@[blueprint "aux:cert-widthlist-le"
  (statement := /-- Under the same hypothesis, the common width of a nonempty list is at most
    $|\mathbf e|^{d+1}$. -/)]
theorem widthList_le {es : List (Expr V)} (hne : es ≠ [])
    (ih : ∀ e ∈ es, e.width ≤ e.size ^ (e.opDepth + 1)) :
    widthList es ≤ sizeList es ^ (opDepthList es + 1) := by
  have key : ∀ (es' : List (Expr V)) (P : ℕ), 1 ≤ P → (∀ e ∈ es', e.width ≤ P) →
      widthList es' ≤ P := by
    intro es' P hP h
    induction es' with
    | nil => simpa [widthList] using hP
    | cons e es' ih' =>
      simp only [widthList]
      exact max_le (h e (by simp)) (ih' fun e' he' => h e' (by simp [he']))
  refine key es _ ?_ (width_le_of_mem ih)
  have : 0 < sizeList es := by
    cases es with
    | nil => exact absurd rfl hne
    | cons e es => have := size_pos e; simp only [sizeList]; omega
  exact Nat.one_le_pow _ _ this

/-- **Length budget**: the width of an expression is polynomial in its size, with degree
the operation depth plus one. So the bit lengths of all intermediate values are polynomial in
the description size as soon as the operation depth is bounded. -/
@[blueprint "lem:cert-lengthbudget"
  (statement := /-- \textbf{Length budget.} For every integer expression $e$:
    $w(e)\le|e|^{\mathrm{od}(e)+1}$. Hence in a derivation of operation depth $c$ and cost $s$
    every expression has at most $s^{c+1}$ magnitude bits: the hypothesis ``all intermediate
    magnitudes have at most $s$ bits'' of Lemma \texttt{lem:arith} is automatic for bounded
    operation depth, and need not be charged separately. (The paper's Lemma
    \texttt{lem:lengthbudget} gives a bound linear in the charged leaf lengths for the exact
    values; the widths used here are those of the templates on arbitrary inputs, which are
    larger but still polynomial.) -/)]
theorem width_le_size_pow (e : Expr V) : e.width ≤ e.size ^ (e.opDepth + 1) := by
  induction e with
  | const c => simp only [width, size, opDepth, zero_add, pow_one]; omega
  | tab xs f =>
    simp only [width, size, opDepth, zero_add, pow_one]
    have h : tabWidth xs.length f + 2 ≤ 2 ^ xs.length * (tabWidth xs.length f + 2) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  | neg a ih =>
    simp only [width, size, opDepth]
    exact le_trans ih (le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  | add a b iha ihb =>
    simp only [width, size, opDepth]
    have ha := size_pos a
    have hb := size_pos b
    have h1 : a.width ≤ (a.size + b.size) ^ (max a.opDepth b.opDepth + 1) :=
      le_trans iha (le_trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : b.width ≤ (a.size + b.size) ^ (max a.opDepth b.opDepth + 1) :=
      le_trans ihb (le_trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have h3 := pow_succ_le_succ_pow (a.size + b.size)
      (n := max a.opDepth b.opDepth + 1) (by omega)
    have h4 : (a.size + b.size + 1) ^ (max a.opDepth b.opDepth + 1) ≤
        (a.size + b.size + 1) ^ (max a.opDepth b.opDepth + 1 + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  | mul a b iha ihb =>
    simp only [width, size, opDepth]
    have ha := size_pos a
    have hb := size_pos b
    have h1 : a.width ≤ (a.size + b.size + 1) ^ (max a.opDepth b.opDepth + 1) :=
      le_trans iha (le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : b.width ≤ (a.size + b.size + 1) ^ (max a.opDepth b.opDepth + 1) :=
      le_trans ihb (le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have h4 : 2 * (a.size + b.size + 1) ^ (max a.opDepth b.opDepth + 1) ≤
        (a.size + b.size + 1) ^ (max a.opDepth b.opDepth + 1 + 1) := by
      rw [pow_succ _ (max a.opDepth b.opDepth + 1), mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  | sum es ih =>
    simp only [width, size, opDepth]
    rcases eq_or_ne es [] with rfl | hne
    · simp [widthList, sizeList]
    · have hW := widthList_le hne ih
      have hm := length_le_sizeList es
      have hpos : 0 < sizeList es := by
        cases es with
        | nil => exact absurd rfl hne
        | cons e es => have := size_pos e; simp only [sizeList]; omega
      have hclog : Nat.clog 2 (es.length + 1) ≤ es.length :=
        Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)
      have hL : sizeList es ≤ sizeList es ^ (opDepthList es + 1) :=
        Nat.le_self_pow (by omega) _
      have h3 : sizeList es ^ (opDepthList es + 1) ≤ (sizeList es + 1) ^ (opDepthList es + 1) :=
        Nat.pow_le_pow_left (Nat.le_succ _) _
      have h4 : 2 * (sizeList es + 1) ^ (opDepthList es + 1) ≤
          (sizeList es + 1) ^ (opDepthList es + 1 + 1) := by
        rw [pow_succ _ (opDepthList es + 1), mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
  | prod es ih =>
    simp only [width, size, opDepth]
    rcases eq_or_ne es [] with rfl | hne
    · simp [widthList, sizeList]
    · have hW := widthList_le hne ih
      have hm := length_le_sizeList es
      have h1 : es.length * widthList es ≤ sizeList es * sizeList es ^ (opDepthList es + 1) :=
        Nat.mul_le_mul hm hW
      have h2 : sizeList es * sizeList es ^ (opDepthList es + 1)
          = sizeList es ^ (opDepthList es + 1 + 1) := by
        rw [pow_succ _ (opDepthList es + 1), mul_comm]
      have h3 := pow_succ_le_succ_pow (sizeList es) (n := opDepthList es + 1 + 1) (by omega)
      omega

/-! ### Restriction -/

@[blueprint "aux:cert-overridelist-map"
  (statement := /-- Overriding the truth values of the variables $\mathbf x$ under $\sigma$ by
    a partial assignment $\rho$ gives the truth values of $\mathbf x$ under $\sigma[\rho]$. -/)]
theorem overrideList_map (ρ : V → Option Bool) (σ : V → Bool) (xs : List V) :
    overrideList ρ xs (xs.map σ) = xs.map fun v => (ρ v).getD (σ v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [overrideList, List.map_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih]

/-- The value of a restriction is the value under the overridden assignment. -/
@[blueprint "aux:cert-eval-restrict"
  (statement := /-- \emph{Restriction is substitution} (semantic form of Lemma
    \texttt{lem:tablerestrict}): $\mathrm{eval}_\sigma(e^\rho)=\mathrm{eval}_{\sigma[\rho]}(e)$,
    where $\sigma[\rho]$ is $\rho$ on the variables fixed by $\rho$ and $\sigma$ elsewhere. In
    particular $e^\rho$ and $e$ have the same value under every assignment that agrees with
    $\rho$. -/)]
theorem eval_restrict (ρ : V → Option Bool) (σ : V → Bool) (e : Expr V) :
    (e.restrict ρ).eval σ = e.eval fun v => (ρ v).getD (σ v) := by
  induction e with
  | const c => rfl
  | tab xs f => simp only [restrict, eval, overrideList_map]
  | neg a ih => simp only [restrict, eval, ih]
  | add a b iha ihb => simp only [restrict, eval, iha, ihb]
  | mul a b iha ihb => simp only [restrict, eval, iha, ihb]
  | sum es ih =>
    simp only [restrict, eval, evalList_eq_map, restrictList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he
  | prod es ih =>
    simp only [restrict, eval, evalList_eq_map, restrictList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he

end Expr

/-! ### Atoms and judgements -/

namespace Atom

variable {V : Type u}

@[simp, blueprint "aux:cert-atoms-size-nil"
  (statement := /-- The total size of the empty list of atoms is $0$. -/)]
theorem sizeList_nil : sizeList ([] : List (Atom V)) = 0 := rfl

@[simp, blueprint "aux:cert-atoms-size-cons"
  (statement := /-- The total size of a list of atoms with first entry $P$ is $|P|$ plus the
    total size of the rest. -/)]
theorem sizeList_cons (P : Atom V) (Ps : List (Atom V)) :
    sizeList (P :: Ps) = P.size + sizeList Ps := by
  simp [sizeList]

@[simp, blueprint "aux:cert-atoms-size-append"
  (statement := /-- The total size of a concatenation of two lists of atoms is the sum of
    their total sizes. -/)]
theorem sizeList_append (Ps Qs : List (Atom V)) :
    sizeList (Ps ++ Qs) = sizeList Ps + sizeList Qs := by
  simp [sizeList]

@[blueprint "aux:cert-atoms-depth-le"
  (statement := /-- The largest operation depth of a list of atoms is at most $c$ iff every
    atom of the list has operation depth at most $c$. -/)]
theorem depthList_le_iff {Ps : List (Atom V)} {c : ℕ} :
    depthList Ps ≤ c ↔ ∀ P ∈ Ps, P.depth ≤ c := by
  induction Ps with
  | nil => simp [depthList]
  | cons P Ps ih => simp [depthList, ih]

end Atom

namespace Judgement

variable {V : Type u}

@[blueprint "aux:cert-judgement-depth-le"
  (statement := /-- A judgement $\Gamma\Rightarrow\Delta$ has operation depth at most $c$ iff
    every atom of $\Gamma$ and of $\Delta$ has operation depth at most $c$. -/)]
theorem depth_le_iff {J : Judgement V} {c : ℕ} :
    J.depth ≤ c ↔ (∀ P ∈ J.ante, P.depth ≤ c) ∧ ∀ P ∈ J.succ, P.depth ≤ c := by
  simp [depth, Atom.depthList_le_iff]

@[simp, blueprint "aux:cert-judgement-weight-mk"
  (statement := /-- $\mathrm{wt}(\Gamma\Rightarrow\Delta)=|\Gamma|+|\Delta|+1$. -/)]
theorem weight_mk (Γ Δ : List (Atom V)) :
    (Γ ⟹ᶜ Δ).weight = Atom.sizeList Γ + Atom.sizeList Δ + 1 := rfl

end Judgement

/-! ### Soundness -/

namespace Axiom

variable {V : Type u}

open _root_.TC0SubExp.Cert.Expr _root_.TC0SubExp.Cert.Atom

@[blueprint "aux:cert-holds-zipwith"
  (statement := /-- If two lists of expressions have the same length and the equalities
    $e_i=e_i'$ of corresponding entries hold under $\sigma$, then the two lists have the same
    list of values under $\sigma$. -/)]
theorem map_eval_eq_of_zipWith {σ : V → Bool} :
    ∀ {es es' : List (Expr V)}, es.length = es'.length →
      (∀ P ∈ List.zipWith Atom.eq es es', P.Holds σ) → es.map (eval σ) = es'.map (eval σ)
  | [], [], _, _ => rfl
  | e :: es, e' :: es', h, hP => by
    have h1 : (Atom.eq e e').Holds σ := hP _ (by simp)
    have h2 := map_eval_eq_of_zipWith (es := es) (es' := es') (by simpa using h)
      (fun P hP' => hP P (by simp [hP']))
    simp only [List.map_cons]
    rw [show eval σ e = eval σ e' from h1, h2]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- Unfolds the truth of the judgement of an axiom under an assignment. -/
local macro "holds_simp" : tactic =>
  `(tactic| simp [judgement, Judgement.Holds, Atom.Holds, eval])

/-- Every axiom of the certified calculus is valid. -/
@[blueprint "lem:cert-axiom-valid"
  (statement := /-- Every axiom of the certified calculus is a valid judgement: (TT) by
    hypothesis, (E) because equality of values is a congruence, (R) and (I) because
    $\mathbb Z$ is a commutative ring and by the recursive description of finite sums and
    products, (O) because $\mathbb Z$ is an ordered integral domain. -/)]
theorem valid (a : Axiom V) : a.judgement.Valid := by
  intro σ
  cases a with
  | tt X Γ Δ hΓ hΔ hvalid => exact hvalid σ
  | congrSum es es' h =>
    intro hP
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [Atom.Holds, eval, evalList_eq_map]
    rw [map_eval_eq_of_zipWith h hP]
  | congrProd es es' h =>
    intro hP
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [Atom.Holds, eval, evalList_eq_map]
    rw [map_eval_eq_of_zipWith h hP]
  | addEqZero a b =>
    simp only [judgement, Judgement.Holds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, exists_eq_left, Atom.Holds, eval]
    intro h
    omega
  | mulEqZero a b =>
    simp only [judgement, Judgement.Holds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, exists_eq_or_imp, exists_eq_left, Atom.Holds, eval]
    exact fun h => mul_eq_zero.1 h
  | sqNonneg a =>
    simp only [judgement, Judgement.Holds, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_left, Atom.Holds, eval]
    exact fun _ => mul_self_nonneg _
  | addNonneg a b =>
    simp only [judgement, Judgement.Holds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, exists_eq_left, Atom.Holds, eval]
    intro h
    omega
  | congrNeg a a' => holds_simp
  | congrAdd a a' b b' => holds_simp; intro h₁ h₂; rw [h₁, h₂]
  | congrMul a a' b b' => holds_simp; intro h₁ h₂; rw [h₁, h₂]
  | congrNonneg a b => holds_simp; intro h₁ h₂; rw [← h₁]; exact h₂
  | refl a => holds_simp
  | symm a b => holds_simp; intro h; exact h.symm
  | trans a b c => holds_simp; intro h₁ h₂; exact h₁.trans h₂
  | addComm a b => holds_simp; ring1
  | addAssoc a b c => holds_simp; ring1
  | addZero a => holds_simp
  | addNeg a => holds_simp
  | mulComm a b => holds_simp; ring1
  | mulAssoc a b c => holds_simp; ring1
  | mulOne a => holds_simp
  | mulAdd a b c => holds_simp; ring1
  | sumSnoc es e => holds_simp
  | prodSnoc es e => holds_simp

end Axiom

namespace Derives

variable {V : Type u}

/-- **Soundness of the certified calculus**, pointwise in the assignment. -/
@[blueprint "thm:cert-sound"
  (statement := /-- \textbf{Soundness of the certified calculus.} If
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ and $\sigma$ is an assignment under which every
    judgement of $\mathcal H$ holds, then $J$ holds under $\sigma$. In particular a judgement
    derived without hypotheses is valid: a derived identity $\Rightarrow a=b$ is a true identity
    $\mathrm{eval}_\sigma(a)=\mathrm{eval}_\sigma(b)$ for all $\sigma$. -/)]
theorem sound {H : Set (Judgement V)} {c s : ℕ} {J : Judgement V} (h : Derives H c s J)
    (σ : V → Bool) (hH : ∀ J' ∈ H, J'.Holds σ) : J.Holds σ := by
  induction h with
  | hyp hJ _ => exact hH _ hJ
  | ax a _ => exact a.valid σ
  | struct _ hΓ hΔ _ ih =>
    intro hA
    obtain ⟨Q, hQ, hQh⟩ := ih hH (fun P hP => hA P (hΓ hP))
    exact ⟨Q, hΔ hQ, hQh⟩
  | cut P _ _ ih₁ ih₂ =>
    intro hA
    obtain ⟨Q, hQ, hQh⟩ := ih₁ hH hA
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact ih₂ hH (fun P' hP' => by
        rcases List.mem_cons.1 hP' with rfl | h
        · exact hQh
        · exact hA _ h)
    · exact ⟨Q, hQ, hQh⟩
  | chain _ _ ih₁ ih₂ =>
    exact ih₂ (fun J' hJ' => by
      rcases Set.mem_insert_iff.1 hJ' with rfl | h
      · exact ih₁ hH
      · exact hH _ h)
  | mono _ _ _ ih => exact ih hH

/-- A judgement derived without hypotheses is valid. -/
@[blueprint "cor:cert-sound-valid"
  (statement := /-- A judgement with a certified derivation without hypotheses is valid. -/)]
theorem valid {c s : ℕ} {J : Judgement V} (h : Derives ∅ c s J) : J.Valid :=
  fun σ => h.sound σ (fun _ hJ => absurd hJ (Set.notMem_empty _))

end Derives

end Cert

end TC0SubExp
