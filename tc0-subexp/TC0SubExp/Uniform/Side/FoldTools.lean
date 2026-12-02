import TC0SubExp.Uniform.Side.LinAlgCert
import TC0SubExp.Uniform.Arith.SumLawsCountCert

/-!
# Tools for certificates of loops

Shared tools for the certificates of algorithms with a loop, in the classes of
`LinAlgCert.lean` (`PolyTimeCertFOModel`, `PolyTimeIntDiv`, `PolyTimeBoundedFold`; no new
class). A loop is a left fold; the fold of the model (`PolyTime.foldlBound`) needs a polynomial
bound of the word of the state after every prefix of the list. The tools are:

* **Polynomial bounds** `u ≤ c * Q ^ a` (`Q = codeLen x + 1`): `polyLe_add`, `polyLe_mul`,
  `polyLe_one`, `polyLe_self`, `polyLe_pair`, and `PolyTime.foldlPoly`, the fold whose
  hypothesis is any bound `c * Q ^ a` (no common `k`).
* **Word bounds** of numbers, Booleans, lists, lists of integers and tables of integers from
  their lengths and bit lengths (`codeLen_natList_le`, `codeLen_intList_le`,
  `codeLen_intTable_le`, ...), and the converse bounds of the entries of an input
  (`size_le_codeLen_of_mem`, `size_le_codeLen_of_mem₂`, `le_codeLen_of_mem`).
* **Folds with a numeric state**: `PolyTime.foldlNatLe` (the state stays below a
  polynomial-time number `B x`; no polynomial bound to prove), the iteration
  `PolyTime.iteratePoly` / `PolyTime.iterateNatLe`, the capped iteration `capIter`
  (`PolyTime.capIter'`, `fun_prop`) and the **capped power with a variable base**
  `min N (a ^ e)` (`PolyTime.minPow`, `fun_prop`).
* **Sums and products of lists of integers**: `PolyTime.intSum`, `PolyTime.intProd`
  (`fun_prop`, on every input: no bound hypothesis).
* **The odometer**: `iterList f s n = [s, f s, …, f^[n-1] s]` (`PolyTime.iterList'`) and its
  pad form `PolyTime.odometer`: the first `min pad N` objects of an enumeration by a successor
  function, polynomial-time in the input and a unary pad.
* **Worked instance**: the binary increment `incBits` on little-endian bit lists (as a fold,
  `incBits_polyTime`), and the list of the first assignments `assignList d N`
  (`assignList_polyTime`, `assignList_getElem`).

How each tool is applied is said in its docstring ("fun_prop" or "explicit call").
-/

namespace TC0SubExp

open Uniform.Side

namespace FoldTools

/-! ## Polynomial bounds -/

@[blueprint "uni:ft-poly-le-add"
  (statement := /-- For $Q\ge1$: if $u\le c_1Q^{a_1}$ and $v\le c_2Q^{a_2}$ then
    $u+v\le(c_1+c_2)Q^{\max(a_1,a_2)}$. -/)]
theorem polyLe_add {Q u v c₁ c₂ a₁ a₂ : ℕ} (hQ : 1 ≤ Q) (hu : u ≤ c₁ * Q ^ a₁)
    (hv : v ≤ c₂ * Q ^ a₂) : u + v ≤ (c₁ + c₂) * Q ^ max a₁ a₂ := by
  have h1 : Q ^ a₁ ≤ Q ^ max a₁ a₂ := Nat.pow_le_pow_right hQ (le_max_left _ _)
  have h2 : Q ^ a₂ ≤ Q ^ max a₁ a₂ := Nat.pow_le_pow_right hQ (le_max_right _ _)
  calc u + v ≤ c₁ * Q ^ max a₁ a₂ + c₂ * Q ^ max a₁ a₂ :=
        Nat.add_le_add (hu.trans (Nat.mul_le_mul_left _ h1)) (hv.trans (Nat.mul_le_mul_left _ h2))
    _ = (c₁ + c₂) * Q ^ max a₁ a₂ := by ring

@[blueprint "uni:ft-poly-le-mul"
  (statement := /-- If $u\le c_1Q^{a_1}$ and $v\le c_2Q^{a_2}$ then
    $uv\le c_1c_2\,Q^{a_1+a_2}$. -/)]
theorem polyLe_mul {Q u v c₁ c₂ a₁ a₂ : ℕ} (hu : u ≤ c₁ * Q ^ a₁) (hv : v ≤ c₂ * Q ^ a₂) :
    u * v ≤ (c₁ * c₂) * Q ^ (a₁ + a₂) :=
  (Nat.mul_le_mul hu hv).trans (le_of_eq (by ring))

@[blueprint "uni:ft-poly-le-cmul"
  (statement := /-- If $u\le cQ^a$ then $ku\le(kc)Q^a$. -/)]
theorem polyLe_cmul {Q u c a : ℕ} (k : ℕ) (h : u ≤ c * Q ^ a) : k * u ≤ (k * c) * Q ^ a :=
  (Nat.mul_le_mul_left k h).trans (le_of_eq (by ring))

@[blueprint "uni:ft-poly-le-one"
  (statement := /-- A constant: $c\le c\,Q^0$. -/)]
theorem polyLe_one (c Q : ℕ) : c ≤ c * Q ^ 0 := by simp

@[blueprint "uni:ft-poly-le-self"
  (statement := /-- $Q\le 1\cdot Q^1$. -/)]
theorem polyLe_self (Q : ℕ) : Q ≤ 1 * Q ^ 1 := by simp

@[blueprint "uni:ft-poly-le-kk"
  (statement := /-- For $Q\ge1$: if $u\le cQ^a$ then $u\le(c+a)Q^{c+a}$ (the form of the
    hypothesis of the fold with a size bound). -/)]
theorem polyLe_kk {Q u c a : ℕ} (hQ : 1 ≤ Q) (h : u ≤ c * Q ^ a) : u ≤ (c + a) * Q ^ (c + a) :=
  h.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hQ (by omega)))

end FoldTools

open FoldTools

/-! ## Word bounds -/

section Laws

variable [PolyTimeModel] [PolyTimeBoundedFold]

@[blueprint "uni:ft-code-len-nat-le-of-le"
  (statement := /-- In a model with bounded folds there is $c$ with $|n|\le c(N+1)$ whenever
    $n\le N$. -/)]
theorem codeLen_nat_le_of_le : ∃ c : ℕ, ∀ n N : ℕ, n ≤ N → codeLen n ≤ c * (N + 1) := by
  obtain ⟨c, hc⟩ := codeLen_nat_le
  exact ⟨c, fun n N h => (hc n).trans (Nat.mul_le_mul_left _ (by omega))⟩

@[blueprint "uni:ft-code-len-list-le-of-length"
  (statement := /-- In a model with bounded folds there is $c$ such that a list of length at
    most $n$ whose elements have words of length at most $L$ has a word of length at most
    $(n+1)(L+c)$. -/)]
theorem codeLen_list_le_of_length : ∃ c : ℕ, ∀ {β : Type} [HasCode β] (l : List β) (n L : ℕ),
    l.length ≤ n → (∀ e ∈ l, codeLen e ≤ L) → codeLen l ≤ (n + 1) * (L + c) := by
  obtain ⟨c, hc⟩ := codeLen_list_le
  exact ⟨c, fun l n L hn hL => (hc l L hL).trans (Nat.mul_le_mul_right _ (by omega))⟩

@[blueprint "uni:ft-code-len-nat-list-le"
  (statement := /-- In a model with bounded folds there is $c$ such that a list of at most $n$
    numbers, each at most $N$, has a word of length at most $c(n+1)(N+1)$. -/)]
theorem codeLen_natList_le : ∃ c : ℕ, ∀ (l : List ℕ) (n N : ℕ), l.length ≤ n →
    (∀ e ∈ l, e ≤ N) → codeLen l ≤ c * ((n + 1) * (N + 1)) := by
  obtain ⟨cN, hN⟩ := codeLen_nat_le_of_le
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  refine ⟨cN + cL, fun l n N hn he =>
    (hL l n (cN * (N + 1)) hn fun e h => hN e N (he e h)).trans ?_⟩
  have : cL * (n + 1) ≤ cL * ((n + 1) * (N + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  calc (n + 1) * (cN * (N + 1) + cL) = cN * ((n + 1) * (N + 1)) + cL * (n + 1) := by ring
    _ ≤ cN * ((n + 1) * (N + 1)) + cL * ((n + 1) * (N + 1)) := by omega
    _ = (cN + cL) * ((n + 1) * (N + 1)) := by ring

omit [PolyTimeBoundedFold] in
@[blueprint "uni:ft-code-len-bool-le"
  (statement := /-- The words of the Booleans have bounded length. -/)]
theorem codeLen_bool_le : ∃ c : ℕ, ∀ b : Bool, codeLen b ≤ c :=
  ⟨codeLen true + codeLen false, fun b => by cases b <;> omega⟩

@[blueprint "uni:ft-code-len-bool-list-le"
  (statement := /-- In a model with bounded folds there is $c$ such that a list of Booleans of
    length $n$ has a word of length at most $c(n+1)$. -/)]
theorem codeLen_boolList_le : ∃ c : ℕ, ∀ l : List Bool, codeLen l ≤ c * (l.length + 1) := by
  obtain ⟨cB, hB⟩ := codeLen_bool_le
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  exact ⟨cB + cL, fun l => (hL l l.length cB le_rfl fun b _ => hB b).trans
    (le_of_eq (by ring))⟩

@[blueprint "uni:ft-code-len-pair-poly"
  (statement := /-- In a model with bounded folds there is $c$ such that for $Q\ge1$, if
    $|y|\le c_1Q^{a_1}$ and $|z|\le c_2Q^{a_2}$ then
    $|(y,z)|\le(c_1+c_2+c)Q^{\max(a_1,a_2)}$. -/)]
theorem polyLe_pair : ∃ c : ℕ, ∀ {β γ : Type} [HasCode β] [HasCode γ] (y : β) (z : γ)
    {Q c₁ c₂ a₁ a₂ : ℕ}, 1 ≤ Q → codeLen y ≤ c₁ * Q ^ a₁ → codeLen z ≤ c₂ * Q ^ a₂ →
      codeLen (y, z) ≤ (c₁ + c₂ + c) * Q ^ max a₁ a₂ := by
  obtain ⟨c, hc⟩ := codeLen_prod_le
  refine ⟨c, fun y z Q c₁ c₂ a₁ a₂ hQ h1 h2 => (hc y z).trans ?_⟩
  have := polyLe_add hQ (polyLe_add hQ h1 h2) (polyLe_one c Q)
  rw [Nat.max_zero] at this
  exact this

@[blueprint "uni:ft-le-code-len-of-mem"
  (statement := /-- An element of a list of numbers is at most the length of the word of the
    list. -/)]
theorem le_codeLen_of_mem {l : List ℕ} {e : ℕ} (h : e ∈ l) : e ≤ codeLen l :=
  (le_codeLen_nat e).trans (codeLen_le_of_mem h)

end Laws

section IntLaws

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]

omit [PolyTimeBoundedFold] in
@[blueprint "uni:ft-code-len-int-le-of-size"
  (statement := /-- In a model with integer division there is $c$ with $|z|\le c(s+1)$ for
    every integer whose absolute value has at most $s$ binary digits. -/)]
theorem codeLen_int_le_of_size : ∃ c : ℕ, ∀ (z : ℤ) (s : ℕ), z.natAbs.size ≤ s →
    codeLen z ≤ c * (s + 1) := by
  obtain ⟨c, hc⟩ := codeLen_int_le
  exact ⟨c, fun z s h => (hc z).trans (Nat.mul_le_mul_left _ (by omega))⟩

@[blueprint "uni:ft-code-len-int-list-le"
  (statement := /-- In a model with integer division and bounded folds there is $c$ such that a
    list of at most $n$ integers, each with at most $s$ binary digits, has a word of length at
    most $c(n+1)(s+1)$. -/)]
theorem codeLen_intList_le : ∃ c : ℕ, ∀ (l : List ℤ) (n s : ℕ), l.length ≤ n →
    (∀ e ∈ l, e.natAbs.size ≤ s) → codeLen l ≤ c * ((n + 1) * (s + 1)) := by
  obtain ⟨cI, hI⟩ := codeLen_int_le_of_size
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  refine ⟨cI + cL, fun l n s hn he =>
    (hL l n (cI * (s + 1)) hn fun e h => hI e s (he e h)).trans ?_⟩
  have : cL * (n + 1) ≤ cL * ((n + 1) * (s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  calc (n + 1) * (cI * (s + 1) + cL) = cI * ((n + 1) * (s + 1)) + cL * (n + 1) := by ring
    _ ≤ cI * ((n + 1) * (s + 1)) + cL * ((n + 1) * (s + 1)) := by omega
    _ = (cI + cL) * ((n + 1) * (s + 1)) := by ring

@[blueprint "uni:ft-code-len-int-table-le"
  (statement := /-- In a model with integer division and bounded folds there is $c$ such that a
    list of at most $m$ rows, each a list of at most $n$ integers with at most $s$ binary digits,
    has a word of length at most $c(m+1)(n+1)(s+1)$. -/)]
theorem codeLen_intTable_le : ∃ c : ℕ, ∀ (rows : List (List ℤ)) (m n s : ℕ), rows.length ≤ m →
    (∀ r ∈ rows, r.length ≤ n ∧ ∀ e ∈ r, e.natAbs.size ≤ s) →
      codeLen rows ≤ c * ((m + 1) * ((n + 1) * (s + 1))) := by
  obtain ⟨cR, hR⟩ := codeLen_intList_le
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  refine ⟨cR + cL, fun rows m n s hm hr => (hL rows m (cR * ((n + 1) * (s + 1))) hm
    fun r h => hR r n s (hr r h).1 (hr r h).2).trans ?_⟩
  have h1 : 1 ≤ (n + 1) * (s + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have : cL * (m + 1) ≤ cL * ((m + 1) * ((n + 1) * (s + 1))) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h1)
  calc (m + 1) * (cR * ((n + 1) * (s + 1)) + cL) =
        cR * ((m + 1) * ((n + 1) * (s + 1))) + cL * (m + 1) := by ring
    _ ≤ cR * ((m + 1) * ((n + 1) * (s + 1))) + cL * ((m + 1) * ((n + 1) * (s + 1))) := by
        omega
    _ = (cR + cL) * ((m + 1) * ((n + 1) * (s + 1))) := by ring

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ft-size-le-of-abs-le"
  (statement := /-- If $|e|\le E$ then the bit length of $|e|$ is at most that of $E$. -/)]
theorem size_le_of_abs_le {e : ℤ} {E : ℕ} (h : |e| ≤ (E : ℤ)) : e.natAbs.size ≤ E.size :=
  Nat.size_le_size (by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)

@[blueprint "uni:ft-size-le-code-len-of-mem"
  (statement := /-- The bit length of an entry of a list of integers is at most the length of
    the word of the list. -/)]
theorem size_le_codeLen_of_mem {l : List ℤ} {e : ℤ} (h : e ∈ l) :
    e.natAbs.size ≤ codeLen l :=
  (size_le_codeLen_int e).trans (codeLen_le_of_mem h)

@[blueprint "uni:ft-size-le-code-len-of-mem-two"
  (statement := /-- The bit length of an entry of a table of integers is at most the length of
    the word of the table. -/)]
theorem size_le_codeLen_of_mem₂ {rows : List (List ℤ)} {r : List ℤ} {e : ℤ} (hr : r ∈ rows)
    (he : e ∈ r) : e.natAbs.size ≤ codeLen rows :=
  (size_le_codeLen_of_mem he).trans (codeLen_le_of_mem hr)

end IntLaws

/-! ## Folds -/

namespace FoldTools

variable {ε γ : Type}

@[blueprint "uni:ft-foldl-cap-le"
  (statement := /-- A fold whose step is capped by $b$, from a start at most $b$, stays at most
    $b$. -/)]
theorem foldl_cap_le (b : ℕ) (h : ℕ → ε → ℕ) :
    ∀ (L : List ε) (s : ℕ), s ≤ b → L.foldl (fun c e => min b (h c e)) s ≤ b
  | [], _, hs => hs
  | _ :: r, _, _ => foldl_cap_le b h r _ (min_le_left _ _)

@[blueprint "uni:ft-foldl-cap-eq"
  (statement := /-- If every prefix fold of $g$ from $s$ is at most $b$, the fold of the step
    capped by $b$ from $\min(b,s)$ equals the fold of $g$ from $s$. -/)]
theorem foldl_cap_eq (b : ℕ) (g : ℕ → ε → ℕ) :
    ∀ (L : List ε) (s : ℕ), (∀ j, (L.take j).foldl g s ≤ b) →
      L.foldl (fun c e => min b (g c e)) (min b s) = L.foldl g s
  | [], s, h => by simpa using h 0
  | e :: r, s, h => by
    have h0 : s ≤ b := by simpa using h 0
    rw [List.foldl_cons, List.foldl_cons, min_eq_right h0]
    exact foldl_cap_eq b g r (g s e) fun j => by simpa using h (j + 1)

@[blueprint "uni:ft-foldl-range-iterate"
  (statement := /-- The fold over $0,\dots,n-1$ of a step that ignores the element is the
    $n$-th iterate. -/)]
theorem foldl_range_iterate (f : γ → γ) (s : γ) (n : ℕ) :
    (List.range n).foldl (fun c _ => f c) s = f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']
    rfl

/-- The `n`-th iterate of a step capped by `N`, from the start capped by `N`. -/
@[blueprint "uni:ft-cap-iter"
  (statement := /-- The capped iteration: $\mathrm{capIter}(N,f,n,s)$ is the $n$-th iterate of
    $c\mapsto\min(N,f(c))$ from $\min(N,s)$. -/)]
def capIter (N : ℕ) (f : ℕ → ℕ) (n s : ℕ) : ℕ := (fun c => min N (f c))^[n] (min N s)

@[blueprint "uni:ft-cap-iter-le"
  (statement := /-- The capped iteration is at most the cap. -/)]
theorem capIter_le (N : ℕ) (f : ℕ → ℕ) (n s : ℕ) : capIter N f n s ≤ N := by
  cases n with
  | zero => exact min_le_left _ _
  | succ n =>
    rw [capIter, Function.iterate_succ_apply']
    exact min_le_left _ _

@[blueprint "uni:ft-min-mul-min"
  (statement := /-- $\min(N,\min(N,u)\,a)=\min(N,ua)$. -/)]
theorem min_mul_min (N u a : ℕ) : min N (min N u * a) = min N (u * a) := by
  rcases le_total u N with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have h1 : N ≤ N * a := Nat.le_mul_of_pos_right _ ha
      have h2 : N ≤ u * a := h1.trans (Nat.mul_le_mul_right _ h)
      rw [min_eq_left h1, min_eq_left h2]

@[blueprint "uni:ft-min-pow-eq-cap-iter"
  (statement := /-- The capped power is a capped iteration:
    $\min(N,a^e)=\mathrm{capIter}(N,c\mapsto ca,e,1)$. -/)]
theorem min_pow_eq_capIter (N a e : ℕ) : min N (a ^ e) = capIter N (· * a) e 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [capIter, Function.iterate_succ_apply', ← capIter, ← ih, min_mul_min, pow_succ]

/-- The first `n` iterates `[s, f s, …, f^[n-1] s]`. -/
@[blueprint "uni:ft-iter-list"
  (statement := /-- The list of the first $n$ iterates $s,f(s),\dots,f^{n-1}(s)$. -/)]
def iterList (f : γ → γ) (s : γ) (n : ℕ) : List γ := (List.range n).map fun i => f^[i] s

@[blueprint "uni:ft-iter-list-fold"
  (statement := /-- The fold over $0,\dots,k-1$ of $(c,l)\mapsto(f(c),l\,c)$ from $(s,())$ is
    $(f^k(s),\mathrm{iterList}(f,s,k))$. -/)]
theorem foldl_iterList (f : γ → γ) (s : γ) (k : ℕ) :
    (List.range k).foldl (fun st _ => (f st.1, st.2 ++ [st.1])) (s, []) =
      (f^[k] s, iterList f s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply', iterList,
      iterList, List.range_succ, List.map_append]
    rfl

@[blueprint "uni:ft-foldl-add"
  (statement := /-- $\mathrm{foldl}(+,a,l)=a+\sum l$. -/)]
theorem foldl_add_eq (a : ℤ) (l : List ℤ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons e r ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

@[blueprint "uni:ft-foldl-mul"
  (statement := /-- $\mathrm{foldl}(\cdot,a,l)=a\prod l$. -/)]
theorem foldl_mul_eq (a : ℤ) (l : List ℤ) : l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons e r ih => rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]

@[blueprint "uni:ft-nat-abs-sum-le"
  (statement := /-- $|\sum l|\le\sum|e|$ over a list of integers. -/)]
theorem natAbs_sum_le (l : List ℤ) : l.sum.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp
  | cons e r ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

@[blueprint "uni:ft-nat-abs-prod"
  (statement := /-- $|\prod l|=\prod|e|$ over a list of integers. -/)]
theorem natAbs_prod (l : List ℤ) : l.prod.natAbs = (l.map Int.natAbs).prod := by
  induction l with
  | nil => simp
  | cons e r ih => rw [List.prod_cons, Int.natAbs_mul, ih, List.map_cons, List.prod_cons]

@[blueprint "uni:ft-size-sum-le"
  (statement := /-- If a list of integers has length at most $L$ and its entries have at most
    $L$ binary digits, its sum has at most $2L$ binary digits. -/)]
theorem size_sum_le {l : List ℤ} {L : ℕ} (hn : l.length ≤ L)
    (he : ∀ e ∈ l, e.natAbs.size ≤ L) : l.sum.natAbs.size ≤ L + L := by
  rw [Nat.size_le]
  have h1 : (l.map Int.natAbs).sum ≤ l.length * 2 ^ L := by
    have := List.sum_le_length_nsmul (l.map Int.natAbs) (2 ^ L) fun a ha => by
      obtain ⟨e, he', rfl⟩ := List.mem_map.1 ha
      exact (Nat.size_le.1 (he e he')).le
    simpa using this
  have h2 : l.length * 2 ^ L < 2 ^ L * 2 ^ L :=
    Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hn Nat.lt_two_pow_self) (by positivity)
  rw [pow_add]
  exact lt_of_le_of_lt ((natAbs_sum_le l).trans h1) h2

@[blueprint "uni:ft-size-prod-le"
  (statement := /-- If a list of integers has length at most $L$ and its entries have at most
    $L$ binary digits, its product has at most $L^2+1$ binary digits. -/)]
theorem size_prod_le {l : List ℤ} {L : ℕ} (hn : l.length ≤ L)
    (he : ∀ e ∈ l, e.natAbs.size ≤ L) : l.prod.natAbs.size ≤ L * L + 1 := by
  rw [Nat.size_le, natAbs_prod]
  have h1 : (l.map Int.natAbs).prod ≤ (2 ^ L) ^ (l.map Int.natAbs).length :=
    List.prod_le_pow_length _ _ fun a ha => by
      obtain ⟨e, he', rfl⟩ := List.mem_map.1 ha
      exact (Nat.size_le.1 (he e he')).le
  rw [List.length_map, ← pow_mul] at h1
  calc (l.map Int.natAbs).prod ≤ 2 ^ (L * l.length) := h1
    _ ≤ 2 ^ (L * L) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hn)
    _ < 2 ^ (L * L + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

end FoldTools

section Folds

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α γ ε : Type} [HasCode α] [HasCode γ]
  [HasCode ε]

namespace PolyTime

/-- **The fold with a polynomial bound** (explicit call): as `PolyTime.foldlBound`, with the
hypothesis in the form `∃ c a, … ≤ c * (codeLen x + 1) ^ a`, as the bounds of `polyLe_add`,
`polyLe_mul`, `polyLe_pair` produce it. Call:
`PolyTime.foldlPoly (l := …) (s := …) (g := fun x c e => …) hl hs hg ⟨c, a, fun x j => …⟩`. -/
@[blueprint "uni:ft-foldl-poly"
  (statement := /-- In a model with bounded folds: let $l(x)$, $s(x)$, $g(x,c,e)$ be
    polynomial-time and $c,a$ constants such that the state after the first $j$ elements of
    $l(x)$ has a word of length at most $c(|x|+1)^a$, for all $x$, $j$. Then the left fold of
    $g(x,\cdot,\cdot)$ over $l(x)$ from $s(x)$ is polynomial-time. -/)]
theorem foldlPoly {l : α → List ε} {s : α → γ} {g : α → γ → ε → γ} (hl : PolyTime l)
    (hs : PolyTime s) (hg : PolyTime fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    (hB : ∃ c a : ℕ, ∀ (x : α) (j : ℕ),
      codeLen (((l x).take j).foldl (g x) (s x)) ≤ c * (codeLen x + 1) ^ a) :
    PolyTime fun x => (l x).foldl (g x) (s x) := by
  obtain ⟨c, a, h⟩ := hB
  exact foldlBound hl hs hg ⟨c + a, fun x j => polyLe_kk (by omega) (h x j)⟩

/-- **A fold whose state is a number below a polynomial-time bound** (explicit call). The
semantic invariant `∀ x j, (prefix fold) ≤ B x` is the only hypothesis: the fold is run with the
step capped by `B x` on the input `(x, B x)`, where the state is below a component of the
input. Call: `PolyTime.foldlNatLe (B := …) hl hs hg hB (fun x j => …)`. -/
@[blueprint "uni:ft-foldl-nat-le"
  (statement := /-- In a model with bounded folds: let $l(x)$, $s(x)\in\mathbb N$,
    $g(x,c,e)\in\mathbb N$ and $B(x)\in\mathbb N$ be polynomial-time (numbers in unary), and let
    the state after every prefix of $l(x)$ be at most $B(x)$. Then the left fold of
    $g(x,\cdot,\cdot)$ over $l(x)$ from $s(x)$ is polynomial-time. -/)]
theorem foldlNatLe {l : α → List ε} {s : α → ℕ} {g : α → ℕ → ε → ℕ} {B : α → ℕ}
    (hl : PolyTime l) (hs : PolyTime s) (hg : PolyTime fun p : α × ℕ × ε => g p.1 p.2.1 p.2.2)
    (hB : PolyTime B) (hinv : ∀ (x : α) (j : ℕ), ((l x).take j).foldl (g x) (s x) ≤ B x) :
    PolyTime fun x => (l x).foldl (g x) (s x) := by
  have hF : PolyTime fun y : α × ℕ =>
      (l y.1).foldl (fun c e => min y.2 (g y.1 c e)) (min y.2 (s y.1)) := by
    refine foldlPoly (l := fun y : α × ℕ => l y.1) (s := fun y => min y.2 (s y.1))
      (g := fun y c e => min y.2 (g y.1 c e)) (by fun_prop) (by fun_prop) ?_ ?_
    · exact natMin (by fun_prop)
        (comp (f := fun p : α × ℕ × ε => g p.1 p.2.1 p.2.2)
          (g := fun p : (α × ℕ) × ℕ × ε => (p.1.1, p.2.1, p.2.2)) hg (by fun_prop))
    · obtain ⟨c, hc⟩ := codeLen_nat_le_of_le
      refine ⟨c, 1, fun y j => ?_⟩
      have h1 := FoldTools.foldl_cap_le y.2 (g y.1) ((l y.1).take j) (min y.2 (s y.1))
        (min_le_left _ _)
      have h2 : y.2 ≤ codeLen y := (le_codeLen_nat _).trans (codeLen_snd_le _ _)
      simpa using hc _ (codeLen y) (h1.trans h2)
  exact (comp hF (prodMk id' hB)).congr fun x =>
    FoldTools.foldl_cap_eq (B x) (g x) (l x) (s x) (hinv x)

/-- **The iteration of a step a unary number of times** (explicit call), with the word of every
iterate up to `n x` polynomially bounded. Call:
`PolyTime.iteratePoly hf hs hn ⟨c, a, fun x i hi => …⟩`. -/
@[blueprint "uni:ft-iterate-poly"
  (statement := /-- In a model with bounded folds: let $f(x,c)$, $s(x)$ and $n(x)$ (unary) be
    polynomial-time, and let the $i$-th iterate $f_x^i(s(x))$ have a word of length at most
    $c(|x|+1)^a$ for all $x$ and $i\le n(x)$. Then $x\mapsto f_x^{n(x)}(s(x))$ is
    polynomial-time. -/)]
theorem iteratePoly {f : α → γ → γ} {s : α → γ} {n : α → ℕ}
    (hf : PolyTime fun p : α × γ => f p.1 p.2) (hs : PolyTime s) (hn : PolyTime n)
    (hB : ∃ c a : ℕ, ∀ (x : α) (i : ℕ), i ≤ n x →
      codeLen ((f x)^[i] (s x)) ≤ c * (codeLen x + 1) ^ a) :
    PolyTime fun x => (f x)^[n x] (s x) := by
  obtain ⟨c, a, h⟩ := hB
  have := foldlPoly (l := fun x => List.range (n x)) (s := s) (g := fun x c _ => f x c)
    (by fun_prop) hs (comp (f := fun p : α × γ => f p.1 p.2)
      (g := fun p : α × γ × ℕ => (p.1, p.2.1)) hf (by fun_prop))
    ⟨c, a, fun x j => by
      rw [List.take_range, FoldTools.foldl_range_iterate]
      exact h x _ (min_le_right _ _)⟩
  exact this.congr fun x => FoldTools.foldl_range_iterate _ _ _

/-- **The iteration with a numeric state below a polynomial-time bound** (explicit call).
Call: `PolyTime.iterateNatLe (B := …) hf hs hn hB (fun x i hi => …)`. -/
@[blueprint "uni:ft-iterate-nat-le"
  (statement := /-- In a model with bounded folds: let $f(x,c)$, $s(x)$, $n(x)$ and $B(x)$ be
    polynomial-time (numbers in unary), and $f_x^i(s(x))\le B(x)$ for all $i\le n(x)$. Then
    $x\mapsto f_x^{n(x)}(s(x))$ is polynomial-time. -/)]
theorem iterateNatLe {f : α → ℕ → ℕ} {s n B : α → ℕ}
    (hf : PolyTime fun p : α × ℕ => f p.1 p.2) (hs : PolyTime s) (hn : PolyTime n)
    (hB : PolyTime B) (hinv : ∀ (x : α) (i : ℕ), i ≤ n x → (f x)^[i] (s x) ≤ B x) :
    PolyTime fun x => (f x)^[n x] (s x) := by
  have := foldlNatLe (l := fun x => List.range (n x)) (s := s) (g := fun x c _ => f x c)
    (by fun_prop) hs (comp (f := fun p : α × ℕ => f p.1 p.2)
      (g := fun p : α × ℕ × ℕ => (p.1, p.2.1)) hf (by fun_prop)) hB
    fun x j => by
      rw [List.take_range, FoldTools.foldl_range_iterate]
      exact hinv x _ (min_le_right _ _)
  exact this.congr fun x => FoldTools.foldl_range_iterate _ _ _

/-- **The capped iteration** (`fun_prop`): no hypothesis besides the certificates of the cap,
the step, the number of steps and the start. -/
@[fun_prop, blueprint "uni:ft-cap-iter-poly-time"
  (statement := /-- In a model with bounded folds, $x\mapsto\mathrm{capIter}(N(x),f_x,n(x),
    s(x))$ is polynomial-time if $N$, $(x,c)\mapsto f_x(c)$, $n$ and $s$ are (numbers in
    unary). -/)]
theorem capIter' {N n s : α → ℕ} {f : α → ℕ → ℕ} (hN : PolyTime N)
    (hf : PolyTime fun p : α × ℕ => f p.1 p.2) (hn : PolyTime n) (hs : PolyTime s) :
    PolyTime fun x => FoldTools.capIter (N x) (f x) (n x) (s x) :=
  iterateNatLe (f := fun x c => min (N x) (f x c)) (s := fun x => min (N x) (s x)) (B := N)
    (natMin (by fun_prop) hf) (by fun_prop) hn hN fun x i _ =>
      FoldTools.capIter_le (N x) (f x) i (s x)

/-- **The capped power with a variable base** (`fun_prop`): `min (N x) (a x ^ e x)`, all three
numbers in unary. -/
@[fun_prop, blueprint "uni:ft-min-pow-poly-time"
  (statement := /-- In a model with bounded folds, $x\mapsto\min(N(x),a(x)^{e(x)})$ is
    polynomial-time if $N$, $a$ and $e$ are (numbers in unary). -/)]
theorem minPow {N a e : α → ℕ} (hN : PolyTime N) (ha : PolyTime a) (he : PolyTime e) :
    PolyTime fun x => min (N x) (a x ^ e x) :=
  (capIter' (f := fun x c => c * a x) hN (by fun_prop) he (by fun_prop)).congr fun x =>
    (FoldTools.min_pow_eq_capIter _ _ _).symm

/-- **The list of the first iterates** (explicit call): the odometer with a number of steps and
the iterates polynomially bounded. Call:
`PolyTime.iterList' hf hs hn ⟨c, a, fun x i hi => …⟩ ⟨cN, aN, fun x => …⟩`. -/
@[blueprint "uni:ft-iter-list-poly-time"
  (statement := /-- In a model with bounded folds: let $f(x,c)$, $s(x)$, $n(x)$ be
    polynomial-time, $n(x)\le c'(|x|+1)^{a'}$, and $f_x^i(s(x))$ have a word of length at most
    $c(|x|+1)^a$ for $i\le n(x)$. Then $x\mapsto(s(x),f_x(s(x)),\dots,f_x^{n(x)-1}(s(x)))$ is
    polynomial-time. -/)]
theorem iterList' {f : α → γ → γ} {s : α → γ} {n : α → ℕ}
    (hf : PolyTime fun p : α × γ => f p.1 p.2) (hs : PolyTime s) (hn : PolyTime n)
    (hB : ∃ c a : ℕ, ∀ (x : α) (i : ℕ), i ≤ n x →
      codeLen ((f x)^[i] (s x)) ≤ c * (codeLen x + 1) ^ a)
    (hN : ∃ c a : ℕ, ∀ x : α, n x ≤ c * (codeLen x + 1) ^ a) :
    PolyTime fun x => FoldTools.iterList (f x) (s x) (n x) := by
  obtain ⟨c, a, h⟩ := hB
  obtain ⟨cN, aN, hn'⟩ := hN
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  obtain ⟨cP, hP⟩ := polyLe_pair
  have hF := foldlPoly (l := fun x => List.range (n x)) (s := fun x => (s x, ([] : List γ)))
    (g := fun x st _ => (f x st.1, st.2 ++ [st.1])) (by fun_prop) (by fun_prop)
    (prodMk (comp (f := fun p : α × γ => f p.1 p.2)
      (g := fun p : α × (γ × List γ) × ℕ => (p.1, p.2.1.1)) hf (by fun_prop)) (by fun_prop))
    ⟨_, _, fun x j => by
      rw [List.take_range, FoldTools.foldl_iterList]
      set Q := codeLen x + 1
      have hQ : 1 ≤ Q := by omega
      have hi : min j (n x) ≤ n x := min_le_right _ _
      have hlist : codeLen (FoldTools.iterList (f x) (s x) (min j (n x))) ≤
          ((cN + 1) * (c + cL)) * Q ^ (aN + a) := by
        refine (hL _ (n x) (c * Q ^ a) (by simp [FoldTools.iterList]) fun e he => ?_).trans ?_
        · obtain ⟨i, hi', rfl⟩ := List.mem_map.1 he
          exact h x i ((List.mem_range.1 hi').le.trans hi)
        · refine polyLe_mul ((polyLe_add hQ (hn' x) (polyLe_one 1 Q)).trans ?_)
            ((polyLe_add hQ le_rfl (polyLe_one cL Q)).trans ?_)
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (by omega))
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (by omega))
      exact hP _ _ hQ (h x _ hi) hlist⟩
  exact (snd hF).congr fun x => by
    rw [FoldTools.foldl_iterList]

/-- **The odometer over a pad** (explicit call): the first `min pad (N x)` objects of the
enumeration by the successor `f x` from `s x` are polynomial-time in the input and a unary pad,
if every iterate up to `N x` has a polynomially bounded word. With `N x ≤ pad` it is the list of
the first `N x` objects. Call: `PolyTime.odometer hf hs hN ⟨c, a, fun x i hi => …⟩`. -/
@[blueprint "uni:ft-odometer"
  (statement := /-- \textbf{The odometer.} In a model with bounded folds: let $f(x,c)$, $s(x)$
    and $N(x)$ be polynomial-time and let $f_x^i(s(x))$ have a word of length at most
    $c(|x|+1)^a$ for all $i\le N(x)$. Then the map from $(x,\mathit{pad})$ ($\mathit{pad}$ in
    unary) to the first $\min(\mathit{pad},N(x))$ iterates $s(x),f_x(s(x)),\dots$ is
    polynomial-time. -/)]
theorem odometer {f : α → γ → γ} {s : α → γ} {N : α → ℕ}
    (hf : PolyTime fun p : α × γ => f p.1 p.2) (hs : PolyTime s) (hN : PolyTime N)
    (hB : ∃ c a : ℕ, ∀ (x : α) (i : ℕ), i ≤ N x →
      codeLen ((f x)^[i] (s x)) ≤ c * (codeLen x + 1) ^ a) :
    PolyTime fun y : α × ℕ => FoldTools.iterList (f y.1) (s y.1) (min y.2 (N y.1)) := by
  obtain ⟨c, a, h⟩ := hB
  refine iterList' (f := fun y : α × ℕ => f y.1) (s := fun y => s y.1)
    (n := fun y => min y.2 (N y.1))
    (comp (f := fun p : α × γ => f p.1 p.2)
      (g := fun p : (α × ℕ) × γ => (p.1.1, p.2)) hf (by fun_prop)) (by fun_prop) (by fun_prop)
    ⟨c, a, fun y i hi => (h y.1 i (hi.trans (min_le_right _ _))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        have : codeLen y.1 ≤ codeLen y := codeLen_fst_le y.1 y.2; omega) _))⟩
    ⟨1, 1, fun y => ?_⟩
  have : y.2 ≤ codeLen y := (le_codeLen_nat y.2).trans (codeLen_snd_le y.1 y.2)
  have := min_le_left y.2 (N y.1)
  simp only [pow_one, one_mul]
  omega

end PolyTime

end Folds

/-! ## Sums and products of lists of integers -/

section IntFolds

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

@[blueprint "uni:ft-int-sum-base"
  (statement := /-- In a model with integer division and bounded folds, the sum of a list of
    integers is polynomial-time. -/)]
theorem intSum_id : PolyTime fun l : List ℤ => l.sum := by
  obtain ⟨cI, hI⟩ := codeLen_int_le_of_size
  have h := foldlPoly (l := fun l : List ℤ => l) (s := fun _ => (0 : ℤ))
    (g := fun _ c e => c + e) id' (const 0) (by fun_prop)
    ⟨2 * cI, 1, fun l j => by
      rw [FoldTools.foldl_add_eq, zero_add]
      have hs := FoldTools.size_sum_le (l := l.take j) (L := codeLen l)
        ((List.length_take_le' _ _).trans (length_le_codeLen l))
        fun e he => size_le_codeLen_of_mem (List.mem_of_mem_take he)
      have := hI _ _ hs
      nlinarith⟩
  exact h.congr fun l => by rw [FoldTools.foldl_add_eq, zero_add]

/-- **The sum of a list of integers** (`fun_prop`; on every input). -/
@[fun_prop, blueprint "uni:ft-int-sum"
  (statement := /-- In a model with integer division and bounded folds, $x\mapsto\sum l(x)$ is
    polynomial-time for a polynomial-time list $l(x)$ of integers. -/)]
theorem intSum {l : α → List ℤ} (hl : PolyTime l) : PolyTime fun x => (l x).sum :=
  comp intSum_id hl

@[blueprint "uni:ft-int-prod-base"
  (statement := /-- In a model with integer division and bounded folds, the product of a list
    of integers is polynomial-time. -/)]
theorem intProd_id : PolyTime fun l : List ℤ => l.prod := by
  obtain ⟨cI, hI⟩ := codeLen_int_le_of_size
  have h := foldlPoly (l := fun l : List ℤ => l) (s := fun _ => (1 : ℤ))
    (g := fun _ c e => c * e) id' (const 1) (by fun_prop)
    ⟨2 * cI, 2, fun l j => by
      rw [FoldTools.foldl_mul_eq, one_mul]
      have hs := FoldTools.size_prod_le (l := l.take j) (L := codeLen l)
        ((List.length_take_le' _ _).trans (length_le_codeLen l))
        fun e he => size_le_codeLen_of_mem (List.mem_of_mem_take he)
      have := hI _ _ hs
      nlinarith⟩
  exact h.congr fun l => by rw [FoldTools.foldl_mul_eq, one_mul]

/-- **The product of a list of integers** (`fun_prop`; on every input). -/
@[fun_prop, blueprint "uni:ft-int-prod"
  (statement := /-- In a model with integer division and bounded folds, $x\mapsto\prod l(x)$
    is polynomial-time for a polynomial-time list $l(x)$ of integers. -/)]
theorem intProd {l : α → List ℤ} (hl : PolyTime l) : PolyTime fun x => (l x).prod :=
  comp intProd_id hl

end PolyTime

end IntFolds

/-! ## Worked instance: the first assignments by an odometer -/

namespace FoldTools

/-- The binary increment of a little-endian bit list (the length is kept; all ones wrap to all
zeros). -/
@[blueprint "uni:ft-inc-bits"
  (statement := /-- The binary increment of a little-endian list of bits, of the same
    length. -/)]
def incBits : List Bool → List Bool
  | [] => []
  | false :: r => true :: r
  | true :: r => false :: incBits r

/-- The value of a little-endian bit list. -/
@[blueprint "uni:ft-bit-val"
  (statement := /-- The value $\sum_k b_k2^k$ of a little-endian list of bits. -/)]
def bitVal : List Bool → ℕ
  | [] => 0
  | b :: r => b.toNat + 2 * bitVal r

@[blueprint "uni:ft-bit-val-lt"
  (statement := /-- The value of a list of $d$ bits is below $2^d$. -/)]
theorem bitVal_lt : ∀ l : List Bool, bitVal l < 2 ^ l.length
  | [] => by simp [bitVal]
  | b :: r => by
    have := bitVal_lt r
    have : b.toNat ≤ 1 := Bool.toNat_le b
    rw [bitVal, List.length_cons, pow_succ]
    omega

@[blueprint "uni:ft-length-inc-bits"
  (statement := /-- The increment keeps the length. -/)]
theorem length_incBits : ∀ l : List Bool, (incBits l).length = l.length
  | [] => rfl
  | false :: _ => rfl
  | true :: r => by rw [incBits, List.length_cons, length_incBits r, List.length_cons]

@[blueprint "uni:ft-bit-val-inc-bits"
  (statement := /-- The value of the increment of $d$ bits is the value plus one, modulo
    $2^d$. -/)]
theorem bitVal_incBits : ∀ l : List Bool, bitVal (incBits l) = (bitVal l + 1) % 2 ^ l.length
  | [] => rfl
  | false :: r => by
    have := bitVal_lt r
    rw [incBits, bitVal, bitVal, List.length_cons, Nat.mod_eq_of_lt (by rw [pow_succ]; simp; omega)]
    simp; omega
  | true :: r => by
    rw [incBits, bitVal, bitVal, bitVal_incBits r, List.length_cons, pow_succ]
    simp only [Bool.toNat_false, Bool.toNat_true, zero_add]
    rw [show 1 + 2 * bitVal r + 1 = 2 * (bitVal r + 1) by ring, mul_comm (2 ^ r.length) 2,
      Nat.mul_mod_mul_left]

/-- The step of the increment as a fold: the carry and the bits written so far. -/
@[blueprint "uni:ft-inc-step"
  (statement := /-- The step of the increment as a fold: from the carry $c$ and the bits written
    so far, a bit $b$ gives the carry $c\wedge b$ and appends $b\oplus c$. -/)]
def incStep (st : Bool × List Bool) (b : Bool) : Bool × List Bool :=
  (bif st.1 then b else false, st.2 ++ [bif st.1 then !b else b])

@[blueprint "uni:ft-foldl-inc-step"
  (statement := /-- The fold of the step from the carry $c$ and bits $o$ over $l$ ends with the
    bits $o$ followed by $l$ incremented if $c$, by $l$ otherwise. -/)]
theorem foldl_incStep : ∀ (l : List Bool) (c : Bool) (o : List Bool),
    (l.foldl incStep (c, o)).2 = o ++ (bif c then incBits l else l)
  | [], c, o => by cases c <;> simp [incBits]
  | b :: r, c, o => by
    rw [List.foldl_cons, incStep, foldl_incStep r]
    cases c <;> cases b <;> simp [incBits]

@[blueprint "uni:ft-inc-bits-eq-foldl"
  (statement := /-- The increment is the fold of its step from the carry $1$. -/)]
theorem incBits_eq_foldl (l : List Bool) : incBits l = (l.foldl incStep (true, [])).2 := by
  rw [foldl_incStep]; rfl

/-- The list of the first `N` assignments of `d` bits, by the odometer. -/
@[blueprint "uni:ft-assign-list"
  (statement := /-- The first $N$ assignments of $d$ bits: the iterates of the increment from
    the zero assignment. -/)]
def assignList (d N : ℕ) : List (List Bool) := iterList incBits (List.replicate d false) N

@[blueprint "uni:ft-iterate-inc-bits"
  (statement := /-- The $i$-th iterate of the increment from the zero assignment of $d$ bits has
    $d$ bits and the value $i\bmod 2^d$. -/)]
theorem iterate_incBits (d i : ℕ) :
    (incBits^[i] (List.replicate d false)).length = d ∧
      bitVal (incBits^[i] (List.replicate d false)) = i % 2 ^ d := by
  induction i with
  | zero =>
    refine ⟨List.length_replicate, ?_⟩
    simp only [Function.iterate_zero, id, Nat.zero_mod]
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ, bitVal, ih]; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', length_incBits, bitVal_incBits, ih.1, ih.2,
      Nat.mod_add_mod]
    exact ⟨rfl, rfl⟩

@[blueprint "uni:ft-assign-list-get"
  (statement := /-- The list of the first $N$ assignments of $d$ bits has length $N$, and its
    $i$-th entry has $d$ bits and the value $i\bmod 2^d$. -/)]
theorem assignList_getElem (d N : ℕ) : (assignList d N).length = N ∧
    ∀ (i : ℕ) (h : i < (assignList d N).length), ((assignList d N)[i]).length = d ∧
      bitVal ((assignList d N)[i]) = i % 2 ^ d := by
  refine ⟨by simp [assignList, iterList], fun i h => ?_⟩
  simp only [assignList, iterList, List.getElem_map, List.getElem_range]
  exact iterate_incBits d i

end FoldTools

section Instance

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold]

/-- The certificate of the increment: a fold with the bound of a list of Booleans. -/
@[blueprint "uni:ft-inc-bits-poly-time"
  (statement := /-- In a model with bounded folds, the binary increment is
    polynomial-time. -/)]
theorem incBits_polyTime : PolyTime FoldTools.incBits := by
  obtain ⟨cB, hB⟩ := codeLen_bool_le
  obtain ⟨cBL, hBL⟩ := codeLen_boolList_le
  obtain ⟨cP, hP⟩ := polyLe_pair
  have h := PolyTime.foldlPoly (l := fun l : List Bool => l) (s := fun _ => (true, []))
    (g := fun _ => FoldTools.incStep) PolyTime.id' (by fun_prop)
    (by unfold FoldTools.incStep; fun_prop)
    ⟨_, _, fun l j => by
      set t := (l.take j).foldl FoldTools.incStep (true, [])
      have hQ : 1 ≤ codeLen l + 1 := by omega
      have hlen : t.2.length ≤ codeLen l := by
        have e := FoldTools.foldl_incStep (l.take j) true []
        have : t.2.length = (l.take j).length := by
          change ((l.take j).foldl FoldTools.incStep (true, [])).2.length = _
          rw [e, List.nil_append]; exact FoldTools.length_incBits _
        rw [this]
        exact (List.length_take_le' _ _).trans (length_le_codeLen l)
      have h2 : codeLen t.2 ≤ cBL * (codeLen l + 1) ^ 1 := by
        rw [pow_one]; exact (hBL _).trans (Nat.mul_le_mul_left _ (by omega))
      exact hP t.1 t.2 hQ ((hB _).trans (polyLe_one cB _)) h2⟩
  exact (PolyTime.snd h).congr fun l => (FoldTools.incBits_eq_foldl l).symm

/-- **The worked instance of the odometer**: on the input `((d, N), pad)`, the first
`min pad N` assignments of `d` bits. -/
@[blueprint "uni:ft-assign-list-poly-time"
  (statement := /-- In a model with bounded folds, the map from $((d,N),\mathit{pad})$ (all in
    unary) to the list of the first $\min(\mathit{pad},N)$ assignments of $d$ bits is
    polynomial-time. -/)]
theorem assignList_polyTime :
    PolyTime fun y : (ℕ × ℕ) × ℕ => FoldTools.assignList y.1.1 (min y.2 y.1.2) := by
  obtain ⟨cBL, hBL⟩ := codeLen_boolList_le
  have hrep : PolyTime fun x : ℕ × ℕ => List.replicate x.1 false :=
    (PolyTime.map (f := fun (_ : ℕ × ℕ) (_ : ℕ) => false) (by fun_prop)
      (PolyTime.range (n := fun x : ℕ × ℕ => x.1) (by fun_prop))).congr fun x => by
        simp [List.map_const']
  exact PolyTime.odometer (f := fun _ => FoldTools.incBits)
    (s := fun x : ℕ × ℕ => List.replicate x.1 false) (N := fun x => x.2)
    (PolyTime.comp (g := fun p : (ℕ × ℕ) × List Bool => p.2) incBits_polyTime
      (PolyTime.snd PolyTime.id')) hrep (by fun_prop)
    ⟨cBL, 1, fun x i _ => by
      rw [pow_one]
      refine (hBL _).trans (Nat.mul_le_mul_left _ ?_)
      rw [(FoldTools.iterate_incBits x.1 i).1]
      have : x.1 ≤ codeLen x := (le_codeLen_nat x.1).trans (codeLen_fst_le x.1 x.2)
      omega⟩

end Instance

end TC0SubExp
