import TC0SubExp.ArithImpl.AddDefs
import TC0SubExp.Arith.Sanity
import TC0SubExp.Proof.Substitution

/-!
# The addition family: semantics, depth and size (I0 and I1 for addition)

Theorem module on the definitions of `TC0SubExp.ArithImpl.AddDefs`. Everything here is ordinary
mathematics about the truth values, the depths and the sizes of the formula families; no PTK
derivation occurs.

## Semantics

* Boolean blocks: `eval_xor3`, `eval_maj3`, `eval_mux`, `eval_biff`.
* Values of bit sequences: `BitSeq.val_lt`, `BitSeq.testBit_val` (the bridge to `Nat.testBit`),
  `BitSeq.val_congr`, `BitSeq.val_eq_sum`, `BitSeq.val_zero`, `BitSeq.val_bnot`.
* The carry: `eval_carry_iff` (the lookahead formula), **`eval_carry_succ`** (the semantic
  carry recurrence `C_{i+1} = maj(X_i, Y_i, C_i)`), `eval_carry`
  (`C_i` is true iff `val^i X + val^i Y ≥ 2^i`).
* Addition: `val_uadd` (`val^n (X + Y) + 2^n [C_n] = val^n X + val^n Y`), `val_uadd_of_lt`.
* Subtraction and comparison: `eval_borrow_succ`, `eval_borrow` (`B_i` is true iff
  `val^i X < val^i Y`), `val_usub` (`val^n (X - Y) + val^n Y = val^n X + 2^n [B_n]`),
  `val_usub_of_le`, `eval_ult`, `eval_ule`, `eval_ueq`.
* Signed layer: `val_magSeq`, `val_posPart`, `val_negPart`, `val_eq_posPart_sub_negPart`;
  `val_normI`, `isCan_normI` (the normal form of `P - N` has value `p - n` and is canonical);
  **`val_addI`, `isCan_addI`** (signed addition of arbitrary interfaces, all assignments) and
  the two I1 fields **`val_addTemplate`, `isCan_addTemplate`**.

## Syntax

* Substitution commutes with every construction (`subst_carry`, …, `addI_subst`), hence
  **`addOf_eq_addI`**: for the completed templates, `Add(x, y)` of `TC0SubExp.Defs.Arith` *is*
  `addI x y`, for arbitrary interfaces. Padding does not change the parts
  (`magSeq_pad`, `posPart_pad`, `negPart_pad`).
* Locality (`carry_congr`, `uadd_congr`, `borrow_congr`, `usub_congr`): the formula at
  position `i` depends on the positions `≤ i` of the operands only.
* Depth: `depth_carry_le` (`+3`), `depth_uadd_le` (`+7`), `depth_borrow_le` (`+4`),
  `depth_usub_le` (`+8`), `depth_normI_le` (`+10`), `depth_addI_le` (`+19`) and the I0 field
  **`depth_addTemplate_le`** (`≤ 19`).
* Size: `size_carry_le`, `size_uadd_le` (`≤ 12 (M+1) (i+1)²`), `size_usub_le`,
  `size_normI_le` (`≤ 30 (M+1) (W+1)³`), `size_addI_le` and the I0 field
  **`size_addTemplate_le`** (`≤ 1830 (B+2)⁵`, hence `≤ 444690 B⁵` for `B ≥ 1`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u v

open Formula

variable {V : Type u} {W : Type v}

/-! ### Boolean building blocks -/

@[blueprint "lem:arith-add-eval-xor3"
  (statement := /-- $\sigma(a\oplus b\oplus c)$ is the sum modulo $2$ of the truth values of
    $a,b,c$. -/)]
theorem eval_xor3 (σ : V → Bool) (a b c : Formula V) :
    (xor3 a b c).eval σ = xor (xor (a.eval σ) (b.eval σ)) (c.eval σ) := by
  cases ha : a.eval σ <;> cases hb : b.eval σ <;> cases hc : c.eval σ <;>
    simp [xor3, ha, hb, hc]

@[blueprint "lem:arith-add-eval-maj3"
  (statement := /-- $\sigma(\mathrm{maj}(a,b,c))$ is true iff at least two of $a,b,c$ are true
    under $\sigma$. -/)]
theorem eval_maj3 (σ : V → Bool) (a b c : Formula V) :
    (maj3 a b c).eval σ =
      ((a.eval σ && b.eval σ) || (a.eval σ && c.eval σ) || (b.eval σ && c.eval σ)) := by
  cases ha : a.eval σ <;> cases hb : b.eval σ <;> cases hc : c.eval σ <;>
    simp [maj3, ha, hb, hc]

@[blueprint "lem:arith-add-eval-mux"
  (statement := /-- $\sigma(\mathrm{mux}(c;a,b))$ is $\sigma(a)$ if $\sigma(c)$ is true and
    $\sigma(b)$ otherwise. -/)]
theorem eval_mux (σ : V → Bool) (c a b : Formula V) :
    (mux c a b).eval σ = if c.eval σ = true then a.eval σ else b.eval σ := by
  cases ha : a.eval σ <;> cases hb : b.eval σ <;> cases hc : c.eval σ <;>
    simp [mux, ha, hb, hc]

@[blueprint "lem:arith-add-eval-biff"
  (statement := /-- The equivalence formula of $a,b$ is true under $\sigma$ iff $a$ and $b$
    have the same truth value. -/)]
theorem eval_biff (σ : V → Bool) (a b : Formula V) :
    (biff a b).eval σ = decide (a.eval σ = b.eval σ) := by
  cases ha : a.eval σ <;> cases hb : b.eval σ <;> simp [biff, ha, hb]

/-! ### Values of bit sequences -/

namespace BitSeq

@[simp, blueprint "aux:arithimpl-add-val-zero-bits"
  (statement := /-- $\mathrm{val}^0_\sigma(X)=0$. -/)]
theorem val_zero_bits (σ : V → Bool) (X : BitSeq V) : BitSeq.val σ X 0 = 0 := rfl

@[simp, blueprint "aux:arithimpl-add-val-succ"
  (statement := /-- $\mathrm{val}^{n+1}_\sigma(X)=\mathrm{val}^n_\sigma(X)+2^n\sigma(X_n)$. -/)]
theorem val_succ (σ : V → Bool) (X : BitSeq V) (n : ℕ) :
    BitSeq.val σ X (n + 1) = BitSeq.val σ X n + 2 ^ n * ((X n).eval σ).toNat := rfl

@[blueprint "lem:arith-add-val-lt"
  (statement := /-- $\mathrm{val}^n_\sigma(X)<2^n$. -/)]
theorem val_lt (σ : V → Bool) (X : BitSeq V) (n : ℕ) : BitSeq.val σ X n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [val_succ, pow_succ]
    cases (X n).eval σ <;> simp <;> omega

@[blueprint "lem:arith-add-val-congr"
  (statement := /-- The value of the first $n$ bits depends on the truth values of the first
    $n$ bits only: if $\sigma(X_i)=\tau(Y_i)$ for all $i<n$ then
    $\mathrm{val}^n_\sigma(X)=\mathrm{val}^n_\tau(Y)$. -/)]
theorem val_congr {σ : V → Bool} {τ : W → Bool} {X : BitSeq V} {Y : BitSeq W} {n : ℕ}
    (h : ∀ i < n, (X i).eval σ = (Y i).eval τ) : BitSeq.val σ X n = BitSeq.val τ Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [val_succ, val_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

@[blueprint "lem:arith-add-val-eq-sum"
  (statement := /-- $\mathrm{val}^n_\sigma(X)=\sum_{i<n}2^i\sigma(X_i)$. -/)]
theorem val_eq_sum (σ : V → Bool) (X : BitSeq V) (n : ℕ) :
    BitSeq.val σ X n = ∑ i ∈ Finset.range n, 2 ^ i * ((X i).eval σ).toNat := by
  induction n with
  | zero => simp
  | succ n ih => rw [val_succ, Finset.sum_range_succ, ih]

@[blueprint "lem:arith-add-testbit-val"
  (statement := /-- \emph{Bridge to binary digits.} The $i$-th binary digit of
    $\mathrm{val}^n_\sigma(X)$ is $\sigma(X_i)$ for $i<n$ and $0$ for $i\ge n$. -/)]
theorem testBit_val (σ : V → Bool) (X : BitSeq V) (n i : ℕ) :
    (BitSeq.val σ X n).testBit i = (decide (i < n) && (X i).eval σ) := by
  have h : BitSeq.val σ X n = Nat.ofBits fun i : Fin n => (X i).eval σ := by
    rw [val_eq_sum, ← Interface.sum_two_pow_mul_toNat,
      ← Fin.sum_univ_eq_sum_range (fun i => 2 ^ i * ((X i).eval σ).toNat) n]
  rw [h, Nat.testBit_ofBits]
  by_cases hi : i < n <;> simp [hi]

@[blueprint "lem:arith-add-val-zero"
  (statement := /-- $\mathrm{val}^n_\sigma(\underline0)=0$. -/)]
theorem val_zero (σ : V → Bool) (n : ℕ) : BitSeq.val σ (BitSeq.zero : BitSeq V) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, BitSeq.zero]

@[blueprint "lem:arith-add-val-subst"
  (statement := /-- $\mathrm{val}^n_\sigma(X\theta)=\mathrm{val}^n_{\sigma_\theta}(X)$ with
    $\sigma_\theta(v)=\sigma(\theta(v))$. -/)]
theorem val_subst (σ : W → Bool) (θ : V → Formula W) (X : BitSeq V) (n : ℕ) :
    BitSeq.val σ (BitSeq.subst θ X) n = BitSeq.val (fun v => (θ v).eval σ) X n :=
  val_congr fun i _ => Formula.eval_subst σ θ (X i)

end BitSeq

@[blueprint "lem:arith-add-val-bnot"
  (statement := /-- $\mathrm{val}^n_\sigma(\overline X)+\mathrm{val}^n_\sigma(X)+1=2^n$. -/)]
theorem val_bnot (σ : V → Bool) (X : BitSeq V) (n : ℕ) :
    BitSeq.val σ (bnot X) n + BitSeq.val σ X n + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [BitSeq.val_succ, BitSeq.val_succ, pow_succ]
    cases hb : (X n).eval σ <;> simp [bnot, hb] <;> omega

/-! ### The carry -/

@[blueprint "aux:arithimpl-add-eval-carryterm"
  (statement := /-- The $j$-th carry term of $C_i(X,Y)$ is true under $\sigma$ iff $X_j$ and
    $Y_j$ are true and $X_k\vee Y_k$ is true for all $j<k<i$. -/)]
theorem eval_carryTerm (σ : V → Bool) (X Y : BitSeq V) (i j : ℕ) :
    (carryTerm X Y i j).eval σ =
      ((X j).eval σ && ((Y j).eval σ &&
        (List.range' (j + 1) (i - (j + 1))).all fun k => (X k).eval σ || (Y k).eval σ)) := by
  rw [carryTerm, Formula.eval_and]
  simp [List.all_map, Function.comp_def]

@[blueprint "aux:arithimpl-add-eval-carryterm-succ"
  (statement := /-- For $j<i$: the $j$-th carry term of $C_{i+1}$ is true iff the $j$-th carry
    term of $C_i$ and $X_i\vee Y_i$ are true. -/)]
theorem eval_carryTerm_succ_of_lt (σ : V → Bool) (X Y : BitSeq V) {i j : ℕ} (h : j < i) :
    (carryTerm X Y (i + 1) j).eval σ =
      ((carryTerm X Y i j).eval σ && ((X i).eval σ || (Y i).eval σ)) := by
  have hr : i + 1 - (j + 1) = (i - (j + 1)) + 1 := by omega
  have hi : j + 1 + (i - (j + 1)) = i := by omega
  rw [eval_carryTerm, eval_carryTerm, hr, List.range'_concat]
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, one_mul, hi]
  cases (X j).eval σ <;> cases (Y j).eval σ <;> simp

@[blueprint "aux:arithimpl-add-eval-carryterm-self"
  (statement := /-- The $i$-th carry term of $C_{i+1}$ is $X_i\wedge Y_i$. -/)]
theorem eval_carryTerm_self (σ : V → Bool) (X Y : BitSeq V) (i : ℕ) :
    (carryTerm X Y (i + 1) i).eval σ = ((X i).eval σ && (Y i).eval σ) := by
  rw [eval_carryTerm]
  simp

@[simp, blueprint "aux:arithimpl-add-eval-carry-zero"
  (statement := /-- $C_0(X,Y)=\bot$: there is no carry into position $0$. -/)]
theorem eval_carry_zero (σ : V → Bool) (X Y : BitSeq V) : (carry X Y 0).eval σ = false := by
  simp [carry]

@[blueprint "lem:arith-add-eval-carry-succ"
  (statement := /-- \emph{The carry recurrence, semantically.} Under every assignment
    $C_{i+1}(X,Y)$ has the truth value of $\mathrm{maj}(X_i,Y_i,C_i(X,Y))$. -/)]
theorem eval_carry_succ (σ : V → Bool) (X Y : BitSeq V) (i : ℕ) :
    (carry X Y (i + 1)).eval σ = (maj3 (X i) (Y i) (carry X Y i)).eval σ := by
  have h1 : (carry X Y (i + 1)).eval σ =
      (((carry X Y i).eval σ && ((X i).eval σ || (Y i).eval σ)) ||
        ((X i).eval σ && (Y i).eval σ)) := by
    rw [carry, carry, Formula.eval_or, Formula.eval_or, List.range_succ, List.map_append,
      List.any_append]
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false,
      eval_carryTerm_self, List.any_map, Function.comp_def]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨j, hj, hjt⟩
      rw [eval_carryTerm_succ_of_lt σ X Y hj, Bool.and_eq_true] at hjt
      exact ⟨⟨j, hj, hjt.1⟩, hjt.2⟩
    · rintro ⟨⟨j, hj, hjt⟩, hp⟩
      exact ⟨j, hj, by rw [eval_carryTerm_succ_of_lt σ X Y hj, hjt, hp]; rfl⟩
  rw [h1, eval_maj3]
  cases (X i).eval σ <;> cases (Y i).eval σ <;> cases (carry X Y i).eval σ <;> rfl

@[blueprint "lem:arith-add-eval-carry-iff"
  (statement := /-- $C_i(X,Y)$ is true under $\sigma$ iff there is $j<i$ such that $X_j$ and
    $Y_j$ are true and $X_k\vee Y_k$ is true for all $j<k<i$ (the lookahead formula). -/)]
theorem eval_carry_iff (σ : V → Bool) (X Y : BitSeq V) (i : ℕ) :
    (carry X Y i).eval σ = true ↔
      ∃ j < i, (X j).eval σ = true ∧ (Y j).eval σ = true ∧
        ∀ k, j < k → k < i → ((X k).eval σ = true ∨ (Y k).eval σ = true) := by
  rw [carry, Formula.eval_or]
  simp only [List.any_map, Function.comp_def, List.any_eq_true, List.mem_range, eval_carryTerm,
    Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true]
  constructor
  · rintro ⟨j, hj, hx, hy, hall⟩
    exact ⟨j, hj, hx, hy, fun k hjk hki => hall k ⟨hjk, by omega⟩⟩
  · rintro ⟨j, hj, hx, hy, hall⟩
    exact ⟨j, hj, hx, hy, fun k hk => hall k hk.1 (by omega)⟩

@[blueprint "lem:arith-add-eval-carry"
  (statement := /-- \emph{The carry is the overflow of the low bits:} $C_i(X,Y)$ is true under
    $\sigma$ iff $\mathrm{val}^i_\sigma(X)+\mathrm{val}^i_\sigma(Y)\ge2^i$. -/)]
theorem eval_carry (σ : V → Bool) (X Y : BitSeq V) (i : ℕ) :
    (carry X Y i).eval σ = decide (2 ^ i ≤ BitSeq.val σ X i + BitSeq.val σ Y i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hx := BitSeq.val_lt σ X i
    have hy := BitSeq.val_lt σ Y i
    rw [eval_carry_succ, eval_maj3, ih, BitSeq.val_succ, BitSeq.val_succ, pow_succ]
    generalize 2 ^ i = p at *
    rw [Bool.eq_iff_iff]
    cases (X i).eval σ <;> cases (Y i).eval σ <;> simp <;> omega

@[blueprint "lem:arith-add-val-uadd"
  (statement := /-- \emph{Value of the unsigned sum.} For all $n$:
    $\mathrm{val}^n_\sigma(X+Y)+2^n\,\sigma(C_n(X,Y))=\mathrm{val}^n_\sigma(X)+
    \mathrm{val}^n_\sigma(Y)$; that is, the first $n$ bits of $X+Y$ are the sum modulo $2^n$
    and $C_n$ is the carry out. -/)]
theorem val_uadd (σ : V → Bool) (X Y : BitSeq V) (n : ℕ) :
    BitSeq.val σ (uadd X Y) n + 2 ^ n * ((carry X Y n).eval σ).toNat =
      BitSeq.val σ X n + BitSeq.val σ Y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [BitSeq.val_succ, BitSeq.val_succ, BitSeq.val_succ, eval_carry_succ, eval_maj3, pow_succ]
    have hs : ((uadd X Y) n).eval σ =
        xor (xor ((X n).eval σ) ((Y n).eval σ)) ((carry X Y n).eval σ) := eval_xor3 σ _ _ _
    rw [hs]
    generalize 2 ^ n = p at *
    cases (X n).eval σ <;> cases (Y n).eval σ <;> cases hc : (carry X Y n).eval σ <;>
      simp [hc] at ih ⊢ <;> omega

@[blueprint "lem:arith-add-val-uadd-of-lt"
  (statement := /-- If $\mathrm{val}^n_\sigma(X)+\mathrm{val}^n_\sigma(Y)<2^n$ then
    $\mathrm{val}^n_\sigma(X+Y)=\mathrm{val}^n_\sigma(X)+\mathrm{val}^n_\sigma(Y)$ (no
    overflow). -/)]
theorem val_uadd_of_lt (σ : V → Bool) (X Y : BitSeq V) (n : ℕ)
    (h : BitSeq.val σ X n + BitSeq.val σ Y n < 2 ^ n) :
    BitSeq.val σ (uadd X Y) n = BitSeq.val σ X n + BitSeq.val σ Y n := by
  have key := val_uadd σ X Y n
  have hc : (carry X Y n).eval σ = false := by
    rw [eval_carry]
    simpa using h
  simpa [hc] using key

/-! ### Subtraction and comparison -/

@[blueprint "lem:arith-add-eval-borrow-succ"
  (statement := /-- \emph{The borrow recurrence, semantically.} $B_{i+1}(X,Y)$ has the truth
    value of $\mathrm{maj}(\neg X_i,Y_i,B_i(X,Y))$. -/)]
theorem eval_borrow_succ (σ : V → Bool) (X Y : BitSeq V) (i : ℕ) :
    (borrow X Y (i + 1)).eval σ = (maj3 (neg (X i)) (Y i) (borrow X Y i)).eval σ :=
  eval_carry_succ σ (bnot X) Y i

@[blueprint "lem:arith-add-eval-borrow"
  (statement := /-- \emph{The borrow is the comparison of the low bits:} $B_i(X,Y)$ is true
    under $\sigma$ iff $\mathrm{val}^i_\sigma(X)<\mathrm{val}^i_\sigma(Y)$. -/)]
theorem eval_borrow (σ : V → Bool) (X Y : BitSeq V) (i : ℕ) :
    (borrow X Y i).eval σ = decide (BitSeq.val σ X i < BitSeq.val σ Y i) := by
  have h := val_bnot σ X i
  have hx := BitSeq.val_lt σ X i
  rw [borrow, eval_carry, decide_eq_decide]
  omega

@[blueprint "lem:arith-add-val-usub"
  (statement := /-- \emph{Value of the difference.} For all $n$:
    $\mathrm{val}^n_\sigma(X-Y)+\mathrm{val}^n_\sigma(Y)=\mathrm{val}^n_\sigma(X)+
    2^n\,\sigma(B_n(X,Y))$; that is, the first $n$ bits of $X-Y$ are the difference modulo
    $2^n$. -/)]
theorem val_usub (σ : V → Bool) (X Y : BitSeq V) (n : ℕ) :
    BitSeq.val σ (usub X Y) n + BitSeq.val σ Y n =
      BitSeq.val σ X n + 2 ^ n * ((borrow X Y n).eval σ).toNat := by
  induction n with
  | zero => simp [borrow]
  | succ n ih =>
    rw [BitSeq.val_succ, BitSeq.val_succ, BitSeq.val_succ, eval_borrow_succ, eval_maj3,
      pow_succ]
    have hs : ((usub X Y) n).eval σ =
        xor (xor ((X n).eval σ) ((Y n).eval σ)) ((borrow X Y n).eval σ) := eval_xor3 σ _ _ _
    rw [hs, Formula.eval_neg]
    generalize 2 ^ n = p at *
    cases (X n).eval σ <;> cases (Y n).eval σ <;> cases hc : (borrow X Y n).eval σ <;>
      simp [hc] at ih ⊢ <;> omega

@[blueprint "lem:arith-add-val-usub-of-le"
  (statement := /-- \emph{Truncated subtraction.} If
    $\mathrm{val}^n_\sigma(Y)\le\mathrm{val}^n_\sigma(X)$ then
    $\mathrm{val}^n_\sigma(X-Y)=\mathrm{val}^n_\sigma(X)-\mathrm{val}^n_\sigma(Y)$. -/)]
theorem val_usub_of_le (σ : V → Bool) (X Y : BitSeq V) (n : ℕ)
    (h : BitSeq.val σ Y n ≤ BitSeq.val σ X n) :
    BitSeq.val σ (usub X Y) n = BitSeq.val σ X n - BitSeq.val σ Y n := by
  have key := val_usub σ X Y n
  have hb : (borrow X Y n).eval σ = false := by
    rw [eval_borrow]
    simpa using h
  rw [hb] at key
  simp only [Bool.toNat_false, mul_zero, add_zero] at key
  omega

@[blueprint "lem:arith-add-eval-ult"
  (statement := /-- $X<_nY$ is true under $\sigma$ iff
    $\mathrm{val}^n_\sigma(X)<\mathrm{val}^n_\sigma(Y)$. -/)]
theorem eval_ult (σ : V → Bool) (X Y : BitSeq V) (n : ℕ) :
    (ult X Y n).eval σ = decide (BitSeq.val σ X n < BitSeq.val σ Y n) :=
  eval_borrow σ X Y n

@[blueprint "lem:arith-add-eval-ule"
  (statement := /-- $X\le_nY$ is true under $\sigma$ iff
    $\mathrm{val}^n_\sigma(X)\le\mathrm{val}^n_\sigma(Y)$. -/)]
theorem eval_ule (σ : V → Bool) (X Y : BitSeq V) (n : ℕ) :
    (ule X Y n).eval σ = decide (BitSeq.val σ X n ≤ BitSeq.val σ Y n) := by
  rw [ule, Formula.eval_neg, eval_ult, ← decide_not, decide_eq_decide]
  omega

@[blueprint "lem:arith-add-eval-ueq"
  (statement := /-- $X=_nY$ is true under $\sigma$ iff
    $\mathrm{val}^n_\sigma(X)=\mathrm{val}^n_\sigma(Y)$ (uniqueness of the binary
    representation). -/)]
theorem eval_ueq (σ : V → Bool) (X Y : BitSeq V) (n : ℕ) :
    (ueq X Y n).eval σ = decide (BitSeq.val σ X n = BitSeq.val σ Y n) := by
  rw [ueq, Formula.eval_and, Bool.eq_iff_iff]
  simp only [List.all_map, Function.comp_def, eval_biff, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · intro h
    exact BitSeq.val_congr h
  · intro h i hi
    have := congrArg (fun m => m.testBit i) h
    simpa [BitSeq.testBit_val, hi] using this

/-! ### The signed layer: positive and negative parts, normal forms, addition -/

section Signed

variable {B : ℕ}

@[blueprint "aux:arithimpl-add-magseq-lt"
  (statement := /-- Below the width the magnitude sequence of $x$ is $x_i$. -/)]
theorem magSeq_of_lt (x : Interface V B) {i : ℕ} (h : i < B) : magSeq x i = x.mag ⟨i, h⟩ := by
  simp [magSeq, h]

@[blueprint "aux:arithimpl-add-magseq-le"
  (statement := /-- At and above the width the magnitude sequence of $x$ is $\bot$. -/)]
theorem magSeq_of_le (x : Interface V B) {i : ℕ} (h : B ≤ i) : magSeq x i = Formula.bot := by
  simp [magSeq, Nat.not_lt.2 h]

@[blueprint "lem:arith-add-val-magseq"
  (statement := /-- For $n\ge B$ the first $n$ bits of the magnitude sequence of a
    $B$-interface $x$ have the value $\sum_{i<B}2^i\sigma(x_i)$, the magnitude of $x$. -/)]
theorem val_magSeq (σ : V → Bool) (x : Interface V B) {n : ℕ} (h : B ≤ n) :
    BitSeq.val σ (magSeq x) n = x.magVal σ := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [BitSeq.val_eq_sum, Interface.magVal,
      ← Fin.sum_univ_eq_sum_range (fun i => 2 ^ i * ((magSeq x i).eval σ).toNat) B]
    exact Finset.sum_congr rfl fun i _ => by rw [magSeq_of_lt x i.isLt]
  | succ n hn ih =>
    rw [BitSeq.val_succ, ih, magSeq_of_le x hn]
    simp

@[blueprint "aux:arithimpl-add-eval-pospart"
  (statement := /-- $\sigma(x^+_i)=\neg\sigma(x^\pm)\wedge\sigma(x_i)$. -/)]
theorem eval_posPart (σ : V → Bool) (x : Interface V B) (i : ℕ) :
    (posPart x i).eval σ = (!(x.sign.eval σ) && (magSeq x i).eval σ) := by
  cases hs : x.sign.eval σ <;> cases hm : (magSeq x i).eval σ <;> simp [posPart, hs, hm]

@[blueprint "aux:arithimpl-add-eval-negpart"
  (statement := /-- $\sigma(x^-_i)=\sigma(x^\pm)\wedge\sigma(x_i)$. -/)]
theorem eval_negPart (σ : V → Bool) (x : Interface V B) (i : ℕ) :
    (negPart x i).eval σ = (x.sign.eval σ && (magSeq x i).eval σ) := by
  cases hs : x.sign.eval σ <;> cases hm : (magSeq x i).eval σ <;> simp [negPart, hs, hm]

@[blueprint "lem:arith-add-val-pospart"
  (statement := /-- The first $n$ bits of the positive part $x^+$ have the value $0$ if the
    sign bit of $x$ is true and the value of the first $n$ bits of the magnitude
    otherwise. -/)]
theorem val_posPart (σ : V → Bool) (x : Interface V B) (n : ℕ) :
    BitSeq.val σ (posPart x) n =
      if x.sign.eval σ = true then 0 else BitSeq.val σ (magSeq x) n := by
  cases hs : x.sign.eval σ
  · simp only [Bool.false_eq_true, ite_false]
    exact BitSeq.val_congr fun i _ => by rw [eval_posPart, hs]; rfl
  · simp only [ite_true]
    rw [← BitSeq.val_zero σ n]
    exact BitSeq.val_congr fun i _ => by rw [eval_posPart, hs]; rfl

@[blueprint "lem:arith-add-val-negpart"
  (statement := /-- The first $n$ bits of the negative part $x^-$ have the value of the first
    $n$ bits of the magnitude if the sign bit of $x$ is true and the value $0$ otherwise. -/)]
theorem val_negPart (σ : V → Bool) (x : Interface V B) (n : ℕ) :
    BitSeq.val σ (negPart x) n =
      if x.sign.eval σ = true then BitSeq.val σ (magSeq x) n else 0 := by
  cases hs : x.sign.eval σ
  · simp only [Bool.false_eq_true, ite_false]
    rw [← BitSeq.val_zero σ n]
    exact BitSeq.val_congr fun i _ => by rw [eval_negPart, hs]; rfl
  · simp only [ite_true]
    exact BitSeq.val_congr fun i _ => by rw [eval_negPart, hs]; rfl

@[blueprint "lem:arith-add-val-parts"
  (statement := /-- For a $B$-interface $x$, every $n\ge B$ and every assignment (also when $x$
    is a negative zero):
    $\mathrm{val}_\sigma(x)=\mathrm{val}^n_\sigma(x^+)-\mathrm{val}^n_\sigma(x^-)$. -/)]
theorem val_eq_posPart_sub_negPart (σ : V → Bool) (x : Interface V B) {n : ℕ} (h : B ≤ n) :
    x.val σ = (BitSeq.val σ (posPart x) n : ℤ) - (BitSeq.val σ (negPart x) n : ℤ) := by
  rw [val_posPart, val_negPart, val_magSeq σ x h, Interface.val_eq_ite]
  cases x.sign.eval σ <;> simp

@[blueprint "lem:arith-add-magval-normi"
  (statement := /-- With $p=\mathrm{val}^W_\sigma(P)$ and $n=\mathrm{val}^W_\sigma(N)$, the
    magnitude of $\mathrm{norm}_W(P,N)$ under $\sigma$ is $n-p$ if $p<n$ and $p-n$
    otherwise. -/)]
theorem magVal_normI (σ : V → Bool) (P N : BitSeq V) (W : ℕ) :
    (normI P N W).magVal σ =
      if BitSeq.val σ P W < BitSeq.val σ N W then BitSeq.val σ N W - BitSeq.val σ P W
      else BitSeq.val σ P W - BitSeq.val σ N W := by
  have h1 : (normI P N W).magVal σ =
      BitSeq.val σ (fun i => mux (ult P N W) (usub N P i) (usub P N i)) W := by
    rw [BitSeq.val_eq_sum, Interface.magVal,
      ← Fin.sum_univ_eq_sum_range
        (fun i => 2 ^ i * ((mux (ult P N W) (usub N P i) (usub P N i)).eval σ).toNat) W]
    rfl
  rw [h1]
  by_cases h : BitSeq.val σ P W < BitSeq.val σ N W
  · have e : BitSeq.val σ (fun i => mux (ult P N W) (usub N P i) (usub P N i)) W =
        BitSeq.val σ (usub N P) W :=
      BitSeq.val_congr fun i _ => by rw [eval_mux, eval_ult]; simp [h]
    rw [e, val_usub_of_le σ N P W h.le]
    simp [h]
  · have e : BitSeq.val σ (fun i => mux (ult P N W) (usub N P i) (usub P N i)) W =
        BitSeq.val σ (usub P N) W :=
      BitSeq.val_congr fun i _ => by rw [eval_mux, eval_ult]; simp [h]
    rw [e, val_usub_of_le σ P N W (not_lt.1 h)]
    simp [h]

@[blueprint "lem:arith-add-val-normi"
  (statement := /-- \emph{Value of the normal form.} Under every assignment,
    $\mathrm{val}_\sigma(\mathrm{norm}_W(P,N))=\mathrm{val}^W_\sigma(P)-\mathrm{val}^W_\sigma(N)$
    (an integer). -/)]
theorem val_normI (σ : V → Bool) (P N : BitSeq V) (W : ℕ) :
    (normI P N W).val σ = (BitSeq.val σ P W : ℤ) - (BitSeq.val σ N W : ℤ) := by
  have hs : (normI P N W).sign.eval σ = decide (BitSeq.val σ P W < BitSeq.val σ N W) :=
    eval_ult σ P N W
  rw [Interface.val_eq_ite, magVal_normI, hs]
  by_cases h : BitSeq.val σ P W < BitSeq.val σ N W
  · simp only [h, decide_true, ite_true]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    omega

@[blueprint "lem:arith-add-iscan-normi"
  (statement := /-- \emph{The normal form is canonical} under every assignment, for all bit
    sequences $P,N$: if its sign bit is true then $\mathrm{val}^W_\sigma(P)<
    \mathrm{val}^W_\sigma(N)$, so its magnitude is not $0$. -/)]
theorem isCan_normI (σ : V → Bool) (P N : BitSeq V) (W : ℕ) : (normI P N W).IsCan σ := by
  have hs : (normI P N W).sign.eval σ = decide (BitSeq.val σ P W < BitSeq.val σ N W) :=
    eval_ult σ P N W
  rw [Interface.isCan_iff, magVal_normI, hs]
  by_cases h : BitSeq.val σ P W < BitSeq.val σ N W
  · simp only [h, ite_true]
    omega
  · simp [h]

@[blueprint "lem:arith-add-val-addi"
  (statement := /-- \emph{I1 for signed addition, arbitrary operands.} For $B$-interfaces
    $x,y$ over any variables and every assignment $\sigma$ (also when $x$ or $y$ is a negative
    zero): $\mathrm{val}_\sigma(\mathsf{Add}(x,y))=\mathrm{val}_\sigma(x)+
    \mathrm{val}_\sigma(y)$. -/)]
theorem val_addI (σ : V → Bool) (x y : Interface V B) :
    (addI x y).val σ = x.val σ + y.val σ := by
  have hx := x.magVal_lt σ
  have hy := y.magVal_lt σ
  have hB := Nat.le_succ B
  have hp : BitSeq.val σ (uadd (posPart x) (posPart y)) (B + 1) =
      BitSeq.val σ (posPart x) (B + 1) + BitSeq.val σ (posPart y) (B + 1) := by
    apply val_uadd_of_lt
    rw [val_posPart, val_posPart, val_magSeq σ x hB, val_magSeq σ y hB, pow_succ]
    split_ifs <;> omega
  have hn : BitSeq.val σ (uadd (negPart x) (negPart y)) (B + 1) =
      BitSeq.val σ (negPart x) (B + 1) + BitSeq.val σ (negPart y) (B + 1) := by
    apply val_uadd_of_lt
    rw [val_negPart, val_negPart, val_magSeq σ x hB, val_magSeq σ y hB, pow_succ]
    split_ifs <;> omega
  rw [addI, val_normI, hp, hn, val_eq_posPart_sub_negPart σ x hB,
    val_eq_posPart_sub_negPart σ y hB]
  push_cast
  ring

@[blueprint "lem:arith-add-iscan-addi"
  (statement := /-- \emph{I1 for signed addition, canonicity.} $\mathsf{Add}(x,y)$ is canonical
    under every assignment, for all interfaces $x,y$. -/)]
theorem isCan_addI (σ : V → Bool) (x y : Interface V B) : (addI x y).IsCan σ :=
  isCan_normI σ _ _ _

end Signed

@[blueprint "lem:arith-add-val-template"
  (statement := /-- \emph{I1 for the addition template (value).} For every width $B$ and every
    assignment $\sigma$ of the formal input bits:
    $\mathrm{val}_\sigma(\mathsf{Add}_B)=\mathrm{val}_\sigma(x)+\mathrm{val}_\sigma(y)$. -/)]
theorem val_addTemplate (B : ℕ) (σ : ArithVar 2 B → Bool) :
    (addTemplate B).val σ = (ArithVar.input 0).val σ + (ArithVar.input 1).val σ :=
  val_addI σ _ _

@[blueprint "lem:arith-add-iscan-template"
  (statement := /-- \emph{I1 for the addition template (canonicity).} $\mathsf{Add}_B$ is
    canonical under every assignment of the formal input bits. -/)]
theorem isCan_addTemplate (B : ℕ) (σ : ArithVar 2 B → Bool) : (addTemplate B).IsCan σ :=
  isCan_addI σ _ _

/-! ### Substitution and padding -/

@[simp, blueprint "aux:arithimpl-add-subst-xor3"
  (statement := /-- $(a\oplus b\oplus c)\theta=a\theta\oplus b\theta\oplus c\theta$. -/)]
theorem subst_xor3 (θ : V → Formula W) (a b c : Formula V) :
    (xor3 a b c).subst θ = xor3 (a.subst θ) (b.subst θ) (c.subst θ) := by
  simp [xor3]

@[simp, blueprint "aux:arithimpl-add-subst-maj3"
  (statement := /-- $\mathrm{maj}(a,b,c)\theta=\mathrm{maj}(a\theta,b\theta,c\theta)$. -/)]
theorem subst_maj3 (θ : V → Formula W) (a b c : Formula V) :
    (maj3 a b c).subst θ = maj3 (a.subst θ) (b.subst θ) (c.subst θ) := by
  simp [maj3]

@[simp, blueprint "aux:arithimpl-add-subst-mux"
  (statement := /-- $\mathrm{mux}(c;a,b)\theta=\mathrm{mux}(c\theta;a\theta,b\theta)$. -/)]
theorem subst_mux (θ : V → Formula W) (c a b : Formula V) :
    (mux c a b).subst θ = mux (c.subst θ) (a.subst θ) (b.subst θ) := by
  simp [mux]

@[simp, blueprint "aux:arithimpl-add-subst-carryterm"
  (statement := /-- A carry term of $X\theta,Y\theta$ is the carry term of $X,Y$ with $\theta$
    applied. -/)]
theorem subst_carryTerm (θ : V → Formula W) (X Y : BitSeq V) (i j : ℕ) :
    (carryTerm X Y i j).subst θ = carryTerm (BitSeq.subst θ X) (BitSeq.subst θ Y) i j := by
  simp [carryTerm, BitSeq.subst, List.map_map, Function.comp_def]

@[simp, blueprint "aux:arithimpl-add-subst-carry"
  (statement := /-- $C_i(X,Y)\theta=C_i(X\theta,Y\theta)$. -/)]
theorem subst_carry (θ : V → Formula W) (X Y : BitSeq V) (i : ℕ) :
    (carry X Y i).subst θ = carry (BitSeq.subst θ X) (BitSeq.subst θ Y) i := by
  simp [carry, List.map_map, Function.comp_def]

@[simp, blueprint "aux:arithimpl-add-subst-uadd"
  (statement := /-- $(X+Y)\theta=X\theta+Y\theta$. -/)]
theorem subst_uadd (θ : V → Formula W) (X Y : BitSeq V) :
    BitSeq.subst θ (uadd X Y) = uadd (BitSeq.subst θ X) (BitSeq.subst θ Y) := by
  funext i
  simp [uadd, BitSeq.subst]

@[simp, blueprint "aux:arithimpl-add-subst-bnot"
  (statement := /-- $\overline X\theta=\overline{X\theta}$. -/)]
theorem subst_bnot (θ : V → Formula W) (X : BitSeq V) :
    BitSeq.subst θ (bnot X) = bnot (BitSeq.subst θ X) := by
  funext i
  simp [bnot, BitSeq.subst]

@[simp, blueprint "aux:arithimpl-add-subst-borrow"
  (statement := /-- $B_i(X,Y)\theta=B_i(X\theta,Y\theta)$. -/)]
theorem subst_borrow (θ : V → Formula W) (X Y : BitSeq V) (i : ℕ) :
    (borrow X Y i).subst θ = borrow (BitSeq.subst θ X) (BitSeq.subst θ Y) i := by
  rw [borrow, subst_carry, subst_bnot, borrow]

@[simp, blueprint "aux:arithimpl-add-subst-usub"
  (statement := /-- $(X-Y)\theta=X\theta-Y\theta$. -/)]
theorem subst_usub (θ : V → Formula W) (X Y : BitSeq V) :
    BitSeq.subst θ (usub X Y) = usub (BitSeq.subst θ X) (BitSeq.subst θ Y) := by
  funext i
  simp [usub, BitSeq.subst]

@[simp, blueprint "aux:arithimpl-add-subst-ult"
  (statement := /-- $(X<_nY)\theta=(X\theta<_nY\theta)$. -/)]
theorem subst_ult (θ : V → Formula W) (X Y : BitSeq V) (n : ℕ) :
    (ult X Y n).subst θ = ult (BitSeq.subst θ X) (BitSeq.subst θ Y) n :=
  subst_borrow θ X Y n

section SignedSubst

variable {B B' : ℕ}

@[simp, blueprint "aux:arithimpl-add-subst-magseq"
  (statement := /-- The magnitude sequence of $x\theta$ is the magnitude sequence of $x$ with
    $\theta$ applied. -/)]
theorem magSeq_subst (θ : V → Formula W) (x : Interface V B) :
    magSeq (x.subst θ) = BitSeq.subst θ (magSeq x) := by
  funext i
  by_cases h : i < B <;> simp [magSeq, BitSeq.subst, Interface.subst, h]

@[simp, blueprint "aux:arithimpl-add-subst-pospart"
  (statement := /-- $(x\theta)^+=x^+\theta$. -/)]
theorem posPart_subst (θ : V → Formula W) (x : Interface V B) :
    posPart (x.subst θ) = BitSeq.subst θ (posPart x) := by
  funext i
  change Formula.and [neg (x.subst θ).sign, magSeq (x.subst θ) i] =
    (Formula.and [neg x.sign, magSeq x i]).subst θ
  rw [magSeq_subst]
  simp [BitSeq.subst, Interface.subst]

@[simp, blueprint "aux:arithimpl-add-subst-negpart"
  (statement := /-- $(x\theta)^-=x^-\theta$. -/)]
theorem negPart_subst (θ : V → Formula W) (x : Interface V B) :
    negPart (x.subst θ) = BitSeq.subst θ (negPart x) := by
  funext i
  change Formula.and [(x.subst θ).sign, magSeq (x.subst θ) i] =
    (Formula.and [x.sign, magSeq x i]).subst θ
  rw [magSeq_subst]
  simp [BitSeq.subst, Interface.subst]

@[simp, blueprint "aux:arithimpl-add-subst-normi"
  (statement := /-- $\mathrm{norm}_W(P,N)\theta=\mathrm{norm}_W(P\theta,N\theta)$. -/)]
theorem normI_subst (θ : V → Formula W) (P N : BitSeq V) (n : ℕ) :
    (normI P N n).subst θ = normI (BitSeq.subst θ P) (BitSeq.subst θ N) n := by
  ext i
  · simp [normI, Interface.subst]
  · simp only [normI, Interface.subst, subst_mux, subst_ult, ← subst_usub]
    rfl

@[simp, blueprint "lem:arith-add-subst-addi"
  (statement := /-- \emph{Signed addition commutes with substitution:}
    $\mathsf{Add}(x,y)\theta=\mathsf{Add}(x\theta,y\theta)$. -/)]
theorem addI_subst (θ : V → Formula W) (x y : Interface V B) :
    (addI x y).subst θ = addI (x.subst θ) (y.subst θ) := by
  simp [addI]

@[blueprint "lem:arith-add-addof-eq"
  (statement := /-- For the templates completed from the addition template, the composite
    expression $\mathsf{Add}(x,y)$ of the arithmetic package (the template with the bits of
    $x,y$ substituted for the formal input bits) \emph{is} the interface
    $\mathrm{norm}_{B+1}(x^++y^+,x^-+y^-)$, for arbitrary $B$-interfaces $x,y$ over any
    variables. -/)]
theorem addOf_eq_addI (x y : Interface V B) :
    (ArithTemplates.ofAdd addTemplate).addOf x y = addI x y := by
  rw [ArithTemplates.addOf]
  change (addI (ArithVar.input 0) (ArithVar.input 1)).subst (ArithVar.assign ![x, y]) = addI x y
  rw [addI_subst, ArithVar.input_subst_assign, ArithVar.input_subst_assign]
  rfl

@[simp, blueprint "aux:arithimpl-add-magseq-pad"
  (statement := /-- Padding does not change the magnitude sequence. -/)]
theorem magSeq_pad (x : Interface V B) (h : B ≤ B') : magSeq (x.pad h) = magSeq x := by
  funext i
  by_cases h1 : i < B
  · have h2 : i < B' := lt_of_lt_of_le h1 h
    simp [magSeq, Interface.pad, h1, h2]
  · by_cases h2 : i < B' <;> simp [magSeq, Interface.pad, h1, h2]

@[simp, blueprint "aux:arithimpl-add-pospart-pad"
  (statement := /-- Padding does not change the positive part: $(\mathrm{pad}\,x)^+=x^+$. -/)]
theorem posPart_pad (x : Interface V B) (h : B ≤ B') : posPart (x.pad h) = posPart x := by
  funext i
  change Formula.and [neg (x.pad h).sign, magSeq (x.pad h) i] =
    Formula.and [neg x.sign, magSeq x i]
  rw [magSeq_pad]
  rfl

@[simp, blueprint "aux:arithimpl-add-negpart-pad"
  (statement := /-- Padding does not change the negative part: $(\mathrm{pad}\,x)^-=x^-$. -/)]
theorem negPart_pad (x : Interface V B) (h : B ≤ B') : negPart (x.pad h) = negPart x := by
  funext i
  change Formula.and [(x.pad h).sign, magSeq (x.pad h) i] = Formula.and [x.sign, magSeq x i]
  rw [magSeq_pad]
  rfl

@[simp, blueprint "aux:arithimpl-add-const-zero"
  (statement := /-- All bits of the constant interface $\underline0$ are the formula
    $\bot$. -/)]
theorem const_zero_bits (B : ℕ) :
    (Interface.const B 0 : Interface V B).sign = Formula.bot ∧
      ∀ i : Fin B, (Interface.const B 0 : Interface V B).mag i = Formula.bot := by
  constructor
  · simp [Interface.const]
  · intro i
    simp [Interface.const]

end SignedSubst

/-! ### Locality: the bit at position `i` depends on the positions `≤ i` -/

@[blueprint "aux:arithimpl-add-carryterm-congr"
  (statement := /-- A carry term of $C_i(X,Y)$ depends on the bits $X_k,Y_k$, $k<i$, only. -/)]
theorem carryTerm_congr {X X' Y Y' : BitSeq V} {i j : ℕ} (hj : j < i)
    (hX : ∀ k < i, X k = X' k) (hY : ∀ k < i, Y k = Y' k) :
    carryTerm X Y i j = carryTerm X' Y' i j := by
  have h : (List.range' (j + 1) (i - (j + 1))).map (fun k => Formula.or [X k, Y k]) =
      (List.range' (j + 1) (i - (j + 1))).map (fun k => Formula.or [X' k, Y' k]) :=
    List.map_congr_left fun k hk => by
      rw [List.mem_range'_1] at hk
      rw [hX k (by omega), hY k (by omega)]
  rw [carryTerm, carryTerm, hX j hj, hY j hj, h]

@[blueprint "lem:arith-add-carry-congr"
  (statement := /-- \emph{Locality of the carry:} $C_i(X,Y)$ depends on the bits $X_k,Y_k$,
    $k<i$, only (as a formula, not only semantically). -/)]
theorem carry_congr {X X' Y Y' : BitSeq V} {i : ℕ} (hX : ∀ k < i, X k = X' k)
    (hY : ∀ k < i, Y k = Y' k) : carry X Y i = carry X' Y' i := by
  have h : (List.range i).map (carryTerm X Y i) = (List.range i).map (carryTerm X' Y' i) :=
    List.map_congr_left fun j hj => carryTerm_congr (List.mem_range.1 hj) hX hY
  rw [carry, carry, h]

@[blueprint "lem:arith-add-uadd-congr"
  (statement := /-- \emph{Locality of the sum:} $(X+Y)_i$ depends on the bits $X_k,Y_k$,
    $k\le i$, only. -/)]
theorem uadd_congr {X X' Y Y' : BitSeq V} {i : ℕ} (hX : ∀ k ≤ i, X k = X' k)
    (hY : ∀ k ≤ i, Y k = Y' k) : uadd X Y i = uadd X' Y' i := by
  rw [uadd, uadd, hX i le_rfl, hY i le_rfl,
    carry_congr (fun k hk => hX k hk.le) (fun k hk => hY k hk.le)]

@[blueprint "lem:arith-add-borrow-congr"
  (statement := /-- \emph{Locality of the borrow:} $B_i(X,Y)$ depends on the bits $X_k,Y_k$,
    $k<i$, only. -/)]
theorem borrow_congr {X X' Y Y' : BitSeq V} {i : ℕ} (hX : ∀ k < i, X k = X' k)
    (hY : ∀ k < i, Y k = Y' k) : borrow X Y i = borrow X' Y' i :=
  carry_congr (fun k hk => by rw [bnot, bnot, hX k hk]) hY

@[blueprint "lem:arith-add-usub-congr"
  (statement := /-- \emph{Locality of the difference:} $(X-Y)_i$ depends on the bits
    $X_k,Y_k$, $k\le i$, only. -/)]
theorem usub_congr {X X' Y Y' : BitSeq V} {i : ℕ} (hX : ∀ k ≤ i, X k = X' k)
    (hY : ∀ k ≤ i, Y k = Y' k) : usub X Y i = usub X' Y' i := by
  rw [usub, usub, hX i le_rfl, hY i le_rfl,
    borrow_congr (fun k hk => hX k hk.le) (fun k hk => hY k hk.le)]

/-! ### Depth (I0) -/

@[blueprint "aux:arithimpl-add-depth-xor3"
  (statement := /-- $\mathrm{dp}(a\oplus b\oplus c)=\max(\mathrm{dp}\,a,\mathrm{dp}\,b,
    \mathrm{dp}\,c)+4$. -/)]
theorem depth_xor3 (a b c : Formula V) :
    (xor3 a b c).depth = max (max a.depth b.depth) c.depth + 4 := by
  simp only [xor3, Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
    Formula.depthList_nil]
  omega

@[blueprint "aux:arithimpl-add-depth-mux"
  (statement := /-- $\mathrm{dp}(\mathrm{mux}(c;a,b))=\max(\mathrm{dp}\,c+3,
    \max(\mathrm{dp}\,a,\mathrm{dp}\,b)+2)$. -/)]
theorem depth_mux (c a b : Formula V) :
    (mux c a b).depth = max (c.depth + 3) (max a.depth b.depth + 2) := by
  simp only [mux, Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
    Formula.depthList_nil]
  omega

@[blueprint "aux:arithimpl-add-depth-carryterm"
  (statement := /-- If $X_k,Y_k$ have depth $\le e$ for $k<i$, every carry term of $C_i(X,Y)$
    has depth $\le e+2$. -/)]
theorem depth_carryTerm_le {X Y : BitSeq V} {i j e : ℕ} (hX : ∀ k < i, (X k).depth ≤ e)
    (hY : ∀ k < i, (Y k).depth ≤ e) (hj : j < i) : (carryTerm X Y i j).depth ≤ e + 2 := by
  rw [carryTerm, Formula.depth_thr]
  have key : depthList (X j :: Y j ::
      (List.range' (j + 1) (i - (j + 1))).map fun k => Formula.or [X k, Y k]) ≤ e + 1 := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [List.mem_cons, List.mem_map, List.mem_range'_1] at hA
    rcases hA with rfl | rfl | ⟨k, hk, rfl⟩
    · exact (hX j hj).trans (Nat.le_succ e)
    · exact (hY j hj).trans (Nat.le_succ e)
    · have h1 := hX k (by omega)
      have h2 := hY k (by omega)
      simp only [Formula.depth_thr, Formula.depthList_cons, Formula.depthList_nil]
      omega
  omega

@[blueprint "lem:arith-add-depth-carry"
  (statement := /-- If $X_k,Y_k$ have depth $\le e$ for $k<i$, then $C_i(X,Y)$ has depth
    $\le e+3$. -/)]
theorem depth_carry_le {X Y : BitSeq V} {i e : ℕ} (hX : ∀ k < i, (X k).depth ≤ e)
    (hY : ∀ k < i, (Y k).depth ≤ e) : (carry X Y i).depth ≤ e + 3 := by
  rw [carry, Formula.depth_thr]
  have key : depthList ((List.range i).map (carryTerm X Y i)) ≤ e + 2 := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [List.mem_map, List.mem_range] at hA
    obtain ⟨j, hj, rfl⟩ := hA
    exact depth_carryTerm_le hX hY hj
  omega

@[blueprint "lem:arith-add-depth-uadd"
  (statement := /-- If $X_k,Y_k$ have depth $\le e$ for $k\le i$, then $(X+Y)_i$ has depth
    $\le e+7$. -/)]
theorem depth_uadd_le {X Y : BitSeq V} {i e : ℕ} (hX : ∀ k ≤ i, (X k).depth ≤ e)
    (hY : ∀ k ≤ i, (Y k).depth ≤ e) : (uadd X Y i).depth ≤ e + 7 := by
  have hc := depth_carry_le (i := i) (fun k hk => hX k hk.le) (fun k hk => hY k hk.le)
  have h1 := hX i le_rfl
  have h2 := hY i le_rfl
  rw [uadd, depth_xor3]
  omega

@[blueprint "lem:arith-add-depth-borrow"
  (statement := /-- If $X_k,Y_k$ have depth $\le e$ for $k<i$, then $B_i(X,Y)$ has depth
    $\le e+4$. -/)]
theorem depth_borrow_le {X Y : BitSeq V} {i e : ℕ} (hX : ∀ k < i, (X k).depth ≤ e)
    (hY : ∀ k < i, (Y k).depth ≤ e) : (borrow X Y i).depth ≤ e + 4 :=
  depth_carry_le (e := e + 1)
    (fun k hk => by simpa [bnot] using hX k hk) (fun k hk => (hY k hk).trans (Nat.le_succ e))

@[blueprint "lem:arith-add-depth-usub"
  (statement := /-- If $X_k,Y_k$ have depth $\le e$ for $k\le i$, then $(X-Y)_i$ has depth
    $\le e+8$. -/)]
theorem depth_usub_le {X Y : BitSeq V} {i e : ℕ} (hX : ∀ k ≤ i, (X k).depth ≤ e)
    (hY : ∀ k ≤ i, (Y k).depth ≤ e) : (usub X Y i).depth ≤ e + 8 := by
  have hc := depth_borrow_le (i := i) (fun k hk => hX k hk.le) (fun k hk => hY k hk.le)
  have h1 := hX i le_rfl
  have h2 := hY i le_rfl
  rw [usub, depth_xor3]
  omega

@[blueprint "lem:arith-add-depth-normi"
  (statement := /-- If $P_k,N_k$ have depth $\le e$ for $k<W$, then the interface
    $\mathrm{norm}_W(P,N)$ has depth $\le e+10$. -/)]
theorem depth_normI_le {P N : BitSeq V} {n e : ℕ} (hP : ∀ k < n, (P k).depth ≤ e)
    (hN : ∀ k < n, (N k).depth ≤ e) : (normI P N n).depth ≤ e + 10 := by
  have hL : (ult P N n).depth ≤ e + 4 := depth_borrow_le hP hN
  rw [Interface.depth_le_iff]
  refine ⟨hL.trans (by omega), fun i => ?_⟩
  have h1 : (usub N P i).depth ≤ e + 8 :=
    depth_usub_le (fun k hk => hN k (lt_of_le_of_lt hk i.isLt))
      (fun k hk => hP k (lt_of_le_of_lt hk i.isLt))
  have h2 : (usub P N i).depth ≤ e + 8 :=
    depth_usub_le (fun k hk => hP k (lt_of_le_of_lt hk i.isLt))
      (fun k hk => hN k (lt_of_le_of_lt hk i.isLt))
  change (mux (ult P N n) (usub N P i) (usub P N i)).depth ≤ e + 10
  rw [depth_mux]
  omega

section SignedBounds

variable {B : ℕ}

@[blueprint "aux:arithimpl-add-depth-magseq"
  (statement := /-- The bits of the magnitude sequence of an interface of depth $\le e$ have
    depth $\le\max(e,1)$ (the constant $\bot$ has depth $1$). -/)]
theorem depth_magSeq_le {x : Interface V B} {e : ℕ} (hx : x.depth ≤ e) (i : ℕ) :
    (magSeq x i).depth ≤ max e 1 := by
  by_cases h : i < B
  · rw [magSeq_of_lt x h]
    exact (((Interface.depth_le_iff x e).1 hx).2 ⟨i, h⟩).trans (le_max_left _ _)
  · rw [magSeq_of_le x (not_lt.1 h)]
    simp

@[blueprint "aux:arithimpl-add-depth-parts"
  (statement := /-- The bits of the positive and of the negative part of an interface of depth
    $\le e$ have depth $\le e+2$. -/)]
theorem depth_parts_le {x : Interface V B} {e : ℕ} (hx : x.depth ≤ e) (i : ℕ) :
    (posPart x i).depth ≤ e + 2 ∧ (negPart x i).depth ≤ e + 2 := by
  have hm := depth_magSeq_le hx i
  have hs := ((Interface.depth_le_iff x e).1 hx).1
  constructor
  · simp only [posPart, Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
      Formula.depthList_nil]
    omega
  · simp only [negPart, Formula.depth_thr, Formula.depthList_cons, Formula.depthList_nil]
    omega

@[blueprint "lem:arith-add-depth-addi"
  (statement := /-- For $B$-interfaces $x,y$ of depth $\le e$, the interface
    $\mathsf{Add}(x,y)$ has depth $\le e+19$. -/)]
theorem depth_addI_le {x y : Interface V B} {e : ℕ} (hx : x.depth ≤ e) (hy : y.depth ≤ e) :
    (addI x y).depth ≤ e + 19 := by
  have hP : ∀ k < B + 1, (uadd (posPart x) (posPart y) k).depth ≤ e + 9 := fun k _ =>
    depth_uadd_le (e := e + 2) (fun j _ => (depth_parts_le hx j).1)
      (fun j _ => (depth_parts_le hy j).1)
  have hN : ∀ k < B + 1, (uadd (negPart x) (negPart y) k).depth ≤ e + 9 := fun k _ =>
    depth_uadd_le (e := e + 2) (fun j _ => (depth_parts_le hx j).2)
      (fun j _ => (depth_parts_le hy j).2)
  exact depth_normI_le hP hN

end SignedBounds

@[blueprint "aux:arithimpl-add-depth-input"
  (statement := /-- The formal inputs have depth $0$ and size $B+1$. -/)]
theorem depth_size_input {m B : ℕ} (t : Fin m) :
    (ArithVar.input t : Interface (ArithVar m B) B).depth = 0 ∧
      (ArithVar.input t : Interface (ArithVar m B) B).size = B + 1 := by
  constructor
  · refine Nat.le_zero.1 ((Interface.depth_le_iff _ 0).2 ⟨?_, fun i => ?_⟩) <;>
      simp [ArithVar.input]
  · rw [Interface.size_eq]
    simp [ArithVar.input, Nat.add_comm]

@[blueprint "lem:arith-add-depth-template"
  (statement := /-- \emph{I0 for the addition template (depth).} For every $B$,
    $\mathsf{Add}_B$ has depth at most $19$. -/)]
theorem depth_addTemplate_le (B : ℕ) : (addTemplate B).depth ≤ 19 := by
  have h := depth_addI_le (x := (ArithVar.input 0 : Interface (ArithVar 2 B) B))
    (y := ArithVar.input 1) (e := 0) (depth_size_input 0).1.le (depth_size_input 1).1.le
  simpa [addTemplate] using h

/-! ### Size (I0) -/

@[blueprint "aux:arithimpl-add-sizelist-map"
  (statement := /-- If $|f(x)|\le M$ for every entry $x$ of a list $l$, then the list
    $(f(x))_{x\in l}$ has size at most $|l|\cdot M$. -/)]
theorem sizeList_map_le {ι : Type*} (l : List ι) (f : ι → Formula V) {M : ℕ}
    (h : ∀ x ∈ l, (f x).size ≤ M) : sizeList (l.map f) ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, Formula.sizeList_cons, List.length_cons, Nat.succ_mul]
    omega

@[blueprint "aux:arithimpl-add-size-xor3"
  (statement := /-- $|a\oplus b\oplus c|=3(|a|+|b|+|c|)+6$. -/)]
theorem size_xor3 (a b c : Formula V) :
    (xor3 a b c).size = 3 * (a.size + b.size + c.size) + 6 := by
  simp only [xor3, Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
    Formula.sizeList_nil]
  omega

@[blueprint "aux:arithimpl-add-size-mux"
  (statement := /-- $|\mathrm{mux}(c;a,b)|=2|c|+|a|+|b|+4$. -/)]
theorem size_mux (c a b : Formula V) :
    (mux c a b).size = 2 * c.size + a.size + b.size + 4 := by
  simp only [mux, Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
    Formula.sizeList_nil]
  omega

@[blueprint "aux:arithimpl-add-size-carryterm"
  (statement := /-- If $|X_k|,|Y_k|\le M$ for $k<i$, every carry term of $C_i(X,Y)$ has size
    at most $i(2M+1)$. -/)]
theorem size_carryTerm_le {X Y : BitSeq V} {i j M : ℕ} (hX : ∀ k < i, (X k).size ≤ M)
    (hY : ∀ k < i, (Y k).size ≤ M) (hj : j < i) :
    (carryTerm X Y i j).size ≤ i * (2 * M + 1) := by
  have h1 := hX j hj
  have h2 := hY j hj
  have h3 : sizeList ((List.range' (j + 1) (i - (j + 1))).map fun k => Formula.or [X k, Y k]) ≤
      (List.range' (j + 1) (i - (j + 1))).length * (2 * M + 1) := by
    refine sizeList_map_le _ _ fun k hk => ?_
    rw [List.mem_range'_1] at hk
    have h4 := hX k (by omega)
    have h5 := hY k (by omega)
    simp only [Formula.size_thr, Formula.sizeList_cons, Formula.sizeList_nil]
    omega
  rw [List.length_range'] at h3
  have h6 : (i - (j + 1) + 1) * (2 * M + 1) ≤ i * (2 * M + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h6
  rw [carryTerm, Formula.size_thr, Formula.sizeList_cons, Formula.sizeList_cons]
  omega

@[blueprint "lem:arith-add-size-carry"
  (statement := /-- If $|X_k|,|Y_k|\le M$ for $k<i$, then $|C_i(X,Y)|\le i^2(2M+1)+1$. -/)]
theorem size_carry_le {X Y : BitSeq V} {i M : ℕ} (hX : ∀ k < i, (X k).size ≤ M)
    (hY : ∀ k < i, (Y k).size ≤ M) : (carry X Y i).size ≤ i * (i * (2 * M + 1)) + 1 := by
  have h := sizeList_map_le (List.range i) (carryTerm X Y i) (M := i * (2 * M + 1))
    fun j hj => size_carryTerm_le hX hY (List.mem_range.1 hj)
  rw [List.length_range] at h
  rw [carry, Formula.size_thr]
  omega

@[blueprint "aux:arithimpl-add-size-arith"
  (statement := /-- For natural numbers $M,i$:
    $3\,(2M+(i^2(2M+3)+1))+6\le12\,(M+1)(i+1)^2$. -/)]
theorem size_arith (M i : ℕ) :
    3 * (2 * M + (i * (i * (2 * M + 3)) + 1)) + 6 ≤ 12 * (M + 1) * (i + 1) ^ 2 := by
  nlinarith [Nat.zero_le (M * (i * i)), Nat.zero_le (M * i), Nat.zero_le (i * i)]

@[blueprint "lem:arith-add-size-uadd"
  (statement := /-- If $|X_k|,|Y_k|\le M$ for $k\le i$, then
    $|(X+Y)_i|\le12\,(M+1)(i+1)^2$. -/)]
theorem size_uadd_le {X Y : BitSeq V} {i M : ℕ} (hX : ∀ k ≤ i, (X k).size ≤ M)
    (hY : ∀ k ≤ i, (Y k).size ≤ M) : (uadd X Y i).size ≤ 12 * (M + 1) * (i + 1) ^ 2 := by
  have hc := size_carry_le (i := i) (fun k hk => hX k hk.le) (fun k hk => hY k hk.le)
  have h1 := hX i le_rfl
  have h2 := hY i le_rfl
  have h3 : i * (i * (2 * M + 1)) ≤ i * (i * (2 * M + 3)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h4 := size_arith M i
  rw [uadd, size_xor3]
  omega

@[blueprint "lem:arith-add-size-borrow"
  (statement := /-- If $|X_k|,|Y_k|\le M$ for $k<i$, then $|B_i(X,Y)|\le i^2(2M+3)+1$. -/)]
theorem size_borrow_le {X Y : BitSeq V} {i M : ℕ} (hX : ∀ k < i, (X k).size ≤ M)
    (hY : ∀ k < i, (Y k).size ≤ M) : (borrow X Y i).size ≤ i * (i * (2 * M + 3)) + 1 := by
  have h := size_carry_le (X := bnot X) (Y := Y) (i := i) (M := M + 1)
    (fun k hk => by simpa [bnot] using hX k hk) (fun k hk => (hY k hk).trans (Nat.le_succ M))
  have e : 2 * (M + 1) + 1 = 2 * M + 3 := by omega
  rwa [e] at h

@[blueprint "lem:arith-add-size-usub"
  (statement := /-- If $|X_k|,|Y_k|\le M$ for $k\le i$, then
    $|(X-Y)_i|\le12\,(M+1)(i+1)^2$. -/)]
theorem size_usub_le {X Y : BitSeq V} {i M : ℕ} (hX : ∀ k ≤ i, (X k).size ≤ M)
    (hY : ∀ k ≤ i, (Y k).size ≤ M) : (usub X Y i).size ≤ 12 * (M + 1) * (i + 1) ^ 2 := by
  have hc := size_borrow_le (i := i) (fun k hk => hX k hk.le) (fun k hk => hY k hk.le)
  have h1 := hX i le_rfl
  have h2 := hY i le_rfl
  have h4 := size_arith M i
  rw [usub, size_xor3]
  omega

@[blueprint "aux:arithimpl-add-size-arith-normi"
  (statement := /-- For natural numbers $M,W$:
    $(W^2(2M+3)+1)+W\,(30\,(M+1)W^2+6)\le30\,(M+1)(W+1)^3$. -/)]
theorem size_arith_normI (M n : ℕ) :
    (n * (n * (2 * M + 3)) + 1) + n * (30 * (M + 1) * n ^ 2 + 6) ≤
      30 * (M + 1) * (n + 1) ^ 3 := by
  nlinarith [Nat.zero_le (M * (n * n)), Nat.zero_le (M * n), Nat.zero_le (n * n),
    Nat.zero_le (M * (n * n * n)), Nat.zero_le (n * n * n)]

@[blueprint "lem:arith-add-size-normi"
  (statement := /-- If $|P_k|,|N_k|\le M$ for $k<W$, then the interface
    $\mathrm{norm}_W(P,N)$ has size at most $30\,(M+1)(W+1)^3$. -/)]
theorem size_normI_le {P N : BitSeq V} {n M : ℕ} (hP : ∀ k < n, (P k).size ≤ M)
    (hN : ∀ k < n, (N k).size ≤ M) : (normI P N n).size ≤ 30 * (M + 1) * (n + 1) ^ 3 := by
  have hL : (ult P N n).size ≤ n * (n * (2 * M + 3)) + 1 := size_borrow_le hP hN
  have hmag : ∀ i : Fin n, ((normI P N n).mag i).size ≤ 30 * (M + 1) * n ^ 2 + 6 := by
    intro i
    have h1 : (usub N P i).size ≤ 12 * (M + 1) * ((i : ℕ) + 1) ^ 2 :=
      size_usub_le (fun k hk => hN k (lt_of_le_of_lt hk i.isLt))
        (fun k hk => hP k (lt_of_le_of_lt hk i.isLt))
    have h2 : (usub P N i).size ≤ 12 * (M + 1) * ((i : ℕ) + 1) ^ 2 :=
      size_usub_le (fun k hk => hP k (lt_of_le_of_lt hk i.isLt))
        (fun k hk => hN k (lt_of_le_of_lt hk i.isLt))
    have h3 : 12 * (M + 1) * ((i : ℕ) + 1) ^ 2 ≤ 12 * (M + 1) * n ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left i.isLt 2)
    have h4 : n * (n * (2 * M + 3)) ≤ 3 * (M + 1) * n ^ 2 := by
      nlinarith [Nat.zero_le (M * (n * n)), Nat.zero_le (n * n)]
    change (mux (ult P N n) (usub N P i) (usub P N i)).size ≤ 30 * (M + 1) * n ^ 2 + 6
    rw [size_mux]
    nlinarith [Nat.zero_le (M * (n * n)), Nat.zero_le (n * n)]
  have hsum : ∑ i : Fin n, ((normI P N n).mag i).size ≤ n * (30 * (M + 1) * n ^ 2 + 6) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
      (fun i => ((normI P N n).mag i).size) (30 * (M + 1) * n ^ 2 + 6) fun i _ => hmag i
    simpa using this
  have h5 := size_arith_normI M n
  rw [Interface.size_eq]
  change (ult P N n).size + _ ≤ _
  omega

section SignedSize

variable {B : ℕ}

@[blueprint "aux:arithimpl-add-size-parts"
  (statement := /-- If the sign bit and every magnitude bit of an interface $x$ have size
    $\le M_0$, the bits of the positive and of the negative part of $x$ have size at most
    $2M_0+2$. -/)]
theorem size_parts_le {x : Interface V B} {M₀ : ℕ} (hs : x.sign.size ≤ M₀)
    (hm : ∀ i : Fin B, (x.mag i).size ≤ M₀) (i : ℕ) :
    (posPart x i).size ≤ 2 * M₀ + 2 ∧ (negPart x i).size ≤ 2 * M₀ + 2 := by
  have hpos := Formula.size_pos x.sign
  have hm' : (magSeq x i).size ≤ M₀ := by
    by_cases h : i < B
    · rw [magSeq_of_lt x h]
      exact hm ⟨i, h⟩
    · rw [magSeq_of_le x (not_lt.1 h)]
      simp only [Formula.size_thr, Formula.sizeList_nil]
      omega
  constructor
  · simp only [posPart, Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
      Formula.sizeList_nil]
    omega
  · simp only [negPart, Formula.size_thr, Formula.sizeList_cons, Formula.sizeList_nil]
    omega

@[blueprint "lem:arith-add-size-addi"
  (statement := /-- For $B$-interfaces $x,y$ all of whose bits have size $\le M_0$, the
    interface $\mathsf{Add}(x,y)$ has size at most
    $30\,\bigl(12\,(2M_0+3)(B+1)^2+1\bigr)(B+2)^3$. -/)]
theorem size_addI_le {x y : Interface V B} {M₀ : ℕ} (hxs : x.sign.size ≤ M₀)
    (hxm : ∀ i : Fin B, (x.mag i).size ≤ M₀) (hys : y.sign.size ≤ M₀)
    (hym : ∀ i : Fin B, (y.mag i).size ≤ M₀) :
    (addI x y).size ≤ 30 * (12 * (2 * M₀ + 3) * (B + 1) ^ 2 + 1) * (B + 2) ^ 3 := by
  have hk : ∀ k < B + 1, 12 * (2 * M₀ + 2 + 1) * (k + 1) ^ 2 ≤
      12 * (2 * M₀ + 3) * (B + 1) ^ 2 := fun k hk =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
  have hP : ∀ k < B + 1, (uadd (posPart x) (posPart y) k).size ≤
      12 * (2 * M₀ + 3) * (B + 1) ^ 2 := fun k hkB =>
    (size_uadd_le (M := 2 * M₀ + 2) (fun j _ => (size_parts_le hxs hxm j).1)
      (fun j _ => (size_parts_le hys hym j).1)).trans (hk k hkB)
  have hN : ∀ k < B + 1, (uadd (negPart x) (negPart y) k).size ≤
      12 * (2 * M₀ + 3) * (B + 1) ^ 2 := fun k hkB =>
    (size_uadd_le (M := 2 * M₀ + 2) (fun j _ => (size_parts_le hxs hxm j).2)
      (fun j _ => (size_parts_le hys hym j).2)).trans (hk k hkB)
  exact size_normI_le hP hN

end SignedSize

@[blueprint "lem:arith-add-size-template"
  (statement := /-- \emph{I0 for the addition template (size).} For every $B$,
    $|\mathsf{Add}_B|\le1830\,(B+2)^5$. -/)]
theorem size_addTemplate_le (B : ℕ) : (addTemplate B).size ≤ 1830 * (B + 2) ^ 5 := by
  have h := size_addI_le (x := (ArithVar.input 0 : Interface (ArithVar 2 B) B))
    (y := ArithVar.input 1) (M₀ := 1) (by simp [ArithVar.input]) (by simp [ArithVar.input])
    (by simp [ArithVar.input]) (by simp [ArithVar.input])
  have h1 : 12 * (2 * 1 + 3) * (B + 1) ^ 2 + 1 ≤ 61 * (B + 2) ^ 2 := by
    have e1 : 12 * (2 * 1 + 3) * (B + 1) ^ 2 + 1 = 60 * (B * B) + 120 * B + 61 := by ring
    have e2 : 61 * (B + 2) ^ 2 = 61 * (B * B) + 244 * B + 244 := by ring
    rw [e1, e2]
    omega
  have h2 : 30 * (12 * (2 * 1 + 3) * (B + 1) ^ 2 + 1) * (B + 2) ^ 3 ≤
      30 * (61 * (B + 2) ^ 2) * (B + 2) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
  have h3 : 30 * (61 * (B + 2) ^ 2) * (B + 2) ^ 3 = 1830 * (B + 2) ^ 5 := by ring
  exact (h.trans h2).trans h3.le

@[blueprint "lem:arith-add-size-template-pos"
  (statement := /-- For $B\ge1$: $|\mathsf{Add}_B|\le444690\,B^5$ (the form $c\,B^c$ of the
    arithmetic package, up to the monotonicity $c\,B^5\le c\,B^c$ for $c\ge5$). -/)]
theorem size_addTemplate_le_of_pos {B : ℕ} (hB : 1 ≤ B) :
    (addTemplate B).size ≤ 444690 * B ^ 5 := by
  have h1 : (B + 2) ^ 5 ≤ (3 * B) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 1830 * (3 * B) ^ 5 = 444690 * B ^ 5 := by ring
  exact (size_addTemplate_le B).trans ((Nat.mul_le_mul_left _ h1).trans h2.le)

end ArithImpl

end TC0SubExp
