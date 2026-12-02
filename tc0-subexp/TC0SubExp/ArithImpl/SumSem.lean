import TC0SubExp.ArithImpl.SumDefs
import TC0SubExp.ArithImpl.TallySem

/-!
# The iterated-addition family: semantics, depth and size (I0 and I1 for iterated addition)

Theorem module on the definitions of `TC0SubExp.ArithImpl.SumDefs`. Everything here is
ordinary mathematics about the truth values, the depths and the sizes of the formula families;
no PTK derivation occurs.

## Semantics

* Windows: `winCat_window` (the bit at position `(2 q + p) b + j`, `j < 2 b`, of `winCat b p Λ`
  is the `j`-th tally bit of `Λ (2 q + p)`), `winCat_bot`, `winCat_block_le` (the block read at
  position `i` starts at or below `i`).
* `val_winCat_add`: if every `Λ q` has fewer than `2^(2b)` true formulas `c_q`, the two
  concatenations add up to `Σ_q 2^(q b) c_q` (stated for the first `(N + 1) b` bits, with the
  high half of the last window as correction term).
* **`val_usumB`**: for `b ≥ 1` and `m ≤ 2^b`, the first `n` bits of `usumB b Xs` have the value
  `Σ_X val^n X mod 2^n`; `val_usum`.
* Signed layer: **`val_sumI`, `isCan_sumI`** (signed iterated addition of arbitrary interfaces,
  all assignments) and the two I1 fields **`val_sumTemplate`, `isCan_sumTemplate`**.

## Syntax

* Substitution commutes with every construction (`winCat_subst`, `usumB_subst`, `sumI_subst`),
  hence **`sumOf_eq_sumI`**: for templates completed from `sumTemplate`, `Sum_m(x⃗)` of
  `TC0SubExp.Defs.Arith` *is* `sumI xs`, for arbitrary interfaces. Padding does not change the
  lists of parts (`posList_pad`, `negList_pad`); the list of `m + 1` inputs is the last input
  followed by the list of the first `m` (`posList_succ`, `negList_succ`).
* Depth: `depth_usumB_le` (`+11`), `depth_sumI_le` (`+23`) and the I0 field
  **`depth_sumTemplate_le`** (`≤ 23`).
* Size: `size_usumB_le`, `size_sumI_le` and the I0 field **`size_sumTemplate_le`**
  (`≤ 15150 (m+1)⁴ (m+B+1)⁵`, hence `≤ 7756800 (m+B)⁹` for `B ≥ 1`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u v

open Formula

variable {V : Type u} {W : Type v}

/-! ### The windows -/

@[blueprint "aux:arithimpl-sum-wincat-window"
  (statement := /-- For $j<2b$ the bit of $\mathrm{cat}_{b,p}(\Lambda)$ at the position
    $(2q+p)b+j$ is the tally bit $\mathrm{tb}_j(\Lambda_{2q+p})$. -/)]
theorem winCat_window (b par : ℕ) (Λ : ℕ → List (Formula V)) (q : ℕ) {j : ℕ}
    (hj : j < 2 * b) :
    winCat b par Λ ((2 * q + par) * b + j) = tallyBit (Λ (2 * q + par)) j := by
  have h1 : (2 * q + par) * b = 2 * b * q + par * b := by ring
  have hi : ¬ ((2 * q + par) * b + j < par * b) := by omega
  have e : (2 * q + par) * b + j - par * b = j + 2 * b * q := by omega
  have hb : 0 < 2 * b := by omega
  simp only [winCat, hi, ↓reduceIte, e, Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]

@[blueprint "aux:arithimpl-sum-wincat-bot"
  (statement := /-- Below the position $pb$ the bits of $\mathrm{cat}_{b,p}(\Lambda)$ are the
    formula $\bot$. -/)]
theorem winCat_bot {b par : ℕ} (Λ : ℕ → List (Formula V)) {i : ℕ} (hi : i < par * b) :
    winCat b par Λ i = Formula.bot := by
  simp [winCat, hi]

@[blueprint "aux:arithimpl-sum-wincat-cases"
  (statement := /-- Every bit of $\mathrm{cat}_{b,p}(\Lambda)$ at a position $i$ is $\bot$ or a
    tally bit of a list $\Lambda_q$ with $qb\le i$. -/)]
theorem winCat_cases (b par : ℕ) (Λ : ℕ → List (Formula V)) (i : ℕ) :
    winCat b par Λ i = Formula.bot ∨ ∃ q k, q * b ≤ i ∧ winCat b par Λ i = tallyBit (Λ q) k := by
  by_cases hi : i < par * b
  · exact Or.inl (winCat_bot Λ hi)
  · refine Or.inr ⟨2 * ((i - par * b) / (2 * b)) + par, (i - par * b) % (2 * b), ?_, ?_⟩
    · have h1 : 2 * b * ((i - par * b) / (2 * b)) ≤ i - par * b := Nat.mul_div_le _ _
      have h2 : (2 * ((i - par * b) / (2 * b)) + par) * b =
          2 * b * ((i - par * b) / (2 * b)) + par * b := by ring
      omega
    · simp [winCat, hi]

/-! ### The value of the two concatenations -/

section Value

variable (σ : V → Bool) (b : ℕ) (Λ : ℕ → List (Formula V))

@[blueprint "aux:arithimpl-sum-val-shift-low"
  (statement := /-- The $b$ bits of $\mathrm{cat}_{b,p}(\Lambda)$ from the position $(2q+p)b$
    on (the low half of the window of the block $2q+p$) have the value $c\bmod2^b$, where $c$
    is the number of true formulas of $\Lambda_{2q+p}$. -/)]
theorem val_shift_winCat_low (par q : ℕ) :
    BitSeq.val σ (BitSeq.shift ((2 * q + par) * b) (winCat b par Λ)) b =
      (Λ (2 * q + par)).countP (eval σ) % 2 ^ b :=
  BitSeq.val_eq_of_testBit fun j hj => by
    change (winCat b par Λ ((2 * q + par) * b + j)).eval σ = _
    rw [winCat_window b par Λ q (by omega), eval_tallyBit]

@[blueprint "aux:arithimpl-sum-val-shift-high"
  (statement := /-- The $b$ bits of $\mathrm{cat}_{b,p}(\Lambda)$ from the position
    $(2q+p+1)b$ on (the high half of the window of the block $2q+p$) have the value
    $\lfloor c/2^b\rfloor\bmod2^b$, where $c$ is the number of true formulas of
    $\Lambda_{2q+p}$. -/)]
theorem val_shift_winCat_high (par q : ℕ) :
    BitSeq.val σ (BitSeq.shift ((2 * q + par + 1) * b) (winCat b par Λ)) b =
      (Λ (2 * q + par)).countP (eval σ) / 2 ^ b % 2 ^ b :=
  BitSeq.val_eq_of_testBit fun j hj => by
    have e : (2 * q + par + 1) * b + j = (2 * q + par) * b + (b + j) := by ring
    change (winCat b par Λ ((2 * q + par + 1) * b + j)).eval σ = _
    rw [e, winCat_window b par Λ q (by omega), eval_tallyBit, Nat.testBit_div_two_pow,
      Nat.add_comm j b]

@[blueprint "aux:arithimpl-sum-val-shift-block"
  (statement := /-- Let $c_q<2^{2b}$ be the number of true formulas of $\Lambda_q$. The $b$
    bits from the position $Nb$ on of $\mathrm{cat}_{b,0}(\Lambda)$ and of
    $\mathrm{cat}_{b,1}(\Lambda)$ have values with the sum $c_0\bmod2^b$ for $N=0$ and
    $(c_N\bmod2^b)+\lfloor c_{N-1}/2^b\rfloor$ for $N\ge1$: the low half of the window of the
    block $N$ and the high half of the window of the block $N-1$. -/)]
theorem val_shift_winCat_block (hcap : ∀ q, (Λ q).countP (eval σ) < 2 ^ (2 * b)) (N : ℕ) :
    BitSeq.val σ (BitSeq.shift (N * b) (winCat b 0 Λ)) b +
        BitSeq.val σ (BitSeq.shift (N * b) (winCat b 1 Λ)) b =
      (Λ N).countP (eval σ) % 2 ^ b +
        (if N = 0 then 0 else (Λ (N - 1)).countP (eval σ) / 2 ^ b) := by
  have hhi : ∀ q, (Λ q).countP (eval σ) / 2 ^ b % 2 ^ b = (Λ q).countP (eval σ) / 2 ^ b :=
    fun q => Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      have := hcap q
      rwa [two_mul, pow_add] at this))
  rcases Nat.even_or_odd' N with ⟨q, rfl | rfl⟩
  · -- `N = 2 q`: low half in the even concatenation
    have h0 := val_shift_winCat_low σ b Λ 0 q
    simp only [Nat.add_zero] at h0
    rw [h0]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have hz : BitSeq.val σ (BitSeq.shift (2 * 0 * b) (winCat b 1 Λ)) b = 0 := by
        have : BitSeq.val σ (BitSeq.shift (2 * 0 * b) (winCat b 1 Λ)) b = 0 % 2 ^ b :=
          BitSeq.val_eq_of_testBit fun j hj => by
            change (winCat b 1 Λ (2 * 0 * b + j)).eval σ = _
            rw [winCat_bot Λ (by omega)]
            simp
        simpa using this
      rw [hz]
      simp
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have h1 := val_shift_winCat_high σ b Λ 1 r
      have e : 2 * r + 1 + 1 = 2 * (r + 1) := by ring
      rw [e] at h1
      rw [h1, hhi]
      have e2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      simp [e2]
  · -- `N = 2 q + 1`: high half in the even concatenation, low half in the odd one
    have h0 := val_shift_winCat_high σ b Λ 0 q
    have h1 := val_shift_winCat_low σ b Λ 1 q
    simp only [Nat.add_zero] at h0
    rw [h0, h1, hhi]
    simp [Nat.add_comm]

@[blueprint "lem:arith-sum-val-wincat-add"
  (statement := /-- \emph{The two concatenations add up to the block sums.} Let $c_q<2^{2b}$
    be the number of true formulas of $\Lambda_q$. For every $N$:
    \[ \mathrm{val}^{(N+1)b}_\sigma(\mathrm{cat}_{b,0}(\Lambda))+
       \mathrm{val}^{(N+1)b}_\sigma(\mathrm{cat}_{b,1}(\Lambda))+
       2^{(N+1)b}\lfloor c_N/2^b\rfloor=\sum_{q\le N}2^{qb}c_q \]
    (the first $(N+1)b$ bits contain the windows of the blocks $q<N$ and the low half of the
    window of the block $N$). -/)]
theorem val_winCat_add (hcap : ∀ q, (Λ q).countP (eval σ) < 2 ^ (2 * b)) (N : ℕ) :
    BitSeq.val σ (winCat b 0 Λ) ((N + 1) * b) + BitSeq.val σ (winCat b 1 Λ) ((N + 1) * b) +
        2 ^ ((N + 1) * b) * ((Λ N).countP (eval σ) / 2 ^ b) =
      ∑ q ∈ Finset.range (N + 1), 2 ^ (q * b) * (Λ q).countP (eval σ) := by
  induction N with
  | zero =>
    have h := val_shift_winCat_block σ b Λ hcap 0
    have e0 := BitSeq.val_add_shift σ (winCat b 0 Λ) (0 * b) b
    have e1 := BitSeq.val_add_shift σ (winCat b 1 Λ) (0 * b) b
    simp only [Nat.zero_mul, Nat.zero_add, BitSeq.val_zero_bits, pow_zero, Nat.one_mul,
      ite_true, Nat.add_zero] at h e0 e1 ⊢
    rw [e0, e1, Finset.sum_range_one]
    simp only [Nat.zero_mul, pow_zero, Nat.one_mul]
    have := Nat.mod_add_div ((Λ 0).countP (eval σ)) (2 ^ b)
    omega
  | succ N ih =>
    have h := val_shift_winCat_block σ b Λ hcap (N + 1)
    have e0 := BitSeq.val_add_shift σ (winCat b 0 Λ) ((N + 1) * b) b
    have e1 := BitSeq.val_add_shift σ (winCat b 1 Λ) ((N + 1) * b) b
    have es : (N + 1 + 1) * b = (N + 1) * b + b := Nat.succ_mul _ _
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h
    rw [Finset.sum_range_succ, ← ih, es, e0, e1, pow_add]
    have hm := Nat.mod_add_div ((Λ (N + 1)).countP (eval σ)) (2 ^ b)
    generalize BitSeq.val σ (BitSeq.shift ((N + 1) * b) (winCat b 0 Λ)) b = s0 at *
    generalize BitSeq.val σ (BitSeq.shift ((N + 1) * b) (winCat b 1 Λ)) b = s1 at *
    generalize (Λ (N + 1)).countP (eval σ) = c1 at *
    generalize (Λ N).countP (eval σ) = c0 at *
    generalize 2 ^ ((N + 1) * b) = p at *
    generalize 2 ^ b = pb at *
    have hs : s0 + s1 = c1 % pb + c0 / pb := h
    calc BitSeq.val σ (winCat b 0 Λ) ((N + 1) * b) + p * s0 +
          (BitSeq.val σ (winCat b 1 Λ) ((N + 1) * b) + p * s1) + p * pb * (c1 / pb)
        = BitSeq.val σ (winCat b 0 Λ) ((N + 1) * b) +
            BitSeq.val σ (winCat b 1 Λ) ((N + 1) * b) + p * (s0 + s1) + p * (pb * (c1 / pb)) := by
          ring
      _ = BitSeq.val σ (winCat b 0 Λ) ((N + 1) * b) +
            BitSeq.val σ (winCat b 1 Λ) ((N + 1) * b) + p * (c0 / pb) +
            p * (c1 % pb + pb * (c1 / pb)) := by rw [hs]; ring
      _ = _ := by rw [hm]

end Value

/-! ### The unsigned iterated sum -/

@[blueprint "aux:arithimpl-sum-val-blocks"
  (statement := /-- A number is the sum of its blocks:
    $\mathrm{val}^{Nb}_\sigma(X)=\sum_{q<N}2^{qb}\,\mathrm{val}^b_\sigma(X_{qb},X_{qb+1},
    \dots)$. -/)]
theorem val_blocks (σ : V → Bool) (X : BitSeq V) (b N : ℕ) :
    BitSeq.val σ X (N * b) =
      ∑ q ∈ Finset.range N, 2 ^ (q * b) * BitSeq.val σ (BitSeq.shift (q * b) X) b := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul, BitSeq.val_add_shift, ih, Finset.sum_range_succ]

@[blueprint "aux:arithimpl-sum-sum-blocks-list"
  (statement := /-- For a list $X^{(1)},\dots,X^{(m)}$ of bit sequences with block sums
    $T_q=\sum_t\mathrm{val}^b_\sigma(X^{(t)}_{qb},\dots)$:
    $\sum_{q<N}2^{qb}T_q=\sum_t\mathrm{val}^{Nb}_\sigma(X^{(t)})$. -/)]
theorem sum_blocks_list (σ : V → Bool) (Xs : List (BitSeq V)) (b N : ℕ) :
    ∑ q ∈ Finset.range N,
        2 ^ (q * b) * (Xs.map fun X => BitSeq.val σ (BitSeq.shift (q * b) X) b).sum =
      (Xs.map fun X => BitSeq.val σ X (N * b)).sum := by
  induction Xs with
  | nil => simp
  | cons X Xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Finset.sum_add_distrib, ih,
      val_blocks σ X b N]

@[blueprint "aux:arithimpl-sum-capacity"
  (statement := /-- \emph{Capacity of a window.} For $m\le2^b$ numbers, every weighted list of
    a block of length $b$ has fewer than $2^{2b}$ formulas: $m(2^b-1)<2^{2b}$. -/)]
theorem length_wlist_lt {b : ℕ} {Xs : List (BitSeq V)} (hm : Xs.length ≤ 2 ^ b) (a : ℕ) :
    (wlist Xs a b).length < 2 ^ (2 * b) := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have h3 : Xs.length * (2 ^ b - 1) ≤ 2 ^ b * (2 ^ b - 1) := Nat.mul_le_mul_right _ hm
  have h4 : 2 ^ b * (2 ^ b - 1) < 2 ^ b * 2 ^ b := Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [length_wlist, two_mul, pow_add]
  omega

@[blueprint "lem:arith-sum-val-usumb"
  (statement := /-- \emph{Value of the unsigned iterated sum.} For $b\ge1$ and a list of
    $m\le2^b$ bit sequences, under every assignment and for every $n$:
    \[ \mathrm{val}^n_\sigma\bigl(\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})\bigr)=
       \Bigl(\sum_t\mathrm{val}^n_\sigma(X^{(t)})\Bigr)\bmod2^n. \] -/)]
theorem val_usumB (σ : V → Bool) {b : ℕ} (hb : 1 ≤ b) {Xs : List (BitSeq V)}
    (hm : Xs.length ≤ 2 ^ b) (n : ℕ) :
    BitSeq.val σ (usumB b Xs) n = (Xs.map fun X => BitSeq.val σ X n).sum % 2 ^ n := by
  have hcap : ∀ q, (wlist Xs (q * b) b).countP (eval σ) < 2 ^ (2 * b) := fun q =>
    lt_of_le_of_lt List.countP_le_length (length_wlist_lt hm (q * b))
  have key := val_winCat_add σ b (fun q => wlist Xs (q * b) b) hcap n
  simp only [countP_wlist] at key
  rw [sum_blocks_list σ Xs b (n + 1)] at key
  have hn : n ≤ (n + 1) * b := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, (n + 1) * b = n + r := ⟨(n + 1) * b - n, by omega⟩
  -- the value of the addition
  have hu := val_uadd σ (winCat b 0 fun q => wlist Xs (q * b) b)
    (winCat b 1 fun q => wlist Xs (q * b) b) n
  have hlt := BitSeq.val_lt σ (usumB b Xs) n
  have e1 : BitSeq.val σ (usumB b Xs) n =
      (BitSeq.val σ (winCat b 0 fun q => wlist Xs (q * b) b) n +
        BitSeq.val σ (winCat b 1 fun q => wlist Xs (q * b) b) n) % 2 ^ n := by
    rw [← hu]
    change _ = (BitSeq.val σ (usumB b Xs) n + _) % _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  -- the first `n` bits of the two concatenations, from their first `(n + 1) b` bits
  have e2 : (BitSeq.val σ (winCat b 0 fun q => wlist Xs (q * b) b) n +
        BitSeq.val σ (winCat b 1 fun q => wlist Xs (q * b) b) n) % 2 ^ n =
      (Xs.map fun X => BitSeq.val σ X ((n + 1) * b)).sum % 2 ^ n := by
    rw [← key, ← BitSeq.val_mod σ _ hn, ← BitSeq.val_mod σ (winCat b 1 _) hn, ← Nat.add_mod,
      hr, pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  -- the summands modulo `2 ^ n`
  have e3 : (Xs.map fun X => BitSeq.val σ X ((n + 1) * b)).sum % 2 ^ n =
      (Xs.map fun X => BitSeq.val σ X n).sum % 2 ^ n := by
    rw [List.sum_nat_mod, List.map_map]
    congr 2
    exact List.map_congr_left fun X _ => BitSeq.val_mod σ X hn
  rw [e1, e2, e3]

@[blueprint "aux:arithimpl-sum-sumblock-pos"
  (statement := /-- $b(m)\ge1$. -/)]
theorem one_le_sumBlock (m : ℕ) : 1 ≤ sumBlock m := le_max_left _ _

@[blueprint "aux:arithimpl-sum-le-two-pow-sumblock"
  (statement := /-- $m\le2^{b(m)}$: the block length for $m$ numbers has the capacity for $m$
    numbers. -/)]
theorem le_two_pow_sumBlock (m : ℕ) : m ≤ 2 ^ sumBlock m :=
  (Nat.le_pow_clog one_lt_two m).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))

@[blueprint "aux:arithimpl-sum-two-pow-sumblock-le"
  (statement := /-- $2^{b(m)}\le2m+2$. -/)]
theorem two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2 := by
  unfold sumBlock
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 : 2 ^ (Nat.clog 2 m).pred < m := Nat.pow_pred_clog_lt_self one_lt_two h
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos one_lt_two h
    have e : max 1 (Nat.clog 2 m) = (Nat.clog 2 m).pred + 1 := by
      rw [Nat.pred_eq_sub_one]
      omega
    rw [e, pow_succ]
    omega
  · have h0 : Nat.clog 2 m = 0 := Nat.clog_of_right_le_one h 2
    rw [h0]
    simp

@[blueprint "lem:arith-sum-val-usum"
  (statement := /-- For every list of bit sequences and every $n$:
    $\mathrm{val}^n_\sigma(\mathrm{usum}(X^{(1)},\dots,X^{(m)}))=
    \bigl(\sum_t\mathrm{val}^n_\sigma(X^{(t)})\bigr)\bmod2^n$. -/)]
theorem val_usum (σ : V → Bool) (Xs : List (BitSeq V)) (n : ℕ) :
    BitSeq.val σ (usum Xs) n = (Xs.map fun X => BitSeq.val σ X n).sum % 2 ^ n :=
  val_usumB σ (one_le_sumBlock _) (le_two_pow_sumBlock _) n

/-! ### The signed layer -/

section Signed

variable {m B B' : ℕ}

@[simp, blueprint "aux:arithimpl-sum-length-poslist"
  (statement := /-- The lists of the positive and of the negative parts of $m$ interfaces have
    length $m$. -/)]
theorem length_posList (xs : Fin m → Interface V B) :
    (posList xs).length = m ∧ (negList xs).length = m := by
  simp [posList, negList]

@[blueprint "aux:arithimpl-sum-mem-poslist"
  (statement := /-- The members of the list of the positive (negative) parts of
    $x_0,\dots,x_{m-1}$ are the bit sequences $x_t^+$ ($x_t^-$), $t<m$. -/)]
theorem mem_posList {xs : Fin m → Interface V B} {X : BitSeq V} :
    (X ∈ posList xs ↔ ∃ t, posPart (xs t) = X) ∧
      (X ∈ negList xs ↔ ∃ t, negPart (xs t) = X) := by
  simp [posList, negList, List.mem_ofFn]

@[blueprint "aux:arithimpl-sum-sum-map-poslist"
  (statement := /-- For a function $f$ on bit sequences:
    $\sum_{X\in(x_{m-1}^+,\dots,x_0^+)}f(X)=\sum_{t<m}f(x_t^+)$, and likewise for the negative
    parts. -/)]
theorem sum_map_posList (f : BitSeq V → ℕ) (xs : Fin m → Interface V B) :
    ((posList xs).map f).sum = ∑ t : Fin m, f (posPart (xs t)) ∧
      ((negList xs).map f).sum = ∑ t : Fin m, f (negPart (xs t)) := by
  constructor
  · rw [posList, List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]
    rfl
  · rw [negList, List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]
    rfl

@[blueprint "aux:arithimpl-sum-val-parts-le"
  (statement := /-- For a $B$-interface $x$ and $n\ge B$: the first $n$ bits of $x^+$ and of
    $x^-$ have values at most $2^B-1$. -/)]
theorem val_parts_le (σ : V → Bool) (x : Interface V B) {n : ℕ} (h : B ≤ n) :
    BitSeq.val σ (posPart x) n ≤ 2 ^ B - 1 ∧ BitSeq.val σ (negPart x) n ≤ 2 ^ B - 1 := by
  have hx := x.magVal_lt σ
  rw [val_posPart, val_negPart, val_magSeq σ x h]
  constructor <;> split_ifs <;> omega

@[blueprint "aux:arithimpl-sum-width-bound"
  (statement := /-- \emph{The exact width suffices:}
    $m\,(2^B-1)<2^{B+\lceil\log_2(m+1)\rceil}$. -/)]
theorem mul_two_pow_sub_one_lt (m B : ℕ) : m * (2 ^ B - 1) < 2 ^ (B + Nat.clog 2 (m + 1)) := by
  have h3 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog one_lt_two _
  have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
  calc m * (2 ^ B - 1) ≤ m * 2 ^ B := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < (m + 1) * 2 ^ B := by nlinarith
    _ ≤ 2 ^ Nat.clog 2 (m + 1) * 2 ^ B := Nat.mul_le_mul_right _ h3
    _ = 2 ^ (B + Nat.clog 2 (m + 1)) := by rw [pow_add, mul_comm]

@[blueprint "lem:arith-sum-val-usumb-parts"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ and
    $W=B+\lceil\log_2(m+1)\rceil$: the first $W$ bits of the unsigned iterated sums of the
    positive and of the negative parts have the values $\sum_t\mathrm{val}^W_\sigma(x_t^+)$ and
    $\sum_t\mathrm{val}^W_\sigma(x_t^-)$ (no reduction modulo $2^W$ occurs). -/)]
theorem val_usumB_parts (σ : V → Bool) (xs : Fin m → Interface V B) :
    BitSeq.val σ (usumB (sumBlock m) (posList xs)) (B + Nat.clog 2 (m + 1)) =
        ∑ t : Fin m, BitSeq.val σ (posPart (xs t)) (B + Nat.clog 2 (m + 1)) ∧
      BitSeq.val σ (usumB (sumBlock m) (negList xs)) (B + Nat.clog 2 (m + 1)) =
        ∑ t : Fin m, BitSeq.val σ (negPart (xs t)) (B + Nat.clog 2 (m + 1)) := by
  have hBW : B ≤ B + Nat.clog 2 (m + 1) := Nat.le_add_right _ _
  have hbound := mul_two_pow_sub_one_lt m B
  constructor
  · rw [val_usumB σ (one_le_sumBlock m)
      (by rw [(length_posList xs).1]; exact le_two_pow_sumBlock m), (sum_map_posList _ xs).1]
    apply Nat.mod_eq_of_lt
    refine lt_of_le_of_lt ?_ hbound
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m))
      (fun t => BitSeq.val σ (posPart (xs t)) (B + Nat.clog 2 (m + 1))) (2 ^ B - 1)
      fun t _ => (val_parts_le σ (xs t) hBW).1
    simpa using this
  · rw [val_usumB σ (one_le_sumBlock m)
      (by rw [(length_posList xs).2]; exact le_two_pow_sumBlock m), (sum_map_posList _ xs).2]
    apply Nat.mod_eq_of_lt
    refine lt_of_le_of_lt ?_ hbound
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m))
      (fun t => BitSeq.val σ (negPart (xs t)) (B + Nat.clog 2 (m + 1))) (2 ^ B - 1)
      fun t _ => (val_parts_le σ (xs t) hBW).2
    simpa using this

@[blueprint "lem:arith-sum-val-sumi"
  (statement := /-- \emph{I1 for signed iterated addition, arbitrary operands.} For
    $B$-interfaces $x_0,\dots,x_{m-1}$ over any variables and every assignment $\sigma$ (also
    when some $x_t$ is a negative zero):
    $\mathrm{val}_\sigma(\mathsf{Sum}_m(x_0,\dots,x_{m-1}))=
    \sum_{t<m}\mathrm{val}_\sigma(x_t)$. -/)]
theorem val_sumI (σ : V → Bool) (xs : Fin m → Interface V B) :
    (sumI xs).val σ = ∑ t : Fin m, (xs t).val σ := by
  have hBW : B ≤ B + Nat.clog 2 (m + 1) := Nat.le_add_right _ _
  rw [sumI, val_normI, (val_usumB_parts σ xs).1, (val_usumB_parts σ xs).2]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => (val_eq_posPart_sub_negPart σ (xs t) hBW).symm

@[blueprint "lem:arith-sum-iscan-sumi"
  (statement := /-- \emph{I1 for signed iterated addition, canonicity.}
    $\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ is canonical under every assignment, for all
    interfaces $x_t$. -/)]
theorem isCan_sumI (σ : V → Bool) (xs : Fin m → Interface V B) : (sumI xs).IsCan σ :=
  isCan_normI σ _ _ _

end Signed

@[blueprint "lem:arith-sum-val-template"
  (statement := /-- \emph{I1 for the iterated-addition template (value).} For all $m,B$ and
    every assignment $\sigma$ of the formal input bits:
    $\mathrm{val}_\sigma(\mathsf{Sum}_{m,B})=\sum_{t<m}\mathrm{val}_\sigma(x_t)$. -/)]
theorem val_sumTemplate (m B : ℕ) (σ : ArithVar m B → Bool) :
    (sumTemplate m B).val σ = ∑ t : Fin m, (ArithVar.input t).val σ :=
  val_sumI σ _

@[blueprint "lem:arith-sum-iscan-template"
  (statement := /-- \emph{I1 for the iterated-addition template (canonicity).}
    $\mathsf{Sum}_{m,B}$ is canonical under every assignment of the formal input bits. -/)]
theorem isCan_sumTemplate (m B : ℕ) (σ : ArithVar m B → Bool) : (sumTemplate m B).IsCan σ :=
  isCan_sumI σ _

/-! ### Substitution, padding, the last input -/

@[simp, blueprint "aux:arithimpl-sum-subst-wincat"
  (statement := /-- $\mathrm{cat}_{b,p}(\Lambda)\theta=\mathrm{cat}_{b,p}(\Lambda\theta)$. -/)]
theorem winCat_subst (θ : V → Formula W) (b par : ℕ) (Λ : ℕ → List (Formula V)) :
    BitSeq.subst θ (winCat b par Λ) = winCat b par fun q => (Λ q).map (Formula.subst θ) := by
  funext i
  by_cases hi : i < par * b <;> simp [BitSeq.subst, winCat, hi]

@[simp, blueprint "lem:arith-sum-subst-usumb"
  (statement := /-- \emph{The unsigned iterated sum commutes with substitution:}
    $\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})\theta=
    \mathrm{usum}_b(X^{(1)}\theta,\dots,X^{(m)}\theta)$. -/)]
theorem usumB_subst (θ : V → Formula W) (b : ℕ) (Xs : List (BitSeq V)) :
    BitSeq.subst θ (usumB b Xs) = usumB b (Xs.map (BitSeq.subst θ)) := by
  rw [usumB, subst_uadd, winCat_subst, winCat_subst]
  simp only [wlist_subst]
  rfl

section SignedSubst

variable {m B B' : ℕ}

@[blueprint "aux:arithimpl-sum-subst-poslist"
  (statement := /-- The lists of the parts of $x_0\theta,\dots,x_{m-1}\theta$ are the lists of
    the parts of $x_0,\dots,x_{m-1}$ with $\theta$ applied. -/)]
theorem posList_subst (θ : V → Formula W) (xs : Fin m → Interface V B) :
    (posList fun t => (xs t).subst θ) = (posList xs).map (BitSeq.subst θ) ∧
      (negList fun t => (xs t).subst θ) = (negList xs).map (BitSeq.subst θ) := by
  simp [posList, negList, List.map_ofFn, Function.comp_def]

@[simp, blueprint "lem:arith-sum-subst-sumi"
  (statement := /-- \emph{Signed iterated addition commutes with substitution:}
    $\mathsf{Sum}_m(x_0,\dots,x_{m-1})\theta=\mathsf{Sum}_m(x_0\theta,\dots,x_{m-1}\theta)$. -/)]
theorem sumI_subst (θ : V → Formula W) (xs : Fin m → Interface V B) :
    (sumI xs).subst θ = sumI fun t => (xs t).subst θ := by
  rw [sumI, normI_subst, usumB_subst, usumB_subst, ← (posList_subst θ xs).1,
    ← (posList_subst θ xs).2]
  rfl

@[blueprint "lem:arith-sum-sumof-eq"
  (statement := /-- For templates completed from the iterated-addition template (with any
    addition template), the composite expression $\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ of the
    arithmetic package (the template with the bits of the $x_t$ substituted for the formal
    input bits) \emph{is} the interface
    $\mathrm{norm}_W(\mathrm{usum}_b(x_t^+),\mathrm{usum}_b(x_t^-))$, for arbitrary
    $B$-interfaces over any variables. -/)]
theorem sumOf_eq_sumI (add : (B : ℕ) → Interface (ArithVar 2 B) (B + 1))
    (xs : Fin m → Interface V B) :
    (ArithTemplates.ofAddSum add sumTemplate).sumOf xs = sumI xs := by
  rw [ArithTemplates.sumOf]
  change (sumI fun t => ArithVar.input t).subst (ArithVar.assign xs) = sumI xs
  rw [sumI_subst]
  have h : (fun t => (ArithVar.input t : Interface (ArithVar m B) B).subst (ArithVar.assign xs)) =
      xs := funext fun t => ArithVar.input_subst_assign xs t
  rw [h]

@[simp, blueprint "aux:arithimpl-sum-poslist-pad"
  (statement := /-- Padding the interfaces does not change the lists of their parts. -/)]
theorem posList_pad (xs : Fin m → Interface V B) (h : B ≤ B') :
    (posList fun t => (xs t).pad h) = posList xs ∧
      (negList fun t => (xs t).pad h) = negList xs := by
  simp [posList, negList]

@[blueprint "lem:arith-sum-poslist-succ"
  (statement := /-- The list of the positive (negative) parts of $x_0,\dots,x_m$ is $x_m^+$
    ($x_m^-$) followed by the list of the positive (negative) parts of
    $x_0,\dots,x_{m-1}$. -/)]
theorem posList_succ (xs : Fin (m + 1) → Interface V B) :
    posList xs = posPart (xs (Fin.last m)) :: posList (fun t : Fin m => xs t.castSucc) ∧
      negList xs = negPart (xs (Fin.last m)) :: negList (fun t : Fin m => xs t.castSucc) := by
  rw [posList, negList, List.ofFn_succ', List.ofFn_succ']
  simp [posList, negList]

end SignedSubst

/-! ### Depth (I0) -/

@[blueprint "aux:arithimpl-sum-depth-wincat"
  (statement := /-- If the lists $\Lambda_q$ with $qb\le i$ have depth $\le e$, the bit of
    $\mathrm{cat}_{b,p}(\Lambda)$ at the position $i$ has depth $\le e+4$. -/)]
theorem depth_winCat_le {b par : ℕ} {Λ : ℕ → List (Formula V)} {e i : ℕ}
    (h : ∀ q, q * b ≤ i → depthList (Λ q) ≤ e) : (winCat b par Λ i).depth ≤ e + 4 := by
  rcases winCat_cases b par Λ i with h0 | ⟨q, k, hq, h1⟩
  · rw [h0]
    simp
  · rw [h1]
    have h2 := depth_tallyBit_le (Λ q) k
    have h3 := h q hq
    omega

@[blueprint "lem:arith-sum-depth-usumb"
  (statement := /-- If the bits $X^{(t)}_k$, $k<n+b$, of the bit sequences of a list have
    depth $\le e$, then the bits $i<n$ of $\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})$ have depth
    $\le e+11$. -/)]
theorem depth_usumB_le {b : ℕ} {Xs : List (BitSeq V)} {n e : ℕ}
    (hX : ∀ X ∈ Xs, ∀ k < n + b, (X k).depth ≤ e) {i : ℕ} (hi : i < n) :
    (usumB b Xs i).depth ≤ e + 11 := by
  have hw : ∀ par, ∀ k ≤ i, (winCat b par (fun q => wlist Xs (q * b) b) k).depth ≤ e + 4 :=
    fun par k hk => depth_winCat_le fun q hq =>
      depthList_wlist_le fun X hXs j hj => hX X hXs _ (by omega)
  exact depth_uadd_le (hw 0) (hw 1)

section SignedBounds

variable {m B : ℕ}

@[blueprint "lem:arith-sum-depth-sumi"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ of depth $\le e$, the interface
    $\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ has depth $\le e+23$. -/)]
theorem depth_sumI_le {xs : Fin m → Interface V B} {e : ℕ} (hx : ∀ t, (xs t).depth ≤ e) :
    (sumI xs).depth ≤ e + 23 := by
  have hP : ∀ k < B + Nat.clog 2 (m + 1),
      (usumB (sumBlock m) (posList xs) k).depth ≤ e + 2 + 11 := fun k hk =>
    depth_usumB_le (fun X hX j _ => by
      obtain ⟨t, rfl⟩ := mem_posList.1.1 hX
      exact (depth_parts_le (hx t) j).1) hk
  have hN : ∀ k < B + Nat.clog 2 (m + 1),
      (usumB (sumBlock m) (negList xs) k).depth ≤ e + 2 + 11 := fun k hk =>
    depth_usumB_le (fun X hX j _ => by
      obtain ⟨t, rfl⟩ := mem_posList.2.1 hX
      exact (depth_parts_le (hx t) j).2) hk
  exact depth_normI_le hP hN

end SignedBounds

@[blueprint "lem:arith-sum-depth-template"
  (statement := /-- \emph{I0 for the iterated-addition template (depth).} For all $m,B$,
    $\mathsf{Sum}_{m,B}$ has depth at most $23$. -/)]
theorem depth_sumTemplate_le (m B : ℕ) : (sumTemplate m B).depth ≤ 23 := by
  have h := depth_sumI_le (xs := fun t : Fin m => (ArithVar.input t : Interface (ArithVar m B) B))
    (e := 0) fun t => (depth_size_input t).1.le
  simpa [sumTemplate] using h

/-! ### Size (I0) -/

@[blueprint "aux:arithimpl-sum-size-wincat"
  (statement := /-- If the lists $\Lambda_q$ with $qb\le i$ have at most $\ell$ formulas and
    total size at most $S$, the bit of $\mathrm{cat}_{b,p}(\Lambda)$ at the position $i$ has
    size at most $\ell\,(2S+4)+1$. -/)]
theorem size_winCat_le {b par : ℕ} {Λ : ℕ → List (Formula V)} {ℓ S i : ℕ}
    (h : ∀ q, q * b ≤ i → (Λ q).length ≤ ℓ ∧ sizeList (Λ q) ≤ S) :
    (winCat b par Λ i).size ≤ ℓ * (2 * S + 4) + 1 := by
  rcases winCat_cases b par Λ i with h0 | ⟨q, k, hq, h1⟩
  · rw [h0]
    simp
  · rw [h1]
    have h2 := size_tallyBit_le (Λ q) k
    have h3 : (Λ q).length * (2 * sizeList (Λ q) + 4) ≤ ℓ * (2 * S + 4) :=
      Nat.mul_le_mul (h q hq).1 (by have := (h q hq).2; omega)
    omega

@[blueprint "lem:arith-sum-size-usumb"
  (statement := /-- If the bits $X^{(t)}_k$, $k<n+b$, of the $m$ bit sequences of a list have
    size $\le M$, then for $i<n$, with $\ell=m(2^b-1)$:
    $|\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})_i|\le12\,(\ell(2\ell M+4)+2)(i+1)^2$. -/)]
theorem size_usumB_le {b : ℕ} {Xs : List (BitSeq V)} {n M : ℕ}
    (hX : ∀ X ∈ Xs, ∀ k < n + b, (X k).size ≤ M) {i : ℕ} (hi : i < n) :
    (usumB b Xs i).size ≤
      12 * (Xs.length * (2 ^ b - 1) * (2 * (Xs.length * (2 ^ b - 1) * M) + 4) + 1 + 1) *
        (i + 1) ^ 2 := by
  have hw : ∀ par, ∀ k ≤ i, (winCat b par (fun q => wlist Xs (q * b) b) k).size ≤
      Xs.length * (2 ^ b - 1) * (2 * (Xs.length * (2 ^ b - 1) * M) + 4) + 1 :=
    fun par k hk => size_winCat_le fun q hq =>
      ⟨(length_wlist Xs (q * b) b).le,
        sizeList_wlist_le fun X hXs j hj => hX X hXs _ (by omega)⟩
  exact size_uadd_le (hw 0) (hw 1)

section SignedSize

variable {m B : ℕ}

@[blueprint "lem:arith-sum-size-sumi"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ all of whose bits have size
    $\le M_0$, with $b=b(m)$, $\ell=m(2^b-1)$, $W=B+\lceil\log_2(m+1)\rceil$ and
    $T=\ell\,(2\ell(2M_0+2)+4)+2$: the interface $\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ has size at
    most $30\,(12\,T\,W^2+1)(W+1)^3$. -/)]
theorem size_sumI_le {xs : Fin m → Interface V B} {M₀ : ℕ} (hs : ∀ t, (xs t).sign.size ≤ M₀)
    (hmag : ∀ t (i : Fin B), ((xs t).mag i).size ≤ M₀) :
    (sumI xs).size ≤
      30 * (12 * (m * (2 ^ sumBlock m - 1) *
          (2 * (m * (2 ^ sumBlock m - 1) * (2 * M₀ + 2)) + 4) + 1 + 1) *
        (B + Nat.clog 2 (m + 1)) ^ 2 + 1) * (B + Nat.clog 2 (m + 1) + 1) ^ 3 := by
  have hmono : ∀ k < B + Nat.clog 2 (m + 1), ∀ T : ℕ,
      12 * T * (k + 1) ^ 2 ≤ 12 * T * (B + Nat.clog 2 (m + 1)) ^ 2 := fun k hk T =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
  have hP : ∀ k < B + Nat.clog 2 (m + 1), (usumB (sumBlock m) (posList xs) k).size ≤
      12 * (m * (2 ^ sumBlock m - 1) *
        (2 * (m * (2 ^ sumBlock m - 1) * (2 * M₀ + 2)) + 4) + 1 + 1) *
        (B + Nat.clog 2 (m + 1)) ^ 2 := fun k hk => by
    have h := size_usumB_le (b := sumBlock m) (Xs := posList xs) (M := 2 * M₀ + 2)
      (fun X hX j _ => by
        obtain ⟨t, rfl⟩ := mem_posList.1.1 hX
        exact (size_parts_le (hs t) (hmag t) j).1) hk
    rw [(length_posList xs).1] at h
    exact h.trans (hmono k hk _)
  have hN : ∀ k < B + Nat.clog 2 (m + 1), (usumB (sumBlock m) (negList xs) k).size ≤
      12 * (m * (2 ^ sumBlock m - 1) *
        (2 * (m * (2 ^ sumBlock m - 1) * (2 * M₀ + 2)) + 4) + 1 + 1) *
        (B + Nat.clog 2 (m + 1)) ^ 2 := fun k hk => by
    have h := size_usumB_le (b := sumBlock m) (Xs := negList xs) (M := 2 * M₀ + 2)
      (fun X hX j _ => by
        obtain ⟨t, rfl⟩ := mem_posList.2.1 hX
        exact (size_parts_le (hs t) (hmag t) j).2) hk
    rw [(length_posList xs).2] at h
    exact h.trans (hmono k hk _)
  exact size_normI_le hP hN

end SignedSize

@[blueprint "aux:arithimpl-sum-clog-le"
  (statement := /-- $\lceil\log_2(m+1)\rceil\le m$. -/)]
theorem clog_succ_le (m : ℕ) : Nat.clog 2 (m + 1) ≤ m :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self

@[blueprint "aux:arithimpl-sum-size-arith"
  (statement := /-- For natural numbers $m$ and $u\le2(m+1)^2$:
    $u\,(2\cdot4u+4)+2\le42\,(m+1)^4$. -/)]
theorem size_arith_sum {m u : ℕ} (hu : u ≤ 2 * (m + 1) ^ 2) :
    u * (2 * (u * (2 * 1 + 2)) + 4) + 1 + 1 ≤ 42 * (m + 1) ^ 4 := by
  have hv : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have e : (m + 1) ^ 4 = (m + 1) ^ 2 * (m + 1) ^ 2 := by ring
  rw [e]
  generalize (m + 1) ^ 2 = v at *
  have h1 : u * (2 * (u * (2 * 1 + 2)) + 4) ≤ 2 * v * (2 * (2 * v * (2 * 1 + 2)) + 4) :=
    Nat.mul_le_mul hu (by omega)
  nlinarith [Nat.mul_le_mul hv hv]

@[blueprint "lem:arith-sum-size-template"
  (statement := /-- \emph{I0 for the iterated-addition template (size).} For all $m,B$:
    $|\mathsf{Sum}_{m,B}|\le15150\,(m+1)^4(m+B+1)^5$. -/)]
theorem size_sumTemplate_le (m B : ℕ) :
    (sumTemplate m B).size ≤ 15150 * (m + 1) ^ 4 * (m + B + 1) ^ 5 := by
  have h := size_sumI_le (xs := fun t : Fin m => (ArithVar.input t : Interface (ArithVar m B) B))
    (M₀ := 1) (by simp [ArithVar.input]) (by simp [ArithVar.input])
  -- the number of formulas of a weighted list
  have hu : m * (2 ^ sumBlock m - 1) ≤ 2 * (m + 1) ^ 2 := by
    have h1 := two_pow_sumBlock_le m
    have h2 : m * (2 ^ sumBlock m - 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hT := size_arith_sum hu
  -- the width
  have hW : B + Nat.clog 2 (m + 1) + 1 ≤ m + B + 1 := by
    have := clog_succ_le m
    omega
  have hW2 : (B + Nat.clog 2 (m + 1)) ^ 2 ≤ (m + B + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hW3 : (B + Nat.clog 2 (m + 1) + 1) ^ 3 ≤ (m + B + 1) ^ 3 := Nat.pow_le_pow_left hW 3
  have hpos : 1 ≤ (m + 1) ^ 4 * (m + B + 1) ^ 2 :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by positivity))
  have h1 : 12 * (m * (2 ^ sumBlock m - 1) *
      (2 * (m * (2 ^ sumBlock m - 1) * (2 * 1 + 2)) + 4) + 1 + 1) *
      (B + Nat.clog 2 (m + 1)) ^ 2 + 1 ≤ 505 * ((m + 1) ^ 4 * (m + B + 1) ^ 2) := by
    have h2 : 12 * (m * (2 ^ sumBlock m - 1) *
        (2 * (m * (2 ^ sumBlock m - 1) * (2 * 1 + 2)) + 4) + 1 + 1) *
        (B + Nat.clog 2 (m + 1)) ^ 2 ≤ 12 * (42 * (m + 1) ^ 4) * (m + B + 1) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) hW2
    have e : 12 * (42 * (m + 1) ^ 4) * (m + B + 1) ^ 2 =
        504 * ((m + 1) ^ 4 * (m + B + 1) ^ 2) := by ring
    omega
  have h3 : 30 * (12 * (m * (2 ^ sumBlock m - 1) *
      (2 * (m * (2 ^ sumBlock m - 1) * (2 * 1 + 2)) + 4) + 1 + 1) *
      (B + Nat.clog 2 (m + 1)) ^ 2 + 1) * (B + Nat.clog 2 (m + 1) + 1) ^ 3 ≤
      30 * (505 * ((m + 1) ^ 4 * (m + B + 1) ^ 2)) * (m + B + 1) ^ 3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hW3
  have e : 30 * (505 * ((m + 1) ^ 4 * (m + B + 1) ^ 2)) * (m + B + 1) ^ 3 =
      15150 * (m + 1) ^ 4 * (m + B + 1) ^ 5 := by ring
  exact (h.trans h3).trans e.le

@[blueprint "lem:arith-sum-size-template-pos"
  (statement := /-- For $B\ge1$: $|\mathsf{Sum}_{m,B}|\le484800\,(m+B)^9$ (the form
    $c\,(m+B)^c$ of the arithmetic package, up to the monotonicity
    $c\,n^9\le c\,n^c$ for $c\ge9$). -/)]
theorem size_sumTemplate_le_of_pos (m : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    (sumTemplate m B).size ≤ 484800 * (m + B) ^ 9 := by
  have h1 : (m + 1) ^ 4 ≤ (m + B) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (m + B + 1) ^ 5 ≤ (2 * (m + B)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h3 : 15150 * (m + 1) ^ 4 * (m + B + 1) ^ 5 ≤ 15150 * (m + B) ^ 4 * (2 * (m + B)) ^ 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  have e : 15150 * (m + B) ^ 4 * (2 * (m + B)) ^ 5 = 484800 * (m + B) ^ 9 := by ring
  exact ((size_sumTemplate_le m B).trans h3).trans e.le

end ArithImpl

end TC0SubExp
