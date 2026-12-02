import TC0SubExp.ArithImpl.TallyDefs
import TC0SubExp.ArithImpl.AddSem

/-!
# Tallies: semantics, depth and size

Theorem module on the definitions of `TC0SubExp.ArithImpl.TallyDefs`. Everything here is
ordinary mathematics about truth values, depths and sizes; no PTK derivation occurs.

* Operations on bit sequences: `BitSeq.eval_ofNat`, `BitSeq.val_ofNat`, `BitSeq.val_take`,
  `BitSeq.val_add_shift` (a number is its low part plus `2^a` times its shift),
  `BitSeq.val_mod` (the first `n` bits are the value modulo `2^n`),
  `BitSeq.val_eq_of_testBit` (the bridge from binary digits to values).
* The tally: **`eval_tallyBit`** (`tallyBit As k` is true iff the number of true formulas of
  `As` has the binary digit `1` at position `k`), `val_tally`, `tallyBit_eq_bot` (the bits
  above the length of the list are the formula `⊥`).
* Weighted lists: `countP_wblock` (the number of true formulas of a weighted block is the
  value of the block), `countP_wlist`, `length_wblock`, `length_wlist`, `wlist_cons`.
* Substitution commutes with every construction (`tallyBit_subst`, `wblock_subst`,
  `wlist_subst`, …).
* Depth: `depth_tallyBit_le` (`+4`). Size: `size_tallyBit_le`
  (`≤ ℓ (2 S + 4) + 1` for a list of `ℓ` formulas of total size `S`), `sizeList_wblock_le`,
  `sizeList_wlist_le`, `depthList_wlist_le`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u v

open Formula

variable {V : Type u} {W : Type v}

/-! ### Operations on bit sequences -/

namespace BitSeq

@[simp, blueprint "aux:arithimpl-tally-eval-ofnat"
  (statement := /-- The $i$-th bit of the constant bit sequence $\underline c$ has the truth
    value of the $i$-th binary digit of $c$. -/)]
theorem eval_ofNat (σ : V → Bool) (c i : ℕ) :
    ((BitSeq.ofNat c : BitSeq V) i).eval σ = c.testBit i := by
  unfold BitSeq.ofNat
  cases c.testBit i <;> simp

@[blueprint "lem:arith-sum-val-of-testbit"
  (statement := /-- \emph{From binary digits to values.} If $\sigma(X_i)$ is the $i$-th binary
    digit of a natural number $c$ for all $i<n$, then $\mathrm{val}^n_\sigma(X)=c\bmod2^n$. -/)]
theorem val_eq_of_testBit {σ : V → Bool} {X : BitSeq V} {n c : ℕ}
    (h : ∀ i < n, (X i).eval σ = c.testBit i) : BitSeq.val σ X n = c % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitSeq.testBit_val, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp [hi, h i hi]
  · simp [hi]

@[blueprint "lem:arith-sum-val-ofnat"
  (statement := /-- $\mathrm{val}^n_\sigma(\underline c)=c\bmod2^n$. -/)]
theorem val_ofNat (σ : V → Bool) (c n : ℕ) :
    BitSeq.val σ (BitSeq.ofNat c : BitSeq V) n = c % 2 ^ n :=
  val_eq_of_testBit fun i _ => eval_ofNat σ c i

@[blueprint "lem:arith-sum-val-mod"
  (statement := /-- For $n\le n'$: $\mathrm{val}^{n'}_\sigma(X)\bmod2^n=\mathrm{val}^n_\sigma(X)$
    (the first $n$ bits are the number modulo $2^n$). -/)]
theorem val_mod (σ : V → Bool) (X : BitSeq V) {n n' : ℕ} (h : n ≤ n') :
    BitSeq.val σ X n' % 2 ^ n = BitSeq.val σ X n := by
  have key : BitSeq.val σ X n = BitSeq.val σ X n' % 2 ^ n :=
    val_eq_of_testBit fun i hi => by
      rw [BitSeq.testBit_val]
      simp [lt_of_lt_of_le hi h]
  exact key.symm

@[blueprint "lem:arith-sum-val-add-shift"
  (statement := /-- $\mathrm{val}^{a+b}_\sigma(X)=\mathrm{val}^a_\sigma(X)+
    2^a\,\mathrm{val}^b_\sigma(X_a,X_{a+1},\dots)$: a number is its low part plus $2^a$ times
    its shift by $a$ positions. -/)]
theorem val_add_shift (σ : V → Bool) (X : BitSeq V) (a b : ℕ) :
    BitSeq.val σ X (a + b) = BitSeq.val σ X a + 2 ^ a * BitSeq.val σ (BitSeq.shift a X) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, BitSeq.val_succ, ih, BitSeq.val_succ, pow_add]
    simp only [BitSeq.shift]
    ring

@[blueprint "lem:arith-sum-val-take"
  (statement := /-- The first $n$ bits of the truncation of $X$ to $b$ bits have the value
    $\mathrm{val}^{\min(n,b)}_\sigma(X)$. -/)]
theorem val_take (σ : V → Bool) (X : BitSeq V) (b n : ℕ) :
    BitSeq.val σ (BitSeq.take b X) n = BitSeq.val σ X (min n b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [BitSeq.val_succ, ih]
    by_cases h : n < b
    · have h1 : min (n + 1) b = min n b + 1 := by omega
      have h2 : min n b = n := by omega
      rw [h1, BitSeq.val_succ, h2]
      simp [BitSeq.take, h]
    · have h1 : min (n + 1) b = min n b := by omega
      rw [h1]
      simp [BitSeq.take, h]

@[simp, blueprint "aux:arithimpl-tally-subst-ofnat"
  (statement := /-- $\underline c\,\theta=\underline c$. -/)]
theorem subst_ofNat (θ : V → Formula W) (c : ℕ) :
    BitSeq.subst θ (BitSeq.ofNat c : BitSeq V) = BitSeq.ofNat c := by
  funext i
  unfold BitSeq.subst BitSeq.ofNat
  cases c.testBit i <;> simp

@[simp, blueprint "aux:arithimpl-tally-subst-shift"
  (statement := /-- Substitution commutes with the shift of a bit sequence. -/)]
theorem subst_shift (θ : V → Formula W) (a : ℕ) (X : BitSeq V) :
    BitSeq.subst θ (BitSeq.shift a X) = BitSeq.shift a (BitSeq.subst θ X) := rfl

@[simp, blueprint "aux:arithimpl-tally-subst-take"
  (statement := /-- Substitution commutes with the truncation of a bit sequence. -/)]
theorem subst_take (θ : V → Formula W) (b : ℕ) (X : BitSeq V) :
    BitSeq.subst θ (BitSeq.take b X) = BitSeq.take b (BitSeq.subst θ X) := by
  funext i
  unfold BitSeq.subst BitSeq.take
  by_cases h : i < b <;> simp [h]

end BitSeq

/-! ### The tally -/

@[blueprint "aux:arithimpl-tally-eval-and-pair"
  (statement := /-- $\sigma(a\wedge b)=\sigma(a)\wedge\sigma(b)$ for the binary conjunction
    $T_{2,2}(a,b)$. -/)]
theorem eval_and_pair (σ : V → Bool) (a b : Formula V) :
    (Formula.and [a, b]).eval σ = (a.eval σ && b.eval σ) := by
  cases ha : a.eval σ <;> cases hb : b.eval σ <;> simp [ha, hb]

@[blueprint "lem:arith-sum-eval-tallybit"
  (statement := /-- \emph{The tally bit is the binary digit of the count.} Under every
    assignment $\sigma$, $\mathrm{tb}_k(\mathbf A)$ is true iff the number
    $c=\#\{i:\sigma(A_i)=1\}$ has the binary digit $1$ at position $k$. -/)]
theorem eval_tallyBit (σ : V → Bool) (As : List (Formula V)) (k : ℕ) :
    (tallyBit As k).eval σ = (As.countP (eval σ)).testBit k := by
  have hc : As.countP (eval σ) ≤ As.length := List.countP_le_length
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [tallyBit, Formula.eval_or, Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq]
  simp only [List.any_map, Function.comp_def, eval_and_pair]
  simp only [Formula.eval_thr, Formula.eval_neg, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
  generalize As.countP (eval σ) = c at hc ⊢
  constructor
  · rintro ⟨j, -, h1, h2⟩
    have hq : c / 2 ^ k = 2 * j + 1 := Nat.div_eq_of_lt_le h1 h2
    rw [hq]
    omega
  · intro h
    have hq : c / 2 ^ k ≤ As.length / 2 ^ k := Nat.div_le_div_right hc
    have e1 : 2 * (c / 2 ^ k / 2) + 1 = c / 2 ^ k := by omega
    have e2 : 2 * (c / 2 ^ k / 2) + 2 = c / 2 ^ k + 1 := by omega
    refine ⟨c / 2 ^ k / 2, by omega, ?_, ?_⟩
    · rw [e1]
      exact Nat.div_mul_le_self c (2 ^ k)
    · rw [e2, Nat.mul_comm]
      exact Nat.lt_mul_div_succ c hpos

@[blueprint "lem:arith-sum-val-tally"
  (statement := /-- The first $n$ bits of the tally of $\mathbf A$ have the value
    $c\bmod2^n$, where $c$ is the number of formulas of $\mathbf A$ that are true under
    $\sigma$. -/)]
theorem val_tally (σ : V → Bool) (As : List (Formula V)) (n : ℕ) :
    BitSeq.val σ (tally As) n = As.countP (eval σ) % 2 ^ n :=
  BitSeq.val_eq_of_testBit fun k _ => eval_tallyBit σ As k

@[blueprint "lem:arith-sum-tallybit-bot"
  (statement := /-- For $2^k>\ell$ the $k$-th tally bit of a list of $\ell$ formulas is the
    formula $\bot$ (the empty disjunction). -/)]
theorem tallyBit_eq_bot {As : List (Formula V)} {k : ℕ} (h : As.length < 2 ^ k) :
    tallyBit As k = Formula.bot := by
  have h0 : As.length / 2 ^ k = 0 := Nat.div_eq_of_lt h
  simp [tallyBit, h0]

/-! ### Weighted lists -/

@[blueprint "aux:arithimpl-tally-wblock-succ"
  (statement := /-- $\mathrm{wb}(X;a,b+1)$ is $\mathrm{wb}(X;a,b)$ followed by $2^b$ copies of
    $X_{a+b}$. -/)]
theorem wblock_succ (X : BitSeq V) (a b : ℕ) :
    wblock X a (b + 1) = wblock X a b ++ List.replicate (2 ^ b) (X (a + b)) := by
  simp [wblock, List.range_succ]

@[simp, blueprint "aux:arithimpl-tally-wlist-nil"
  (statement := /-- The weighted list of the empty list of bit sequences is empty. -/)]
theorem wlist_nil (a b : ℕ) : wlist ([] : List (BitSeq V)) a b = [] := rfl

@[simp, blueprint "aux:arithimpl-tally-wlist-cons"
  (statement := /-- The weighted list of $X,X^{(1)},\dots,X^{(m)}$ is the weighted block of
    $X$ followed by the weighted list of $X^{(1)},\dots,X^{(m)}$. -/)]
theorem wlist_cons (X : BitSeq V) (Xs : List (BitSeq V)) (a b : ℕ) :
    wlist (X :: Xs) a b = wblock X a b ++ wlist Xs a b := by
  simp [wlist]

@[simp, blueprint "aux:arithimpl-tally-length-wblock"
  (statement := /-- A weighted block of length $b$ has $2^b-1$ formulas. -/)]
theorem length_wblock (X : BitSeq V) (a b : ℕ) : (wblock X a b).length = 2 ^ b - 1 := by
  induction b with
  | zero => simp [wblock]
  | succ b ih =>
    have := Nat.two_pow_pos b
    rw [wblock_succ, List.length_append, ih, List.length_replicate, pow_succ]
    omega

@[simp, blueprint "aux:arithimpl-tally-length-wlist"
  (statement := /-- The weighted list of a block of length $b$ of $m$ bit sequences has
    $m(2^b-1)$ formulas. -/)]
theorem length_wlist (Xs : List (BitSeq V)) (a b : ℕ) :
    (wlist Xs a b).length = Xs.length * (2 ^ b - 1) := by
  induction Xs with
  | nil => simp
  | cons X Xs ih =>
    rw [wlist_cons, List.length_append, ih, length_wblock, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

@[blueprint "lem:arith-sum-countp-wblock"
  (statement := /-- \emph{A weighted block counts its value:} the number of formulas of
    $\mathrm{wb}(X;a,b)$ that are true under $\sigma$ is $\sum_{j<b}2^j\sigma(X_{a+j})$, the
    value of the first $b$ bits of the shift of $X$ by $a$. -/)]
theorem countP_wblock (σ : V → Bool) (X : BitSeq V) (a b : ℕ) :
    (wblock X a b).countP (eval σ) = BitSeq.val σ (BitSeq.shift a X) b := by
  induction b with
  | zero => simp [wblock]
  | succ b ih =>
    rw [wblock_succ, List.countP_append, ih, BitSeq.val_succ, List.countP_replicate]
    simp only [BitSeq.shift]
    cases (X (a + b)).eval σ <;> simp

@[blueprint "lem:arith-sum-countp-wlist"
  (statement := /-- The number of true formulas of the weighted list of the block $[a,a+b)$ of
    $X^{(1)},\dots,X^{(m)}$ is the sum of the values of these blocks. -/)]
theorem countP_wlist (σ : V → Bool) (Xs : List (BitSeq V)) (a b : ℕ) :
    (wlist Xs a b).countP (eval σ) =
      (Xs.map fun X => BitSeq.val σ (BitSeq.shift a X) b).sum := by
  induction Xs with
  | nil => simp
  | cons X Xs ih => rw [wlist_cons, List.countP_append, ih, countP_wblock, List.map_cons,
      List.sum_cons]

@[blueprint "aux:arithimpl-tally-mem-wblock"
  (statement := /-- Every formula of $\mathrm{wb}(X;a,b)$ is a bit $X_{a+j}$ with $j<b$. -/)]
theorem mem_wblock {X : BitSeq V} {a b : ℕ} {A : Formula V} (h : A ∈ wblock X a b) :
    ∃ j < b, A = X (a + j) := by
  simp only [wblock, List.mem_flatMap, List.mem_range, List.mem_replicate] at h
  obtain ⟨j, hj, -, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

@[blueprint "aux:arithimpl-tally-mem-wlist"
  (statement := /-- Every formula of the weighted list of the block $[a,a+b)$ of a list of bit
    sequences is a bit $X_{a+j}$, $j<b$, of a member $X$ of the list. -/)]
theorem mem_wlist {Xs : List (BitSeq V)} {a b : ℕ} {A : Formula V} (h : A ∈ wlist Xs a b) :
    ∃ X ∈ Xs, ∃ j < b, A = X (a + j) := by
  simp only [wlist, List.mem_flatMap] at h
  obtain ⟨X, hX, hA⟩ := h
  exact ⟨X, hX, mem_wblock hA⟩

/-! ### Substitution -/

@[simp, blueprint "aux:arithimpl-tally-subst-tallybit"
  (statement := /-- $\mathrm{tb}_k(\mathbf A)\theta=\mathrm{tb}_k(\mathbf A\theta)$. -/)]
theorem tallyBit_subst (θ : V → Formula W) (As : List (Formula V)) (k : ℕ) :
    (tallyBit As k).subst θ = tallyBit (As.map (Formula.subst θ)) k := by
  simp [tallyBit, List.map_map, Function.comp_def]

@[simp, blueprint "aux:arithimpl-tally-subst-wblock"
  (statement := /-- $\mathrm{wb}(X;a,b)\theta=\mathrm{wb}(X\theta;a,b)$. -/)]
theorem wblock_subst (θ : V → Formula W) (X : BitSeq V) (a b : ℕ) :
    (wblock X a b).map (Formula.subst θ) = wblock (BitSeq.subst θ X) a b := by
  simp [wblock, List.map_flatMap, BitSeq.subst]

@[simp, blueprint "aux:arithimpl-tally-subst-wlist"
  (statement := /-- The weighted list of $X^{(1)}\theta,\dots,X^{(m)}\theta$ is the weighted
    list of $X^{(1)},\dots,X^{(m)}$ with $\theta$ applied. -/)]
theorem wlist_subst (θ : V → Formula W) (Xs : List (BitSeq V)) (a b : ℕ) :
    (wlist Xs a b).map (Formula.subst θ) = wlist (Xs.map (BitSeq.subst θ)) a b := by
  induction Xs with
  | nil => simp
  | cons X Xs ih => rw [wlist_cons, List.map_append, ih, wblock_subst, List.map_cons, wlist_cons]

/-! ### Depth and size -/

@[blueprint "lem:arith-sum-depth-tallybit"
  (statement := /-- $\mathrm{dp}(\mathrm{tb}_k(\mathbf A))\le\max_i\mathrm{dp}(A_i)+4$. -/)]
theorem depth_tallyBit_le (As : List (Formula V)) (k : ℕ) :
    (tallyBit As k).depth ≤ depthList As + 4 := by
  rw [tallyBit, Formula.depth_thr]
  have key : depthList ((List.range ((As.length / 2 ^ k + 1) / 2)).map fun j =>
      Formula.and [thr ((2 * j + 1) * 2 ^ k) As, neg (thr ((2 * j + 2) * 2 ^ k) As)]) ≤
      depthList As + 3 := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [List.mem_map, List.mem_range] at hA
    obtain ⟨j, -, rfl⟩ := hA
    simp only [Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
      Formula.depthList_nil]
    omega
  omega

@[blueprint "lem:arith-sum-size-tallybit"
  (statement := /-- For a list $\mathbf A$ of $\ell$ formulas of total size $S$:
    $|\mathrm{tb}_k(\mathbf A)|\le\ell\,(2S+4)+1$. -/)]
theorem size_tallyBit_le (As : List (Formula V)) (k : ℕ) :
    (tallyBit As k).size ≤ As.length * (2 * sizeList As + 4) + 1 := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hN : (As.length / 2 ^ k + 1) / 2 ≤ As.length := by
    have h1 : As.length / 2 ^ k ≤ As.length := Nat.div_le_self _ _
    omega
  have h := sizeList_map_le (List.range ((As.length / 2 ^ k + 1) / 2))
    (fun j => Formula.and [thr ((2 * j + 1) * 2 ^ k) As, neg (thr ((2 * j + 2) * 2 ^ k) As)])
    (M := 2 * sizeList As + 4) fun j _ => by
      simp only [Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
        Formula.sizeList_nil]
      omega
  rw [List.length_range] at h
  have h2 : (As.length / 2 ^ k + 1) / 2 * (2 * sizeList As + 4) ≤
      As.length * (2 * sizeList As + 4) := Nat.mul_le_mul_right _ hN
  rw [tallyBit, Formula.size_thr]
  omega

@[blueprint "aux:arithimpl-tally-sizelist-wblock"
  (statement := /-- If $|X_{a+j}|\le M$ for $j<b$, the weighted block
    $\mathrm{wb}(X;a,b)$ has total size at most $(2^b-1)M$. -/)]
theorem sizeList_wblock_le {X : BitSeq V} {a b M : ℕ} (hX : ∀ j < b, (X (a + j)).size ≤ M) :
    sizeList (wblock X a b) ≤ (2 ^ b - 1) * M := by
  have h := sizeList_map_le (wblock X a b) id (M := M) fun A hA => by
    obtain ⟨j, hj, rfl⟩ := mem_wblock hA
    exact hX j hj
  rwa [List.map_id, length_wblock] at h

@[blueprint "aux:arithimpl-tally-sizelist-wlist"
  (statement := /-- If $|X_{a+j}|\le M$ for $j<b$ and every member $X$ of a list of $m$ bit
    sequences, the weighted list of the block $[a,a+b)$ has total size at most
    $m(2^b-1)M$. -/)]
theorem sizeList_wlist_le {Xs : List (BitSeq V)} {a b M : ℕ}
    (hX : ∀ X ∈ Xs, ∀ j < b, (X (a + j)).size ≤ M) :
    sizeList (wlist Xs a b) ≤ Xs.length * (2 ^ b - 1) * M := by
  have h := sizeList_map_le (wlist Xs a b) id (M := M) fun A hA => by
    obtain ⟨X, hXs, j, hj, rfl⟩ := mem_wlist hA
    exact hX X hXs j hj
  rwa [List.map_id, length_wlist] at h

@[blueprint "aux:arithimpl-tally-depthlist-wlist"
  (statement := /-- If $\mathrm{dp}(X_{a+j})\le e$ for $j<b$ and every member $X$ of a list of
    bit sequences, the weighted list of the block $[a,a+b)$ has depth at most $e$. -/)]
theorem depthList_wlist_le {Xs : List (BitSeq V)} {a b e : ℕ}
    (hX : ∀ X ∈ Xs, ∀ j < b, (X (a + j)).depth ≤ e) : depthList (wlist Xs a b) ≤ e := by
  rw [Formula.depthList_le_iff]
  intro A hA
  obtain ⟨X, hXs, j, hj, rfl⟩ := mem_wlist hA
  exact hX X hXs j hj

end ArithImpl

end TC0SubExp
