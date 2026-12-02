import TC0SubExp.ArithImpl.ModDefs
import TC0SubExp.ArithImpl.TallySem

/-!
# Reduction modulo constants: semantics, depth and size

Theorem module on the definitions of `TC0SubExp.ArithImpl.ModDefs`. Everything here is ordinary
mathematics about truth values, depths and sizes; no PTK derivation occurs.

## Semantics

* The weighted list modulo `q`: `countP_modList_mod` (its number of true formulas is congruent
  to the value of the bits modulo `q`), `length_modList_le` (at most `W (q - 1)` formulas),
  `mem_modList`.
* **`eval_modIs`** (`modIs q r As` is true iff the number of true formulas of `As` is
  `≡ r (mod q)`) and **`eval_resIs`** (`resIs q X W r` is true iff
  `val^W X mod q = r`): the value of the residue formulas, for every modulus and all
  assignments.
* `eval_geC` (`geC X c n` is true iff `c ≤ val^n X`), `eval_rankIs` (`rankIs Q n X i` is true
  iff `⌊val^n X / Q⌋ = i`), `eval_umodC`, and **`val_umodC`**, `val_umodC_of_le`: the first
  `n` bits (hence any `n' ≥ n` bits) of `umodC Q n X` have the value `val^n X mod Q`.

## Syntax

* Substitution commutes with every construction: `modList_subst`, `modIs_subst`,
  `resIs_subst`, `geC_subst`, `rankIs_subst`, `umodC_subst`.
* Depth: `depth_modIs_le` (`+4`), `depth_resIs_le` (`+4`), `depth_geC_le` (`+5`),
  `depth_rankIs_le` (`+7`), `depth_umodC_le` (`+10`).
* Size: `size_modIs_le` (`≤ (ℓ + 1) (2 S + 5) + 1` for a list of `ℓ` formulas of total size
  `S`), `size_resIs_le`, `size_geC_le`, `size_rankIs_le`, `size_umodC_le`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u v

open Formula

variable {V : Type u} {W : Type v}

/-! ### The weighted list modulo `q` -/

@[simp, blueprint "aux:arithimpl-mod-list-zero"
  (statement := /-- $\mathrm{ml}_q(X;0)$ is the empty list. -/)]
theorem modList_zero (q : ℕ) (X : BitSeq V) : modList q X 0 = [] := rfl

@[blueprint "aux:arithimpl-mod-list-succ"
  (statement := /-- $\mathrm{ml}_q(X;n+1)$ is $2^n\bmod q$ copies of $X_n$ followed by
    $\mathrm{ml}_q(X;n)$ (by definition). -/)]
theorem modList_succ (q : ℕ) (X : BitSeq V) (n : ℕ) :
    modList q X (n + 1) = List.replicate (2 ^ n % q) (X n) ++ modList q X n := rfl

@[blueprint "aux:arithimpl-mod-list-length"
  (statement := /-- For $q\ge1$ the list $\mathrm{ml}_q(X;n)$ has at most $n(q-1)$
    formulas. -/)]
theorem length_modList_le {q : ℕ} (hq : 0 < q) (X : BitSeq V) (n : ℕ) :
    (modList q X n).length ≤ n * (q - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [modList_succ, List.length_append, List.length_replicate, Nat.succ_mul]
    have := Nat.mod_lt (2 ^ n) hq
    omega

@[blueprint "aux:arithimpl-mod-list-mem"
  (statement := /-- Every member of $\mathrm{ml}_q(X;n)$ is a bit $X_k$ with $k<n$. -/)]
theorem mem_modList {q : ℕ} {X : BitSeq V} {n : ℕ} {A : Formula V} (h : A ∈ modList q X n) :
    ∃ k < n, A = X k := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [modList_succ, List.mem_append] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, (List.mem_replicate.1 h).2⟩
    · obtain ⟨k, hk, rfl⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩

@[blueprint "lem:arith-mod-countp-list"
  (statement := /-- \emph{The count of the weighted list is the residue.} Under every
    assignment the number of true formulas of $\mathrm{ml}_q(X;n)$ is congruent to
    $\mathrm{val}^n_\sigma(X)$ modulo $q$ (for every $q$; it is
    $\sum_{k<n}(2^k\bmod q)\,\sigma(X_k)$). -/)]
theorem countP_modList_mod (σ : V → Bool) (q : ℕ) (X : BitSeq V) (n : ℕ) :
    (modList q X n).countP (eval σ) % q = BitSeq.val σ X n % q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [modList_succ, List.countP_append, List.countP_replicate, BitSeq.val_succ]
    have h1 : (if (X n).eval σ = true then 2 ^ n % q else 0) =
        2 ^ n % q * ((X n).eval σ).toNat := by
      cases (X n).eval σ <;> simp
    rw [h1, Nat.add_comm (BitSeq.val σ X n)]
    exact Nat.ModEq.add (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)) ih

/-! ### The residue indicators -/

@[blueprint "lem:arith-mod-eval-modis"
  (statement := /-- $\mathrm{Mod}_{q,r}(\mathbf A)$ is true under $\sigma$ iff the number $c$
    of formulas of $\mathbf A$ that are true under $\sigma$ satisfies $c\bmod q=r$. -/)]
theorem eval_modIs (σ : V → Bool) (q r : ℕ) (As : List (Formula V)) :
    (modIs q r As).eval σ = decide (As.countP (eval σ) % q = r) := by
  have hc : As.countP (eval σ) ≤ As.length := List.countP_le_length
  rw [modIs, Formula.eval_or, Bool.eq_iff_iff]
  simp only [List.any_map, Function.comp_def, Formula.eval_exact, List.any_eq_true,
    List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨v, ⟨-, hv⟩, hcv⟩
    rw [hcv]
    exact hv
  · intro h
    exact ⟨_, ⟨by omega, h⟩, rfl⟩

@[blueprint "lem:arith-mod-eval-resis"
  (statement := /-- \emph{Value of the residue formulas.} For every modulus $q$, every bit
    sequence $X$, all $n,r$ and every assignment $\sigma$: the residue indicator
    $[X]^n_q=r$ is true under $\sigma$ iff $\mathrm{val}^n_\sigma(X)\bmod q=r$. -/)]
theorem eval_resIs (σ : V → Bool) (q : ℕ) (X : BitSeq V) (n r : ℕ) :
    (resIs q X n r).eval σ = decide (BitSeq.val σ X n % q = r) := by
  rw [resIs, eval_modIs, countP_modList_mod]

/-! ### Comparison with constants and reduction modulo a constant -/

@[blueprint "lem:arith-mod-eval-gec"
  (statement := /-- $(X\ge_nc)$ is true under $\sigma$ iff $c\le\mathrm{val}^n_\sigma(X)$. -/)]
theorem eval_geC (σ : V → Bool) (X : BitSeq V) (c n : ℕ) :
    (geC X c n).eval σ = decide (c ≤ BitSeq.val σ X n) := by
  have hx := BitSeq.val_lt σ X n
  unfold geC
  split_ifs with h
  · rw [Formula.eval_neg, eval_ult, BitSeq.val_ofNat, Nat.mod_eq_of_lt h, Bool.eq_iff_iff]
    simp
  · rw [Bool.eq_iff_iff]
    simp
    omega

@[blueprint "lem:arith-mod-eval-rankis"
  (statement := /-- For $Q\ge1$: the rank indicator $\mathrm{rk}_{Q,n}(X)=i$ is true under
    $\sigma$ iff $\lfloor\mathrm{val}^n_\sigma(X)/Q\rfloor=i$. -/)]
theorem eval_rankIs (σ : V → Bool) {Q : ℕ} (hQ : 0 < Q) (n : ℕ) (X : BitSeq V) (i : ℕ) :
    (rankIs Q n X i).eval σ = decide (BitSeq.val σ X n / Q = i) := by
  rw [rankIs, eval_and_pair, Formula.eval_neg, eval_geC, eval_geC, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_le]
  rw [← Nat.le_div_iff_mul_le hQ, ← Nat.div_lt_iff_lt_mul hQ]
  omega

@[blueprint "aux:arithimpl-mod-umodc-high"
  (statement := /-- The bits $j\ge n$ of $[X]^n_Q$ are the formula $\bot$. -/)]
theorem umodC_of_le (Q : ℕ) {n j : ℕ} (h : n ≤ j) (X : BitSeq V) :
    umodC Q n X j = Formula.bot := by
  simp only [umodC, not_lt.mpr h, ↓reduceIte]

@[blueprint "lem:arith-mod-eval-umodc"
  (statement := /-- For $Q\ge1$ and $j<n$: the bit $j$ of $[X]^n_Q$ has under $\sigma$ the
    truth value of the bit $j$ of $X-\underline{iQ}$, where
    $i=\lfloor\mathrm{val}^n_\sigma(X)/Q\rfloor$. -/)]
theorem eval_umodC (σ : V → Bool) {Q : ℕ} (hQ : 0 < Q) {n j : ℕ} (hj : j < n) (X : BitSeq V) :
    (umodC Q n X j).eval σ =
      (usub X (BitSeq.ofNat (BitSeq.val σ X n / Q * Q)) j).eval σ := by
  have hx := BitSeq.val_lt σ X n
  simp only [umodC, hj, ↓reduceIte]
  rw [Formula.eval_or, Bool.eq_iff_iff]
  simp only [List.any_map, Function.comp_def, eval_and_pair, eval_rankIs σ hQ, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, -, hi, hu⟩
    rw [hi]
    exact hu
  · intro h
    exact ⟨_, Nat.lt_succ_of_le (Nat.div_le_div_right hx.le), rfl, h⟩

@[blueprint "lem:arith-mod-val-umodc"
  (statement := /-- \emph{Value of the reduction modulo a constant.} For $Q\ge1$, every bit
    sequence $X$, every $n$ and every assignment $\sigma$:
    $\mathrm{val}^n_\sigma([X]^n_Q)=\mathrm{val}^n_\sigma(X)\bmod Q$. -/)]
theorem val_umodC (σ : V → Bool) {Q : ℕ} (hQ : 0 < Q) (n : ℕ) (X : BitSeq V) :
    BitSeq.val σ (umodC Q n X) n = BitSeq.val σ X n % Q := by
  have hx := BitSeq.val_lt σ X n
  have hle : BitSeq.val σ X n / Q * Q ≤ BitSeq.val σ X n := Nat.div_mul_le_self _ _
  have h1 : BitSeq.val σ (umodC Q n X) n =
      BitSeq.val σ (usub X (BitSeq.ofNat (BitSeq.val σ X n / Q * Q))) n :=
    BitSeq.val_congr fun j hj => eval_umodC σ hQ hj X
  have h2 : BitSeq.val σ (BitSeq.ofNat (BitSeq.val σ X n / Q * Q) : BitSeq V) n =
      BitSeq.val σ X n / Q * Q := by
    rw [BitSeq.val_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt hle hx)]
  rw [h1, val_usub_of_le σ X _ n (by rw [h2]; exact hle), h2]
  have := Nat.div_add_mod (BitSeq.val σ X n) Q
  have e : Q * (BitSeq.val σ X n / Q) = BitSeq.val σ X n / Q * Q := Nat.mul_comm _ _
  omega

@[blueprint "lem:arith-mod-val-umodc-le"
  (statement := /-- For $Q\ge1$ and $n\le n'$:
    $\mathrm{val}^{n'}_\sigma([X]^n_Q)=\mathrm{val}^n_\sigma(X)\bmod Q$ (the bits from $n$ on
    are $\bot$). -/)]
theorem val_umodC_of_le (σ : V → Bool) {Q : ℕ} (hQ : 0 < Q) {n n' : ℕ} (h : n ≤ n')
    (X : BitSeq V) : BitSeq.val σ (umodC Q n X) n' = BitSeq.val σ X n % Q := by
  induction n', h using Nat.le_induction with
  | base => exact val_umodC σ hQ n X
  | succ k hk ih =>
    rw [BitSeq.val_succ, ih, umodC_of_le Q hk X]
    simp

/-! ### Substitution -/

@[simp, blueprint "aux:arithimpl-mod-subst-list"
  (statement := /-- $\mathrm{ml}_q(X;n)\theta=\mathrm{ml}_q(X\theta;n)$. -/)]
theorem modList_subst (θ : V → Formula W) (q : ℕ) (X : BitSeq V) (n : ℕ) :
    (modList q X n).map (Formula.subst θ) = modList q (BitSeq.subst θ X) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [modList_succ, List.map_append, ih, List.map_replicate, modList_succ]
    rfl

@[simp, blueprint "aux:arithimpl-mod-subst-modis"
  (statement := /-- $\mathrm{Mod}_{q,r}(\mathbf A)\theta=\mathrm{Mod}_{q,r}(\mathbf A\theta)$. -/)]
theorem modIs_subst (θ : V → Formula W) (q r : ℕ) (As : List (Formula V)) :
    (modIs q r As).subst θ = modIs q r (As.map (Formula.subst θ)) := by
  simp [modIs, Formula.exact, List.map_map, Function.comp_def]

@[simp, blueprint "aux:arithimpl-mod-subst-resis"
  (statement := /-- $([X]^n_q=r)\theta=([X\theta]^n_q=r)$. -/)]
theorem resIs_subst (θ : V → Formula W) (q : ℕ) (X : BitSeq V) (n r : ℕ) :
    (resIs q X n r).subst θ = resIs q (BitSeq.subst θ X) n r := by
  rw [resIs, modIs_subst, modList_subst, resIs]

@[simp, blueprint "aux:arithimpl-mod-subst-gec"
  (statement := /-- $(X\ge_nc)\theta=(X\theta\ge_nc)$. -/)]
theorem geC_subst (θ : V → Formula W) (X : BitSeq V) (c n : ℕ) :
    (geC X c n).subst θ = geC (BitSeq.subst θ X) c n := by
  unfold geC
  split_ifs
  · rw [Formula.subst_neg, subst_ult, BitSeq.subst_ofNat]
  · simp

@[simp, blueprint "aux:arithimpl-mod-subst-rankis"
  (statement := /-- $(\mathrm{rk}_{Q,n}(X)=i)\theta=(\mathrm{rk}_{Q,n}(X\theta)=i)$. -/)]
theorem rankIs_subst (θ : V → Formula W) (Q n : ℕ) (X : BitSeq V) (i : ℕ) :
    (rankIs Q n X i).subst θ = rankIs Q n (BitSeq.subst θ X) i := by
  simp [rankIs]

@[simp, blueprint "aux:arithimpl-mod-subst-umodc"
  (statement := /-- $[X]^n_Q\,\theta=[X\theta]^n_Q$. -/)]
theorem umodC_subst (θ : V → Formula W) (Q n : ℕ) (X : BitSeq V) :
    BitSeq.subst θ (umodC Q n X) = umodC Q n (BitSeq.subst θ X) := by
  funext j
  have hu : ∀ i, (usub X (BitSeq.ofNat (i * Q)) j).subst θ =
      usub (BitSeq.subst θ X) (BitSeq.ofNat (i * Q)) j := fun i => by
    have h := congrFun (subst_usub θ X (BitSeq.ofNat (i * Q))) j
    rwa [BitSeq.subst_ofNat] at h
  by_cases hj : j < n
  · simp [BitSeq.subst, umodC, hj, List.map_map, Function.comp_def, hu]
  · simp [BitSeq.subst, umodC, hj]

/-! ### Depth -/

@[blueprint "lem:arith-mod-depth-modis"
  (statement := /-- $\mathrm{dp}(\mathrm{Mod}_{q,r}(\mathbf A))\le\max_i\mathrm{dp}(A_i)+4$. -/)]
theorem depth_modIs_le (q r : ℕ) (As : List (Formula V)) :
    (modIs q r As).depth ≤ depthList As + 4 := by
  rw [modIs, Formula.depth_thr]
  have key : depthList (((List.range (As.length + 1)).filter fun v => v % q = r).map fun v =>
      Formula.exact v As) ≤ depthList As + 3 := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [List.mem_map] at hA
    obtain ⟨v, -, rfl⟩ := hA
    simp only [Formula.exact, Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
      Formula.depthList_nil]
    omega
  omega

@[blueprint "lem:arith-mod-depth-resis"
  (statement := /-- If the bits $X_k$, $k<n$, have depth $\le e$, the residue indicator
    $[X]^n_q=r$ has depth $\le e+4$. -/)]
theorem depth_resIs_le {q : ℕ} {X : BitSeq V} {n e : ℕ} (hX : ∀ k < n, (X k).depth ≤ e)
    (r : ℕ) : (resIs q X n r).depth ≤ e + 4 := by
  have h1 : depthList (modList q X n) ≤ e := by
    rw [Formula.depthList_le_iff]
    intro A hA
    obtain ⟨k, hk, rfl⟩ := mem_modList hA
    exact hX k hk
  have h2 := depth_modIs_le q r (modList q X n)
  rw [resIs]
  omega

@[blueprint "aux:arithimpl-mod-depth-ofnat"
  (statement := /-- The bits of a constant bit sequence have depth $1$. -/)]
theorem depth_ofNat (c i : ℕ) : ((BitSeq.ofNat c : BitSeq V) i).depth = 1 := by
  unfold BitSeq.ofNat
  split_ifs <;> simp

@[blueprint "aux:arithimpl-mod-size-ofnat"
  (statement := /-- The bits of a constant bit sequence have size $1$. -/)]
theorem size_ofNat (c i : ℕ) : ((BitSeq.ofNat c : BitSeq V) i).size = 1 := by
  unfold BitSeq.ofNat
  split_ifs <;> simp

@[blueprint "lem:arith-mod-depth-gec"
  (statement := /-- If the bits $X_k$, $k<n$, have depth $\le e$ with $e\ge1$, then
    $(X\ge_nc)$ has depth $\le e+5$. -/)]
theorem depth_geC_le {X : BitSeq V} {n e : ℕ} (hX : ∀ k < n, (X k).depth ≤ e) (he : 1 ≤ e)
    (c : ℕ) : (geC X c n).depth ≤ e + 5 := by
  unfold geC
  split_ifs
  · rw [Formula.depth_neg]
    have h := depth_borrow_le (X := X) (Y := BitSeq.ofNat c) (i := n) (e := e) hX
      (fun k _ => by rw [depth_ofNat]; exact he)
    rw [ult]
    omega
  · simp

@[blueprint "lem:arith-mod-depth-rankis"
  (statement := /-- If the bits $X_k$, $k<n$, have depth $\le e$ with $e\ge1$, the rank
    indicators $\mathrm{rk}_{Q,n}(X)=i$ have depth $\le e+7$. -/)]
theorem depth_rankIs_le {X : BitSeq V} {n e : ℕ} (hX : ∀ k < n, (X k).depth ≤ e) (he : 1 ≤ e)
    (Q i : ℕ) : (rankIs Q n X i).depth ≤ e + 7 := by
  have h1 := depth_geC_le hX he (i * Q)
  have h2 := depth_geC_le hX he ((i + 1) * Q)
  simp only [rankIs, Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
    Formula.depthList_nil]
  omega

@[blueprint "lem:arith-mod-depth-umodc"
  (statement := /-- If the bits $X_k$, $k<n$, have depth $\le e$ with $e\ge1$, every bit of
    $[X]^n_Q$ has depth $\le e+10$. -/)]
theorem depth_umodC_le {X : BitSeq V} {n e : ℕ} (hX : ∀ k < n, (X k).depth ≤ e) (he : 1 ≤ e)
    (Q j : ℕ) : (umodC Q n X j).depth ≤ e + 10 := by
  unfold umodC
  split_ifs with hj
  · rw [Formula.depth_thr]
    have key : depthList ((List.range (2 ^ n / Q + 1)).map fun i =>
        Formula.and [rankIs Q n X i, usub X (BitSeq.ofNat (i * Q)) j]) ≤ e + 9 := by
      rw [Formula.depthList_le_iff]
      intro A hA
      simp only [List.mem_map] at hA
      obtain ⟨i, -, rfl⟩ := hA
      have h1 := depth_rankIs_le hX he Q i
      have h2 := depth_usub_le (X := X) (Y := BitSeq.ofNat (i * Q)) (i := j) (e := e)
        (fun k hk => hX k (by omega)) (fun k _ => by rw [depth_ofNat]; exact he)
      simp only [Formula.depth_thr, Formula.depthList_cons, Formula.depthList_nil]
      omega
    omega
  · simp

/-! ### Size -/

@[blueprint "lem:arith-mod-size-modis"
  (statement := /-- For a list $\mathbf A$ of $\ell$ formulas of total size $S$:
    $|\mathrm{Mod}_{q,r}(\mathbf A)|\le(\ell+1)(2S+5)+1$. -/)]
theorem size_modIs_le (q r : ℕ) (As : List (Formula V)) :
    (modIs q r As).size ≤ (As.length + 1) * (2 * sizeList As + 5) + 1 := by
  have h := sizeList_map_le ((List.range (As.length + 1)).filter fun v => v % q = r)
    (fun v => Formula.exact v As) (M := 2 * sizeList As + 5) fun v _ => by
      simp only [Formula.exact, Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
        Formula.sizeList_nil]
      omega
  have hlen : ((List.range (As.length + 1)).filter fun v => v % q = r).length ≤
      As.length + 1 := (List.length_filter_le _ _).trans (by simp)
  have h2 := Nat.mul_le_mul_right (2 * sizeList As + 5) hlen
  rw [modIs, Formula.size_thr]
  omega

@[blueprint "aux:arithimpl-mod-sizelist-list"
  (statement := /-- If $q\ge1$ and the bits $X_k$, $k<n$, have size $\le M$, the weighted
    list $\mathrm{ml}_q(X;n)$ has total size at most $n(q-1)M$. -/)]
theorem sizeList_modList_le {q : ℕ} (hq : 0 < q) {X : BitSeq V} {n M : ℕ}
    (hX : ∀ k < n, (X k).size ≤ M) : sizeList (modList q X n) ≤ n * (q - 1) * M := by
  have h := sizeList_map_le (modList q X n) id (M := M) fun A hA => by
    obtain ⟨k, hk, rfl⟩ := mem_modList hA
    exact hX k hk
  rw [List.map_id] at h
  exact h.trans (Nat.mul_le_mul_right M (length_modList_le hq X n))

@[blueprint "lem:arith-mod-size-resis"
  (statement := /-- If $q\ge1$ and the bits $X_k$, $k<n$, have size $\le M$:
    $|[X]^n_q=r|\le(nq+1)(2nqM+5)+1$. -/)]
theorem size_resIs_le {q : ℕ} (hq : 0 < q) {X : BitSeq V} {n M : ℕ}
    (hX : ∀ k < n, (X k).size ≤ M) (r : ℕ) :
    (resIs q X n r).size ≤ (n * q + 1) * (2 * (n * q * M) + 5) + 1 := by
  have h1 := size_modIs_le q r (modList q X n)
  have h2 : (modList q X n).length ≤ n * q :=
    (length_modList_le hq X n).trans (Nat.mul_le_mul_left n (Nat.sub_le q 1))
  have h3 : sizeList (modList q X n) ≤ n * q * M :=
    (sizeList_modList_le hq hX).trans
      (Nat.mul_le_mul_right M (Nat.mul_le_mul_left n (Nat.sub_le q 1)))
  have h4 : ((modList q X n).length + 1) * (2 * sizeList (modList q X n) + 5) ≤
      (n * q + 1) * (2 * (n * q * M) + 5) := Nat.mul_le_mul (by omega) (by omega)
  rw [resIs]
  omega

@[blueprint "lem:arith-mod-size-gec"
  (statement := /-- If the bits $X_k$, $k<n$, have size $\le M$ with $M\ge1$:
    $|X\ge_nc|\le n^2(2M+3)+2$. -/)]
theorem size_geC_le {X : BitSeq V} {n M : ℕ} (hX : ∀ k < n, (X k).size ≤ M) (hM : 1 ≤ M)
    (c : ℕ) : (geC X c n).size ≤ n ^ 2 * (2 * M + 3) + 2 := by
  unfold geC
  split_ifs
  · rw [Formula.size_neg]
    have h := size_borrow_le (X := X) (Y := BitSeq.ofNat c) (i := n) (M := M) hX
      (fun k _ => by rw [size_ofNat]; exact hM)
    have e : n * (n * (2 * M + 3)) = n ^ 2 * (2 * M + 3) := by ring
    rw [ult]
    omega
  · simp

@[blueprint "lem:arith-mod-size-rankis"
  (statement := /-- If the bits $X_k$, $k<n$, have size $\le M$ with $M\ge1$:
    $|\mathrm{rk}_{Q,n}(X)=i|\le2n^2(2M+3)+6$. -/)]
theorem size_rankIs_le {X : BitSeq V} {n M : ℕ} (hX : ∀ k < n, (X k).size ≤ M) (hM : 1 ≤ M)
    (Q i : ℕ) : (rankIs Q n X i).size ≤ 2 * (n ^ 2 * (2 * M + 3)) + 6 := by
  have h1 := size_geC_le hX hM (i * Q)
  have h2 := size_geC_le hX hM ((i + 1) * Q)
  simp only [rankIs, Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
    Formula.sizeList_nil]
  omega

@[blueprint "lem:arith-mod-size-umodc"
  (statement := /-- If the bits $X_k$, $k<n$, have size $\le M$ with $M\ge1$, every bit of
    $[X]^n_Q$ has size at most $(\lfloor2^n/Q\rfloor+1)\,(2n^2(2M+3)+12(M+1)n^2+7)+1$. -/)]
theorem size_umodC_le {X : BitSeq V} {n M : ℕ} (hX : ∀ k < n, (X k).size ≤ M) (hM : 1 ≤ M)
    (Q j : ℕ) : (umodC Q n X j).size ≤
      (2 ^ n / Q + 1) * (2 * (n ^ 2 * (2 * M + 3)) + 12 * (M + 1) * n ^ 2 + 7) + 1 := by
  unfold umodC
  split_ifs with hj
  · have h := sizeList_map_le (List.range (2 ^ n / Q + 1))
      (fun i => Formula.and [rankIs Q n X i, usub X (BitSeq.ofNat (i * Q)) j])
      (M := 2 * (n ^ 2 * (2 * M + 3)) + 12 * (M + 1) * n ^ 2 + 7) fun i _ => by
        have h1 := size_rankIs_le hX hM Q i
        have h2 := size_usub_le (X := X) (Y := BitSeq.ofNat (i * Q)) (i := j) (M := M)
          (fun k hk => hX k (by omega)) (fun k _ => by rw [size_ofNat]; exact hM)
        have h3 : 12 * (M + 1) * (j + 1) ^ 2 ≤ 12 * (M + 1) * n ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj 2)
        simp only [Formula.size_thr, Formula.sizeList_cons, Formula.sizeList_nil]
        omega
    rw [List.length_range] at h
    rw [Formula.size_thr]
    omega
  · simp

end ArithImpl

end TC0SubExp
