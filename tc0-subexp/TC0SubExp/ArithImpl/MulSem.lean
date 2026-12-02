import TC0SubExp.ArithImpl.MulDefs
import TC0SubExp.ArithImpl.SumSem

/-!
# The multiplication family (semantics and bounds)

Theorem module for the formula families of `TC0SubExp.ArithImpl.MulDefs`: the fields **I0**
(depth, size) and **I1** (value, canonicality, for *all* assignments) of the multiplication
package for the template `mulTemplate`, and the general forms for arbitrary operands. No
`sorry`.

## Contents

* Building blocks: `eval_bxor`, `BitSeq.revList_succ`, `BitSeq.mem_revList`,
  `BitSeq.sum_map_revList`, `eval_scaleSeq`, `val_scaleSeq`
  (`val^n (a · 2^j · Y) = σ(a) · 2^j · val^(n-j) Y`), `ppList_succ`, `length_ppList`,
  `mem_ppList`.
* Unsigned product: **`val_umulB`** (`val^n (umulB b B X Y) = val^B X · val^n Y mod 2^n` for
  `b ≥ 1`, `B ≤ 2^b`: arbitrary bit sequences, no bound on `Y`), `val_umul`,
  `val_umul_magSeq` (the first `2 B` bits of the product of two magnitudes are exact).
* Signed product: `magVal_mulI`, `eval_sign_mulI`, **`val_mulI`**, **`isCan_mulI`** (arbitrary
  interfaces, all assignments, also negative zeros), `val_mulTemplate`, `isCan_mulTemplate`
  (I1).
* Substitution and padding: `scaleSeq_subst`, `ppList_subst`, `umulB_subst`, `umul_subst`,
  `mulI_subst`, **`mulOf_eq_mulI`** (for templates completed from `mulTemplate`, the composite
  expression `Mul(x, y)` of `TC0SubExp.Defs.Arith` *is* `mulI x y`, for arbitrary operands),
  `sign_mulI`, `mag_mulI`, `magSeq_mulI`, `mag_mulI_pad`, `magSeq_const`.
* Depth (I0): `depth_bxor`, `depth_scaleSeq_le`, `depth_umulB_le` (`e + 12`),
  `depth_mulI_le` (`e + 15`), **`depth_mulTemplate_le`** (`≤ 15`).
* Size (I0): `size_bxor`, `size_scaleSeq_le`, `size_umulB_le`, `size_mulI_le`,
  **`size_mulTemplate_le`** (`≤ 6539 (B + 1)^7`), `size_mulTemplate_le_of_pos`
  (`≤ 836992 B^7` for `B ≥ 1`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u v

open Formula

variable {V : Type u} {W : Type v}

/-! ### Building blocks -/

@[simp, blueprint "aux:arithimpl-mul-eval-bxor"
  (statement := /-- $a\oplus b$ is true under $\sigma$ iff exactly one of $a,b$ is. -/)]
theorem eval_bxor (σ : V → Bool) (a b : Formula V) :
    (bxor a b).eval σ = xor (a.eval σ) (b.eval σ) := by
  cases ha : a.eval σ <;> cases hb : b.eval σ <;> simp [bxor, ha, hb]

namespace BitSeq

@[simp, blueprint "aux:arithimpl-mul-revlist-zero"
  (statement := /-- The reversed list of the first $0$ sequences of a family is empty. -/)]
theorem revList_zero (F : ℕ → BitSeq V) : BitSeq.revList 0 F = [] := rfl

@[blueprint "aux:arithimpl-mul-revlist-succ"
  (statement := /-- The reversed list $(F_n,\dots,F_0)$ of the first $n+1$ sequences of a
    family is $F_n$ followed by the reversed list of the first $n$. -/)]
theorem revList_succ (n : ℕ) (F : ℕ → BitSeq V) :
    BitSeq.revList (n + 1) F = F n :: BitSeq.revList n F := by
  simp [BitSeq.revList, List.range_succ]

@[simp, blueprint "aux:arithimpl-mul-length-revlist"
  (statement := /-- The reversed list of the first $n$ sequences of a family has length
    $n$. -/)]
theorem length_revList (n : ℕ) (F : ℕ → BitSeq V) : (BitSeq.revList n F).length = n := by
  simp [BitSeq.revList]

@[blueprint "aux:arithimpl-mul-mem-revlist"
  (statement := /-- The members of the reversed list of the first $n$ sequences of a family
    $F$ are the $F_j$, $j<n$. -/)]
theorem mem_revList {n : ℕ} {F : ℕ → BitSeq V} {X : BitSeq V} :
    X ∈ BitSeq.revList n F ↔ ∃ j < n, F j = X := by
  simp [BitSeq.revList]

@[blueprint "aux:arithimpl-mul-map-revlist"
  (statement := /-- Applying a map to the reversed list of a family is the reversed list of the
    family of the images. -/)]
theorem map_revList (g : BitSeq V → BitSeq W) (n : ℕ) (F : ℕ → BitSeq V) :
    (BitSeq.revList n F).map g = BitSeq.revList n fun j => g (F j) := by
  simp [BitSeq.revList, Function.comp_def]

@[blueprint "aux:arithimpl-mul-sum-map-revlist"
  (statement := /-- The sum of a function over the reversed list of the first $n$ sequences of
    a family $F$ is $\sum_{j<n}g(F_j)$. -/)]
theorem sum_map_revList (g : BitSeq V → ℕ) (n : ℕ) (F : ℕ → BitSeq V) :
    ((BitSeq.revList n F).map g).sum = ∑ j ∈ Finset.range n, g (F j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [revList_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ,
      Nat.add_comm]

end BitSeq

@[blueprint "aux:arithimpl-mul-scaleseq-of-le"
  (statement := /-- At a position $i\ge j$ the bit of $a\cdot2^j\cdot Y$ is the formula
    $a\wedge Y_{i-j}$. -/)]
theorem scaleSeq_of_le (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : j ≤ i) :
    scaleSeq a j Y i = Formula.and [a, Y (i - j)] := by
  simp [scaleSeq, h]

@[blueprint "aux:arithimpl-mul-scaleseq-of-lt"
  (statement := /-- At a position $i<j$ the bit of $a\cdot2^j\cdot Y$ is $\bot$. -/)]
theorem scaleSeq_of_lt (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : i < j) :
    scaleSeq a j Y i = Formula.bot := by
  simp [scaleSeq, Nat.not_le.2 h]

@[blueprint "aux:arithimpl-mul-eval-scaleseq"
  (statement := /-- The bit of $a\cdot2^j\cdot Y$ at the position $i$ is true under $\sigma$
    iff $j\le i$ and $a$ and $Y_{i-j}$ are true. -/)]
theorem eval_scaleSeq (σ : V → Bool) (a : Formula V) (j : ℕ) (Y : BitSeq V) (i : ℕ) :
    (scaleSeq a j Y i).eval σ = (decide (j ≤ i) && (a.eval σ && (Y (i - j)).eval σ)) := by
  by_cases h : j ≤ i
  · rw [scaleSeq_of_le a Y h, Formula.eval_and]
    simp [h]
  · rw [scaleSeq_of_lt a Y (Nat.not_le.1 h)]
    simp [h]

@[blueprint "aux:arithimpl-mul-val-and-seq"
  (statement := /-- The first $n$ bits of the sequence $(a\wedge Y_i)_i$ have the value
    $\sigma(a)\cdot\mathrm{val}^n_\sigma(Y)$. -/)]
theorem val_andSeq (σ : V → Bool) (a : Formula V) (Y : BitSeq V) (n : ℕ) :
    BitSeq.val σ (fun i => Formula.and [a, Y i]) n = (a.eval σ).toNat * BitSeq.val σ Y n := by
  cases ha : a.eval σ
  · have h : BitSeq.val σ (fun i => Formula.and [a, Y i]) n =
        BitSeq.val σ (BitSeq.zero : BitSeq V) n :=
      BitSeq.val_congr fun i _ => by
        change (Formula.and [a, Y i]).eval σ = (Formula.bot : Formula V).eval σ
        rw [Formula.eval_and]
        simp [ha]
    rw [h, BitSeq.val_zero]
    simp
  · have h : BitSeq.val σ (fun i => Formula.and [a, Y i]) n = BitSeq.val σ Y n :=
      BitSeq.val_congr fun i _ => by
        rw [Formula.eval_and]
        simp [ha]
    rw [h]
    simp

@[blueprint "lem:arith-mul-val-scaleseq"
  (statement := /-- \emph{Value of a partial product.} The first $n$ bits of
    $a\cdot2^j\cdot Y$ have the value $\sigma(a)\cdot2^j\cdot\mathrm{val}^{n-j}_\sigma(Y)$
    ($0$ for $n\le j$). -/)]
theorem val_scaleSeq (σ : V → Bool) (a : Formula V) (j : ℕ) (Y : BitSeq V) (n : ℕ) :
    BitSeq.val σ (scaleSeq a j Y) n = (a.eval σ).toNat * (2 ^ j * BitSeq.val σ Y (n - j)) := by
  have hlow : ∀ m ≤ j, BitSeq.val σ (scaleSeq a j Y) m = 0 := fun m hm => by
    have h : BitSeq.val σ (scaleSeq a j Y) m = BitSeq.val σ (BitSeq.zero : BitSeq V) m :=
      BitSeq.val_congr fun i hi => by
        rw [scaleSeq_of_lt a Y (lt_of_lt_of_le hi hm)]
        rfl
    rw [h, BitSeq.val_zero]
  rcases Nat.le_total n j with h | h
  · rw [hlow n h, Nat.sub_eq_zero_of_le h]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [BitSeq.val_add_shift, hlow j le_rfl, Nat.add_sub_cancel_left, Nat.zero_add]
    have e : BitSeq.val σ (BitSeq.shift j (scaleSeq a j Y)) k =
        BitSeq.val σ (fun i => Formula.and [a, Y i]) k :=
      BitSeq.val_congr fun i _ => by
        change (scaleSeq a j Y (j + i)).eval σ = _
        rw [scaleSeq_of_le a Y (Nat.le_add_right j i), Nat.add_sub_cancel_left]
    rw [e, val_andSeq]
    exact Nat.mul_left_comm _ _ _

@[blueprint "aux:arithimpl-mul-two-pow-mul-val-mod"
  (statement := /-- $2^j\,\mathrm{val}^{n-j}_\sigma(Y)\equiv2^j\,\mathrm{val}^n_\sigma(Y)
    \pmod{2^n}$: the bits of $Y$ from $n-j$ on are shifted out. -/)]
theorem two_pow_mul_val_mod (σ : V → Bool) (Y : BitSeq V) (j n : ℕ) :
    (2 ^ j * BitSeq.val σ Y (n - j)) % 2 ^ n = (2 ^ j * BitSeq.val σ Y n) % 2 ^ n := by
  rcases Nat.le_total n j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right n k), BitSeq.val_zero_bits, pow_add,
      Nat.mul_zero, Nat.mul_assoc, Nat.mul_mod_right, Nat.zero_mod]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.add_comm j k, BitSeq.val_add_shift, Nat.mul_add,
      ← Nat.mul_assoc, ← pow_add, Nat.add_comm j k, Nat.add_mul_mod_self_left]

@[blueprint "aux:arithimpl-mul-pplist-succ"
  (statement := /-- The list of the $B+1$ partial products is the partial product
    $X_B\cdot2^B\cdot Y$ followed by the list of the first $B$ partial products. -/)]
theorem ppList_succ (B : ℕ) (X Y : BitSeq V) :
    ppList (B + 1) X Y = scaleSeq (X B) B Y :: ppList B X Y :=
  BitSeq.revList_succ B _

@[simp, blueprint "aux:arithimpl-mul-length-pplist"
  (statement := /-- The list of the partial products for $B$ bits has length $B$. -/)]
theorem length_ppList (B : ℕ) (X Y : BitSeq V) : (ppList B X Y).length = B :=
  BitSeq.length_revList B _

@[blueprint "aux:arithimpl-mul-mem-pplist"
  (statement := /-- The members of the list of the partial products for $B$ bits are the
    sequences $X_j\cdot2^j\cdot Y$, $j<B$. -/)]
theorem mem_ppList {B : ℕ} {X Y Z : BitSeq V} :
    Z ∈ ppList B X Y ↔ ∃ j < B, scaleSeq (X j) j Y = Z :=
  BitSeq.mem_revList

/-! ### The unsigned product -/

@[blueprint "lem:arith-mul-val-umulb"
  (statement := /-- \emph{Value of the unsigned product.} For $b\ge1$, $B\le2^b$, arbitrary
    bit sequences $X,Y$ and every $n$:
    \[ \mathrm{val}^n_\sigma\bigl(\mathrm{umul}_{b,B}(X,Y)\bigr)=
       \mathrm{val}^B_\sigma(X)\cdot\mathrm{val}^n_\sigma(Y)\bmod2^n. \]
    (The unsigned iterated sum of the partial products
    $\sigma(X_j)\,2^j\,\mathrm{val}^{n-j}_\sigma(Y)$, and
    $2^j\,\mathrm{val}^{n-j}_\sigma(Y)\equiv2^j\,\mathrm{val}^n_\sigma(Y)$ modulo $2^n$.) -/)]
theorem val_umulB (σ : V → Bool) {b B : ℕ} (hb : 1 ≤ b) (hB : B ≤ 2 ^ b) (X Y : BitSeq V)
    (n : ℕ) :
    BitSeq.val σ (umulB b B X Y) n = (BitSeq.val σ X B * BitSeq.val σ Y n) % 2 ^ n := by
  have key : ∀ j, BitSeq.val σ (scaleSeq (X j) j Y) n % 2 ^ n =
      (2 ^ j * ((X j).eval σ).toNat * BitSeq.val σ Y n) % 2 ^ n := fun j => by
    rw [val_scaleSeq]
    calc ((X j).eval σ).toNat * (2 ^ j * BitSeq.val σ Y (n - j)) % 2 ^ n
        = ((X j).eval σ).toNat % 2 ^ n * ((2 ^ j * BitSeq.val σ Y (n - j)) % 2 ^ n) % 2 ^ n :=
          Nat.mul_mod _ _ _
      _ = ((X j).eval σ).toNat % 2 ^ n * ((2 ^ j * BitSeq.val σ Y n) % 2 ^ n) % 2 ^ n := by
          rw [two_pow_mul_val_mod]
      _ = ((X j).eval σ).toNat * (2 ^ j * BitSeq.val σ Y n) % 2 ^ n := (Nat.mul_mod _ _ _).symm
      _ = (2 ^ j * ((X j).eval σ).toNat * BitSeq.val σ Y n) % 2 ^ n := by
          congr 1
          ring
  rw [umulB, val_usumB σ hb (by rw [length_ppList]; exact hB) n, ppList,
    BitSeq.sum_map_revList, BitSeq.val_eq_sum σ X B, Finset.sum_mul, Finset.sum_nat_mod,
    Finset.sum_congr rfl (fun j _ => key j), ← Finset.sum_nat_mod]

@[blueprint "lem:arith-mul-val-umul"
  (statement := /-- For arbitrary bit sequences $X,Y$ and all $B,n$:
    $\mathrm{val}^n_\sigma(\mathrm{umul}_B(X,Y))=
    \mathrm{val}^B_\sigma(X)\cdot\mathrm{val}^n_\sigma(Y)\bmod2^n$. -/)]
theorem val_umul (σ : V → Bool) (B : ℕ) (X Y : BitSeq V) (n : ℕ) :
    BitSeq.val σ (umul B X Y) n = (BitSeq.val σ X B * BitSeq.val σ Y n) % 2 ^ n :=
  val_umulB σ (one_le_sumBlock B) (le_two_pow_sumBlock B) X Y n

section Signed

variable {B B' : ℕ}

@[blueprint "lem:arith-mul-val-umul-magseq"
  (statement := /-- \emph{The width $2B$ is exact.} For $B$-interfaces $x,y$, the first $2B$
    bits of $\mathrm{umul}_B(|x|,|y|)$ have the value $|x|_\sigma\cdot|y|_\sigma$ (the product
    of the magnitudes is below $2^{2B}$). -/)]
theorem val_umul_magSeq (σ : V → Bool) (x y : Interface V B) :
    BitSeq.val σ (umul B (magSeq x) (magSeq y)) (2 * B) = x.magVal σ * y.magVal σ := by
  rw [val_umul, val_magSeq σ x le_rfl, val_magSeq σ y (by omega : B ≤ 2 * B)]
  apply Nat.mod_eq_of_lt
  have hx := x.magVal_lt σ
  have hy := y.magVal_lt σ
  calc x.magVal σ * y.magVal σ < 2 ^ B * 2 ^ B := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]

/-! ### The signed product -/

@[blueprint "aux:arithimpl-mul-sign-muli"
  (statement := /-- The sign bit of $\mathsf{Mul}(x,y)$ is the formula
    $(x^\pm\oplus y^\pm)\wedge\bigvee(\text{magnitude bits of }\mathsf{Mul}(x,y))$ (by
    definition). -/)]
theorem sign_mulI (x y : Interface V B) :
    (mulI x y).sign = Formula.and [bxor x.sign y.sign, Formula.or (mulI x y).mags] := rfl

@[blueprint "aux:arithimpl-mul-mag-muli"
  (statement := /-- The $i$-th magnitude bit of $\mathsf{Mul}(x,y)$ is the $i$-th bit of
    $\mathrm{umul}_B(|x|,|y|)$ (by definition). -/)]
theorem mag_mulI (x y : Interface V B) (i : Fin (2 * B)) :
    (mulI x y).mag i = umul B (magSeq x) (magSeq y) i := rfl

@[blueprint "aux:arithimpl-mul-magseq-muli"
  (statement := /-- The magnitude sequence of $\mathsf{Mul}(x,y)$ is the truncation of
    $\mathrm{umul}_B(|x|,|y|)$ to its first $2B$ bits. -/)]
theorem magSeq_mulI (x y : Interface V B) :
    magSeq (mulI x y) = BitSeq.take (2 * B) (umul B (magSeq x) (magSeq y)) := by
  funext i
  by_cases h : i < 2 * B
  · rw [magSeq_of_lt _ h]
    simp [BitSeq.take, h, mag_mulI]
  · rw [magSeq_of_le _ (Nat.not_lt.1 h)]
    simp [BitSeq.take, h]

@[blueprint "lem:arith-mul-magval-muli"
  (statement := /-- The magnitude of $\mathsf{Mul}(x,y)$ under $\sigma$ is the product of the
    magnitudes of $x$ and $y$. -/)]
theorem magVal_mulI (σ : V → Bool) (x y : Interface V B) :
    (mulI x y).magVal σ = x.magVal σ * y.magVal σ := by
  rw [← val_umul_magSeq, BitSeq.val_eq_sum, Interface.magVal,
    ← Fin.sum_univ_eq_sum_range
      (fun i => 2 ^ i * ((umul B (magSeq x) (magSeq y) i).eval σ).toNat) (2 * B)]
  rfl

@[blueprint "aux:arithimpl-mul-eval-sign-muli"
  (statement := /-- The sign bit of $\mathsf{Mul}(x,y)$ is true under $\sigma$ iff exactly one
    of the sign bits of $x,y$ is true and the product of the magnitudes is not $0$. -/)]
theorem eval_sign_mulI (σ : V → Bool) (x y : Interface V B) :
    (mulI x y).sign.eval σ =
      (xor (x.sign.eval σ) (y.sign.eval σ) && decide (x.magVal σ * y.magVal σ ≠ 0)) := by
  rw [sign_mulI, Formula.eval_and]
  simp only [List.all_cons, List.all_nil, Bool.and_true, eval_bxor]
  rw [Interface.eval_or_mags, magVal_mulI]

@[blueprint "lem:arith-mul-val-muli"
  (statement := /-- \emph{I1 for signed multiplication, arbitrary operands.} For $B$-interfaces
    $x,y$ over any variables and every assignment $\sigma$ (also when $x$ or $y$ is a negative
    zero): $\mathrm{val}_\sigma(\mathsf{Mul}(x,y))=\mathrm{val}_\sigma(x)\cdot
    \mathrm{val}_\sigma(y)$. -/)]
theorem val_mulI (σ : V → Bool) (x y : Interface V B) :
    (mulI x y).val σ = x.val σ * y.val σ := by
  rw [Interface.val_eq_ite, Interface.val_eq_ite σ x, Interface.val_eq_ite σ y, eval_sign_mulI,
    magVal_mulI]
  by_cases h0 : x.magVal σ * y.magVal σ = 0
  · rcases Nat.mul_eq_zero.1 h0 with h | h <;> simp [h]
  · cases x.sign.eval σ <;> cases y.sign.eval σ <;> simp [h0]

@[blueprint "lem:arith-mul-iscan-muli"
  (statement := /-- \emph{I1 for signed multiplication, canonicity.} $\mathsf{Mul}(x,y)$ is
    canonical under every assignment, for all interfaces $x,y$: its sign bit implies the
    disjunction of its magnitude bits. -/)]
theorem isCan_mulI (σ : V → Bool) (x y : Interface V B) : (mulI x y).IsCan σ := by
  rw [Interface.isCan_iff, eval_sign_mulI, magVal_mulI]
  intro h
  simp [h]

end Signed

@[blueprint "lem:arith-mul-val-template"
  (statement := /-- \emph{I1 for the multiplication template (value).} For every $B$ and every
    assignment $\sigma$ of the formal input bits:
    $\mathrm{val}_\sigma(\mathsf{Mul}_B)=\mathrm{val}_\sigma(x)\cdot\mathrm{val}_\sigma(y)$. -/)]
theorem val_mulTemplate (B : ℕ) (σ : ArithVar 2 B → Bool) :
    (mulTemplate B).val σ = (ArithVar.input 0).val σ * (ArithVar.input 1).val σ :=
  val_mulI σ _ _

@[blueprint "lem:arith-mul-iscan-template"
  (statement := /-- \emph{I1 for the multiplication template (canonicity).} $\mathsf{Mul}_B$ is
    canonical under every assignment of the formal input bits. -/)]
theorem isCan_mulTemplate (B : ℕ) (σ : ArithVar 2 B → Bool) : (mulTemplate B).IsCan σ :=
  isCan_mulI σ _ _

/-! ### Substitution and padding -/

@[simp, blueprint "aux:arithimpl-mul-subst-bxor"
  (statement := /-- $(a\oplus b)\theta=a\theta\oplus b\theta$. -/)]
theorem subst_bxor (θ : V → Formula W) (a b : Formula V) :
    (bxor a b).subst θ = bxor (a.subst θ) (b.subst θ) := by
  simp [bxor]

@[simp, blueprint "aux:arithimpl-mul-subst-scaleseq"
  (statement := /-- $(a\cdot2^j\cdot Y)\theta=a\theta\cdot2^j\cdot Y\theta$. -/)]
theorem scaleSeq_subst (θ : V → Formula W) (a : Formula V) (j : ℕ) (Y : BitSeq V) :
    BitSeq.subst θ (scaleSeq a j Y) = scaleSeq (a.subst θ) j (BitSeq.subst θ Y) := by
  funext i
  by_cases h : j ≤ i <;> simp [BitSeq.subst, scaleSeq, h]

@[blueprint "aux:arithimpl-mul-subst-pplist"
  (statement := /-- The partial products of $X\theta$, $Y\theta$ are the partial products of
    $X$, $Y$ with $\theta$ applied. -/)]
theorem ppList_subst (θ : V → Formula W) (B : ℕ) (X Y : BitSeq V) :
    (ppList B X Y).map (BitSeq.subst θ) = ppList B (BitSeq.subst θ X) (BitSeq.subst θ Y) := by
  rw [ppList, BitSeq.map_revList]
  simp only [scaleSeq_subst]
  rfl

@[simp, blueprint "lem:arith-mul-subst-umulb"
  (statement := /-- \emph{The unsigned product commutes with substitution:}
    $\mathrm{umul}_{b,B}(X,Y)\theta=\mathrm{umul}_{b,B}(X\theta,Y\theta)$. -/)]
theorem umulB_subst (θ : V → Formula W) (b B : ℕ) (X Y : BitSeq V) :
    BitSeq.subst θ (umulB b B X Y) = umulB b B (BitSeq.subst θ X) (BitSeq.subst θ Y) := by
  rw [umulB, usumB_subst, ppList_subst]
  rfl

@[simp, blueprint "aux:arithimpl-mul-subst-umul"
  (statement := /-- $\mathrm{umul}_B(X,Y)\theta=\mathrm{umul}_B(X\theta,Y\theta)$. -/)]
theorem umul_subst (θ : V → Formula W) (B : ℕ) (X Y : BitSeq V) :
    BitSeq.subst θ (umul B X Y) = umul B (BitSeq.subst θ X) (BitSeq.subst θ Y) :=
  umulB_subst θ _ B X Y

section SignedSubst

variable {B B' : ℕ}

@[simp, blueprint "lem:arith-mul-subst-muli"
  (statement := /-- \emph{Signed multiplication commutes with substitution:}
    $\mathsf{Mul}(x,y)\theta=\mathsf{Mul}(x\theta,y\theta)$. -/)]
theorem mulI_subst (θ : V → Formula W) (x y : Interface V B) :
    (mulI x y).subst θ = mulI (x.subst θ) (y.subst θ) := by
  have hbit : ∀ i : ℕ, (umul B (magSeq x) (magSeq y) i).subst θ =
      umul B (magSeq (x.subst θ)) (magSeq (y.subst θ)) i := fun i => by
    rw [magSeq_subst, magSeq_subst, ← umul_subst]
    rfl
  ext
  · change (Formula.and [bxor x.sign y.sign,
      Formula.or (List.ofFn fun i : Fin (2 * B) => umul B (magSeq x) (magSeq y) i)]).subst θ =
      Formula.and [bxor (x.subst θ).sign (y.subst θ).sign,
        Formula.or (List.ofFn fun i : Fin (2 * B) =>
          umul B (magSeq (x.subst θ)) (magSeq (y.subst θ)) i)]
    simp only [Formula.subst_thr, List.map_cons, List.map_nil, subst_bxor, List.map_ofFn,
      Function.comp_def, hbit, List.length_cons, List.length_nil]
    rfl
  · exact hbit _

@[blueprint "lem:arith-mul-mulof-eq"
  (statement := /-- For templates completed from the multiplication template (with any
    addition and iterated-addition templates), the composite expression $\mathsf{Mul}(x,y)$ of
    the arithmetic package (the template with the bits of $x,y$ substituted for the formal
    input bits) \emph{is} the sign-magnitude interface $\mathsf{Mul}(x,y)$ of the definition
    module, for arbitrary $B$-interfaces over any variables. -/)]
theorem mulOf_eq_mulI (add : (B : ℕ) → Interface (ArithVar 2 B) (B + 1))
    (sum : (m B : ℕ) → Interface (ArithVar m B) (B + Nat.clog 2 (m + 1)))
    (x y : Interface V B) :
    (ArithTemplates.ofAddSumMul add sum mulTemplate).mulOf x y = mulI x y := by
  rw [ArithTemplates.mulOf]
  change (mulI (ArithVar.input 0) (ArithVar.input 1)).subst (ArithVar.assign ![x, y]) = mulI x y
  rw [mulI_subst, ArithVar.input_subst_assign, ArithVar.input_subst_assign]
  rfl

@[blueprint "aux:arithimpl-mul-mag-muli-pad"
  (statement := /-- For $B\le B'$ the magnitude bits of
    $\mathsf{Mul}(\mathrm{pad}_{B'}x,\mathrm{pad}_{B'}y)$ are the bits of
    $\mathrm{umul}_{B'}(|x|,|y|)$: padding does not change the magnitude sequences, only the
    number of partial products. -/)]
theorem mag_mulI_pad (x y : Interface V B) (h : B ≤ B') (i : Fin (2 * B')) :
    (mulI (x.pad h) (y.pad h)).mag i = umul B' (magSeq x) (magSeq y) i := by
  rw [mag_mulI, magSeq_pad, magSeq_pad]

@[blueprint "aux:arithimpl-mul-magseq-const"
  (statement := /-- The magnitude sequence of the constant interface $\underline c$ of width
    $B$ is the truncation to $B$ bits of the constant bit sequence $\underline{|c|}$. -/)]
theorem magSeq_const (B : ℕ) (c : ℤ) :
    magSeq (Interface.const B c : Interface V B) = BitSeq.take B (BitSeq.ofNat c.natAbs) := by
  funext i
  by_cases h : i < B
  · rw [magSeq_of_lt _ h]
    simp [BitSeq.take, h, BitSeq.ofNat, Interface.const]
  · rw [magSeq_of_le _ (Nat.not_lt.1 h)]
    simp [BitSeq.take, h]

end SignedSubst

/-! ### Depth (I0) -/

@[blueprint "aux:arithimpl-mul-depth-bxor"
  (statement := /-- $\mathrm{dp}(a\oplus b)=\max(\mathrm{dp}\,a,\mathrm{dp}\,b)+3$. -/)]
theorem depth_bxor (a b : Formula V) : (bxor a b).depth = max a.depth b.depth + 3 := by
  simp only [bxor, Formula.depth_thr, Formula.depthList_cons, Formula.depth_neg,
    Formula.depthList_nil]
  omega

@[blueprint "aux:arithimpl-mul-depth-scaleseq"
  (statement := /-- If $a$ and the bits $Y_k$, $k\le i$, have depth $\le e$, the bit of
    $a\cdot2^j\cdot Y$ at the position $i$ has depth $\le e+1$. -/)]
theorem depth_scaleSeq_le {a : Formula V} {Y : BitSeq V} {j i e : ℕ} (ha : a.depth ≤ e)
    (hY : ∀ k ≤ i, (Y k).depth ≤ e) : (scaleSeq a j Y i).depth ≤ e + 1 := by
  by_cases h : j ≤ i
  · rw [scaleSeq_of_le a Y h]
    have := hY (i - j) (Nat.sub_le i j)
    simp only [Formula.depth_thr, Formula.depthList_cons, Formula.depthList_nil]
    omega
  · rw [scaleSeq_of_lt a Y (Nat.not_le.1 h)]
    simp

@[blueprint "lem:arith-mul-depth-umulb"
  (statement := /-- If the bits $X_j$, $j<B$, and $Y_k$, $k<n+b$, have depth $\le e$, then the
    bits $i<n$ of $\mathrm{umul}_{b,B}(X,Y)$ have depth $\le e+12$. -/)]
theorem depth_umulB_le {b B : ℕ} {X Y : BitSeq V} {n e : ℕ} (hX : ∀ j < B, (X j).depth ≤ e)
    (hY : ∀ k < n + b, (Y k).depth ≤ e) {i : ℕ} (hi : i < n) :
    (umulB b B X Y i).depth ≤ e + 12 :=
  depth_usumB_le (e := e + 1) (fun Z hZ k hk => by
    obtain ⟨j, hj, rfl⟩ := mem_ppList.1 hZ
    exact depth_scaleSeq_le (hX j hj) fun k' hk' => hY k' (lt_of_le_of_lt hk' hk)) hi

section SignedBounds

variable {B : ℕ}

@[blueprint "lem:arith-mul-depth-muli"
  (statement := /-- For $B$-interfaces $x,y$ of depth $\le e$, the interface
    $\mathsf{Mul}(x,y)$ has depth $\le e+15$. -/)]
theorem depth_mulI_le {x y : Interface V B} {e : ℕ} (hx : x.depth ≤ e) (hy : y.depth ≤ e) :
    (mulI x y).depth ≤ e + 15 := by
  have hbit : ∀ i < 2 * B, (umul B (magSeq x) (magSeq y) i).depth ≤ e + 1 + 12 := fun i hi =>
    depth_umulB_le (fun j _ => (depth_magSeq_le hx j).trans (by omega))
      (fun k _ => (depth_magSeq_le hy k).trans (by omega)) hi
  rw [Interface.depth_le_iff]
  refine ⟨?_, fun i => (hbit i i.isLt).trans (by omega)⟩
  have hsx := ((Interface.depth_le_iff x e).1 hx).1
  have hsy := ((Interface.depth_le_iff y e).1 hy).1
  have hor : depthList (List.ofFn fun i : Fin (2 * B) => umul B (magSeq x) (magSeq y) i) ≤
      e + 13 := by
    rw [Formula.depthList_le_iff]
    intro A hA
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
    exact hbit i i.isLt
  have hx3 := depth_bxor x.sign y.sign
  change (Formula.and [bxor x.sign y.sign,
    Formula.or (List.ofFn fun i : Fin (2 * B) => umul B (magSeq x) (magSeq y) i)]).depth ≤ e + 15
  simp only [Formula.depth_thr, Formula.depthList_cons, Formula.depthList_nil]
  omega

end SignedBounds

@[blueprint "lem:arith-mul-depth-template"
  (statement := /-- \emph{I0 for the multiplication template (depth).} For all $B$,
    $\mathsf{Mul}_B$ has depth at most $15$. -/)]
theorem depth_mulTemplate_le (B : ℕ) : (mulTemplate B).depth ≤ 15 := by
  have h := depth_mulI_le (x := (ArithVar.input 0 : Interface (ArithVar 2 B) B))
    (y := ArithVar.input 1) (e := 0) (depth_size_input 0).1.le (depth_size_input 1).1.le
  simpa [mulTemplate] using h

/-! ### Size (I0) -/

@[blueprint "aux:arithimpl-mul-size-bxor"
  (statement := /-- $|a\oplus b|=2(|a|+|b|)+5$. -/)]
theorem size_bxor (a b : Formula V) : (bxor a b).size = 2 * (a.size + b.size) + 5 := by
  simp only [bxor, Formula.size_thr, Formula.sizeList_cons, Formula.size_neg,
    Formula.sizeList_nil]
  omega

@[blueprint "aux:arithimpl-mul-size-scaleseq"
  (statement := /-- If $a$ and the bits $Y_k$, $k\le i$, have size $\le M$, the bit of
    $a\cdot2^j\cdot Y$ at the position $i$ has size $\le2M+1$. -/)]
theorem size_scaleSeq_le {a : Formula V} {Y : BitSeq V} {j i M : ℕ} (ha : a.size ≤ M)
    (hY : ∀ k ≤ i, (Y k).size ≤ M) : (scaleSeq a j Y i).size ≤ 2 * M + 1 := by
  by_cases h : j ≤ i
  · rw [scaleSeq_of_le a Y h]
    have := hY (i - j) (Nat.sub_le i j)
    simp only [Formula.size_thr, Formula.sizeList_cons, Formula.sizeList_nil]
    omega
  · rw [scaleSeq_of_lt a Y (Nat.not_le.1 h)]
    simp

@[blueprint "lem:arith-mul-size-umulb"
  (statement := /-- If the bits $X_j$, $j<B$, and $Y_k$, $k<n+b$, have size $\le M$, then for
    $i<n$, with $\ell=B(2^b-1)$:
    $|\mathrm{umul}_{b,B}(X,Y)_i|\le12\,(\ell\,(2\ell(2M+1)+4)+2)(i+1)^2$. -/)]
theorem size_umulB_le {b B : ℕ} {X Y : BitSeq V} {n M : ℕ} (hX : ∀ j < B, (X j).size ≤ M)
    (hY : ∀ k < n + b, (Y k).size ≤ M) {i : ℕ} (hi : i < n) :
    (umulB b B X Y i).size ≤
      12 * (B * (2 ^ b - 1) * (2 * (B * (2 ^ b - 1) * (2 * M + 1)) + 4) + 1 + 1) *
        (i + 1) ^ 2 := by
  have h := size_usumB_le (b := b) (Xs := ppList B X Y) (n := n) (M := 2 * M + 1)
    (fun Z hZ k hk => by
      obtain ⟨j, hj, rfl⟩ := mem_ppList.1 hZ
      exact size_scaleSeq_le (hX j hj) fun k' hk' => hY k' (lt_of_le_of_lt hk' hk)) hi
  rwa [length_ppList] at h

section SignedSize

variable {B : ℕ}

@[blueprint "lem:arith-mul-size-muli"
  (statement := /-- For $B$-interfaces $x,y$ all of whose bits have size $\le M_0$, with
    $b=b(B)$, $\ell=B(2^b-1)$ and $T=12\,(\ell\,(2\ell(2M_0+1)+4)+2)(2B)^2$ (a bound for the
    size of a magnitude bit of the product): the interface $\mathsf{Mul}(x,y)$ has size at
    most $4B\,T+4M_0+7$. -/)]
theorem size_mulI_le {x y : Interface V B} {M₀ : ℕ} (hxs : x.sign.size ≤ M₀)
    (hxm : ∀ i : Fin B, (x.mag i).size ≤ M₀) (hys : y.sign.size ≤ M₀)
    (hym : ∀ i : Fin B, (y.mag i).size ≤ M₀) :
    (mulI x y).size ≤
      4 * B * (12 * (B * (2 ^ sumBlock B - 1) *
        (2 * (B * (2 ^ sumBlock B - 1) * (2 * M₀ + 1)) + 4) + 1 + 1) * (2 * B) ^ 2) +
        4 * M₀ + 7 := by
  have hM₀ : 1 ≤ M₀ := (Nat.succ_le_of_lt (Formula.size_pos x.sign)).trans hxs
  have hmx : ∀ k, (magSeq x k).size ≤ M₀ := fun k => by
    by_cases h : k < B
    · rw [magSeq_of_lt x h]
      exact hxm _
    · rw [magSeq_of_le x (Nat.not_lt.1 h)]
      simpa using hM₀
  have hmy : ∀ k, (magSeq y k).size ≤ M₀ := fun k => by
    by_cases h : k < B
    · rw [magSeq_of_lt y h]
      exact hym _
    · rw [magSeq_of_le y (Nat.not_lt.1 h)]
      simpa using hM₀
  obtain ⟨T, hT⟩ : ∃ T, T = 12 * (B * (2 ^ sumBlock B - 1) *
      (2 * (B * (2 ^ sumBlock B - 1) * (2 * M₀ + 1)) + 4) + 1 + 1) * (2 * B) ^ 2 := ⟨_, rfl⟩
  rw [← hT]
  have hbit : ∀ i < 2 * B, (umul B (magSeq x) (magSeq y) i).size ≤ T := fun i hi => by
    have h := size_umulB_le (b := sumBlock B) (B := B) (X := magSeq x) (Y := magSeq y)
      (n := 2 * B) (M := M₀) (fun j _ => hmx j) (fun k _ => hmy k) hi
    rw [hT]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2))
  have hmags : ∑ i : Fin (2 * B), ((mulI x y).mag i).size ≤ 2 * B * T := by
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (2 * B)))
      (fun i => ((mulI x y).mag i).size) T fun i _ => hbit i i.isLt
    simpa using h
  have hor : sizeList (List.ofFn fun i : Fin (2 * B) => umul B (magSeq x) (magSeq y) i) ≤
      2 * B * T := by
    rw [Formula.sizeList_eq_sum, List.map_ofFn, List.sum_ofFn]
    exact hmags
  have hsign : (mulI x y).sign.size ≤ 2 * B * T + 4 * M₀ + 7 := by
    change (Formula.and [bxor x.sign y.sign,
      Formula.or (List.ofFn fun i : Fin (2 * B) => umul B (magSeq x) (magSeq y) i)]).size ≤ _
    have hx3 := size_bxor x.sign y.sign
    simp only [Formula.size_thr, Formula.sizeList_cons, Formula.sizeList_nil]
    omega
  rw [Interface.size_eq]
  have e : 4 * B * T = 2 * B * T + 2 * B * T := by ring
  omega

end SignedSize

@[blueprint "lem:arith-mul-size-template"
  (statement := /-- \emph{I0 for the multiplication template (size).} For all $B$:
    $|\mathsf{Mul}_B|\le6539\,(B+1)^7$. -/)]
theorem size_mulTemplate_le (B : ℕ) : (mulTemplate B).size ≤ 6539 * (B + 1) ^ 7 := by
  have h := size_mulI_le (x := (ArithVar.input 0 : Interface (ArithVar 2 B) B))
    (y := ArithVar.input 1) (M₀ := 1) (by simp [ArithVar.input]) (by simp [ArithVar.input])
    (by simp [ArithVar.input]) (by simp [ArithVar.input])
  -- the number of formulas of a weighted list
  have hu : B * (2 ^ sumBlock B - 1) ≤ 2 * (B + 1) ^ 2 := by
    have h1 := two_pow_sumBlock_le B
    have h2 : B * (2 ^ sumBlock B - 1) ≤ B * (2 * B + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  obtain ⟨v, hv⟩ : ∃ v, v = (B + 1) ^ 2 := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := by
    rw [hv]
    exact Nat.one_le_pow _ _ (Nat.succ_pos B)
  rw [← hv] at hu
  -- one magnitude bit
  have hT : B * (2 ^ sumBlock B - 1) * (2 * (B * (2 ^ sumBlock B - 1) * (2 * 1 + 1)) + 4) + 1 + 1
      ≤ 34 * (v * v) := by
    have h1 : B * (2 ^ sumBlock B - 1) * (2 * (B * (2 ^ sumBlock B - 1) * (2 * 1 + 1)) + 4) ≤
        2 * v * (2 * (2 * v * (2 * 1 + 1)) + 4) := Nat.mul_le_mul hu (by omega)
    nlinarith [Nat.mul_le_mul hv1 hv1]
  have hB2 : (2 * B) ^ 2 ≤ 4 * v := by
    rw [hv]
    nlinarith
  have h1 : 12 * (B * (2 ^ sumBlock B - 1) *
      (2 * (B * (2 ^ sumBlock B - 1) * (2 * 1 + 1)) + 4) + 1 + 1) * (2 * B) ^ 2 ≤
      12 * (34 * (v * v)) * (4 * v) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) hB2
  have h2 : 4 * B * (12 * (B * (2 ^ sumBlock B - 1) *
      (2 * (B * (2 ^ sumBlock B - 1) * (2 * 1 + 1)) + 4) + 1 + 1) * (2 * B) ^ 2) ≤
      4 * (B + 1) * (12 * (34 * (v * v)) * (4 * v)) :=
    Nat.mul_le_mul (by omega) h1
  have e : 4 * (B + 1) * (12 * (34 * (v * v)) * (4 * v)) = 6528 * (B + 1) ^ 7 := by
    rw [hv]
    ring
  have hpos : 1 ≤ (B + 1) ^ 7 := Nat.one_le_pow _ _ (Nat.succ_pos B)
  change (mulI (ArithVar.input 0) (ArithVar.input 1)).size ≤ _
  omega

@[blueprint "lem:arith-mul-size-template-pos"
  (statement := /-- For $B\ge1$: $|\mathsf{Mul}_B|\le836992\,B^7$ (the form $c\,B^c$ of the
    arithmetic package, up to the monotonicity $c\,B^7\le c\,B^c$ for $c\ge7$). -/)]
theorem size_mulTemplate_le_of_pos {B : ℕ} (hB : 1 ≤ B) :
    (mulTemplate B).size ≤ 836992 * B ^ 7 := by
  have h1 : (B + 1) ^ 7 ≤ (2 * B) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have e : 6539 * (2 * B) ^ 7 = 836992 * B ^ 7 := by ring
  exact ((size_mulTemplate_le B).trans (Nat.mul_le_mul_left _ h1)).trans e.le

end ArithImpl

end TC0SubExp
