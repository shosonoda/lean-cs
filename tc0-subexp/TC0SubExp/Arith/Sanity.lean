import TC0SubExp.Defs.Statement
import TC0SubExp.Proof.Soundness

/-!
# Sanity checks for the arithmetic interface and for the main statement

Theorem module that tests the definitions of `TC0SubExp.Defs.Arith` and
`TC0SubExp.Defs.Statement`. Nothing here is used to *state* the main theorem.

## Interfaces

* `Interface.magVal_eq_ofBits`, `Interface.testBit_magVal`, `Interface.magVal_lt`: the magnitude
  is the number with the binary digits `σ(x_i)`.
* `Interface.val_pad`, `Interface.isCan_pad_iff`: padding preserves the value and canonicality.
* `Interface.val_const`, `Interface.isCan_const`: the constant interface of `c` has value `c` and
  is canonical when `|c| < 2^B`. `Interface.val_neg`, `Interface.isCan_neg`.
* `Interface.eval_canSeq`, `Interface.eval_canFormula`: the canonicality sequent and the paper's
  canonicality formula are true exactly under the assignments under which the interface is
  canonical.
* `Interface.forall_eqSeqs_eval_iff`: all sequents of `x ≐ y` are true under `σ` iff the padded
  tuples agree bit by bit under `σ`; `Interface.forall_eqSeqs_eval_iff_val_eq`: for canonical
  interfaces, iff the values are equal. `Interface.val_eq_of_forall_eqSeqs_eval`: bitwise
  equality implies equality of values, without canonicality.

## The package

* `ArithTemplates.Correct` is I1 as a property of templates; `ArithPackage.correct`.
* From I1 alone: `val (addOf x y) = val x + val y` etc. for arbitrary interfaces
  (`ArithTemplates.Correct.val_addOf`, …), and a closed example
  (`ArithTemplates.Correct.val_addOf_const`).
* **Every law of the package is valid, as a consequence of I1 alone**
  (`ArithTemplates.Correct.addCanLaw_valid`, …, `prodSuccLaw_valid`; 22 laws). So no
  derivability field of `ArithPackage` asserts the derivability of a sequent that fails under
  an assignment satisfying the hypotheses. Conversely `Law.Derivable.valid` (soundness);
  `Law.Derivable.mono`.
* The base cases that are *not* fields are valid as well (`sumZero_valid`, `prodZero_valid`).
* **I1 is satisfiable**: `ArithTemplates.exists_correct` constructs templates (truth tables, of
  exponential size) that satisfy I1. In particular the output widths of `ArithTemplates` suffice
  for all inputs.

## The main statement

In the namespace `Sanity`: `satisfiable_nil`, `not_satisfiable_of_nil_mem`,
`nil_mem_of_not_satisfiable_zero`, `exists_refutation_of_nil_mem`, `one_le_mainBound`,
`mainBound_mono`, `mainTheoremFor_body_of_nil_mem`, `mainTheoremFor_body_zero`,
`unitRefutation_within_bounds`, `mainTheoremFor_congr`, `gLittleO_iff`: the small cases listed
in the module docstring of `TC0SubExp.Defs.Statement`, and the reading of `GLittleO`.

## Remark: is the package inhabited?

See the docstring at the end of the file (`ArithPackage` is expected to be inhabited by the
bounded-arithmetic literature; this project does not prove it).
-/

namespace TC0SubExp

universe u v

open Formula

/-! ### Binary digits -/

namespace Interface

@[blueprint "lem:arith-sanity-bitsum"
  (statement := /-- For $f\colon\{0,\dots,B-1\}\to\{0,1\}$, the number $\sum_{i<B}2^if(i)$ is the
    number with binary digits $f(0),\dots,f(B-1)$ (\texttt{Nat.ofBits}). -/)]
theorem sum_two_pow_mul_toNat (B : ℕ) (f : Fin B → Bool) :
    ∑ i : Fin B, 2 ^ (i : ℕ) * (f i).toNat = Nat.ofBits f := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_succ, Nat.ofBits_succ, ← ih (f ∘ Fin.succ), Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply]
    rw [Nat.add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

variable {V : Type u} {W : Type v} {B B' : ℕ}

/-! ### Magnitude and value -/

@[blueprint "lem:arith-sanity-magval-ofbits"
  (statement := /-- The magnitude of an interface under $\sigma$ is the natural number whose
    binary digits are $\sigma(x_0),\dots,\sigma(x_{B-1})$. -/)]
theorem magVal_eq_ofBits (σ : V → Bool) (x : Interface V B) :
    x.magVal σ = Nat.ofBits fun i => (x.mag i).eval σ :=
  sum_two_pow_mul_toNat B _

@[blueprint "lem:arith-sanity-magval-lt"
  (statement := /-- The magnitude of a $B$-interface is less than $2^B$. -/)]
theorem magVal_lt (σ : V → Bool) (x : Interface V B) : x.magVal σ < 2 ^ B := by
  rw [magVal_eq_ofBits]
  exact Nat.ofBits_lt_two_pow _

@[blueprint "lem:arith-sanity-testbit-magval"
  (statement := /-- The $i$-th binary digit of the magnitude of a $B$-interface $x$ under
    $\sigma$ is $\sigma(x_i)$ for $i<B$ and $0$ for $i\ge B$. -/)]
theorem testBit_magVal (σ : V → Bool) (x : Interface V B) (i : ℕ) :
    (x.magVal σ).testBit i = if h : i < B then (x.mag ⟨i, h⟩).eval σ else false := by
  rw [magVal_eq_ofBits, Nat.testBit_ofBits]

@[blueprint "lem:arith-sanity-magval-eq-iff"
  (statement := /-- Two $B$-interfaces have the same magnitude under $\sigma$ iff their
    magnitude bits agree under $\sigma$ (uniqueness of the binary representation). -/)]
theorem magVal_eq_iff (σ : V → Bool) (x y : Interface V B) :
    x.magVal σ = y.magVal σ ↔ ∀ i : Fin B, (x.mag i).eval σ = (y.mag i).eval σ := by
  constructor
  · intro h i
    have := congrArg (fun n => n.testBit i) h
    simpa [testBit_magVal] using this
  · intro h
    unfold magVal
    exact Finset.sum_congr rfl fun i _ => by rw [h i]

@[blueprint "lem:arith-sanity-magval-eq-zero"
  (statement := /-- The magnitude of an interface under $\sigma$ is $0$ iff all its magnitude
    bits are false under $\sigma$. -/)]
theorem magVal_eq_zero_iff (σ : V → Bool) (x : Interface V B) :
    x.magVal σ = 0 ↔ ∀ i : Fin B, (x.mag i).eval σ = false := by
  constructor
  · intro h i
    have := testBit_magVal σ x i
    simpa [h] using this.symm
  · intro h
    unfold magVal
    exact Finset.sum_eq_zero fun i _ => by simp [h i]

@[blueprint "lem:arith-sanity-val-ite"
  (statement := /-- $\mathrm{val}_\sigma(x)$ is the magnitude of $x$ if $\sigma(x^\pm)=0$ and
    minus the magnitude if $\sigma(x^\pm)=1$. -/)]
theorem val_eq_ite (σ : V → Bool) (x : Interface V B) :
    x.val σ = if x.sign.eval σ = true then -(x.magVal σ : ℤ) else (x.magVal σ : ℤ) := by
  unfold val
  cases x.sign.eval σ <;> simp

@[blueprint "lem:arith-sanity-natabs-val"
  (statement := /-- $|\mathrm{val}_\sigma(x)|$ is the magnitude of $x$ under $\sigma$; in
    particular $|\mathrm{val}_\sigma(x)|<2^B$ for a $B$-interface. -/)]
theorem natAbs_val (σ : V → Bool) (x : Interface V B) : (x.val σ).natAbs = x.magVal σ := by
  rw [val_eq_ite]
  split <;> simp

@[blueprint "lem:arith-sanity-abs-val-lt"
  (statement := /-- $|\mathrm{val}_\sigma(x)|<2^B$ for a $B$-interface $x$. -/)]
theorem abs_val_lt (σ : V → Bool) (x : Interface V B) : |x.val σ| < 2 ^ B := by
  rw [← Int.natCast_natAbs, natAbs_val]
  exact_mod_cast magVal_lt σ x

@[blueprint "lem:arith-sanity-val-eq-zero"
  (statement := /-- $\mathrm{val}_\sigma(x)=0$ iff the magnitude of $x$ under $\sigma$ is
    $0$. -/)]
theorem val_eq_zero_iff (σ : V → Bool) (x : Interface V B) : x.val σ = 0 ↔ x.magVal σ = 0 := by
  rw [← natAbs_val σ x, Int.natAbs_eq_zero]

/-! ### Canonicality -/

@[blueprint "lem:arith-sanity-iscan-iff"
  (statement := /-- An interface is canonical under $\sigma$ iff: if its magnitude under $\sigma$
    is $0$ then its sign bit is false under $\sigma$. -/)]
theorem isCan_iff (σ : V → Bool) (x : Interface V B) :
    x.IsCan σ ↔ (x.magVal σ = 0 → x.sign.eval σ = false) := by
  rw [magVal_eq_zero_iff]
  rfl

@[blueprint "lem:arith-sanity-sign-of-iscan"
  (statement := /-- For an interface $x$ that is canonical under $\sigma$, the sign bit is true
    under $\sigma$ iff $\mathrm{val}_\sigma(x)<0$. -/)]
theorem sign_eq_decide_of_isCan {σ : V → Bool} {x : Interface V B} (hx : x.IsCan σ) :
    x.sign.eval σ = decide (x.val σ < 0) := by
  rw [isCan_iff] at hx
  rw [val_eq_ite]
  cases hs : x.sign.eval σ
  · simp
  · have h0 : x.magVal σ ≠ 0 := fun h => by simp [hx h] at hs
    have : 0 < x.magVal σ := Nat.pos_of_ne_zero h0
    simp [this]

@[blueprint "lem:arith-sanity-val-eq-iff"
  (statement := /-- \emph{Uniqueness of canonical codes.} For interfaces $x,y$ (of any widths)
    that are canonical under $\sigma$: $\mathrm{val}_\sigma(x)=\mathrm{val}_\sigma(y)$ iff the
    sign bits agree and the magnitudes are equal under $\sigma$. -/)]
theorem val_eq_iff_of_isCan {σ : V → Bool} {x : Interface V B} {y : Interface V B'}
    (hx : x.IsCan σ) (hy : y.IsCan σ) :
    x.val σ = y.val σ ↔ x.sign.eval σ = y.sign.eval σ ∧ x.magVal σ = y.magVal σ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [sign_eq_decide_of_isCan hx, sign_eq_decide_of_isCan hy, h]
    · rw [← natAbs_val, ← natAbs_val, h]
  · rintro ⟨hs, hm⟩
    unfold val
    rw [hs, hm]

@[blueprint "lem:arith-sanity-eval-canseq"
  (statement := /-- The canonicality sequent $x^\pm\Rightarrow x_0,\dots,x_{B-1}$ is true under
    $\sigma$ iff $x$ is canonical under $\sigma$. -/)]
theorem eval_canSeq (σ : V → Bool) (x : Interface V B) :
    x.canSeq.eval σ = true ↔ x.IsCan σ := by
  rw [Sequent.eval_eq_true_iff]
  simp only [canSeq, mags, List.mem_singleton, forall_eq, List.mem_ofFn, exists_exists_eq_and,
    IsCan]
  constructor
  · intro h hall
    by_contra hs
    obtain ⟨i, hi⟩ := h (by simpa using hs)
    simp [hall i] at hi
  · intro h hs
    by_contra hne
    have hall : ∀ i : Fin B, (x.mag i).eval σ = false := fun i => by
      by_contra hi
      exact hne ⟨i, by simpa using hi⟩
    simp [h hall] at hs

@[blueprint "lem:arith-sanity-eval-canformula"
  (statement := /-- The paper's canonicality formula
    $(\bigwedge_{i<B}\neg x_i)\to\neg x^\pm$ is true under $\sigma$ iff $x$ is canonical under
    $\sigma$. -/)]
theorem eval_canFormula (σ : V → Bool) (x : Interface V B) :
    x.canFormula.eval σ = true ↔ x.IsCan σ := by
  unfold canFormula IsCan mags
  rw [Formula.eval_or]
  simp only [List.any_cons, List.any_nil, Bool.or_false, Formula.eval_neg, Formula.eval_and,
    Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, List.mem_map, List.mem_ofFn]
  constructor
  · rintro (⟨A, ⟨F, ⟨i, rfl⟩, rfl⟩, hA⟩ | hs) hall
    · simp [hall i] at hA
    · exact hs
  · intro h
    by_cases hall : ∀ i : Fin B, (x.mag i).eval σ = false
    · exact Or.inr (h hall)
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      exact Or.inl ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, by simpa using hi⟩

@[blueprint "lem:arith-sanity-eval-nnseq"
  (statement := /-- The nonnegativity sequent $x^\pm\Rightarrow$ is true under $\sigma$ iff the
    sign bit of $x$ is false under $\sigma$. -/)]
theorem eval_nnSeq (σ : V → Bool) (x : Interface V B) :
    x.nnSeq.eval σ = true ↔ x.sign.eval σ = false := by
  simp [nnSeq, Sequent.eval]

@[blueprint "lem:arith-sanity-eval-nn"
  (statement := /-- The formula $\mathrm{nn}(x)=\neg x^\pm$ is true under $\sigma$ iff the
    nonnegativity sequent of $x$ is. -/)]
theorem eval_nn (σ : V → Bool) (x : Interface V B) :
    x.nn.eval σ = true ↔ x.nnSeq.eval σ = true := by
  simp [nn, eval_nnSeq]

@[blueprint "lem:arith-sanity-val-nonneg"
  (statement := /-- If the sign bit of $x$ is false under $\sigma$ then
    $\mathrm{val}_\sigma(x)\ge0$. -/)]
theorem val_nonneg_of_sign {σ : V → Bool} {x : Interface V B} (h : x.sign.eval σ = false) :
    0 ≤ x.val σ := by
  rw [val_eq_ite, h]
  simp

@[blueprint "lem:arith-sanity-sign-of-nonneg"
  (statement := /-- If $x$ is canonical under $\sigma$ and $\mathrm{val}_\sigma(x)\ge0$, then the
    sign bit of $x$ is false under $\sigma$. -/)]
theorem sign_of_isCan_of_nonneg {σ : V → Bool} {x : Interface V B} (hx : x.IsCan σ)
    (h : 0 ≤ x.val σ) : x.sign.eval σ = false := by
  rw [sign_eq_decide_of_isCan hx]
  simpa using h

@[blueprint "lem:arith-sanity-eval-nzseq"
  (statement := /-- The nonvanishing sequent $\Rightarrow x_0,\dots,x_{B-1}$ is true under
    $\sigma$ iff $\mathrm{val}_\sigma(x)\ne0$. -/)]
theorem eval_nzSeq (σ : V → Bool) (x : Interface V B) :
    x.nzSeq.eval σ = true ↔ x.val σ ≠ 0 := by
  rw [Ne, val_eq_zero_iff, magVal_eq_zero_iff, Sequent.eval_eq_true_iff]
  simp [nzSeq, mags, List.mem_ofFn]

/-! ### Padding -/

@[blueprint "lem:arith-sanity-magval-pad"
  (statement := /-- Padding preserves the magnitude. -/)]
theorem magVal_pad (σ : V → Bool) (x : Interface V B) (h : B ≤ B') :
    (x.pad h).magVal σ = x.magVal σ := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_magVal, testBit_magVal]
  by_cases h1 : i < B
  · have h2 : i < B' := lt_of_lt_of_le h1 h
    simp [pad, h1, h2]
  · by_cases h2 : i < B' <;> simp [pad, h1, h2]

@[blueprint "lem:arith-sanity-val-pad"
  (statement := /-- \emph{Padding preserves the value:}
    $\mathrm{val}_\sigma(\mathrm{pad}_{B'}(x))=\mathrm{val}_\sigma(x)$ for $B\le B'$. -/)]
theorem val_pad (σ : V → Bool) (x : Interface V B) (h : B ≤ B') :
    (x.pad h).val σ = x.val σ := by
  unfold val
  rw [magVal_pad]
  rfl

@[blueprint "lem:arith-sanity-iscan-pad"
  (statement := /-- $\mathrm{pad}_{B'}(x)$ is canonical under $\sigma$ iff $x$ is. -/)]
theorem isCan_pad_iff (σ : V → Bool) (x : Interface V B) (h : B ≤ B') :
    (x.pad h).IsCan σ ↔ x.IsCan σ := by
  rw [isCan_iff, isCan_iff, magVal_pad]
  rfl

end Interface

/-! ### The equality judgement -/

@[blueprint "lem:arith-sanity-iffseqs"
  (statement := /-- The two sequents $F\Rightarrow G$ and $G\Rightarrow F$ are true under
    $\sigma$ iff $\sigma(F)=\sigma(G)$. -/)]
theorem Formula.forall_iffSeqs_eval {V : Type u} (σ : V → Bool) (F G : Formula V) :
    (∀ S ∈ Formula.iffSeqs F G, S.eval σ = true) ↔ F.eval σ = G.eval σ := by
  simp only [Formula.iffSeqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Sequent.eval, List.all_cons, List.all_nil, Bool.and_true, List.any_cons,
    List.any_nil, Bool.or_false]
  cases F.eval σ <;> cases G.eval σ <;> simp

namespace Interface

variable {V : Type u} {W : Type v} {B B' : ℕ}

@[blueprint "lem:arith-sanity-eq-bitwise"
  (statement := /-- All sequents of $x\doteq y$ are true under $\sigma$ iff the sign bits agree
    under $\sigma$ and the magnitude bits of the paddings of $x$ and $y$ to the width
    $\max(B,B')$ agree under $\sigma$, bit by bit. -/)]
theorem forall_eqSeqs_eval_iff (σ : V → Bool) (x : Interface V B) (y : Interface V B') :
    (∀ S ∈ x ≐ y, S.eval σ = true) ↔
      x.sign.eval σ = y.sign.eval σ ∧ ∀ i : Fin (max B B'),
        ((x.pad (le_max_left B B')).mag i).eval σ =
          ((y.pad (le_max_right B B')).mag i).eval σ := by
  unfold eqSeqs
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨(Formula.forall_iffSeqs_eval σ _ _).1 fun S hS => h S (Or.inl hS), fun i => ?_⟩
    exact (Formula.forall_iffSeqs_eval σ _ _).1 fun S hS => h S (Or.inr ⟨i, hS⟩)
  · rintro ⟨hs, hm⟩ S (hS | ⟨i, hS⟩)
    · exact (Formula.forall_iffSeqs_eval σ _ _).2 hs S hS
    · exact (Formula.forall_iffSeqs_eval σ _ _).2 (hm i) S hS

@[blueprint "lem:arith-sanity-eq-magval"
  (statement := /-- All sequents of $x\doteq y$ are true under $\sigma$ iff the sign bits agree
    and the magnitudes are equal under $\sigma$. -/)]
theorem forall_eqSeqs_eval_iff_magVal (σ : V → Bool) (x : Interface V B) (y : Interface V B') :
    (∀ S ∈ x ≐ y, S.eval σ = true) ↔
      x.sign.eval σ = y.sign.eval σ ∧ x.magVal σ = y.magVal σ := by
  rw [forall_eqSeqs_eval_iff, ← magVal_eq_iff, magVal_pad, magVal_pad]

@[blueprint "lem:arith-sanity-eq-val"
  (statement := /-- For interfaces $x,y$ that are canonical under $\sigma$: all sequents of
    $x\doteq y$ are true under $\sigma$ iff
    $\mathrm{val}_\sigma(x)=\mathrm{val}_\sigma(y)$. -/)]
theorem forall_eqSeqs_eval_iff_val_eq {σ : V → Bool} {x : Interface V B} {y : Interface V B'}
    (hx : x.IsCan σ) (hy : y.IsCan σ) :
    (∀ S ∈ x ≐ y, S.eval σ = true) ↔ x.val σ = y.val σ := by
  rw [forall_eqSeqs_eval_iff_magVal, val_eq_iff_of_isCan hx hy]

@[blueprint "lem:arith-sanity-eq-val-of"
  (statement := /-- If all sequents of $x\doteq y$ are true under $\sigma$ then
    $\mathrm{val}_\sigma(x)=\mathrm{val}_\sigma(y)$ (no canonicality needed). The converse fails
    for a negative zero. -/)]
theorem val_eq_of_forall_eqSeqs_eval {σ : V → Bool} {x : Interface V B} {y : Interface V B'}
    (h : ∀ S ∈ x ≐ y, S.eval σ = true) : x.val σ = y.val σ := by
  obtain ⟨hs, hm⟩ := (forall_eqSeqs_eval_iff_magVal σ x y).1 h
  unfold val
  rw [hs, hm]

/-! ### Constants and negation -/

@[blueprint "lem:arith-sanity-magval-const"
  (statement := /-- The magnitude of the constant interface of $c$ at width $B$ is
    $|c|\bmod 2^B$. -/)]
theorem magVal_const (σ : V → Bool) (B : ℕ) (c : ℤ) :
    (const B c : Interface V B).magVal σ = c.natAbs % 2 ^ B := by
  rw [magVal_eq_ofBits, ← Nat.ofBits_testBit]
  congr 1
  funext i
  simp only [const]
  split <;> simp_all

@[blueprint "lem:arith-sanity-val-const"
  (statement := /-- \emph{The value of the constant interface is the constant:} if $|c|<2^B$
    then $\mathrm{val}_\sigma(\underline c)=c$ for every assignment $\sigma$. -/)]
theorem val_const (σ : V → Bool) {B : ℕ} {c : ℤ} (h : c.natAbs < 2 ^ B) :
    (const B c : Interface V B).val σ = c := by
  unfold val
  rw [magVal_const, Nat.mod_eq_of_lt h]
  by_cases hc : c < 0
  · have habs : (c.natAbs : ℤ) = -c := by omega
    simp [const, hc, habs]
  · have habs : (c.natAbs : ℤ) = c := by omega
    simp [const, hc, habs]

@[blueprint "lem:arith-sanity-iscan-const"
  (statement := /-- If $|c|<2^B$ then the constant interface $\underline c$ is canonical under
    every assignment. -/)]
theorem isCan_const (σ : V → Bool) {B : ℕ} {c : ℤ} (h : c.natAbs < 2 ^ B) :
    (const B c : Interface V B).IsCan σ := by
  rw [isCan_iff, magVal_const, Nat.mod_eq_of_lt h]
  intro h0
  have hc : ¬ c < 0 := by omega
  simp [const, hc]

@[blueprint "lem:arith-sanity-eval-or-mags"
  (statement := /-- The disjunction of the magnitude bits of $x$ is true under $\sigma$ iff the
    magnitude of $x$ under $\sigma$ is nonzero. -/)]
theorem eval_or_mags (σ : V → Bool) (x : Interface V B) :
    (Formula.or x.mags).eval σ = decide (x.magVal σ ≠ 0) := by
  rw [Formula.eval_or, Bool.eq_iff_iff]
  simp only [mags, List.any_eq_true, List.mem_ofFn, exists_exists_eq_and, decide_eq_true_eq, Ne,
    magVal_eq_zero_iff, not_forall, Bool.not_eq_false]

@[blueprint "lem:arith-sanity-val-neg"
  (statement := /-- $\mathrm{val}_\sigma(\mathsf{Neg}(x))=-\mathrm{val}_\sigma(x)$ for every
    interface $x$ and every assignment. -/)]
theorem val_neg (σ : V → Bool) (x : Interface V B) : x.neg.val σ = -x.val σ := by
  have hm : x.neg.magVal σ = x.magVal σ := rfl
  have hs : x.neg.sign.eval σ = (!x.sign.eval σ && decide (x.magVal σ ≠ 0)) := by
    simp only [neg, Formula.eval_and, List.all_cons, List.all_nil, Bool.and_true,
      Formula.eval_neg, eval_or_mags]
  unfold val
  rw [hm, hs]
  by_cases h0 : x.magVal σ = 0
  · simp [h0]
  · cases x.sign.eval σ <;> simp [h0]

@[blueprint "lem:arith-sanity-iscan-neg"
  (statement := /-- $\mathsf{Neg}(x)$ is canonical under every assignment, for every interface
    $x$. -/)]
theorem isCan_neg (σ : V → Bool) (x : Interface V B) : x.neg.IsCan σ := by
  have hm : x.neg.magVal σ = x.magVal σ := rfl
  rw [isCan_iff, hm]
  intro h0
  simp only [neg, Formula.eval_and, List.all_cons, List.all_nil, Bool.and_true,
    Formula.eval_neg, eval_or_mags]
  simp [h0]

/-! ### Substitution, size and depth -/

@[blueprint "lem:arith-sanity-magval-subst"
  (statement := /-- The magnitude of $x\theta$ under $\sigma$ is the magnitude of $x$ under the
    assignment $v\mapsto\sigma(\theta(v))$. -/)]
theorem magVal_subst (σ : W → Bool) (θ : V → Formula W) (x : Interface V B) :
    (x.subst θ).magVal σ = x.magVal fun v => (θ v).eval σ := by
  unfold magVal
  exact Finset.sum_congr rfl fun i _ => by simp [subst, Formula.eval_subst]

@[blueprint "lem:arith-sanity-val-subst"
  (statement := /-- $\mathrm{val}_\sigma(x\theta)=\mathrm{val}_{\sigma_\theta}(x)$ with
    $\sigma_\theta(v)=\sigma(\theta(v))$. -/)]
theorem val_subst (σ : W → Bool) (θ : V → Formula W) (x : Interface V B) :
    (x.subst θ).val σ = x.val fun v => (θ v).eval σ := by
  unfold val
  rw [magVal_subst]
  simp [subst, Formula.eval_subst]

@[blueprint "lem:arith-sanity-iscan-subst"
  (statement := /-- $x\theta$ is canonical under $\sigma$ iff $x$ is canonical under
    $v\mapsto\sigma(\theta(v))$. -/)]
theorem isCan_subst (σ : W → Bool) (θ : V → Formula W) (x : Interface V B) :
    (x.subst θ).IsCan σ ↔ x.IsCan fun v => (θ v).eval σ := by
  rw [isCan_iff, isCan_iff, magVal_subst]
  simp [subst, Formula.eval_subst]

@[blueprint "lem:arith-sanity-depth-le-iff"
  (statement := /-- An interface has depth at most $d$ iff its sign bit and all its magnitude
    bits have depth at most $d$. -/)]
theorem depth_le_iff (x : Interface V B) (d : ℕ) :
    x.depth ≤ d ↔ x.sign.depth ≤ d ∧ ∀ i : Fin B, (x.mag i).depth ≤ d := by
  simp [depth, bits, mags, Formula.depthList_le_iff, List.mem_ofFn]

@[blueprint "lem:arith-sanity-size-eq"
  (statement := /-- The size of an interface is $|x^\pm|+\sum_{i<B}|x_i|$; in particular every
    bit formula is at most as large as the interface. -/)]
theorem size_eq (x : Interface V B) : x.size = x.sign.size + ∑ i : Fin B, (x.mag i).size := by
  simp [size, bits, mags, Formula.sizeList_eq_sum, List.sum_ofFn]

end Interface

/-! ### Formal inputs and templates -/

@[blueprint "lem:arith-sanity-subst-var"
  (statement := /-- Substituting every variable by itself does not change a formula, hence does
    not change an interface. -/)]
theorem Interface.subst_var {V : Type u} {B : ℕ} (x : Interface V B) :
    x.subst Formula.var = x := by
  have key : ∀ A : Formula V, A.subst Formula.var = A := by
    intro A
    induction A with
    | var v => simp
    | neg A ih => simp [ih]
    | thr j As ih =>
      rw [Formula.subst_thr]
      congr 1
      conv_rhs => rw [← List.map_id As]
      exact List.map_congr_left fun A hA => ih A hA
  ext i <;> simp [Interface.subst, key]

namespace ArithVar

variable {V : Type u} {m B : ℕ}

@[blueprint "lem:arith-sanity-input-subst"
  (statement := /-- Substituting the interfaces $X_0,\dots,X_{m-1}$ for the formal inputs turns
    the $t$-th formal input into $X_t$. -/)]
theorem input_subst_assign (xs : Fin m → Interface V B) (t : Fin m) :
    (input t).subst (assign xs) = xs t := by
  ext i <;> simp [input, assign, Interface.subst]

@[blueprint "lem:arith-sanity-assign-input"
  (statement := /-- Substituting the formal inputs for themselves is the identity
    substitution. -/)]
theorem assign_input : assign (fun t : Fin m => (input t : Interface (ArithVar m B) B)) =
    Formula.var := by
  funext v
  cases v <;> rfl

@[blueprint "lem:arith-sanity-val-input"
  (statement := /-- Under the assignment induced by $X_0,\dots,X_{m-1}$ and $\sigma$, the value
    of the $t$-th formal input is $\mathrm{val}_\sigma(X_t)$. -/)]
theorem val_input_assign (σ : V → Bool) (xs : Fin m → Interface V B) (t : Fin m) :
    (input t).val (fun v => (assign xs v).eval σ) = (xs t).val σ := by
  rw [← Interface.val_subst, input_subst_assign]

@[blueprint "lem:arith-sanity-iscan-input"
  (statement := /-- Under the assignment induced by $X_0,\dots,X_{m-1}$ and $\sigma$, the
    $t$-th formal input is canonical iff $X_t$ is canonical under $\sigma$. -/)]
theorem isCan_input_assign (σ : V → Bool) (xs : Fin m → Interface V B) (t : Fin m) :
    (input t).IsCan (fun v => (assign xs v).eval σ) ↔ (xs t).IsCan σ := by
  rw [← Interface.isCan_subst, input_subst_assign]

@[blueprint "lem:arith-sanity-canseqs"
  (statement := /-- All canonicality sequents of the $m$ formal inputs are true under $\sigma$
    iff every formal input is canonical under $\sigma$. -/)]
theorem forall_canSeqs_eval (σ : ArithVar m B → Bool) :
    (∀ H ∈ canSeqs m B, H.eval σ = true) ↔ ∀ t : Fin m, (input t).IsCan σ := by
  simp [canSeqs, List.mem_ofFn, Interface.eval_canSeq]

end ArithVar

/-! ### Laws: soundness -/

namespace Law

variable {V : Type u}

@[blueprint "lem:arith-sanity-derivable-valid"
  (statement := /-- \emph{Soundness for laws.} A law that is derivable (with any depth and size)
    is valid. -/)]
theorem Derivable.valid {L : Law V} {d s : ℕ} (h : L.Derivable d s) : L.Valid := by
  intro σ hH S hS
  exact (h S hS).sound σ fun H hHm => hH H hHm

@[blueprint "lem:arith-sanity-derivable-mono"
  (statement := /-- Derivability of a law is monotone in the depth bound and in the size
    bound. -/)]
theorem Derivable.mono {L : Law V} {d d' s s' : ℕ} (h : L.Derivable d s) (hd : d ≤ d')
    (hs : s ≤ s') : L.Derivable d' s' :=
  fun S hS => (h S hS).mono hd hs (Set.Subset.refl _)

@[blueprint "lem:arith-sanity-valid-of-can"
  (statement := /-- If an interface $y$ over the formal input bits is canonical under every
    assignment, then the law $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})\vdash\mathrm{Can}(y)$
    is valid. -/)]
theorem valid_of_can {m B W : ℕ} (y : Interface (ArithVar m B) W)
    (h : ∀ σ : ArithVar m B → Bool, y.IsCan σ) :
    (⟨ArithVar.canSeqs m B, [y.canSeq]⟩ : Law (ArithVar m B)).Valid := by
  intro σ _ S hS
  obtain rfl := List.mem_singleton.1 hS
  exact (Interface.eval_canSeq σ y).2 (h σ)

@[blueprint "lem:arith-sanity-valid-of-eq"
  (statement := /-- Let $l,r$ be interfaces over the formal input bits. If under every
    assignment that makes all formal inputs canonical, $l$ and $r$ are canonical and have the
    same value, then the law
    $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})\vdash l\doteq r$ is valid. -/)]
theorem valid_of_eq {m B W W' : ℕ} (l : Interface (ArithVar m B) W)
    (r : Interface (ArithVar m B) W')
    (h : ∀ σ : ArithVar m B → Bool, (∀ t : Fin m, (ArithVar.input t).IsCan σ) →
      l.IsCan σ ∧ r.IsCan σ ∧ l.val σ = r.val σ) :
    (⟨ArithVar.canSeqs m B, l ≐ r⟩ : Law (ArithVar m B)).Valid := by
  intro σ hH
  obtain ⟨hl, hr, hv⟩ := h σ ((ArithVar.forall_canSeqs_eval σ).1 hH)
  exact (Interface.forall_eqSeqs_eval_iff_val_eq hl hr).2 hv

end Law

/-! ### I1 as a property of templates, and its consequences -/

open ArithVar (input) in
/-- I1 as a property of arithmetic templates: for all widths `B ≥ 1` the four templates compute
the sum, the product, the iterated sum and the iterated product of the values of the formal
inputs under every assignment, and their outputs are canonical. -/
@[blueprint "def:arith-sanity-correct"
  (statement := /-- Arithmetic templates are \emph{correct} if they satisfy item I1 of the
    arithmetic package: for all $m\ge0$, $B\ge1$ and every assignment $\sigma$ of the formal
    input bits, $\mathsf{Add}_B$, $\mathsf{Mul}_B$, $\mathsf{Sum}_{m,B}$, $\mathsf{Prod}_{m,B}$
    have the values $\mathrm{val}_\sigma x+\mathrm{val}_\sigma y$,
    $\mathrm{val}_\sigma x\cdot\mathrm{val}_\sigma y$, $\sum_{t<m}\mathrm{val}_\sigma x_t$,
    $\prod_{t<m}\mathrm{val}_\sigma x_t$ and are canonical under $\sigma$. -/)]
structure ArithTemplates.Correct (T : ArithTemplates) : Prop where
  /-- The value of `add B`. -/
  val_add : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool,
    (T.add B).val σ = (input 0).val σ + (input 1).val σ
  /-- `add B` is canonical. -/
  isCan_add : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool, (T.add B).IsCan σ
  /-- The value of `mul B`. -/
  val_mul : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool,
    (T.mul B).val σ = (input 0).val σ * (input 1).val σ
  /-- `mul B` is canonical. -/
  isCan_mul : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool, (T.mul B).IsCan σ
  /-- The value of `sum m B`. -/
  val_sum : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool,
    (T.sum m B).val σ = ∑ t : Fin m, (input t).val σ
  /-- `sum m B` is canonical. -/
  isCan_sum : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool, (T.sum m B).IsCan σ
  /-- The value of `prod m B`. -/
  val_prod : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool,
    (T.prod m B).val σ = ∏ t : Fin m, (input t).val σ
  /-- `prod m B` is canonical. -/
  isCan_prod : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool, (T.prod m B).IsCan σ

@[blueprint "lem:arith-sanity-package-correct"
  (statement := /-- The templates of an arithmetic package are correct (this is item I1). -/)]
theorem ArithPackage.correct (A : ArithPackage) : A.toArithTemplates.Correct :=
  ⟨A.val_add, A.isCan_add, A.val_mul, A.isCan_mul, A.val_sum, A.isCan_sum, A.val_prod,
    A.isCan_prod⟩

namespace ArithTemplates

open ArithVar (input)

variable (T : ArithTemplates) {V : Type u} {B B' : ℕ}

@[blueprint "lem:arith-sanity-addof-input"
  (statement := /-- $\mathsf{Add}(x,y)$ for the two formal inputs $x,y$ is the template
    $\mathsf{Add}_B$ itself; similarly for $\mathsf{Mul}$. -/)]
theorem addOf_input (B : ℕ) :
    T.addOf (input 0) (input 1) = T.add B ∧ T.mulOf (input 0) (input 1) = T.mul B := by
  have h : ArithVar.assign ![(input 0 : Interface (ArithVar 2 B) B), input 1] = Formula.var := by
    funext v
    cases v with
    | sign t => fin_cases t <;> rfl
    | bit t i => fin_cases t <;> rfl
  constructor
  · rw [addOf, h, Interface.subst_var]
  · rw [mulOf, h, Interface.subst_var]

@[blueprint "lem:arith-sanity-sumof-input"
  (statement := /-- $\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ for the formal inputs is the template
    $\mathsf{Sum}_{m,B}$ itself; similarly for $\mathsf{Prod}_m$. -/)]
theorem sumOf_input (m B : ℕ) :
    (T.sumOf fun t : Fin m => input t) = T.sum m B ∧
      (T.prodOf fun t : Fin m => input t) = T.prod m B := by
  constructor
  · rw [sumOf, ArithVar.assign_input, Interface.subst_var]
  · rw [prodOf, ArithVar.assign_input, Interface.subst_var]

namespace Correct

variable {T} (hT : T.Correct)
include hT

/-! #### Values of composite expressions, from I1 alone -/

@[blueprint "lem:arith-sanity-val-addof"
  (statement := /-- For correct templates and arbitrary $B$-interfaces $x,y$ over any variables
    ($B\ge1$): $\mathrm{val}_\sigma\mathsf{Add}(x,y)=\mathrm{val}_\sigma x+\mathrm{val}_\sigma y$
    for every assignment $\sigma$. -/)]
theorem val_addOf (hB : 1 ≤ B) (σ : V → Bool) (x y : Interface V B) :
    (T.addOf x y).val σ = x.val σ + y.val σ := by
  unfold ArithTemplates.addOf
  rw [Interface.val_subst, hT.val_add B hB, ArithVar.val_input_assign,
    ArithVar.val_input_assign]
  rfl

@[blueprint "lem:arith-sanity-iscan-addof"
  (statement := /-- For correct templates, $\mathsf{Add}(x,y)$ is canonical under every
    assignment ($B\ge1$). -/)]
theorem isCan_addOf (hB : 1 ≤ B) (σ : V → Bool) (x y : Interface V B) :
    (T.addOf x y).IsCan σ := by
  unfold ArithTemplates.addOf
  rw [Interface.isCan_subst]
  exact hT.isCan_add B hB _

@[blueprint "lem:arith-sanity-val-mulof"
  (statement := /-- For correct templates and $B$-interfaces $x,y$ ($B\ge1$):
    $\mathrm{val}_\sigma\mathsf{Mul}(x,y)=\mathrm{val}_\sigma x\cdot\mathrm{val}_\sigma y$. -/)]
theorem val_mulOf (hB : 1 ≤ B) (σ : V → Bool) (x y : Interface V B) :
    (T.mulOf x y).val σ = x.val σ * y.val σ := by
  unfold ArithTemplates.mulOf
  rw [Interface.val_subst, hT.val_mul B hB, ArithVar.val_input_assign,
    ArithVar.val_input_assign]
  rfl

@[blueprint "lem:arith-sanity-iscan-mulof"
  (statement := /-- For correct templates, $\mathsf{Mul}(x,y)$ is canonical under every
    assignment ($B\ge1$). -/)]
theorem isCan_mulOf (hB : 1 ≤ B) (σ : V → Bool) (x y : Interface V B) :
    (T.mulOf x y).IsCan σ := by
  unfold ArithTemplates.mulOf
  rw [Interface.isCan_subst]
  exact hT.isCan_mul B hB _

@[blueprint "lem:arith-sanity-val-sumof"
  (statement := /-- For correct templates and $B$-interfaces $x_0,\dots,x_{m-1}$ ($B\ge1$):
    $\mathrm{val}_\sigma\mathsf{Sum}_m(\vec x)=\sum_{t<m}\mathrm{val}_\sigma x_t$. -/)]
theorem val_sumOf (hB : 1 ≤ B) (σ : V → Bool) {m : ℕ} (xs : Fin m → Interface V B) :
    (T.sumOf xs).val σ = ∑ t : Fin m, (xs t).val σ := by
  unfold ArithTemplates.sumOf
  rw [Interface.val_subst, hT.val_sum m B hB]
  exact Finset.sum_congr rfl fun t _ => ArithVar.val_input_assign σ xs t

@[blueprint "lem:arith-sanity-iscan-sumof"
  (statement := /-- For correct templates, $\mathsf{Sum}_m(\vec x)$ is canonical under every
    assignment ($B\ge1$). -/)]
theorem isCan_sumOf (hB : 1 ≤ B) (σ : V → Bool) {m : ℕ} (xs : Fin m → Interface V B) :
    (T.sumOf xs).IsCan σ := by
  unfold ArithTemplates.sumOf
  rw [Interface.isCan_subst]
  exact hT.isCan_sum m B hB _

@[blueprint "lem:arith-sanity-val-prodof"
  (statement := /-- For correct templates and $B$-interfaces $x_0,\dots,x_{m-1}$ ($B\ge1$):
    $\mathrm{val}_\sigma\mathsf{Prod}_m(\vec x)=\prod_{t<m}\mathrm{val}_\sigma x_t$. -/)]
theorem val_prodOf (hB : 1 ≤ B) (σ : V → Bool) {m : ℕ} (xs : Fin m → Interface V B) :
    (T.prodOf xs).val σ = ∏ t : Fin m, (xs t).val σ := by
  unfold ArithTemplates.prodOf
  rw [Interface.val_subst, hT.val_prod m B hB]
  exact Finset.prod_congr rfl fun t _ => ArithVar.val_input_assign σ xs t

@[blueprint "lem:arith-sanity-iscan-prodof"
  (statement := /-- For correct templates, $\mathsf{Prod}_m(\vec x)$ is canonical under every
    assignment ($B\ge1$). -/)]
theorem isCan_prodOf (hB : 1 ≤ B) (σ : V → Bool) {m : ℕ} (xs : Fin m → Interface V B) :
    (T.prodOf xs).IsCan σ := by
  unfold ArithTemplates.prodOf
  rw [Interface.isCan_subst]
  exact hT.isCan_prod m B hB _

@[blueprint "lem:arith-sanity-val-addpad"
  (statement := /-- For correct templates, a $B$-interface $x$ and a $B'$-interface $y$ with
    $\max(B,B')\ge1$: the mixed-width $\mathsf{Add}(x,y)$ has value
    $\mathrm{val}_\sigma x+\mathrm{val}_\sigma y$ and is canonical. -/)]
theorem val_addPad (h : 1 ≤ max B B') (σ : V → Bool) (x : Interface V B) (y : Interface V B') :
    (T.addPad x y).val σ = x.val σ + y.val σ ∧ (T.addPad x y).IsCan σ := by
  unfold ArithTemplates.addPad
  exact ⟨by rw [hT.val_addOf h, Interface.val_pad, Interface.val_pad], hT.isCan_addOf h σ _ _⟩

@[blueprint "lem:arith-sanity-val-mulpad"
  (statement := /-- For correct templates, a $B$-interface $x$ and a $B'$-interface $y$ with
    $\max(B,B')\ge1$: the mixed-width $\mathsf{Mul}(x,y)$ has value
    $\mathrm{val}_\sigma x\cdot\mathrm{val}_\sigma y$ and is canonical. -/)]
theorem val_mulPad (h : 1 ≤ max B B') (σ : V → Bool) (x : Interface V B) (y : Interface V B') :
    (T.mulPad x y).val σ = x.val σ * y.val σ ∧ (T.mulPad x y).IsCan σ := by
  unfold ArithTemplates.mulPad
  exact ⟨by rw [hT.val_mulOf h, Interface.val_pad, Interface.val_pad], hT.isCan_mulOf h σ _ _⟩

@[blueprint "lem:arith-sanity-example-const"
  (statement := /-- A closed example: for correct templates,
    $\mathsf{Add}(\underline2,\underline3)$ at width $3$ has value $5$ under every
    assignment. -/)]
theorem val_addOf_const (σ : V → Bool) :
    (T.addOf (Interface.const 3 2) (Interface.const 3 3) : Interface V 4).val σ = 5 := by
  rw [hT.val_addOf (by norm_num), Interface.val_const σ (by decide),
    Interface.val_const σ (by decide)]
  norm_num

@[blueprint "lem:arith-sanity-example-sum-two"
  (statement := /-- The semantic fields are consistent with each other: for correct templates
    and $B$-interfaces $x,y$ ($B\ge1$), all sequents of
    $\mathsf{Sum}_2(x,y)\doteq\mathsf{Add}(x,y)$ are true under every assignment. -/)]
theorem sumOf_two_eq_addOf (hB : 1 ≤ B) (σ : V → Bool) (x y : Interface V B) :
    ∀ S ∈ T.sumOf ![x, y] ≐ T.addOf x y, S.eval σ = true := by
  refine (Interface.forall_eqSeqs_eval_iff_val_eq (hT.isCan_sumOf hB σ _)
    (hT.isCan_addOf hB σ _ _)).2 ?_
  rw [hT.val_sumOf hB, hT.val_addOf hB, Fin.sum_univ_two]
  rfl

/-! #### Every law of the package is valid, from I1 alone

For each law `L` of `TC0SubExp.Defs.Arith` whose derivability is a field of `ArithPackage`, the
theorem `L_valid` below shows that `L` is valid for correct templates (`B ≥ 1`). -/

/-! ##### I2 -/

@[blueprint "lem:arith-sanity-valid-add-can"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\vdash\mathrm{Can}(\mathsf{Add}(x,y))$ is valid. -/)]
theorem addCanLaw_valid (hB : 1 ≤ B) : (T.addCanLaw B).Valid :=
  Law.valid_of_can _ fun σ => hT.isCan_addOf hB σ _ _

@[blueprint "lem:arith-sanity-valid-mul-can"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\vdash\mathrm{Can}(\mathsf{Mul}(x,y))$ is valid. -/)]
theorem mulCanLaw_valid (hB : 1 ≤ B) : (T.mulCanLaw B).Valid :=
  Law.valid_of_can _ fun σ => hT.isCan_mulOf hB σ _ _

@[blueprint "lem:arith-sanity-valid-sum-can"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\vdash\mathrm{Can}(\mathsf{Sum}_m(\vec x))$ is valid. -/)]
theorem sumCanLaw_valid (m : ℕ) (hB : 1 ≤ B) : (T.sumCanLaw m B).Valid :=
  Law.valid_of_can _ fun σ => hT.isCan_sumOf hB σ _

@[blueprint "lem:arith-sanity-valid-prod-can"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\vdash\mathrm{Can}(\mathsf{Prod}_m(\vec x))$ is valid. -/)]
theorem prodCanLaw_valid (m : ℕ) (hB : 1 ≤ B) : (T.prodCanLaw m B).Valid :=
  Law.valid_of_can _ fun σ => hT.isCan_prodOf hB σ _

@[blueprint "lem:arith-sanity-valid-add-padding"
  (statement := /-- For correct templates and $1\le B\le B'$ the padding law of $\mathsf{Add}$ is
    valid. -/)]
theorem addPaddingLaw_valid (h : B ≤ B') (hB : 1 ≤ B) : (T.addPaddingLaw B B' h).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_addOf (hB.trans h) σ _ _, hT.isCan_addOf hB σ _ _, by
      rw [hT.val_addOf (hB.trans h), hT.val_addOf hB, Interface.val_pad, Interface.val_pad]⟩

@[blueprint "lem:arith-sanity-valid-mul-padding"
  (statement := /-- For correct templates and $1\le B\le B'$ the padding law of $\mathsf{Mul}$ is
    valid. -/)]
theorem mulPaddingLaw_valid (h : B ≤ B') (hB : 1 ≤ B) : (T.mulPaddingLaw B B' h).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_mulOf (hB.trans h) σ _ _, hT.isCan_mulOf hB σ _ _, by
      rw [hT.val_mulOf (hB.trans h), hT.val_mulOf hB, Interface.val_pad, Interface.val_pad]⟩

@[blueprint "lem:arith-sanity-valid-sum-padding"
  (statement := /-- For correct templates and $1\le B\le B'$ the padding law of $\mathsf{Sum}_m$
    is valid. -/)]
theorem sumPaddingLaw_valid (m : ℕ) (h : B ≤ B') (hB : 1 ≤ B) :
    (T.sumPaddingLaw m B B' h).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_sumOf (hB.trans h) σ _, hT.isCan_sumOf hB σ _, by
      rw [hT.val_sumOf (hB.trans h), hT.val_sumOf hB]
      simp only [Interface.val_pad]⟩

@[blueprint "lem:arith-sanity-valid-prod-padding"
  (statement := /-- For correct templates and $1\le B\le B'$ the padding law of
    $\mathsf{Prod}_m$ is valid. -/)]
theorem prodPaddingLaw_valid (m : ℕ) (h : B ≤ B') (hB : 1 ≤ B) :
    (T.prodPaddingLaw m B B' h).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_prodOf (hB.trans h) σ _, hT.isCan_prodOf hB σ _, by
      rw [hT.val_prodOf (hB.trans h), hT.val_prodOf hB]
      simp only [Interface.val_pad]⟩

/-! ##### I3 -/

@[blueprint "lem:arith-sanity-valid-add-comm"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathsf{Add}(x,y)\doteq\mathsf{Add}(y,x)$ is valid. -/)]
theorem addCommLaw_valid (hB : 1 ≤ B) : (T.addCommLaw B).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_addOf hB σ _ _, hT.isCan_addOf hB σ _ _, by
      rw [hT.val_addOf hB, hT.val_addOf hB, add_comm]⟩

@[blueprint "lem:arith-sanity-valid-add-assoc"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathsf{Add}(\mathsf{Add}(x,y),z)\doteq\mathsf{Add}(x,\mathsf{Add}(y,z))$ is valid. -/)]
theorem addAssocLaw_valid (hB : 1 ≤ B) : (T.addAssocLaw B).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨(hT.val_addPad (by omega) σ _ _).2, (hT.val_addPad (by omega) σ _ _).2, by
      rw [(hT.val_addPad (by omega) σ _ _).1, (hT.val_addPad (by omega) σ _ _).1,
        hT.val_addOf hB, hT.val_addOf hB, add_assoc]⟩

@[blueprint "lem:arith-sanity-valid-add-zero"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathsf{Add}(x,\underline0)\doteq x$ is valid. -/)]
theorem addZeroLaw_valid (hB : 1 ≤ B) : (T.addZeroLaw B).Valid :=
  Law.valid_of_eq _ _ fun σ hc =>
    ⟨hT.isCan_addOf hB σ _ _, hc 0, by
      rw [hT.val_addOf hB, Interface.val_const σ (by simp), add_zero]⟩

@[blueprint "lem:arith-sanity-valid-add-neg"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathsf{Add}(x,\mathsf{Neg}\,x)\doteq\underline0$ is valid. -/)]
theorem addNegLaw_valid (hB : 1 ≤ B) : (T.addNegLaw B).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_addOf hB σ _ _, Interface.isCan_const σ (by simp), by
      rw [hT.val_addOf hB, Interface.val_neg, Interface.val_const σ (by simp),
        add_neg_cancel]⟩

@[blueprint "lem:arith-sanity-valid-mul-comm"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathsf{Mul}(x,y)\doteq\mathsf{Mul}(y,x)$ is valid. -/)]
theorem mulCommLaw_valid (hB : 1 ≤ B) : (T.mulCommLaw B).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_mulOf hB σ _ _, hT.isCan_mulOf hB σ _ _, by
      rw [hT.val_mulOf hB, hT.val_mulOf hB, mul_comm]⟩

@[blueprint "lem:arith-sanity-valid-mul-assoc"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathsf{Mul}(\mathsf{Mul}(x,y),z)\doteq\mathsf{Mul}(x,\mathsf{Mul}(y,z))$ is valid. -/)]
theorem mulAssocLaw_valid (hB : 1 ≤ B) : (T.mulAssocLaw B).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨(hT.val_mulPad (by omega) σ _ _).2, (hT.val_mulPad (by omega) σ _ _).2, by
      rw [(hT.val_mulPad (by omega) σ _ _).1, (hT.val_mulPad (by omega) σ _ _).1,
        hT.val_mulOf hB, hT.val_mulOf hB, mul_assoc]⟩

@[blueprint "lem:arith-sanity-valid-mul-one"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathsf{Mul}(x,\underline1)\doteq x$ is valid. -/)]
theorem mulOneLaw_valid (hB : 1 ≤ B) : (T.mulOneLaw B).Valid :=
  Law.valid_of_eq _ _ fun σ hc =>
    ⟨hT.isCan_mulOf hB σ _ _, hc 0, by
      have h1 : (1 : ℤ).natAbs < 2 ^ B := by
        simpa using Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.1 hB)
      rw [hT.val_mulOf hB, Interface.val_const σ h1, mul_one]⟩

@[blueprint "lem:arith-sanity-valid-mul-add"
  (statement := /-- For correct templates and $B\ge1$ the distributive law
    $\mathsf{Mul}(x,\mathsf{Add}(y,z))\doteq\mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))$
    is valid. -/)]
theorem mulAddLaw_valid (hB : 1 ≤ B) : (T.mulAddLaw B).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨(hT.val_mulPad (by omega) σ _ _).2, hT.isCan_addOf (by omega) σ _ _, by
      rw [(hT.val_mulPad (by omega) σ _ _).1, hT.val_addOf hB, hT.val_addOf (by omega),
        hT.val_mulOf hB, hT.val_mulOf hB, mul_add]⟩

@[blueprint "lem:arith-sanity-valid-sq-nonneg"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\vdash\mathrm{nn}(\mathsf{Mul}(x,x))$ is valid. -/)]
theorem sqNonnegLaw_valid (hB : 1 ≤ B) : (T.sqNonnegLaw B).Valid := by
  intro σ _ S hS
  obtain rfl := List.mem_singleton.1 hS
  rw [Interface.eval_nnSeq]
  refine Interface.sign_of_isCan_of_nonneg (hT.isCan_mulOf hB σ _ _) ?_
  rw [hT.val_mulOf hB]
  exact mul_self_nonneg _

@[blueprint "lem:arith-sanity-valid-add-nonneg"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathrm{nn}(x),\mathrm{nn}(y)\vdash\mathrm{nn}(\mathsf{Add}(x,y))$ is valid. -/)]
theorem addNonnegLaw_valid (hB : 1 ≤ B) : (T.addNonnegLaw B).Valid := by
  intro σ hH S hS
  obtain rfl := List.mem_singleton.1 hS
  have hx := Interface.val_nonneg_of_sign ((Interface.eval_nnSeq σ _).1
    (hH (input 0).nnSeq (List.mem_append_right _ (by simp))))
  have hy := Interface.val_nonneg_of_sign ((Interface.eval_nnSeq σ _).1
    (hH (input 1).nnSeq (List.mem_append_right _ (by simp))))
  rw [Interface.eval_nnSeq]
  refine Interface.sign_of_isCan_of_nonneg (hT.isCan_addOf hB σ _ _) ?_
  rw [hT.val_addOf hB]
  exact add_nonneg hx hy

@[blueprint "lem:arith-sanity-valid-add-eq-zero"
  (statement := /-- For correct templates and $B\ge1$ the law
    $\mathrm{nn}(x),\mathrm{nn}(y),\mathsf{Add}(x,y)\doteq\underline0\vdash x\doteq\underline0$
    is valid. -/)]
theorem addEqZeroLaw_valid (hB : 1 ≤ B) : (T.addEqZeroLaw B).Valid := by
  intro σ hH
  have hc := (ArithVar.forall_canSeqs_eval σ).1 fun H hHm =>
    hH H (List.mem_append_left _ (List.mem_append_left _ hHm))
  have hx := Interface.val_nonneg_of_sign ((Interface.eval_nnSeq σ _).1
    (hH (input 0).nnSeq (List.mem_append_left _ (List.mem_append_right _ (by simp)))))
  have hy := Interface.val_nonneg_of_sign ((Interface.eval_nnSeq σ _).1
    (hH (input 1).nnSeq (List.mem_append_left _ (List.mem_append_right _ (by simp)))))
  have hsum := Interface.val_eq_of_forall_eqSeqs_eval fun S hS =>
    hH S (List.mem_append_right _ hS)
  rw [hT.val_addOf hB, Interface.val_const σ (by simp)] at hsum
  refine (Interface.forall_eqSeqs_eval_iff_val_eq (hc 0)
    (Interface.isCan_const σ (by simp))).2 ?_
  rw [Interface.val_const σ (by simp)]
  omega

@[blueprint "lem:arith-sanity-valid-mul-eq-zero"
  (statement := /-- For correct templates and $B\ge1$ the law
    $x\ne0,\ \mathsf{Mul}(x,y)\doteq\underline0\vdash y\doteq\underline0$ is valid. -/)]
theorem mulEqZeroLaw_valid (hB : 1 ≤ B) : (T.mulEqZeroLaw B).Valid := by
  intro σ hH
  have hc := (ArithVar.forall_canSeqs_eval σ).1 fun H hHm =>
    hH H (List.mem_append_left _ (List.mem_append_left _ hHm))
  have hx := (Interface.eval_nzSeq σ _).1
    (hH (input 0).nzSeq (List.mem_append_left _ (List.mem_append_right _ (by simp))))
  have hprod := Interface.val_eq_of_forall_eqSeqs_eval fun S hS =>
    hH S (List.mem_append_right _ hS)
  rw [hT.val_mulOf hB, Interface.val_const σ (by simp)] at hprod
  refine (Interface.forall_eqSeqs_eval_iff_val_eq (hc 1)
    (Interface.isCan_const σ (by simp))).2 ?_
  rw [Interface.val_const σ (by simp)]
  exact (mul_eq_zero.1 hprod).resolve_left hx

/-! ##### I4 -/

@[blueprint "lem:arith-sanity-valid-sum-succ"
  (statement := /-- For correct templates and $B\ge1$ the recurrence law
    $\mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)$
    is valid. -/)]
theorem sumSuccLaw_valid (m : ℕ) (hB : 1 ≤ B) : (T.sumSuccLaw m B).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_sumOf hB σ _, (hT.val_addPad (by omega) σ _ _).2, by
      rw [hT.val_sumOf hB, (hT.val_addPad (by omega) σ _ _).1, hT.val_sumOf hB,
        Fin.sum_univ_castSucc]⟩

@[blueprint "lem:arith-sanity-valid-prod-succ"
  (statement := /-- For correct templates and $B\ge1$ the recurrence law
    $\mathsf{Prod}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Mul}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}),x_m)$
    is valid. -/)]
theorem prodSuccLaw_valid (m : ℕ) (hB : 1 ≤ B) : (T.prodSuccLaw m B).Valid :=
  Law.valid_of_eq _ _ fun σ _ =>
    ⟨hT.isCan_prodOf hB σ _, (hT.val_mulPad (by omega) σ _ _).2, by
      rw [hT.val_prodOf hB, (hT.val_mulPad (by omega) σ _ _).1, hT.val_prodOf hB,
        Fin.prod_univ_castSucc]⟩

/-! ##### The base cases, which are not fields of the package -/

@[blueprint "lem:arith-sanity-valid-sum-zero"
  (statement := /-- For correct templates and $B\ge1$, all sequents of
    $\mathsf{Sum}_{0,B}()\doteq\underline0$ are true under every assignment. (This base case is
    not a field of the arithmetic package: $\mathsf{Sum}_{0,B}$ has no variables, so its bits
    are evaluated inside PTK.) -/)]
theorem sumZero_valid (hB : 1 ≤ B) :
    (⟨[], T.sum 0 B ≐ (Interface.const B 0 : Interface (ArithVar 0 B) B)⟩ : Law _).Valid := by
  intro σ _
  refine (Interface.forall_eqSeqs_eval_iff_val_eq (hT.isCan_sum 0 B hB σ)
    (Interface.isCan_const σ (by simp))).2 ?_
  rw [hT.val_sum 0 B hB, Interface.val_const σ (by simp)]
  simp

@[blueprint "lem:arith-sanity-valid-prod-zero"
  (statement := /-- For correct templates and $B\ge1$, all sequents of
    $\mathsf{Prod}_{0,B}()\doteq\underline1$ are true under every assignment. (Not a field of the
    arithmetic package, for the same reason.) -/)]
theorem prodZero_valid (hB : 1 ≤ B) :
    (⟨[], T.prod 0 B ≐ (Interface.const 1 1 : Interface (ArithVar 0 B) 1)⟩ : Law _).Valid := by
  intro σ _
  refine (Interface.forall_eqSeqs_eval_iff_val_eq (hT.isCan_prod 0 B hB σ)
    (Interface.isCan_const σ (by decide))).2 ?_
  rw [hT.val_prod 0 B hB, Interface.val_const σ (by decide)]
  simp

end Correct

end ArithTemplates

/-! ### I1 is satisfiable: truth-table templates

The templates constructed here have exponential size; they only show that item I1 of the
package can be satisfied, in particular that the output widths are large enough. -/

section Table

variable {V : Type u} [Fintype V]

/-- The minterm of an assignment `τ`: the conjunction of the literals that hold under `τ`. -/
@[blueprint "def:arith-sanity-minterm"
  (statement := /-- For a finite set $V$ of variables and $\tau\colon V\to\{0,1\}$, the
    \emph{minterm} of $\tau$ is the conjunction of the literals $v$ ($\tau(v)=1$) and $\neg v$
    ($\tau(v)=0$), over all $v\in V$. -/)]
noncomputable def Interface.minterm (τ : V → Bool) : Formula V :=
  Formula.and (Finset.univ.toList.map fun v =>
    if τ v then Formula.var v else Formula.neg (Formula.var v))

@[blueprint "lem:arith-sanity-eval-minterm"
  (statement := /-- The minterm of $\tau$ is true under $\sigma$ iff $\sigma=\tau$. -/)]
theorem Interface.eval_minterm (σ τ : V → Bool) :
    (Interface.minterm τ).eval σ = true ↔ σ = τ := by
  rw [Interface.minterm, Formula.eval_and]
  simp only [List.all_eq_true, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    funext v
    have := h v
    cases hτ : τ v <;> simp_all
  · rintro rfl v
    cases hσ : σ v <;> simp [hσ]

variable [DecidableEq V]

/-- The truth-table formula of a Boolean function: the disjunction of the minterms of its
satisfying assignments. -/
@[blueprint "def:arith-sanity-offun"
  (statement := /-- For $f\colon\{0,1\}^V\to\{0,1\}$ ($V$ finite), the \emph{truth-table
    formula} of $f$ is the disjunction of the minterms of the assignments $\tau$ with
    $f(\tau)=1$. -/)]
noncomputable def Interface.bitOfFun (f : (V → Bool) → Bool) : Formula V :=
  Formula.or ((Finset.univ.filter fun τ : V → Bool => f τ = true).toList.map Interface.minterm)

@[blueprint "lem:arith-sanity-eval-offun"
  (statement := /-- The truth-table formula of $f$ has the truth value $f(\sigma)$ under
    $\sigma$. -/)]
theorem Interface.eval_bitOfFun (f : (V → Bool) → Bool) (σ : V → Bool) :
    (Interface.bitOfFun f).eval σ = f σ := by
  rw [Bool.eq_iff_iff, Interface.bitOfFun, Formula.eval_or]
  simp only [List.any_eq_true, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, ⟨τ, hτ, rfl⟩, hA⟩
    rw [Interface.eval_minterm] at hA
    rw [hA]
    exact hτ
  · intro h
    exact ⟨_, ⟨σ, h, rfl⟩, (Interface.eval_minterm σ σ).2 rfl⟩

/-- The truth-table interface of an integer-valued function `c` of the assignment: the sign bit
is the table of `c < 0` and the `i`-th magnitude bit the table of the `i`-th binary digit of
`|c|`. -/
@[blueprint "def:arith-sanity-table-interface"
  (statement := /-- For $c\colon\{0,1\}^V\to\mathbb Z$ ($V$ finite) and a width $W$, the
    \emph{truth-table interface} of $c$: its sign bit is the truth-table formula of $[c<0]$ and
    its $i$-th magnitude bit that of the $i$-th binary digit of $|c|$. -/)]
noncomputable def Interface.ofFun (W : ℕ) (c : (V → Bool) → ℤ) : Interface V W where
  sign := Interface.bitOfFun fun σ => decide (c σ < 0)
  mag i := Interface.bitOfFun fun σ => (c σ).natAbs.testBit i

@[blueprint "lem:arith-sanity-val-table-interface"
  (statement := /-- If $|c(\sigma)|<2^W$ then the truth-table interface of $c$ at width $W$ has
    value $c(\sigma)$ and is canonical under $\sigma$. -/)]
theorem Interface.val_ofFun {W : ℕ} {c : (V → Bool) → ℤ} (σ : V → Bool)
    (h : (c σ).natAbs < 2 ^ W) :
    (Interface.ofFun W c).val σ = c σ ∧ (Interface.ofFun W c).IsCan σ := by
  have hm : (Interface.ofFun W c).magVal σ = (c σ).natAbs := by
    rw [Interface.magVal_eq_ofBits, ← Nat.mod_eq_of_lt h, ← Nat.ofBits_testBit]
    congr 1
    funext i
    simp [Interface.ofFun, Interface.eval_bitOfFun]
  have hs : (Interface.ofFun W c).sign.eval σ = decide (c σ < 0) := by
    simp [Interface.ofFun, Interface.eval_bitOfFun]
  constructor
  · unfold Interface.val
    rw [hm, hs]
    by_cases hc : c σ < 0
    · have habs : ((c σ).natAbs : ℤ) = -c σ := by omega
      simp [hc, habs]
    · have habs : ((c σ).natAbs : ℤ) = c σ := by omega
      simp [hc, habs]
  · rw [Interface.isCan_iff, hm, hs]
    intro h0
    have hc : ¬ c σ < 0 := by omega
    simp [hc]

end Table

namespace ArithTemplates

open ArithVar (input)

/-- Truth-table templates: each output is the truth-table interface of the intended integer
function of the formal input bits. -/
@[blueprint "def:arith-sanity-table-templates"
  (statement := /-- The \emph{truth-table templates}: $\mathsf{Add}_B$, $\mathsf{Mul}_B$,
    $\mathsf{Sum}_{m,B}$, $\mathsf{Prod}_{m,B}$ are the truth-table interfaces, at the widths
    $B+1$, $2B$, $B+\lceil\log_2(m+1)\rceil$, $mB+1$, of the functions
    $\mathrm{val}\,x+\mathrm{val}\,y$, $\mathrm{val}\,x\cdot\mathrm{val}\,y$,
    $\sum_t\mathrm{val}\,x_t$, $\prod_t\mathrm{val}\,x_t$ of the formal input bits. Their size
    is exponential. -/)]
noncomputable def table : ArithTemplates where
  add B := Interface.ofFun (B + 1) fun σ => (input 0).val σ + (input 1).val σ
  mul B := Interface.ofFun (2 * B) fun σ => (input 0).val σ * (input 1).val σ
  sum m B := Interface.ofFun (B + Nat.clog 2 (m + 1)) fun σ => ∑ t : Fin m, (input t).val σ
  prod m B := Interface.ofFun (m * B + 1) fun σ => ∏ t : Fin m, (input t).val σ

@[blueprint "lem:arith-sanity-width-add"
  (statement := /-- \emph{The widths suffice.} For integers with $|a|,|b|<2^B$:
    $|a+b|<2^{B+1}$ and $|ab|<2^{2B}$. -/)]
theorem natAbs_add_mul_lt {B : ℕ} {a b : ℤ} (ha : a.natAbs < 2 ^ B) (hb : b.natAbs < 2 ^ B) :
    (a + b).natAbs < 2 ^ (B + 1) ∧ (a * b).natAbs < 2 ^ (2 * B) := by
  constructor
  · have := Int.natAbs_add_le a b
    rw [pow_succ]
    omega
  · rw [Int.natAbs_mul, two_mul, pow_add]
    exact Nat.mul_lt_mul'' ha hb

@[blueprint "lem:arith-sanity-width-sum"
  (statement := /-- \emph{The widths suffice.} For integers $v_0,\dots,v_{m-1}$ with
    $|v_t|<2^B$: $|\sum_{t<m}v_t|<2^{B+\lceil\log_2(m+1)\rceil}$. -/)]
theorem natAbs_sum_lt {m B : ℕ} {v : Fin m → ℤ} (hv : ∀ t, (v t).natAbs < 2 ^ B) :
    (∑ t : Fin m, v t).natAbs < 2 ^ (B + Nat.clog 2 (m + 1)) := by
  have h1 : (∑ t : Fin m, v t).natAbs ≤ ∑ t : Fin m, (v t).natAbs :=
    Finset.le_sum_of_subadditive Int.natAbs (by simp) Int.natAbs_add_le _ _
  have h2 : ∑ t : Fin m, (v t).natAbs ≤ m * (2 ^ B - 1) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) (fun t => (v t).natAbs)
      (2 ^ B - 1) fun t _ => by have := hv t; omega
    simpa using this
  have h3 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog one_lt_two _
  have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
  calc (∑ t : Fin m, v t).natAbs ≤ m * (2 ^ B - 1) := h1.trans h2
    _ ≤ m * 2 ^ B := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < (m + 1) * 2 ^ B := by nlinarith
    _ ≤ 2 ^ Nat.clog 2 (m + 1) * 2 ^ B := Nat.mul_le_mul_right _ h3
    _ = 2 ^ (B + Nat.clog 2 (m + 1)) := by rw [pow_add, mul_comm]

@[blueprint "lem:arith-sanity-width-prod"
  (statement := /-- \emph{The widths suffice.} For integers $v_0,\dots,v_{m-1}$ with
    $|v_t|<2^B$: $|\prod_{t<m}v_t|<2^{mB+1}$ (also for $m=0$, where the product is $1$). -/)]
theorem natAbs_prod_lt {m B : ℕ} {v : Fin m → ℤ} (hv : ∀ t, (v t).natAbs < 2 ^ B) :
    (∏ t : Fin m, v t).natAbs < 2 ^ (m * B + 1) := by
  have h1 : (∏ t : Fin m, v t).natAbs = ∏ t : Fin m, (v t).natAbs :=
    map_prod Int.natAbsHom _ _
  have h2 : ∏ t : Fin m, (v t).natAbs ≤ ∏ _t : Fin m, 2 ^ B :=
    Finset.prod_le_prod fun t _ => (hv t).le
  rw [h1]
  calc ∏ t : Fin m, (v t).natAbs ≤ ∏ _t : Fin m, 2 ^ B := h2
    _ = 2 ^ (m * B) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    _ < 2 ^ (m * B + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)

@[blueprint "lem:arith-sanity-table-correct"
  (statement := /-- The truth-table templates are correct (they satisfy I1, for every
    $B\ge0$). -/)]
theorem table_correct : table.Correct where
  val_add B _ σ := (Interface.val_ofFun σ (natAbs_add_mul_lt
    (by rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)
    (by rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)).1).1
  isCan_add B _ σ := (Interface.val_ofFun σ (natAbs_add_mul_lt
    (by rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)
    (by rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)).1).2
  val_mul B _ σ := (Interface.val_ofFun σ (natAbs_add_mul_lt
    (by rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)
    (by rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)).2).1
  isCan_mul B _ σ := (Interface.val_ofFun σ (natAbs_add_mul_lt
    (by rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)
    (by rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)).2).2
  val_sum m B _ σ := (Interface.val_ofFun σ (natAbs_sum_lt fun t => by
    rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)).1
  isCan_sum m B _ σ := (Interface.val_ofFun σ (natAbs_sum_lt fun t => by
    rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)).2
  val_prod m B _ σ := (Interface.val_ofFun σ (natAbs_prod_lt fun t => by
    rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)).1
  isCan_prod m B _ σ := (Interface.val_ofFun σ (natAbs_prod_lt fun t => by
    rw [Interface.natAbs_val]; exact Interface.magVal_lt σ _)).2

@[blueprint "lem:arith-sanity-exists-correct"
  (statement := /-- \emph{I1 is satisfiable:} there are correct arithmetic templates. Hence the
    validity statements of this module are not vacuous and the output widths of the templates
    suffice for all inputs. (The truth-table templates do not satisfy the size bounds I0.) -/)]
theorem exists_correct : ∃ T : ArithTemplates, T.Correct :=
  ⟨table, table_correct⟩

end ArithTemplates

/-! ### Sanity of the main statement -/

namespace Sanity

@[blueprint "lem:arith-sanity-cnf-nil"
  (statement := /-- The CNF without clauses is satisfiable, for every number $n$ of declared
    variables. So it is excluded by the hypothesis of the main statement. -/)]
theorem satisfiable_nil (n : ℕ) : CNF.Satisfiable ([] : CNF n) :=
  ⟨fun _ => false, rfl⟩

@[blueprint "lem:arith-sanity-cnf-empty-clause"
  (statement := /-- A CNF that contains the empty clause is unsatisfiable. -/)]
theorem not_satisfiable_of_nil_mem {n : ℕ} {F : CNF n} (h : [] ∈ F) : ¬ F.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨l, hl, -⟩ := (CNF.eval_eq_true_iff σ F).1 hσ [] h
  simp at hl

@[blueprint "lem:arith-sanity-cnf-zero-vars"
  (statement := /-- An unsatisfiable CNF on $n=0$ declared variables contains the empty clause
    (all its clauses are empty, and it has at least one clause). -/)]
theorem nil_mem_of_not_satisfiable_zero {F : CNF 0} (h : ¬ F.Satisfiable) : [] ∈ F := by
  cases F with
  | nil => exact absurd (satisfiable_nil 0) h
  | cons C F =>
    have hC : C = [] := by
      cases C with
      | nil => rfl
      | cons l _ => exact l.1.elim0
    simp [hC]

@[blueprint "lem:arith-sanity-refutation-empty-clause"
  (statement := /-- A CNF that contains the empty clause has a PTK refutation of depth $0$ and
    size $1$: the single line $\Rightarrow$, which is the sequent of the empty clause. -/)]
theorem exists_refutation_of_nil_mem {n : ℕ} {F : CNF n} (h : [] ∈ F) :
    ∃ π : PTK.Refutation F, π.depth = 0 ∧ π.size = 1 := by
  have hmem : (Sequent.empty : Sequent (Fin n)) ∈ F.hyps := CNF.mem_hyps_iff.2 ⟨[], h, rfl⟩
  exact ⟨⟨[Sequent.empty], PTK.isDerivation_nil.concat_hyp hmem, rfl⟩, rfl, rfl⟩

@[blueprint "lem:arith-sanity-bound-ge-one"
  (statement := /-- For $C,N\in\mathbb N$ and a real $e\ge0$: $2^{Ce}(N+2)^C\ge1$. With
    $e=g_k(n)$ and $e=n/\log_2\log_2(n+4)$ these are the right-hand sides of the bounds of the
    main statement, which are therefore never below the size of a one-line refutation. -/)]
theorem one_le_mainBound (C N : ℕ) {e : ℝ} (he : 0 ≤ e) :
    (1 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * e) * ((N : ℝ) + 2) ^ C := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * e) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) he)
  have h2 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ C :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  exact one_le_mul_of_one_le_of_one_le h1 h2

@[blueprint "lem:arith-sanity-bound-mono"
  (statement := /-- The bound $2^{Ce}(N+2)^C$ ($e\ge0$) is nondecreasing in $C$. So the
    constants of the main statement may always be increased. -/)]
theorem mainBound_mono {C C' : ℕ} (hC : C ≤ C') (N : ℕ) {e : ℝ} (he : 0 ≤ e) :
    (2 : ℝ) ^ ((C : ℝ) * e) * ((N : ℝ) + 2) ^ C ≤
      (2 : ℝ) ^ ((C' : ℝ) * e) * ((N : ℝ) + 2) ^ C' := by
  have hN : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h1 : (2 : ℝ) ^ ((C : ℝ) * e) ≤ (2 : ℝ) ^ ((C' : ℝ) * e) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) he)
  have h2 : ((N : ℝ) + 2) ^ C ≤ ((N : ℝ) + 2) ^ C' := pow_le_pow_right₀ hN hC
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

@[blueprint "lem:arith-sanity-main-empty-clause"
  (statement := /-- For a CNF $F$ that contains the empty clause, the conclusion of the main
    statement holds with arbitrary constants $D$, $C$, $C'(\cdot)$ (and any $k$, $n$): the
    one-line refutation satisfies the three bounds. -/)]
theorem mainTheoremFor_body_of_nil_mem (k D C : ℕ) (Cs : ℕ → ℕ) {n : ℕ} {F : CNF n}
    (h : [] ∈ F) :
    ∃ π : PTK.Refutation F, π.depth ≤ D ∧
      (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C ∧
      ∀ Δ : ℕ, F.maxOcc ≤ Δ →
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent n) * ((F.encLength : ℝ) + 2) ^ Cs Δ := by
  obtain ⟨π, hd, hs⟩ := exists_refutation_of_nil_mem h
  refine ⟨π, by omega, ?_, fun Δ _ => ?_⟩
  · rw [hs, Nat.cast_one]
    exact one_le_mainBound C _ (g_nonneg k n)
  · rw [hs, Nat.cast_one]
    exact one_le_mainBound (Cs Δ) _ (sparseExponent_nonneg n)

@[blueprint "lem:arith-sanity-main-zero-vars"
  (statement := /-- \emph{The case $n=0$.} For every unsatisfiable CNF on $0$ declared variables
    the conclusion of the main statement holds with arbitrary constants $D$, $C$,
    $C'(\cdot)$. -/)]
theorem mainTheoremFor_body_zero (k D C : ℕ) (Cs : ℕ → ℕ) {F : CNF 0} (hF : ¬ F.Satisfiable) :
    ∃ π : PTK.Refutation F, π.depth ≤ D ∧
      (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k 0) * ((F.encLength : ℝ) + 2) ^ C ∧
      ∀ Δ : ℕ, F.maxOcc ≤ Δ →
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent 0) * ((F.encLength : ℝ) + 2) ^ Cs Δ :=
  mainTheoremFor_body_of_nil_mem k D C Cs (nil_mem_of_not_satisfiable_zero hF)

@[blueprint "lem:arith-sanity-main-unit"
  (statement := /-- \emph{A case with $n=1$.} The CNF $x_0\wedge\neg x_0$ has width $1\le k$ and
    is unsatisfiable, so it is in the scope of the main statement for every $k\ge2$; its
    refutation of depth $1$ and size $9$ satisfies the bounds with $D=1$ and $C=2$:
    $9\le2^{2g_k(1)}\cdot7^2$. -/)]
theorem unitRefutation_within_bounds (k : ℕ) (hk : 2 ≤ k) :
    PTK.unitCNF.width ≤ k ∧ ¬ PTK.unitCNF.Satisfiable ∧ PTK.unitRefutation.depth ≤ 1 ∧
      (PTK.unitRefutation.size : ℝ) ≤
        (2 : ℝ) ^ (((2 : ℕ) : ℝ) * g k 1) * ((PTK.unitCNF.encLength : ℝ) + 2) ^ 2 := by
  have hw : PTK.unitCNF.width = 1 := rfl
  have he : PTK.unitCNF.encLength = 5 := rfl
  obtain ⟨hd, hs⟩ := PTK.unitRefutation_depth_size
  refine ⟨by omega, PTK.unitCNF_not_satisfiable, hd.le, ?_⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((2 : ℕ) : ℝ) * g k 1) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (g_nonneg k 1))
  rw [hs, he]
  norm_num at h1 ⊢
  nlinarith

@[blueprint "lem:arith-sanity-main-indep"
  (statement := /-- The main statement relative to a package does not depend on the package:
    for two arithmetic packages $\mathcal A,\mathcal A'$ the statements are the same
    proposition. Hence the main theorem is equivalent to: if an arithmetic package exists, then
    the statement holds. -/)]
theorem mainTheoremFor_congr (A A' : ArithPackage) : MainTheoremFor A ↔ MainTheoremFor A' :=
  Iff.rfl

@[blueprint "lem:arith-sanity-g-little-o-iff"
  (statement := /-- $g_k(n)=o(n)$ for every $k$ iff for every $k$ and every $\varepsilon>0$
    there is $N$ with $g_k(n)\le\varepsilon n$ for all $n\ge N$. -/)]
theorem gLittleO_iff :
    GLittleO ↔ ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g k n ≤ ε * n := by
  unfold GLittleO
  refine forall_congr' fun k => ?_
  rw [Asymptotics.isLittleO_iff]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [Filter.eventually_atTop]
  simp only [Real.norm_eq_abs, abs_of_nonneg (g_nonneg k _), Nat.abs_cast]

end Sanity

/-!
## Remark: is the arithmetic package inhabited?

`MainTheorem` is `∀ A : ArithPackage, MainTheoremFor A`, and `MainTheoremFor A` does not mention
`A` (`Sanity.mainTheoremFor_congr`). So the main theorem says: *if an arithmetic package exists*,
then unsatisfiable CNFs of bounded width have the refutations of Theorem 1.1. If no package
existed the theorem would be vacuous.

What this module proves about the hypothesis:

* its semantic part I1 is satisfiable, with the prescribed output widths
  (`ArithTemplates.exists_correct`);
* every law whose derivability is assumed in I2–I4 is valid for all templates satisfying I1
  (the 22 theorems `ArithTemplates.Correct.…Law_valid`), so that no field asserts the
  derivability of a sequent that is false under some assignment satisfying the hypotheses of
  its law. (Derivable laws are valid: `Law.Derivable.valid`.)

What it does **not** prove: that there are templates of bounded depth and polynomial size (I0)
satisfying I1 for which the valid laws have PTK derivations of bounded depth and polynomial size
(I2–I4). This is the content of the hypothesis, and the project does not prove it. It is
expected to hold for the following reasons, all taken from the paper (Section 2 and Appendix A)
and its references, as cited by the paper and not checked against the sources:

* iterated addition, multiplication and iterated multiplication of binary integers have
  bounded-depth polynomial-size threshold formulas (they are in `TC⁰`; for the iterated product:
  Hesse–Allender–Barrington 2002), which gives I0 and I1;
* the theory `VTC⁰` proves the ring and order laws of binary addition and multiplication and the
  recurrence of iterated addition (Nguyen–Cook 2006; Cook–Nguyen 2010), and the recurrence of
  the iterated product (Jeřábek 2022, Theorem 8.6);
* proofs in `VTC⁰` of bounded-number statements translate into polynomial-size bounded-depth
  PTK proofs of their propositional translations (Cook–Nguyen 2010, Section X.4.3), which gives
  I2–I4 for the formulas that translate the defining formulas of the function symbols. The paper
  uses this translation in a form that includes these function symbols and padded strings, and
  proves that form itself (its Lemmas `lem:onehot`, `lem:fixedtranslation`, `lem:canonical`,
  `lem:arraytemplates`). The paper also points to the direct
  threshold-Frege proofs of arithmetic facts of Bonet–Pitassi–Raz (2000).

Constructing an `ArithPackage` in Lean (even partially, e.g. `add` and `sum` by carry-lookahead
and counting) is a separate task; because the main theorem is stated for an arbitrary package,
it does not have to be changed when a package is constructed.
-/

end TC0SubExp
