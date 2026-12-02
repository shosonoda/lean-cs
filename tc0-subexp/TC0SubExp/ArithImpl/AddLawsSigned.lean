import TC0SubExp.ArithImpl.AddLawsOrder

/-!
# PTK derivations for the signed layer

Theorem module: the derivability statements of the laws of the signed layer of
`TC0SubExp.ArithImpl.AddLawDefs`: the parts of an interface (`partsHighLaw_derivable`,
`partsNonnegLaw_derivable`, `partsNegLaw_derivable`), normal forms (`normCanLaw_derivable`,
`normRepLaw_derivable`), difference pairs (`pairTransLaw_derivable`, `pairAddLaw_derivable`)
and uniqueness of canonical codes (`signedUniqueLaw_derivable`, `repUniqueLaw_derivable`).
The nine main statements are proved from the laws of the unsigned layer
(`TC0SubExp.ArithImpl.AddLawsUnsigned`, `TC0SubExp.ArithImpl.AddLawsOrder`) with the toolkit
of `TC0SubExp.ArithImpl.LawCalc`; the file has no `sorry`. Every law is tested for validity on
all assignments for small parameters in `TC0SubExp.ArithImpl.AddTest`.

## The method of difference pairs

An integer in sign-magnitude form is treated as the difference `w⁺ - w⁻` of its positive and
its negative part (`posPart`, `negPart`), two unsigned numbers of which at most one is not
zero. For unsigned bit sequences `P, N` and a horizon `n`:

* `w` *represents* `(P, N)` if `w⁺ + N ≡ₙ w⁻ + P`;
* `(P, N)` and `(P', N')` are *equivalent* if `P + N' ≡ₙ P' + N`.

Equivalence is transitive (`pairTransLaw_derivable`, by cancellation) and compatible with
addition (`pairAddLaw_derivable`); the normal form `normI P N W` represents `(P, N)`
(`normRepLaw_derivable`) and is canonical (`normCanLaw_derivable`); canonical interfaces that
represent equivalent pairs modulo `2^(max B B' + 1)` are equal bit by bit
(`repUniqueLaw_derivable`, from `signedUniqueLaw_derivable`). Every equational law of a signed
operation that is defined through `normI` (addition here, iterated addition in the next stage)
is then one equivalence of pairs, i.e. one identity of **unsigned** arithmetic modulo `2^n`,
followed by `repUniqueLaw_derivable`. The only case distinctions in the derivations are: the
sign bit `P <_W N` of a normal form (in `normRepLaw_derivable`) and the two sign bits (in
`signedUniqueLaw_derivable`); they are made with `PTK.DerivesEach.by_cases_hyp` (the deduction
theorem and one cut).

The horizon `n = max B B' + 1` of the uniqueness laws is one more than the widths: modulo
`2^(max B B')` the statement is false (see the negative controls in `AddTest`).

## Structure of the proofs

* **Tools of `LawCalc` used here beyond the recipe**: cuts over a list of succedent formulas
  (`Derives.cut_succ_list_le`, `Derives.cut_succ_all_le`), the case distinction with a budget
  (`DerivesEach.by_cases_hyp_le`), and the small rules `DerivesEach.iffSeqs_of_false`,
  `iffSeqs_of_true`, `iffSeqs_of_empty`, `zeroSeqs_of_eqSeqs_zeroSeqs`, `zeroSeqs_cons_bit`,
  `eqSeqs_split`.
* **Bounds used downstream**: `size_depth_normI_of_le`, `magSeq_bounded`,
  `size_depth_canSeq_le`, `length_pairTransLaw_hyps`; the form `normRepLaw_derivable_of_le`
  of the representation law (a common horizon `m ≥ W, n` for the bounds).
* **Canonicality** (`normCanLaw_derivable`): `ultNonzeroLaw`, one step law (`muxSelLaw`) per
  magnitude bit, and a cut over the list of the bits of the difference.
* **Representation** (`normRepLaw_derivable`): both cases on the sign bit are instances of one
  law of unsigned arithmetic, `repCaseLaw` (commutativity, zero, congruence, `usubAddLaw`,
  `uaddHighLaw`); the cases are `normRep_neg` and `normRep_nonneg`. The parts of the normal
  form have depth `e + 12` and the unsigned laws are used at depth `e + 27`: the depth
  `e + 28` of the statement is met with a margin of `1`.
* **Difference pairs** (`pairTransLaw_derivable`, `pairAddLaw_derivable`): equational chains
  from interchange, commutativity, congruence and cancellation (`uaddSwap_derivesEach`,
  `uaddSwapFirst_derivesEach`).
* **Uniqueness** (`signedUniqueLaw_derivable`): equal signs are an identity of unsigned
  arithmetic (`sameSignLaw`), different signs a contradiction (`mixedSignLaw`: zero sums and
  canonicality); the four cases are joined by two case distinctions. The laws are proved at an
  arbitrary width `m ≥ B, B'` (`signedUniqueLawAt`, `repUniqueLawAt`) and specialized to
  `m = max B B'` at the end, so that all sizes are functions of one horizon.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

/-! ### The parts of an interface (proved: the model of "small valid law + substitution") -/

@[blueprint "lem:arith-add-partshigh-derivable"
  (statement := /-- For a $B$-interface $x$ of size $\le M$ and depth $\le e$: the sequents
    $x^+_i\Rightarrow$ and $x^-_i\Rightarrow$, $B\le i<n$, are derivable with depth $e+10$ and
    size $c\,((n+1)(M+1))^c$. -/)]
theorem partsHighLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (x : Interface V B)
    (n M e : ℕ), x.size ≤ M → x.depth ≤ e →
      (partsHighLaw x n).Derivable (e + 10) (c * ((n + 1) * (M + 1)) ^ c) := by
  /-- The abstract law over one atom $s$: $\vdash(\neg s\wedge\bot\Rightarrow),\
  (s\wedge\bot\Rightarrow)$; it is valid, hence derivable (small semantic consequences). -/
  obtain ⟨La, hLa⟩ : ∃ La : Law (Fin 1), La = ⟨[],
      [[Formula.and [neg (var 0), Formula.bot]] ⟹ [], [Formula.and [var 0, Formula.bot]] ⟹ []]⟩ :=
    ⟨_, rfl⟩
  have hvalid : La.Valid := by
    subst hLa
    intro σ _ S hS
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
    rcases hS with rfl | rfl <;> cases h0 : σ 0 <;> simp [Sequent.eval, h0]
  have hvars : Formula.varsList La.formulas ⊆ [0] := by
    intro v _
    fin_cases v
    simp
  have hdepth : La.depth = 2 := by subst hLa; rfl
  have hsize : La.size = 9 := by subst hLa; rfl
  have key := Law.derivable_of_valid La [0] hvars hvalid
  rw [hdepth, hsize] at key
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ [(0 : Fin 1)].length *
      (2866 * (9 + [(0 : Fin 1)].length + 1) ^ 6) := ⟨_, rfl⟩
  rw [← hK] at key
  have hK1 : K ≠ 0 := by rw [hK]; simp
  refine ⟨K, fun {V B} x n M e hM he => ?_⟩
  /-- The instance at $s\mapsto x^\pm$; above the width the magnitude bit is $\bot$. -/
  have hbits := size_bits_le x
  have hsd := (Interface.depth_le_iff x e).1 he
  have inst : (La.subst ![x.sign]).Derivable (2 + 2 + e) (K * (M + 1)) :=
    key.subst (M := M + 1) (e := e)
      (fun v => by fin_cases v; simpa using hbits.1.trans (hM.trans (Nat.le_succ M)))
      (Nat.succ_pos M) (fun v => by fin_cases v; simpa using hsd.1)
  have hsz : K * (M + 1) ≤ K * ((n + 1) * (M + 1)) ^ K :=
    Nat.mul_le_mul_left K ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
      (Nat.le_self_pow hK1 _))
  intro S hS
  have huse : S ∈ (La.subst ![x.sign]).concl →
      PTK.Derives {H | H ∈ (partsHighLaw x n).hyps} (e + 10)
        (K * ((n + 1) * (M + 1)) ^ K) S := fun hi =>
    (inst S hi).mono (by omega) hsz (by subst hLa; exact Set.Subset.rfl)
  rcases List.mem_append.1 hS with hS | hS
  · obtain ⟨i, hi, -, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
    exact huse (by subst hLa; simp [Law.subst, Sequent.subst, posPart, magSeq_of_le x hi])
  · obtain ⟨i, hi, -, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
    exact huse (by subst hLa; simp [Law.subst, Sequent.subst, negPart, magSeq_of_le x hi])

@[blueprint "lem:arith-add-partsnonneg-derivable"
  (statement := /-- For an interface $x$ of size $\le M$ and depth $\le e$: the law
    $(x^\pm\Rightarrow)\vdash x^+\equiv_n|x|,\ x^-\equiv_n\underline0$ is derivable with depth
    $e+10$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem partsNonnegLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (x : Interface V B)
    (n M e : ℕ), x.size ≤ M → x.depth ≤ e →
      (partsNonnegLaw x n).Derivable (e + 10) (c * ((n + 1) * (M + 1)) ^ c) := by
  /-- The abstract law over the two atoms $s$ (the sign bit) and $m$ (a magnitude bit):
  $(s\Rightarrow)\vdash(\neg s\wedge m)\Leftrightarrow m,\ (s\wedge m\Rightarrow)$; it is
  valid, hence derivable (small semantic consequences). -/
  obtain ⟨La, hLa⟩ : ∃ La : Law (Fin 2), La = ⟨[[var 0] ⟹ []],
      [[Formula.and [neg (var 0), var 1]] ⟹ [var 1],
        [var 1] ⟹ [Formula.and [neg (var 0), var 1]], [Formula.and [var 0, var 1]] ⟹ []]⟩ :=
    ⟨_, rfl⟩
  have hvalid : La.Valid := by
    subst hLa
    intro σ hH S hS
    have h0 : σ 0 = false := by
      have := hH ([var 0] ⟹ []) (by simp)
      simpa [Sequent.eval] using this
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
    rcases hS with rfl | rfl | rfl <;> cases h1 : σ 1 <;> simp [Sequent.eval, h0, h1]
  have hvars : Formula.varsList La.formulas ⊆ [0, 1] := by
    intro v _
    fin_cases v <;> simp
  have hdepth : La.depth = 2 := by subst hLa; rfl
  have hsize : La.size = 18 := by subst hLa; rfl
  have key := Law.derivable_of_valid La [0, 1] hvars hvalid
  rw [hdepth, hsize] at key
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ [(0 : Fin 2), 1].length *
      (2866 * (18 + [(0 : Fin 2), 1].length + 1) ^ 6) := ⟨_, rfl⟩
  rw [← hK] at key
  have hK1 : K ≠ 0 := by rw [hK]; simp
  refine ⟨K, fun {V B} x n M e hM he => ?_⟩
  /-- The instance at $s\mapsto x^\pm$, $m\mapsto x_i$, for each $i<n$: the size is multiplied
  by the size of the substituted formulas and the depth grows by their depth. -/
  have hbits := size_bits_le x
  have hsd := (Interface.depth_le_iff x e).1 he
  have inst : ∀ i : ℕ, (La.subst ![x.sign, magSeq x i]).Derivable (2 + 2 + (e + 1))
      (K * (M + 1)) := fun i =>
    key.subst (M := M + 1) (e := e + 1)
      (Fin.forall_fin_two.2 ⟨by simpa using hbits.1.trans (hM.trans (Nat.le_succ M)), by
        by_cases h : i < B
        · simpa [magSeq_of_lt x h] using (hbits.2 ⟨i, h⟩).trans (hM.trans (Nat.le_succ M))
        · simp [magSeq_of_le x (not_lt.1 h)]⟩)
      (Nat.succ_pos M)
      (Fin.forall_fin_two.2 ⟨by simpa using hsd.1.trans (Nat.le_succ e), by
        have := depth_magSeq_le he i
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        omega⟩)
  have hsz : K * (M + 1) ≤ K * ((n + 1) * (M + 1)) ^ K :=
    Nat.mul_le_mul_left K ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
      (Nat.le_self_pow hK1 _))
  intro S hS
  /-- Every conclusion of the law is a conclusion of an instance, and the hypothesis of the
  instance is the hypothesis $x^\pm\Rightarrow$ of the law. -/
  have huse : ∀ i : ℕ, S ∈ (La.subst ![x.sign, magSeq x i]).concl →
      PTK.Derives {H | H ∈ (partsNonnegLaw x n).hyps} (e + 10)
        (K * ((n + 1) * (M + 1)) ^ K) S := fun i hi =>
    ((inst i) S hi).mono (by omega) hsz (by subst hLa; exact Set.Subset.rfl)
  rcases List.mem_append.1 hS with hS | hS
  · obtain ⟨i, -, rfl | rfl⟩ := BitSeq.mem_eqSeqs.1 hS
    · exact huse i (by subst hLa; simp [Law.subst, Sequent.subst, posPart])
    · exact huse i (by subst hLa; simp [Law.subst, Sequent.subst, posPart])
  · obtain ⟨i, -, -, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
    exact huse i (by subst hLa; simp [Law.subst, Sequent.subst, negPart])

@[blueprint "lem:arith-add-partsneg-derivable"
  (statement := /-- For an interface $x$ of size $\le M$ and depth $\le e$: the law
    $(\Rightarrow x^\pm)\vdash x^-\equiv_n|x|,\ x^+\equiv_n\underline0$ is derivable with depth
    $e+10$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem partsNegLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (x : Interface V B)
    (n M e : ℕ), x.size ≤ M → x.depth ≤ e →
      (partsNegLaw x n).Derivable (e + 10) (c * ((n + 1) * (M + 1)) ^ c) := by
  /-- The abstract law over the two atoms $s,m$:
  $(\Rightarrow s)\vdash(s\wedge m)\Leftrightarrow m,\ (\neg s\wedge m\Rightarrow)$. -/
  obtain ⟨La, hLa⟩ : ∃ La : Law (Fin 2), La = ⟨[[] ⟹ [var 0]],
      [[Formula.and [var 0, var 1]] ⟹ [var 1],
        [var 1] ⟹ [Formula.and [var 0, var 1]], [Formula.and [neg (var 0), var 1]] ⟹ []]⟩ :=
    ⟨_, rfl⟩
  have hvalid : La.Valid := by
    subst hLa
    intro σ hH S hS
    have h0 : σ 0 = true := by
      have := hH ([] ⟹ [var 0]) (by simp)
      simpa [Sequent.eval] using this
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
    rcases hS with rfl | rfl | rfl <;> cases h1 : σ 1 <;> simp [Sequent.eval, h0, h1]
  have hvars : Formula.varsList La.formulas ⊆ [0, 1] := by
    intro v _
    fin_cases v <;> simp
  have hdepth : La.depth = 2 := by subst hLa; rfl
  have hsize : La.size = 17 := by subst hLa; rfl
  have key := Law.derivable_of_valid La [0, 1] hvars hvalid
  rw [hdepth, hsize] at key
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ [(0 : Fin 2), 1].length *
      (2866 * (17 + [(0 : Fin 2), 1].length + 1) ^ 6) := ⟨_, rfl⟩
  rw [← hK] at key
  have hK1 : K ≠ 0 := by rw [hK]; simp
  refine ⟨K, fun {V B} x n M e hM he => ?_⟩
  have hbits := size_bits_le x
  have hsd := (Interface.depth_le_iff x e).1 he
  have inst : ∀ i : ℕ, (La.subst ![x.sign, magSeq x i]).Derivable (2 + 2 + (e + 1))
      (K * (M + 1)) := fun i =>
    key.subst (M := M + 1) (e := e + 1)
      (Fin.forall_fin_two.2 ⟨by simpa using hbits.1.trans (hM.trans (Nat.le_succ M)), by
        by_cases h : i < B
        · simpa [magSeq_of_lt x h] using (hbits.2 ⟨i, h⟩).trans (hM.trans (Nat.le_succ M))
        · simp [magSeq_of_le x (not_lt.1 h)]⟩)
      (Nat.succ_pos M)
      (Fin.forall_fin_two.2 ⟨by simpa using hsd.1.trans (Nat.le_succ e), by
        have := depth_magSeq_le he i
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        omega⟩)
  have hsz : K * (M + 1) ≤ K * ((n + 1) * (M + 1)) ^ K :=
    Nat.mul_le_mul_left K ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
      (Nat.le_self_pow hK1 _))
  intro S hS
  have huse : ∀ i : ℕ, S ∈ (La.subst ![x.sign, magSeq x i]).concl →
      PTK.Derives {H | H ∈ (partsNegLaw x n).hyps} (e + 10)
        (K * ((n + 1) * (M + 1)) ^ K) S := fun i hi =>
    ((inst i) S hi).mono (by omega) hsz (by subst hLa; exact Set.Subset.rfl)
  rcases List.mem_append.1 hS with hS | hS
  · obtain ⟨i, -, rfl | rfl⟩ := BitSeq.mem_eqSeqs.1 hS
    · exact huse i (by subst hLa; simp [Law.subst, Sequent.subst, negPart])
    · exact huse i (by subst hLa; simp [Law.subst, Sequent.subst, negPart])
  · obtain ⟨i, -, -, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
    exact huse i (by subst hLa; simp [Law.subst, Sequent.subst, posPart])

open PTK

/-! ### Auxiliary lemmas of several sections -/

section PartsAux

variable {V : Type u} {B : ℕ}

@[blueprint "aux:arithimpl-slaw-size-depth-sign"
  (statement := /-- The sign bit of an interface of size $\le M$ and depth $\le e$ has size
    $\le M$ and depth $\le e$. -/)]
theorem size_depth_sign_le {x : Interface V B} {M e : ℕ} (hM : x.size ≤ M) (he : x.depth ≤ e) :
    x.sign.size ≤ M ∧ x.sign.depth ≤ e :=
  ⟨(size_bits_le x).1.trans hM, ((Interface.depth_le_iff x e).1 he).1⟩

end PartsAux

/-! #### The parts laws, as they are used -/

@[blueprint "aux:arithimpl-slaw-partsnonneg-each"
  (statement := /-- \emph{The parts of a nonnegative interface, as the law is used.} There is
    a constant $c$ such that for an interface $x$ of size $\le M$ and depth $\le e$ and every
    set $\mathcal H$ of hypotheses that contains $x^\pm\Rightarrow$: each sequent of
    $x^+\equiv_n|x|$ and of $x^-\equiv_n\underline0$ is derivable from $\mathcal H$ with depth
    $e+10$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem partsNonneg_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x : Interface V B) (n M e : ℕ), x.size ≤ M → x.depth ≤ e → ([x.sign] ⟹ []) ∈ hyps →
      DerivesEach hyps (e + 10) (c * ((n + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (posPart x) (magSeq x) n ++ BitSeq.zeroSeqs (negPart x) 0 n) := by
  obtain ⟨c₁, h₁⟩ := partsNonnegLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x n M e hM he hmem =>
    DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    have hs := size_depth_sign_le hM he
    exact (h₁ x n M e hM he).apply (r := 1) le_rfl (by simp [partsNonnegLaw])
      (DerivesEach.single (Derives.hyp_le (S := [x.sign] ⟹ []) (L := M + 1) hmem
        (by seq_arith) (by seq_arith)))
  case hf => poly_bdd

@[blueprint "aux:arithimpl-slaw-partsneg-each"
  (statement := /-- \emph{The parts of an interface with true sign bit, as the law is used.}
    There is a constant $c$ such that for an interface $x$ of size $\le M$ and depth $\le e$
    and every set $\mathcal H$ of hypotheses that contains $\Rightarrow x^\pm$: each sequent of
    $x^-\equiv_n|x|$ and of $x^+\equiv_n\underline0$ is derivable from $\mathcal H$ with depth
    $e+10$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem partsNeg_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x : Interface V B) (n M e : ℕ), x.size ≤ M → x.depth ≤ e → ([] ⟹ [x.sign]) ∈ hyps →
      DerivesEach hyps (e + 10) (c * ((n + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (negPart x) (magSeq x) n ++ BitSeq.zeroSeqs (posPart x) 0 n) := by
  obtain ⟨c₁, h₁⟩ := partsNegLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x n M e hM he hmem =>
    DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    have hs := size_depth_sign_le hM he
    exact (h₁ x n M e hM he).apply (r := 1) le_rfl (by simp [partsNegLaw])
      (DerivesEach.single (Derives.hyp_le (S := [] ⟹ [x.sign]) (L := M + 1) hmem
        (by seq_arith) (by seq_arith)))
  case hf => poly_bdd

/-! ### Normal forms -/

/-! #### The normal form is canonical -/

section NormCan

variable {V : Type u}

/-- The step of canonicality: if the comparison bit `l` and the bit `a` are true, so is the
magnitude bit `mux l a b` of the normal form. -/
@[blueprint "aux:arithimpl-slaw-muxsellaw"
  (statement := /-- The law $\vdash(a,\,l\Rightarrow\mathrm{mux}(l;a,b))$ over three formulas
    ($l$: the sign bit of a normal form; $a,b$: the bits of the two differences). -/)]
def muxSelLaw (l a b : Formula V) : Law V where
  hyps := []
  concl := [[a, l] ⟹ [mux l a b]]

@[blueprint "aux:arithimpl-slaw-muxsellaw-valid"
  (statement := /-- The step law of canonicality is valid over three atoms. -/)]
theorem muxSelLaw_valid : (muxSelLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-slaw-muxsellaw-subst"
  (statement := /-- The step law of canonicality at $l,a,b$ is the instance of the abstract
    law. -/)]
theorem muxSelLaw_subst (l a b : Formula V) :
    (muxSelLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![l, a, b] = muxSelLaw l a b := rfl

@[blueprint "aux:arithimpl-slaw-mux-mem-mags"
  (statement := /-- For $i<W$ the formula $\mathrm{mux}(L;(N-P)_i,(P-N)_i)$, $L=(P<_WN)$, is
    a magnitude bit of $\mathrm{norm}_W(P,N)$. -/)]
theorem mux_mem_mags_normI (P N : BitSeq V) {W i : ℕ} (hi : i < W) :
    mux (ult P N W) (usub N P i) (usub P N i) ∈ (normI P N W).mags :=
  List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩

@[blueprint "aux:arithimpl-slaw-normi-atoms"
  (statement := /-- For $(m,M,e)$-bounded $P,N$ and $i<W\le m$: the three formulas $P<_WN$,
    $(N-P)_i$, $(P-N)_i$ have size $\le\mathrm{carrySize}(m,M+1)+12(M+1)m^2$ and depth
    $\le e+8$. -/)]
theorem normI_atoms {P N : BitSeq V} {W m M e i : ℕ} (hW : W ≤ m)
    (hP : BitSeq.Bounded P m M e) (hN : BitSeq.Bounded N m M e) (hi : i < W) :
    ∀ v, (![ult P N W, usub N P i, usub P N i] v).size ≤
        carrySize m (M + 1) + 12 * (M + 1) * m ^ 2 ∧
      (![ult P N W, usub N P i, usub P N i] v).depth ≤ e + 8 := by
  have hb := size_depth_borrow_le hP hN hW
  have h₁ := bounded_usub hN hP i (lt_of_lt_of_le hi hW)
  have h₂ := bounded_usub hP hN i (lt_of_lt_of_le hi hW)
  exact bdd_vecCons (bdd_mono hb) <| bdd_vecCons (bdd_mono h₁) <|
    bdd_vecCons (bdd_mono h₂) bdd_vecEmpty

@[blueprint "aux:arithimpl-slaw-normcan-seq-bdd"
  (statement := /-- For $(W,M,e)$-bounded $P,N$, $L=(P<_WN)$ and $u=\mathrm{norm}_W(P,N)$:
    the sequent $L\Rightarrow(N-P)_0,\dots,(N-P)_{W-1},u_0,\dots,u_{W-1}$ has size at most
    $\mathrm{carrySize}(W,M+1)+W\cdot12(M+1)W^2+30(M+1)(W+1)^3+1$ and depth at most
    $e+10$. -/)]
theorem normCan_seq_bdd {P N : BitSeq V} {W M e : ℕ} (hP : BitSeq.Bounded P W M e)
    (hN : BitSeq.Bounded N W M e) :
    ([ult P N W] ⟹ (List.range W).map (usub N P) ++ (normI P N W).mags).size ≤
        carrySize W (M + 1) + W * (12 * (M + 1) * W ^ 2) + 30 * (M + 1) * (W + 1) ^ 3 + 1 ∧
      ([ult P N W] ⟹ (List.range W).map (usub N P) ++ (normI P N W).mags).depth ≤ e + 10 := by
  have hL : (ult P N W).size ≤ carrySize W (M + 1) ∧ (ult P N W).depth ≤ e + 4 :=
    size_depth_borrow_le hP hN (le_refl W)
  have hD := bounded_usub hN hP
  have h1 : sizeList ((List.range W).map (usub N P)) ≤ W * (12 * (M + 1) * W ^ 2) := by
    have := sizeList_map_le (List.range W) (usub N P) (M := 12 * (M + 1) * W ^ 2)
      fun i hi => (hD i (List.mem_range.1 hi)).1
    rwa [List.length_range] at this
  have h2 : depthList ((List.range W).map (usub N P)) ≤ e + 8 := by
    rw [depthList_le_iff]
    intro A hA
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hA
    exact (hD i (List.mem_range.1 hi)).2
  have h3 : sizeList (normI P N W).mags ≤ 30 * (M + 1) * (W + 1) ^ 3 := by
    have := size_normI_le (P := P) (N := N) (n := W) (M := M) (fun k hk => (hP k hk).1)
      (fun k hk => (hN k hk).1)
    rw [Cert.size_eq_sign_add_mags] at this
    omega
  have h4 : depthList (normI P N W).mags ≤ e + 10 := by
    have := depth_normI_le (P := P) (N := N) (n := W) (e := e) (fun k hk => (hP k hk).2)
      (fun k hk => (hN k hk).2)
    rw [Cert.depth_eq_max_sign_mags] at this
    omega
  constructor
  · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, sizeList_append]
    omega
  · simp only [Sequent.depth_mk, depthList_cons, depthList_nil, depthList_append]
    omega

@[blueprint "aux:arithimpl-slaw-normcan-cut-bdd"
  (statement := /-- For $(W,M,e)$-bounded $P,N$, $i<W$, $L=(P<_WN)$ and
    $u=\mathrm{norm}_W(P,N)$: the sequent $(N-P)_i,L\Rightarrow u_0,\dots,u_{W-1}$ has size at
    most $\mathrm{carrySize}(W,M+1)+W\cdot12(M+1)W^2+30(M+1)(W+1)^3+1$ and depth at most
    $e+10$. -/)]
theorem normCan_cut_bdd {P N : BitSeq V} {W M e i : ℕ} (hP : BitSeq.Bounded P W M e)
    (hN : BitSeq.Bounded N W M e) (hi : i < W) :
    (usub N P i :: [ult P N W] ⟹ (normI P N W).mags).size ≤
        carrySize W (M + 1) + W * (12 * (M + 1) * W ^ 2) + 30 * (M + 1) * (W + 1) ^ 3 + 1 ∧
      (usub N P i :: [ult P N W] ⟹ (normI P N W).mags).depth ≤ e + 10 := by
  have h := normCan_seq_bdd hP hN
  have hmem : usub N P i ∈ (List.range W).map (usub N P) :=
    List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  have h1 := size_le_sizeList hmem
  have h2 := depth_le_depthList hmem
  simp only [Sequent.size_mk, Sequent.depth_mk, sizeList_cons, sizeList_nil,
    sizeList_append, depthList_cons, depthList_nil, depthList_append] at h ⊢
  exact ⟨by omega, by omega⟩

end NormCan

@[blueprint "lem:arith-add-normcan-derivable"
  (statement := /-- \emph{The normal form is provably canonical:} for $(W,M,e)$-bounded bit
    sequences $P,N$, the sequent $\mathrm{Can}(\mathrm{norm}_W(P,N))$ is derivable with depth
    $e+18$ and size $c\,((W+1)(M+1))^c$. No hypothesis on $P,N$ is needed. -/)]
theorem normCanLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (P N : BitSeq V) (W M e : ℕ),
    BitSeq.Bounded P W M e → BitSeq.Bounded N W M e →
      (normCanLaw P N W).Derivable (e + 18) (c * ((W + 1) * (M + 1)) ^ c) := by
  obtain ⟨cZ, hZ⟩ := ultNonzeroLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} P N W M e hP hN =>
    Law.Derivable.of_le ?core le_rfl (hc W M)⟩
  case core =>
    /-- Notation: $L=(P<_WN)$ is the sign bit and $u_i=\mathrm{mux}(L;D_i,E_i)$,
    $D=N-P$, $E=P-N$, are the magnitude bits of $u=\mathrm{norm}_W(P,N)$; the sequent to
    derive is $L\Rightarrow u_0,\dots,u_{W-1}$. -/
    let H : Set (Sequent V) := {H | H ∈ (normCanLaw P N W).hyps}
    have hbd := normCan_seq_bdd hP hN
    /-- Step 1: $L\Rightarrow D_0,\dots,D_{W-1}$ (a strict inequality has a nonzero
    difference), weakened to $L\Rightarrow D_0,\dots,D_{W-1},u_0,\dots,u_{W-1}$. -/
    have h1 : Derives H (e + 18) _ ([ult P N W] ⟹ (List.range W).map (usub N P)) :=
      (((hZ P N W M e hP hN).apply_nil rfl).mono_depth).head
    have h2 : Derives H (e + 18) _
        ([ult P N W] ⟹ (List.range W).map (usub N P) ++ (normI P N W).mags) :=
      h1.weaken_le (List.Subset.refl _) (List.subset_append_left _ _)
        (hbd.2.trans (by omega)) hbd.1
    /-- Step 2: for $i<W$, $D_i,L\Rightarrow u_i$ (the step law), weakened to
    $D_i,L\Rightarrow u_0,\dots,u_{W-1}$. -/
    have h3 : ∀ A ∈ (List.range W).map (usub N P),
        Derives H (e + 18) _ (A :: [ult P N W] ⟹ (normI P N W).mags) := fun A hA => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hA
      have hi' := List.mem_range.1 hi
      have hb := normCan_cut_bdd hP hN hi'
      exact ((Law.step_of_abstract _ muxSelLaw_valid (k := 5) (by decide) _
        (muxSelLaw_subst (ult P N W) (usub N P i) (usub P N i))
        (normI_atoms le_rfl hP hN hi') (by omega) DerivesEach.nil).head).weaken_le
        (List.Subset.refl _)
        (List.cons_subset.2 ⟨mux_mem_mags_normI P N hi', List.nil_subset _⟩)
        (hb.2.trans (by omega)) hb.1
    /-- Step 3: the formulas $D_0,\dots,D_{W-1}$ are cut one by one. -/
    have final : DerivesEach H (e + 18) _ [[ult P N W] ⟹ (normI P N W).mags] :=
      DerivesEach.single (Derives.cut_succ_list_le _ h3 h2 (m := W) (by simp) hbd.1)
    exact final
  case hf => poly_bdd

/-! #### The normal form represents the difference -/

section NormRepAux

variable {V : Type u}

/-! #### The propositional steps -/

/-- If the comparison bit `l` is true, the bit `l ∧ mux l a b` of the negative part is `a`. -/
@[blueprint "aux:arithimpl-slaw-negmuxlaw"
  (statement := /-- The law $(\Rightarrow l)\vdash l\wedge\mathrm{mux}(l;a,b)\Leftrightarrow a$
    over three formulas ($l$: the sign bit of a normal form; $a,b$: the bits of the two
    differences). -/)]
def negMuxLaw (l a b : Formula V) : Law V where
  hyps := [[] ⟹ [l]]
  concl := Formula.iffSeqs (Formula.and [l, mux l a b]) a

/-- If the comparison bit `l` is false, the bit `¬l ∧ mux l a b` of the positive part is
`b`. -/
@[blueprint "aux:arithimpl-slaw-posmuxlaw"
  (statement := /-- The law $(l\Rightarrow)\vdash\neg l\wedge\mathrm{mux}(l;a,b)
    \Leftrightarrow b$ over three formulas. -/)]
def posMuxLaw (l a b : Formula V) : Law V where
  hyps := [[l] ⟹ []]
  concl := Formula.iffSeqs (Formula.and [neg l, mux l a b]) b

/-- The parity of three false formulas is false. -/
@[blueprint "aux:arithimpl-slaw-xorfalselaw"
  (statement := /-- The law $(a\Rightarrow),\ (b\Rightarrow),\ (c\Rightarrow)\vdash
    (a\oplus b\oplus c\Rightarrow)$ over three formulas. -/)]
def xorFalseLaw (a b c : Formula V) : Law V where
  hyps := [[a] ⟹ [], [b] ⟹ [], [c] ⟹ []]
  concl := [[xor3 a b c] ⟹ []]

/-! #### (i) Validity of the abstract laws -/

@[blueprint "aux:arithimpl-slaw-negmuxlaw-valid"
  (statement := /-- The law of the negative part of a normal form is valid over three
    atoms. -/)]
theorem negMuxLaw_valid : (negMuxLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-slaw-posmuxlaw-valid"
  (statement := /-- The law of the positive part of a normal form is valid over three
    atoms. -/)]
theorem posMuxLaw_valid : (posMuxLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-slaw-xorfalselaw-valid"
  (statement := /-- The law of the parity of three false formulas is valid over three
    atoms. -/)]
theorem xorFalseLaw_valid : (xorFalseLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) The instances are substitution instances -/

@[blueprint "aux:arithimpl-slaw-negmuxlaw-subst"
  (statement := /-- The law of the negative part at $l,a,b$ is the instance of the abstract
    law. -/)]
theorem negMuxLaw_subst (l a b : Formula V) :
    (negMuxLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![l, a, b] = negMuxLaw l a b := rfl

@[blueprint "aux:arithimpl-slaw-posmuxlaw-subst"
  (statement := /-- The law of the positive part at $l,a,b$ is the instance of the abstract
    law. -/)]
theorem posMuxLaw_subst (l a b : Formula V) :
    (posMuxLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![l, a, b] = posMuxLaw l a b := rfl

@[blueprint "aux:arithimpl-slaw-xorfalselaw-subst"
  (statement := /-- The law of the parity of three false formulas at $a,b,c$ is the instance
    of the abstract law. -/)]
theorem xorFalseLaw_subst (a b c : Formula V) :
    (xorFalseLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![a, b, c] =
      xorFalseLaw a b c := rfl

@[blueprint "aux:arithimpl-slaw-negpart-normi"
  (statement := /-- For $i<W$ the bit $i$ of the negative part of
    $u=\mathrm{norm}_W(P,N)$ is the formula $L\wedge\mathrm{mux}(L;(N-P)_i,(P-N)_i)$ with
    $L=(P<_WN)$. -/)]
theorem negPart_normI_of_lt (P N : BitSeq V) {W i : ℕ} (hi : i < W) :
    negPart (normI P N W) i =
      Formula.and [ult P N W, mux (ult P N W) (usub N P i) (usub P N i)] := by
  change Formula.and [(normI P N W).sign, magSeq (normI P N W) i] = _
  rw [magSeq_of_lt _ hi]
  rfl

@[blueprint "aux:arithimpl-slaw-pospart-normi"
  (statement := /-- For $i<W$ the bit $i$ of the positive part of
    $u=\mathrm{norm}_W(P,N)$ is the formula $\neg L\wedge\mathrm{mux}(L;(N-P)_i,(P-N)_i)$
    with $L=(P<_WN)$. -/)]
theorem posPart_normI_of_lt (P N : BitSeq V) {W i : ℕ} (hi : i < W) :
    posPart (normI P N W) i =
      Formula.and [neg (ult P N W), mux (ult P N W) (usub N P i) (usub P N i)] := by
  change Formula.and [neg (normI P N W).sign, magSeq (normI P N W) i] = _
  rw [magSeq_of_lt _ hi]
  rfl

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-slaw-bounded-usub-of-le"
  (statement := /-- For $(m,M,e)$-bounded $X,Y$ and $W\le m$: the difference $X-Y$ is
    $(W,\ M+12(M+1)m^2,\ e+12)$-bounded (a common bound for $X-Y$ and for operands of size
    $\le M$ and depth $\le e+12$). -/)]
theorem bounded_usub_of_le {X Y : BitSeq V} {W m M e : ℕ} (hW : W ≤ m)
    (hX : BitSeq.Bounded X m M e) (hY : BitSeq.Bounded Y m M e) :
    BitSeq.Bounded (usub X Y) W (M + 12 * (M + 1) * m ^ 2) (e + 12) :=
  ((bounded_usub hX hY).mono hW le_rfl le_rfl).mono_bdd

@[blueprint "aux:arithimpl-slaw-size-depth-normi"
  (statement := /-- For $(m,M,e)$-bounded $P,N$ and $W\le m$: the interface
    $\mathrm{norm}_W(P,N)$ has size $\le30(M+1)(m+1)^3$ and depth $\le e+10$. -/)]
theorem size_depth_normI_of_le {P N : BitSeq V} {W m M e : ℕ} (hW : W ≤ m)
    (hP : BitSeq.Bounded P m M e) (hN : BitSeq.Bounded N m M e) :
    (normI P N W).size ≤ 30 * (M + 1) * (m + 1) ^ 3 ∧ (normI P N W).depth ≤ e + 10 := by
  refine ⟨?_, ?_⟩
  · have h1 := size_normI_le (P := P) (N := N) (n := W) (M := M)
      (fun k hk => (hP k (lt_of_lt_of_le hk hW)).1)
      (fun k hk => (hN k (lt_of_lt_of_le hk hW)).1)
    have h2 : (W + 1) ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.succ_le_succ hW) 3
    have h3 : 30 * (M + 1) * (W + 1) ^ 3 ≤ 30 * (M + 1) * (m + 1) ^ 3 :=
      Nat.mul_le_mul_left _ h2
    exact h1.trans h3
  · exact depth_normI_le (P := P) (N := N) (n := W) (e := e)
      (fun k hk => (hP k (lt_of_lt_of_le hk hW)).2)
      (fun k hk => (hN k (lt_of_lt_of_le hk hW)).2)

@[blueprint "aux:arithimpl-slaw-xorfalse-atoms"
  (statement := /-- For $(m,M,e)$-bounded $Q,Y$ and $i<m$: the three formulas $Q_i$, $Y_i$,
    $C_i(Q,Y)$ have size $\le M+\mathrm{carrySize}(m,M)$ and depth $\le e+3$. -/)]
theorem xorFalse_atoms {Q Y : BitSeq V} {m M e i : ℕ} (hQ : BitSeq.Bounded Q m M e)
    (hY : BitSeq.Bounded Y m M e) (hi : i < m) :
    ∀ v, (![Q i, Y i, carry Q Y i] v).size ≤ M + carrySize m M ∧
      (![Q i, Y i, carry Q Y i] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hQ i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hQ hY hi.le)) bdd_vecEmpty

/-! #### One case of the normal form: an identity of unsigned arithmetic -/

/-- The unsigned core of both cases of `normRepLaw`: `Q` is the part of the normal form that
carries the magnitude, `Z` the part that vanishes, `X` the larger and `Y` the smaller of the
two numbers. -/
@[blueprint "aux:arithimpl-slaw-repcaselaw"
  (statement := /-- The law
    \[ Z\equiv_n\underline0,\ Q\equiv_WX-Y,\ (Q_i\Rightarrow)_{W\le i<n},\
       (B_W(X,Y)\Rightarrow),\ (X_i\Rightarrow)_{W\le i<n},\ (Y_i\Rightarrow)_{W\le i<n}
       \ \vdash\ Z+X\equiv_nQ+Y \]
    over four bit sequences. If the sign bit of $u=\mathrm{norm}_W(P,N)$ is true it is used
    with $Q=u^-$, $Z=u^+$, $X=N$, $Y=P$; if it is false with $Q=u^+$, $Z=u^-$, $X=P$,
    $Y=N$. -/)]
def repCaseLaw (Q Z X Y : BitSeq V) (W n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs Z 0 n ++ BitSeq.eqSeqs Q (usub X Y) W ++ BitSeq.zeroSeqs Q W n ++
    [[borrow X Y W] ⟹ []] ++ BitSeq.zeroSeqs X W n ++ BitSeq.zeroSeqs Y W n
  concl := BitSeq.eqSeqs (uadd Z X) (uadd Q Y) n

@[blueprint "aux:arithimpl-slaw-length-repcase-hyps"
  (statement := /-- The law of one case of the normal form at a width $W\le m$ and a horizon
    $n\le m$ has at most $4m+1$ hypothesis sequents. -/)]
theorem length_repCaseLaw_hyps (Q Z X Y : BitSeq V) {W n m : ℕ} (hW : W ≤ m) (hn : n ≤ m) :
    (repCaseLaw Q Z X Y W n).hyps.length ≤ 4 * m + 1 := by
  simp only [repCaseLaw, List.length_append, BitSeq.length_zeroSeqs, BitSeq.length_eqSeqs,
    List.length_cons, List.length_nil]
  omega

end NormRepAux

@[blueprint "aux:arithimpl-slaw-repcase-derivable"
  (statement := /-- For $W,n\le m$, bit sequences $Q,Z$ that are $(m,M,e+12)$-bounded and
    $X,Y$ that are $(m,M,e)$-bounded: the law of one case of the normal form
    \[ Z\equiv_n\underline0,\ Q\equiv_WX-Y,\ (Q_i\Rightarrow)_{W\le i<n},\
       (B_W(X,Y)\Rightarrow),\ (X_i\Rightarrow)_{W\le i<n},\ (Y_i\Rightarrow)_{W\le i<n}
       \ \vdash\ Z+X\equiv_nQ+Y \]
    is derivable with depth $e+28$ and size $c\,((m+1)(M+1))^c$. -/)]
theorem repCaseLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (Q Z X Y : BitSeq V)
    (W n m M e : ℕ), W ≤ m → n ≤ m → BitSeq.Bounded Q m M (e + 12) →
      BitSeq.Bounded Z m M (e + 12) → BitSeq.Bounded X m M e → BitSeq.Bounded Y m M e →
      (repCaseLaw Q Z X Y W n).Derivable (e + 28) (c * ((m + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hComm⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₂, hZero⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₃, hCongr⟩ := uaddCongrLaw_derivable.{u}
  obtain ⟨c₄, hSubAdd⟩ := usubAddLaw_derivable.{u}
  obtain ⟨c₅, hHigh⟩ := uaddHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} Q Z X Y W n m M e hW hn hQ hZ hX hY =>
      Law.Derivable.of_le ?core le_rfl (hc m M)⟩
  case core =>
    /-- Notation: $\mathcal H$ is the set of the hypotheses of the law. The unsigned laws are
    used at operands of depth $\le e+12$ (commutativity, zero, congruence, high bits: depth
    $e+27$) and at $X,Y$ (subtraction and addition: depth $e+23$). -/
    let H : Set (Sequent V) := {H | H ∈ (repCaseLaw Q Z X Y W n).hyps}
    have hX' : BitSeq.Bounded X m M (e + 12) := hX.mono_bdd
    have hY' : BitSeq.Bounded Y m M (e + 12) := hY.mono_bdd
    have hQn := hQ.mono hn le_rfl le_rfl
    have hZn := hZ.mono hn le_rfl le_rfl
    have hXn := hX.mono hn le_rfl le_rfl
    have hYn := hY.mono hn le_rfl le_rfl
    have hXn' := hX'.mono hn le_rfl le_rfl
    have hYn' := hY'.mono hn le_rfl le_rfl
    have hU := bounded_usub_of_le hW hX hY
    have hQW : BitSeq.Bounded Q W (M + 12 * (M + 1) * m ^ 2) (e + 12) :=
      (hQ.mono hW le_rfl le_rfl).mono_bdd
    have hYW : BitSeq.Bounded Y W (M + 12 * (M + 1) * m ^ 2) (e + 12) :=
      (hY.mono hW le_rfl le_rfl).mono_bdd
    have hXW₀ := hX.mono hW le_rfl le_rfl
    have hYW₀ := hY.mono hW le_rfl le_rfl
    have hB := size_depth_borrow_le hX hY hW
    /-- The hypotheses of the law. -/
    have hzZ : DerivesEach H (e + 28) _ (BitSeq.zeroSeqs Z 0 n) :=
      (DerivesEach.zeroSeqs_of_hyps
        (fun _ hP => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hP)))))
        (fun i _ hb => hZn i hb)).mono_depth
    have heQ : DerivesEach H (e + 28) _ (BitSeq.eqSeqs Q (usub X Y) W) :=
      (DerivesEach.eqSeqs_of_hyps
        (fun _ hP => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hP))))) hQW hU).mono_depth
    have hzQ : DerivesEach H (e + 28) _ (BitSeq.zeroSeqs Q W n) :=
      (DerivesEach.zeroSeqs_of_hyps
        (fun _ hP => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ hP))))
        (fun i _ hb => hQn i hb)).mono_depth
    have hb : Derives H (e + 28) (carrySize m (M + 1) + 1) ([borrow X Y W] ⟹ []) :=
      Derives.hyp_le (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self))) (by seq_arith) (by seq_arith)
    have hzX : DerivesEach H (e + 28) _ (BitSeq.zeroSeqs X W n) :=
      (DerivesEach.zeroSeqs_of_hyps
        (fun _ hP => List.mem_append_left _ (List.mem_append_right _ hP))
        (fun i _ hb => hXn i hb)).mono_depth
    have hzY : DerivesEach H (e + 28) _ (BitSeq.zeroSeqs Y W n) :=
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => List.mem_append_right _ hP)
        (fun i _ hb => hYn i hb)).mono_depth
    /-- Left side: $Z+X\equiv_nX+Z\equiv_nX$ (commutativity, zero law). -/
    have l1 : DerivesEach H (e + 28) _ (BitSeq.eqSeqs (uadd Z X) (uadd X Z) n) :=
      (((hComm Z X m M (e + 12) hZ hX').apply_nil rfl).mono_depth).eqSeqs_mono hn
    have l2 : DerivesEach H (e + 28) _ (BitSeq.eqSeqs (uadd X Z) X n) :=
      (((hZero X Z n M (e + 12) hXn' hZn).of_le le_rfl (polyBound_mono hn le_rfl)).apply
        (r := m) (by omega) (length_uaddZeroLaw_hyps _ _ hn) hzZ).left
    have l12 := l1.eqSeqs_trans l2
    /-- Right side below the width: $Q+Y\equiv_W(X-Y)+Y\equiv_WX$ (congruence, subtraction and
    addition), and $C_W(Q,Y)\Leftrightarrow C_W(X-Y,Y)\Leftrightarrow B_W(X,Y)$, which is
    false by hypothesis. -/
    have cg : DerivesEach H (e + 28) _ (BitSeq.eqSeqs (uadd Q Y) (uadd (usub X Y) Y) W ++
        Formula.iffSeqs (carry Q Y W) (carry (usub X Y) Y W)) :=
      ((hCongr Q (usub X Y) Y Y W _ _ hQW hU hYW hYW).of_le le_rfl
        (polyBound_mono hW le_rfl)).apply (r := 4 * m) (by omega)
        (length_uaddCongrLaw_hyps _ _ _ _ hW)
        (heQ.append (DerivesEach.eqSeqs_refl hYW).mono_depth)
    have sa : DerivesEach H (e + 28) _ (BitSeq.eqSeqs (uadd (usub X Y) Y) X W ++
        Formula.iffSeqs (carry (usub X Y) Y W) (borrow X Y W)) :=
      ((hSubAdd X Y W M e hXW₀ hYW₀).apply_nil rfl).mono_bounds (by omega)
        (polyBound_mono hW le_rfl)
    have r1 : DerivesEach H (e + 28) _ (BitSeq.eqSeqs (uadd Q Y) X W) :=
      cg.left.eqSeqs_trans sa.left
    have hcW : Derives H (e + 28) _ ([carry Q Y W] ⟹ []) :=
      ((cg.right.iffSeqs_trans sa.right).iff_mp).cut_append_le (Γ₁ := [carry Q Y W])
        (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) hb
    /-- Right side from the width on: the bits of $Q+Y$ at the positions $W<i<n$ are false
    (high bits of a sum); the bit at $W$ is the parity of three false formulas. -/
    have hi : DerivesEach H (e + 28) _ (BitSeq.zeroSeqs (uadd Q Y) (W + 1) n ++
        BitSeq.zeroSeqs (carry Q Y) (W + 1) (n + 1)) :=
      ((hHigh Q Y W n M (e + 12) hQn hYn').of_le le_rfl (polyBound_mono hn le_rfl)).apply
        (r := 2 * m) (by omega) (length_uaddHighLaw_hyps _ _ _ hn) (hzQ.append hzY)
    have hbW : W < n → Derives H (e + 28) _ ([uadd Q Y W] ⟹ []) := fun hWn =>
      (Law.step_of_abstract _ xorFalseLaw_valid (k := 6) (by decide) _
        (xorFalseLaw_subst (Q W) (Y W) (carry Q Y W))
        (xorFalse_atoms hQ hY' (lt_of_lt_of_le hWn hn)) (by omega)
        (DerivesEach.cons (hzQ.zeroSeqs_bit le_rfl hWn)
          (DerivesEach.cons (hzY.zeroSeqs_bit le_rfl hWn) (DerivesEach.single hcW)))).head
    have hQhigh : DerivesEach H (e + 28) _ (BitSeq.zeroSeqs (uadd Q Y) W n) :=
      DerivesEach.zeroSeqs_cons_bit hbW hi.left
    /-- Assembly bit by bit: below the width both sides are equivalent to $X_i$; from the
    width on both sides are false. -/
    have final : DerivesEach H (e + 28) _ (BitSeq.eqSeqs (uadd Z X) (uadd Q Y) n) :=
      DerivesEach.eqSeqs_split
        (fun i hi' hiW => (l12.eqSeqs_bit hi').iffSeqs_trans (r1.eqSeqs_bit hiW).iffSeqs_symm)
        (fun i hi' hWi => DerivesEach.iffSeqs_of_false (M := 12 * (M + 1) * m ^ 2)
          (((l12.eqSeqs_bit hi').iff_mp).cut_append_le (Γ₁ := [uadd Z X i]) (Δ₁ := [])
            (Γ₂ := []) (Δ₂ := []) (hzX.zeroSeqs_bit hWi hi'))
          (hQhigh.zeroSeqs_bit hWi hi')
          (bdd_mono (bounded_uadd hZ hX' i (lt_of_lt_of_le hi' hn)))
          (bdd_mono (bounded_uadd hQ hY' i (lt_of_lt_of_le hi' hn))))
    exact final
  case hf => poly_bdd

@[blueprint "aux:arithimpl-slaw-normrep-neg"
  (statement := /-- \emph{The normal form represents the difference, sign bit true.} Let
    $P,N$ be $(m,M,e)$-bounded, $W,n\le m$, $u=\mathrm{norm}_W(P,N)$, and $\mathcal K$ a set of
    hypotheses that contains $\Rightarrow(P<_WN)$ and the sequents $P_i\Rightarrow$,
    $N_i\Rightarrow$ ($W\le i<n$). Then $u^++N\equiv_nu^-+P$ is derivable from $\mathcal K$
    with depth $e+28$ and size $c\,((m+1)(M+1))^c$. -/)]
theorem normRep_neg : ∃ c : ℕ, ∀ {V : Type u} (K : Set (Sequent V)) (P N : BitSeq V)
    (W n m M e : ℕ), W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e →
      ([] ⟹ [ult P N W]) ∈ K → (∀ S ∈ BitSeq.zeroSeqs P W n, S ∈ K) →
      (∀ S ∈ BitSeq.zeroSeqs N W n, S ∈ K) →
      DerivesEach K (e + 28) (c * ((m + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P) n) := by
  obtain ⟨c₁, hNeg⟩ := partsNeg_derivesEach.{u}
  obtain ⟨c₂, hHigh⟩ := partsHighLaw_derivable.{u}
  obtain ⟨c₃, hAsymm⟩ := ultAsymmLaw_derivable.{u}
  obtain ⟨c₄, hCase⟩ := repCaseLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} K P N W n m M e hW hn hP hN hL hzP hzN =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    /-- Notation: $u=\mathrm{norm}_W(P,N)$, $L=(P<_WN)$ its sign bit. The interface $u$ has
    size $\le30(M+1)(m+1)^3$ and depth $\le e+10$; its parts are bounded with depth
    $e+12$. -/
    have hu := size_depth_normI_of_le hW hP hN
    have hpu := bounded_parts hu.1 hu.2 m
    have hLb : (ult P N W).size ≤ carrySize m (M + 1) ∧ (ult P N W).depth ≤ e + 4 :=
      size_depth_borrow_le hP hN hW
    have hL' : Derives K (e + 28) (carrySize m (M + 1) + 1) ([] ⟹ [ult P N W]) :=
      Derives.hyp_le hL (by seq_arith) (by seq_arith)
    /-- $u^+\equiv_n\underline0$ (the sign bit is true). -/
    have hz0 : DerivesEach K (e + 28) _ (BitSeq.zeroSeqs (posPart (normI P N W)) 0 n) :=
      ((hNeg K (normI P N W) m _ _ hu.1 hu.2 hL).mono_depth.right).zeroSeqs_mono le_rfl hn
    /-- $u^-\equiv_WN-P$: bit by bit, the law of the negative part. -/
    have heQ : DerivesEach K (e + 28) _
        (BitSeq.eqSeqs (negPart (normI P N W)) (usub N P) W) :=
      DerivesEach.eqSeqs fun i hi => by
        rw [negPart_normI_of_lt P N hi]
        exact Law.step_of_abstract _ negMuxLaw_valid (k := 6) (by decide) _
          (negMuxLaw_subst (ult P N W) (usub N P i) (usub P N i)) (normI_atoms hW hP hN hi)
          (by omega) (DerivesEach.single hL')
    /-- $u^-_i\Rightarrow$ above the width. -/
    have hzQ : DerivesEach K (e + 28) _ (BitSeq.zeroSeqs (negPart (normI P N W)) W n) :=
      ((((hHigh (normI P N W) m _ _ hu.1 hu.2).apply_nil rfl).mono_depth).right).zeroSeqs_mono
        le_rfl hn
    /-- $(N<_WP)\Rightarrow$: asymmetry of the order and $\Rightarrow L$. -/
    have hasym : Derives K (e + 28) _ ([ult P N W, ult N P W] ⟹ []) :=
      (((hAsymm P N W M e (hP.mono hW le_rfl le_rfl) (hN.mono hW le_rfl le_rfl)).apply_nil
        rfl).mono_bounds (by omega) (polyBound_mono hW le_rfl)).head
    have hb : Derives K (e + 28) _ ([ult N P W] ⟹ []) :=
      hL'.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [ult N P W]) (Δ₂ := []) hasym
    have hzN' : DerivesEach K (e + 28) _ (BitSeq.zeroSeqs N W n) :=
      (DerivesEach.zeroSeqs_of_hyps hzN
        (fun i _ hb => hN i (lt_of_lt_of_le hb hn))).mono_depth
    have hzP' : DerivesEach K (e + 28) _ (BitSeq.zeroSeqs P W n) :=
      (DerivesEach.zeroSeqs_of_hyps hzP
        (fun i _ hb => hP i (lt_of_lt_of_le hb hn))).mono_depth
    /-- The law of one case with $Q=u^-$, $Z=u^+$, $X=N$, $Y=P$. -/
    exact (hCase (negPart (normI P N W)) (posPart (normI P N W)) N P W n m
      (M + (2 * (30 * (M + 1) * (m + 1) ^ 3) + 2)) e hW hn hpu.2.mono_bdd hpu.1.mono_bdd
      hN.mono_bdd hP.mono_bdd).apply (r := 4 * m + 1) le_rfl
      (length_repCaseLaw_hyps _ _ _ _ hW hn)
      (((((hz0.append heQ).append hzQ).append (DerivesEach.single hb)).append hzN').append hzP')
  case hf => poly_bdd

@[blueprint "aux:arithimpl-slaw-normrep-nonneg"
  (statement := /-- \emph{The normal form represents the difference, sign bit false.} Let
    $P,N$ be $(m,M,e)$-bounded, $W,n\le m$, $u=\mathrm{norm}_W(P,N)$, and $\mathcal K$ a set of
    hypotheses that contains $(P<_WN)\Rightarrow$ and the sequents $P_i\Rightarrow$,
    $N_i\Rightarrow$ ($W\le i<n$). Then $u^++N\equiv_nu^-+P$ is derivable from $\mathcal K$
    with depth $e+28$ and size $c\,((m+1)(M+1))^c$. -/)]
theorem normRep_nonneg : ∃ c : ℕ, ∀ {V : Type u} (K : Set (Sequent V)) (P N : BitSeq V)
    (W n m M e : ℕ), W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e →
      ([ult P N W] ⟹ []) ∈ K → (∀ S ∈ BitSeq.zeroSeqs P W n, S ∈ K) →
      (∀ S ∈ BitSeq.zeroSeqs N W n, S ∈ K) →
      DerivesEach K (e + 28) (c * ((m + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P) n) := by
  obtain ⟨c₁, hNN⟩ := partsNonneg_derivesEach.{u}
  obtain ⟨c₂, hHigh⟩ := partsHighLaw_derivable.{u}
  obtain ⟨c₄, hCase⟩ := repCaseLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} K P N W n m M e hW hn hP hN hL hzP hzN =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    have hu := size_depth_normI_of_le hW hP hN
    have hpu := bounded_parts hu.1 hu.2 m
    have hLb : (ult P N W).size ≤ carrySize m (M + 1) ∧ (ult P N W).depth ≤ e + 4 :=
      size_depth_borrow_le hP hN hW
    have hL' : Derives K (e + 28) (carrySize m (M + 1) + 1) ([ult P N W] ⟹ []) :=
      Derives.hyp_le hL (by seq_arith) (by seq_arith)
    /-- $u^-\equiv_n\underline0$ (the sign bit is false). -/
    have hz0 : DerivesEach K (e + 28) _ (BitSeq.zeroSeqs (negPart (normI P N W)) 0 n) :=
      ((hNN K (normI P N W) m _ _ hu.1 hu.2 hL).mono_depth.right).zeroSeqs_mono le_rfl hn
    /-- $u^+\equiv_WP-N$: bit by bit, the law of the positive part. -/
    have heQ : DerivesEach K (e + 28) _
        (BitSeq.eqSeqs (posPart (normI P N W)) (usub P N) W) :=
      DerivesEach.eqSeqs fun i hi => by
        rw [posPart_normI_of_lt P N hi]
        exact Law.step_of_abstract _ posMuxLaw_valid (k := 6) (by decide) _
          (posMuxLaw_subst (ult P N W) (usub N P i) (usub P N i)) (normI_atoms hW hP hN hi)
          (by omega) (DerivesEach.single hL')
    /-- $u^+_i\Rightarrow$ above the width. -/
    have hzQ : DerivesEach K (e + 28) _ (BitSeq.zeroSeqs (posPart (normI P N W)) W n) :=
      ((((hHigh (normI P N W) m _ _ hu.1 hu.2).apply_nil rfl).mono_depth).left).zeroSeqs_mono
        le_rfl hn
    have hzN' : DerivesEach K (e + 28) _ (BitSeq.zeroSeqs N W n) :=
      (DerivesEach.zeroSeqs_of_hyps hzN
        (fun i _ hb => hN i (lt_of_lt_of_le hb hn))).mono_depth
    have hzP' : DerivesEach K (e + 28) _ (BitSeq.zeroSeqs P W n) :=
      (DerivesEach.zeroSeqs_of_hyps hzP
        (fun i _ hb => hP i (lt_of_lt_of_le hb hn))).mono_depth
    /-- The law of one case with $Q=u^+$, $Z=u^-$, $X=P$, $Y=N$ (the hypothesis
    $B_W(P,N)\Rightarrow$ is the hypothesis on the sign bit), and symmetry. -/
    exact ((hCase (posPart (normI P N W)) (negPart (normI P N W)) P N W n m
      (M + (2 * (30 * (M + 1) * (m + 1) ^ 3) + 2)) e hW hn hpu.1.mono_bdd hpu.2.mono_bdd
      hP.mono_bdd hN.mono_bdd).apply (r := 4 * m + 1) le_rfl
      (length_repCaseLaw_hyps _ _ _ _ hW hn)
      (((((hz0.append heQ).append hzQ).append (DerivesEach.single hL')).append hzP').append
        hzN')).eqSeqs_symm
  case hf => poly_bdd

@[blueprint "aux:arithimpl-slaw-normrep-of-le"
  (statement := /-- \emph{The normal form represents the difference, with a common horizon.}
    For $W,n\le m$ and $(m,M,e)$-bounded $P,N$: the law
    $(P_i\Rightarrow),(N_i\Rightarrow)\ (W\le i<n)\vdash u^++N\equiv_nu^-+P$,
    $u=\mathrm{norm}_W(P,N)$, is derivable with depth $e+28$ and size
    $c\,((m+1)(M+1))^c$. -/)]
theorem normRepLaw_derivable_of_le : ∃ c : ℕ, ∀ {V : Type u} (P N : BitSeq V)
    (W n m M e : ℕ), W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e →
      (normRepLaw P N W n).Derivable (e + 28) (c * ((m + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hA⟩ := normRep_neg.{u}
  obtain ⟨c₂, hB⟩ := normRep_nonneg.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} P N W n m M e hW hn hP hN =>
    Law.Derivable.of_le ?core le_rfl (hc m M)⟩
  case core =>
    /-- The two cases on the sign bit $L=(P<_WN)$ of the normal form are derived from the
    hypotheses of the law and one additional hypothesis sequent each, and joined by a case
    distinction on $L$. -/
    let K₀ : Set (Sequent V) := {H | H ∈ (normRepLaw P N W n).hyps}
    have hzP : ∀ S ∈ BitSeq.zeroSeqs P W n, S ∈ K₀ := fun _ hS => List.mem_append_left _ hS
    have hzN : ∀ S ∈ BitSeq.zeroSeqs N W n, S ∈ K₀ := fun _ hS => List.mem_append_right _ hS
    have hLb : (ult P N W).size ≤ carrySize m (M + 1) ∧ (ult P N W).depth ≤ e + 4 :=
      size_depth_borrow_le hP hN hW
    have final : DerivesEach K₀ (e + 28) _ (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N)
        (uadd (negPart (normI P N W)) P) n) :=
      DerivesEach.by_cases_hyp_le (M := carrySize m (M + 1)) (ult P N W)
        (hA _ P N W n m M e hW hn hP hN (Set.mem_insert _ _)
          (fun S hS => Set.mem_insert_of_mem _ (hzP S hS))
          (fun S hS => Set.mem_insert_of_mem _ (hzN S hS)))
        (hB _ P N W n m M e hW hn hP hN (Set.mem_insert _ _)
          (fun S hS => Set.mem_insert_of_mem _ (hzP S hS))
          (fun S hS => Set.mem_insert_of_mem _ (hzN S hS)))
        (bdd_mono hLb)
    exact final
  case hf => poly_bdd

@[blueprint "lem:arith-add-normrep-derivable"
  (statement := /-- \emph{The normal form provably represents the difference.} For bit
    sequences $P,N$ that are $(\max(W,n),M,e)$-bounded and $u=\mathrm{norm}_W(P,N)$: the law
    $(P_i\Rightarrow),(N_i\Rightarrow)\ (W\le i<n)\vdash u^++N\equiv_nu^-+P$ is derivable with
    depth $e+28$ and size $c\,((\max(W,n)+1)(M+1))^c$. -/)]
theorem normRepLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (P N : BitSeq V) (W n M e : ℕ),
    BitSeq.Bounded P (max W n) M e → BitSeq.Bounded N (max W n) M e →
      (normRepLaw P N W n).Derivable (e + 28) (c * ((max W n + 1) * (M + 1)) ^ c) := by
  obtain ⟨c, hc⟩ := normRepLaw_derivable_of_le.{u}
  exact ⟨c, fun {V} P N W n M e hP hN =>
    hc P N W n (max W n) M e (le_max_left _ _) (le_max_right _ _) hP hN⟩

/-! ### Difference pairs -/

@[blueprint "aux:arithimpl-slaw-uadd-swap"
  (statement := /-- \emph{Exchange of the second summands.} There is a constant $c$ such that
    for $(n,M,e)$-bounded $A,B,C,D$ and every set $\mathcal H$ of hypotheses,
    $(A+B)+(C+D)\equiv_n(A+D)+(C+B)$ is derivable from $\mathcal H$ with depth $e+32$ and size
    $c\,((n+1)(M+1))^c$. -/)]
theorem uaddSwap_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (A B C D : BitSeq V) (n M e : ℕ), BitSeq.Bounded A n M e → BitSeq.Bounded B n M e →
      BitSeq.Bounded C n M e → BitSeq.Bounded D n M e →
      DerivesEach hyps (e + 32) (c * ((n + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd A D) (uadd C B)) n) := by
  obtain ⟨c₁, hComm⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₂, hCongr⟩ := uaddCongrLaw_derivable.{u}
  obtain ⟨c₃, hInter⟩ := uaddInterchangeLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps A B C D n M e hA hB hC hD =>
    DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    have hAB := bounded_uadd hA hB
    have hAD := bounded_uadd hA hD
    have hCD := bounded_uadd hC hD
    have hDC := bounded_uadd hD hC
    have hBC := bounded_uadd hB hC
    have hCB := bounded_uadd hC hB
    /-- $(A+B)+(C+D)\equiv_n(A+B)+(D+C)$: congruence and commutativity of $C,D$. -/
    have s1 : DerivesEach hyps (e + 32) _
        (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd A B) (uadd D C)) n) :=
      ((hCongr (uadd A B) (uadd A B) (uadd C D) (uadd D C) n _ _ hAB hAB hCD hDC).apply
        (r := 4 * n) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl)
        ((DerivesEach.eqSeqs_refl hAB).mono_depth.append
          ((hComm C D n M e hC hD).apply_nil rfl).mono_depth)).left
    /-- $(A+B)+(D+C)\equiv_n(A+D)+(B+C)$: interchange. -/
    have s2 : DerivesEach hyps (e + 32) _
        (BitSeq.eqSeqs (uadd (uadd A B) (uadd D C)) (uadd (uadd A D) (uadd B C)) n) :=
      (hInter A B D C n M e hA hB hD hC).apply_nil rfl
    /-- $(A+D)+(B+C)\equiv_n(A+D)+(C+B)$: congruence and commutativity of $B,C$. -/
    have s3 : DerivesEach hyps (e + 32) _
        (BitSeq.eqSeqs (uadd (uadd A D) (uadd B C)) (uadd (uadd A D) (uadd C B)) n) :=
      ((hCongr (uadd A D) (uadd A D) (uadd B C) (uadd C B) n _ _ hAD hAD hBC hCB).apply
        (r := 4 * n) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl)
        ((DerivesEach.eqSeqs_refl hAD).mono_depth.append
          ((hComm B C n M e hB hC).apply_nil rfl).mono_depth)).left
    exact (s1.eqSeqs_trans s2).eqSeqs_trans s3
  case hf => poly_bdd

@[blueprint "aux:arithimpl-slaw-uadd-swap-first"
  (statement := /-- \emph{Exchange of the first summands.} There is a constant $c$ such that
    for $(n,M,e)$-bounded $A,B,C,D$ and every set $\mathcal H$ of hypotheses,
    $(A+B)+(C+D)\equiv_n(C+B)+(A+D)$ is derivable from $\mathcal H$ with depth $e+32$ and size
    $c\,((n+1)(M+1))^c$. -/)]
theorem uaddSwapFirst_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (A B C D : BitSeq V) (n M e : ℕ), BitSeq.Bounded A n M e → BitSeq.Bounded B n M e →
      BitSeq.Bounded C n M e → BitSeq.Bounded D n M e →
      DerivesEach hyps (e + 32) (c * ((n + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd C B) (uadd A D)) n) := by
  obtain ⟨c₁, hComm⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₂, hSwap⟩ := uaddSwap_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps A B C D n M e hA hB hC hD =>
    DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    /-- $(A+B)+(C+D)\equiv_n(C+D)+(A+B)$: commutativity at the two sums. -/
    have s1 : DerivesEach hyps (e + 32) _
        (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd C D) (uadd A B)) n) :=
      ((hComm (uadd A B) (uadd C D) n _ _ (bounded_uadd hA hB) (bounded_uadd hC hD)).apply_nil
        rfl).mono_depth
    /-- $(C+D)+(A+B)\equiv_n(C+B)+(A+D)$: exchange of the second summands. -/
    exact s1.eqSeqs_trans (hSwap hyps C D A B n M e hC hD hA hB)
  case hf => poly_bdd

@[blueprint "lem:arith-add-pairtrans-derivable"
  (statement := /-- \emph{Transitivity of the equivalence of difference pairs in PTK:}
    $P+N'\equiv_nP'+N,\ P'+N''\equiv_nP''+N'\vdash P+N''\equiv_nP''+N$ is derivable with depth
    $e+34$ and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem pairTransLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (P N P' N' P'' N'' : BitSeq V)
    (n M e : ℕ), BitSeq.Bounded P n M e → BitSeq.Bounded N n M e → BitSeq.Bounded P' n M e →
      BitSeq.Bounded N' n M e → BitSeq.Bounded P'' n M e → BitSeq.Bounded N'' n M e →
      (pairTransLaw P N P' N' P'' N'' n).Derivable (e + 34) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hSwap⟩ := uaddSwap_derivesEach.{u}
  obtain ⟨c₂, hSwapF⟩ := uaddSwapFirst_derivesEach.{u}
  obtain ⟨c₃, hCongr⟩ := uaddCongrLaw_derivable.{u}
  obtain ⟨c₄, hCancel⟩ := uaddCancelLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} P N P' N' P'' N'' n M e hP hN hP' hN' hP'' hN'' =>
      Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $\mathcal H$ is the set of the hypotheses
    $P+N'\equiv_nP'+N$ and $P'+N''\equiv_nP''+N'$ of the law. All sums of two operands are
    $(n,12(M+1)n^2,e+7)$-bounded. -/
    let H : Set (Sequent V) := {H | H ∈ (pairTransLaw P N P' N' P'' N'' n).hyps}
    have b1 := bounded_uadd hP hN''
    have b2 := bounded_uadd hP' hN'
    have b3 := bounded_uadd hP hN'
    have b4 := bounded_uadd hP' hN''
    have b5 := bounded_uadd hP' hN
    have b6 := bounded_uadd hP'' hN'
    have b7 := bounded_uadd hP'' hN
    have hyp1 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd P N') (uadd P' N) n) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hQ => List.mem_append_left _ hQ) b3 b5).mono_depth
    have hyp2 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd P' N'') (uadd P'' N') n) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hQ => List.mem_append_right _ hQ) b4 b6).mono_depth
    /-- $(P+N'')+(P'+N')\equiv_n(P+N')+(P'+N'')$: exchange of the second summands. -/
    have s1 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P N'') (uadd P' N'))
        (uadd (uadd P N') (uadd P' N'')) n) :=
      (hSwap H P N'' P' N' n M e hP hN'' hP' hN').mono_depth
    /-- $(P+N')+(P'+N'')\equiv_n(P'+N)+(P''+N')$: congruence with the two hypotheses. -/
    have s2 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P N') (uadd P' N''))
        (uadd (uadd P' N) (uadd P'' N')) n) :=
      ((hCongr (uadd P N') (uadd P' N) (uadd P' N'') (uadd P'' N') n _ _ b3 b5 b4 b6).apply
        (r := 4 * n) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl)
        (hyp1.append hyp2)).left
    /-- $(P'+N)+(P''+N')\equiv_n(P''+N)+(P'+N')$: exchange of the first summands. -/
    have s3 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P' N) (uadd P'' N'))
        (uadd (uadd P'' N) (uadd P' N')) n) :=
      (hSwapF H P' N P'' N' n M e hP' hN hP'' hN').mono_depth
    /-- Cancellation of $P'+N'$. -/
    have final : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd P N'') (uadd P'' N) n) :=
      (hCancel (uadd P N'') (uadd P'' N) (uadd P' N') n _ _ b1 b7 b2).apply (r := 2 * n)
        (by omega) (length_uaddCancelLaw_hyps _ _ _ le_rfl)
        ((s1.eqSeqs_trans s2).eqSeqs_trans s3)
    exact final
  case hf => poly_bdd

@[blueprint "lem:arith-add-pairadd-derivable"
  (statement := /-- \emph{Addition of equivalent difference pairs in PTK:}
    $P_1+N_1'\equiv_nP_1'+N_1,\ P_2+N_2'\equiv_nP_2'+N_2\vdash
    (P_1+P_2)+(N_1'+N_2')\equiv_n(P_1'+P_2')+(N_1+N_2)$ is derivable with depth $e+34$ and size
    $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem pairAddLaw_derivable : ∃ c : ℕ, ∀ {V : Type u}
    (P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded P₁ n M e → BitSeq.Bounded N₁ n M e → BitSeq.Bounded P₁' n M e →
      BitSeq.Bounded N₁' n M e → BitSeq.Bounded P₂ n M e → BitSeq.Bounded N₂ n M e →
      BitSeq.Bounded P₂' n M e → BitSeq.Bounded N₂' n M e →
      (pairAddLaw P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n).Derivable (e + 34)
        (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hInter⟩ := uaddInterchangeLaw_derivable.{u}
  obtain ⟨c₂, hCongr⟩ := uaddCongrLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n M e hP₁ hN₁ hP₁' hN₁' hP₂ hN₂ hP₂' hN₂' =>
      Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $\mathcal H$ is the set of the hypotheses
    $P_1+N_1'\equiv_nP_1'+N_1$ and $P_2+N_2'\equiv_nP_2'+N_2$ of the law. -/
    let H : Set (Sequent V) := {H | H ∈ (pairAddLaw P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n).hyps}
    have b1 := bounded_uadd hP₁ hN₁'
    have b2 := bounded_uadd hP₁' hN₁
    have b3 := bounded_uadd hP₂ hN₂'
    have b4 := bounded_uadd hP₂' hN₂
    have hyp1 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd P₁ N₁') (uadd P₁' N₁) n) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hQ => List.mem_append_left _ hQ) b1 b2).mono_depth
    have hyp2 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd P₂ N₂') (uadd P₂' N₂) n) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hQ => List.mem_append_right _ hQ) b3 b4).mono_depth
    /-- $(P_1+P_2)+(N_1'+N_2')\equiv_n(P_1+N_1')+(P_2+N_2')$: interchange. -/
    have s1 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P₁ P₂) (uadd N₁' N₂'))
        (uadd (uadd P₁ N₁') (uadd P₂ N₂')) n) :=
      ((hInter P₁ P₂ N₁' N₂' n M e hP₁ hP₂ hN₁' hN₂').apply_nil rfl).mono_depth
    /-- $(P_1+N_1')+(P_2+N_2')\equiv_n(P_1'+N_1)+(P_2'+N_2)$: congruence with the two
    hypotheses. -/
    have s2 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P₁ N₁') (uadd P₂ N₂'))
        (uadd (uadd P₁' N₁) (uadd P₂' N₂)) n) :=
      ((hCongr (uadd P₁ N₁') (uadd P₁' N₁) (uadd P₂ N₂') (uadd P₂' N₂) n _ _ b1 b2 b3 b4).apply
        (r := 4 * n) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl)
        (hyp1.append hyp2)).left
    /-- $(P_1'+N_1)+(P_2'+N_2)\equiv_n(P_1'+P_2')+(N_1+N_2)$: interchange. -/
    have s3 : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P₁' N₁) (uadd P₂' N₂))
        (uadd (uadd P₁' P₂') (uadd N₁ N₂)) n) :=
      ((hInter P₁' N₁ P₂' N₂ n M e hP₁' hN₁ hP₂' hN₂).apply_nil rfl).mono_depth
    have final : DerivesEach H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P₁ P₂) (uadd N₁' N₂'))
        (uadd (uadd P₁' P₂') (uadd N₁ N₂)) n) :=
      (s1.eqSeqs_trans s2).eqSeqs_trans s3
    exact final
  case hf => poly_bdd

/-! ### Uniqueness of canonical codes -/

section UniqueAux

variable {V : Type u} {B : ℕ}

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-slaw-bounded-magseq"
  (statement := /-- The magnitude sequence of an interface of size $\le M$ and depth $\le e$
    is $(n,M+1,e+1)$-bounded for every $n$ (above the width its bits are $\bot$). -/)]
theorem magSeq_bounded {x : Interface V B} {M e : ℕ} (hM : x.size ≤ M) (he : x.depth ≤ e)
    (n : ℕ) : BitSeq.Bounded (magSeq x) n (M + 1) (e + 1) := by
  intro k _
  have hd := depth_magSeq_le he k
  refine ⟨?_, by omega⟩
  by_cases h : k < B
  · rw [magSeq_of_lt x h]
    exact ((size_bits_le x).2 ⟨k, h⟩).trans (hM.trans (Nat.le_succ M))
  · rw [magSeq_of_le x (not_lt.1 h)]
    simp

@[blueprint "aux:arithimpl-slaw-size-depth-canseq"
  (statement := /-- The canonicality sequent of an interface of size $\le M$ and depth
    $\le e$ has size $\le M+1$ and depth $\le e$. -/)]
theorem size_depth_canSeq_le {x : Interface V B} {M e : ℕ} (hM : x.size ≤ M)
    (he : x.depth ≤ e) : x.canSeq.size ≤ M + 1 ∧ x.canSeq.depth ≤ e := by
  have h1 := Cert.size_eq_sign_add_mags x
  have h2 := Cert.depth_eq_max_sign_mags x
  constructor
  · simp only [Interface.canSeq, Sequent.size_mk, sizeList_cons, sizeList_nil]
    omega
  · simp only [Interface.canSeq, Sequent.depth_mk, depthList_cons, depthList_nil]
    omega

@[blueprint "aux:arithimpl-slaw-size-nzseq"
  (statement := /-- For an interface $x$ of size $\le M$, the sequent
    $\Rightarrow x_0,\dots,x_{B-1}$ has size $\le M+1$. -/)]
theorem size_nzSeq_le {x : Interface V B} {M : ℕ} (hM : x.size ≤ M) :
    (([] : List (Formula V)) ⟹ x.mags).size ≤ M + 1 := by
  have h1 := Cert.size_eq_sign_add_mags x
  have h2 := Formula.size_pos x.sign
  simp only [Sequent.size_mk, sizeList_nil]
  omega

end UniqueAux

/-! #### Equal signs: an identity of unsigned arithmetic -/

section SameSign

variable {V : Type u}

/-- The unsigned core of the two cases of equal signs: if `Z`, `Z'` vanish and
`A + Z' ≡ₙ Z + A'`, then `A ≡ₙ A'`. -/
@[blueprint "aux:arithimpl-slaw-samesignlaw"
  (statement := /-- The law $Z\equiv_n\underline0,\ Z'\equiv_n\underline0,\
    A+Z'\equiv_nZ+A'\vdash A\equiv_nA'$ over four bit sequences (in the case of two
    nonnegative interfaces $w,w'$: $A=w^+$, $Z=w^-$, $A'=w'^+$, $Z'=w'^-$). -/)]
def sameSignLaw (A Z A' Z' : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs Z 0 n ++ BitSeq.zeroSeqs Z' 0 n ++
    BitSeq.eqSeqs (uadd A Z') (uadd Z A') n
  concl := BitSeq.eqSeqs A A' n

@[blueprint "aux:arithimpl-slaw-length-samesign-hyps"
  (statement := /-- The law of equal signs at the horizon $n$ has at most $4n$ hypothesis
    sequents. -/)]
theorem length_sameSignLaw_hyps (A Z A' Z' : BitSeq V) (n : ℕ) :
    (sameSignLaw A Z A' Z' n).hyps.length ≤ 4 * n := by
  simp only [sameSignLaw, List.length_append, BitSeq.length_zeroSeqs, BitSeq.length_eqSeqs]
  omega

end SameSign

@[blueprint "aux:arithimpl-slaw-samesign-derivable"
  (statement := /-- The law of equal signs
    $Z\equiv_n\underline0,\ Z'\equiv_n\underline0,\ A+Z'\equiv_nZ+A'\vdash A\equiv_nA'$ is
    derivable with depth $e+15$ and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded
    operands. -/)]
theorem sameSignLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (A Z A' Z' : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded A n M e → BitSeq.Bounded Z n M e → BitSeq.Bounded A' n M e →
      BitSeq.Bounded Z' n M e →
      (sameSignLaw A Z A' Z' n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hComm⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₂, hZero⟩ := uaddZeroLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} A Z A' Z' n M e hA hZ hA' hZ' =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    let H : Set (Sequent V) := {H | H ∈ (sameSignLaw A Z A' Z' n).hyps}
    have hz : DerivesEach H (e + 15) _ (BitSeq.zeroSeqs Z 0 n) :=
      (DerivesEach.zeroSeqs_of_hyps
        (fun _ hP => List.mem_append_left _ (List.mem_append_left _ hP))
        (fun i _ hb => hZ i hb)).mono_depth
    have hz' : DerivesEach H (e + 15) _ (BitSeq.zeroSeqs Z' 0 n) :=
      (DerivesEach.zeroSeqs_of_hyps
        (fun _ hP => List.mem_append_left _ (List.mem_append_right _ hP))
        (fun i _ hb => hZ' i hb)).mono_depth
    have hE : DerivesEach H (e + 15) _ (BitSeq.eqSeqs (uadd A Z') (uadd Z A') n) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hP => List.mem_append_right _ hP)
        (bounded_uadd hA hZ') (bounded_uadd hZ hA')).mono_depth
    /-- $A+Z'\equiv_nA$ (zero law). -/
    have s1 : DerivesEach H (e + 15) _ (BitSeq.eqSeqs (uadd A Z') A n) :=
      ((hZero A Z' n M e hA hZ').apply (r := n) le_rfl (length_uaddZeroLaw_hyps _ _ le_rfl)
        hz').left
    /-- $Z+A'\equiv_nA'+Z$ (commutativity) and $A'+Z\equiv_nA'$ (zero law). -/
    have s2 : DerivesEach H (e + 15) _ (BitSeq.eqSeqs (uadd Z A') (uadd A' Z) n) :=
      (hComm Z A' n M e hZ hA').apply_nil rfl
    have s3 : DerivesEach H (e + 15) _ (BitSeq.eqSeqs (uadd A' Z) A' n) :=
      ((hZero A' Z n M e hA' hZ).apply (r := n) le_rfl (length_uaddZeroLaw_hyps _ _ le_rfl)
        hz).left
    have final : DerivesEach H (e + 15) _ (BitSeq.eqSeqs A A' n) :=
      ((s1.eqSeqs_symm.eqSeqs_trans hE).eqSeqs_trans s2).eqSeqs_trans s3
    exact final
  case hf => poly_bdd

/-! #### Different signs: a contradiction -/

section MixedSign

variable {V : Type u} {B : ℕ}

/-- The core of the two cases of different signs: a canonical interface `v` with true sign bit
whose negative part has a zero sum with some `Y` (without overflow) gives the empty sequent. -/
@[blueprint "aux:arithimpl-slaw-mixedsignlaw"
  (statement := /-- The law $(\Rightarrow v^\pm),\ \mathrm{Can}(v),\
    v^-+Y\equiv_{m+1}\underline0,\ (Y_m\Rightarrow)\vdash(\Rightarrow)$ for a $B$-interface
    $v$, $B\le m$, and a bit sequence $Y$: a canonical negative number is not zero. -/)]
def mixedSignLaw (v : Interface V B) (Y : BitSeq V) (m : ℕ) : Law V where
  hyps := [[] ⟹ [v.sign], v.canSeq] ++ BitSeq.zeroSeqs (uadd (negPart v) Y) 0 (m + 1) ++
    [[Y m] ⟹ []]
  concl := [[] ⟹ []]

@[blueprint "aux:arithimpl-slaw-length-mixedsign-hyps"
  (statement := /-- The law of different signs at the width $m$ has at most $m+4$ hypothesis
    sequents. -/)]
theorem length_mixedSignLaw_hyps (v : Interface V B) (Y : BitSeq V) (m : ℕ) :
    (mixedSignLaw v Y m).hyps.length ≤ m + 4 := by
  simp only [mixedSignLaw, List.length_append, BitSeq.length_zeroSeqs, List.length_cons,
    List.length_nil]
  omega

end MixedSign

@[blueprint "aux:arithimpl-slaw-mixedsign-derivable"
  (statement := /-- For a $B$-interface $v$ of size $\le M$ and depth $\le e$, $B\le m$, and
    an $(m+1,2M+2,e+2)$-bounded bit sequence $Y$: the law of different signs
    $(\Rightarrow v^\pm),\ \mathrm{Can}(v),\ v^-+Y\equiv_{m+1}\underline0,\
    (Y_m\Rightarrow)\vdash(\Rightarrow)$ is derivable with depth $e+20$ and size
    $c\,((m+1)(M+1))^c$. -/)]
theorem mixedSignLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (v : Interface V B)
    (Y : BitSeq V) (m M e : ℕ), B ≤ m → v.size ≤ M → v.depth ≤ e →
      BitSeq.Bounded Y (m + 1) (2 * M + 2) (e + 2) →
      (mixedSignLaw v Y m).Derivable (e + 20) (c * ((m + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hNeg⟩ := partsNeg_derivesEach.{u}
  obtain ⟨c₂, hHigh⟩ := partsHighLaw_derivable.{u}
  obtain ⟨c₃, hEqZ⟩ := uaddEqZeroLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} v Y m M e hBm hM he hY =>
    Law.Derivable.of_le ?core le_rfl (hc m M)⟩
  case core =>
    let H : Set (Sequent V) := {H | H ∈ (mixedSignLaw v Y m).hyps}
    have hpv := (bounded_parts hM he (m + 1)).2
    have hsb := size_depth_sign_le hM he
    have hcb := size_depth_canSeq_le hM he
    have hYm := hY m (Nat.lt_succ_self m)
    /-- The hypotheses of the law. -/
    have hs : Derives H (e + 20) (M + 1) ([] ⟹ [v.sign]) :=
      Derives.hyp_le (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
        (by seq_arith) (by seq_arith)
    have hcan : Derives H (e + 20) (M + 1) v.canSeq :=
      Derives.hyp_le (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ List.mem_cons_self))) (hcb.2.trans (by omega)) hcb.1
    have hz : DerivesEach H (e + 20) _ (BitSeq.zeroSeqs (uadd (negPart v) Y) 0 (m + 1)) :=
      (DerivesEach.zeroSeqs_of_hyps
        (fun _ hP => List.mem_append_left _ (List.mem_append_right _ hP))
        (fun i _ hb => bounded_uadd hpv hY i hb)).mono_depth
    have hym : Derives H (e + 20) (2 * M + 2 + 1) ([Y m] ⟹ []) :=
      Derives.hyp_le (List.mem_append_right _ List.mem_cons_self) (by seq_arith)
        (by seq_arith)
    /-- $v^-\equiv_{m+1}|v|$ (the sign bit is true) and $v^-_m\Rightarrow$ ($m$ is above the
    width). -/
    have hN : DerivesEach H (e + 20) _ (BitSeq.eqSeqs (negPart v) (magSeq v) (m + 1)) :=
      ((hNeg H v (m + 1) M e hM he
        (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))).mono_depth).left
    have hH : DerivesEach H (e + 20) _ (BitSeq.zeroSeqs (negPart v) B (m + 1)) :=
      (((hHigh v (m + 1) M e hM he).apply_nil rfl).mono_depth).right
    /-- Zero sums: $v^-\equiv_m\underline0$. -/
    have hE : DerivesEach H (e + 20) _ (BitSeq.zeroSeqs (negPart v) 0 m) :=
      (hEqZ (negPart v) Y m _ _ hpv hY).apply (r := m + 3) (by omega)
        (length_uaddEqZeroLaw_hyps _ _ m)
        (hz.append (DerivesEach.cons (hH.zeroSeqs_bit hBm (Nat.lt_succ_self m))
          (DerivesEach.single hym)))
    /-- Every magnitude bit of $v$ is false: $v_i\Rightarrow v^-_i$ and $v^-_i\Rightarrow$. -/
    have hmag : ∀ A ∈ v.mags, Derives H (e + 20) _ (A :: [] ⟹ []) := fun A hA => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
      have hi : (i : ℕ) < m := lt_of_lt_of_le i.isLt hBm
      have e1 : magSeq v i = v.mag i := magSeq_of_lt v i.isLt
      rw [← e1]
      exact ((hN.eqSeqs_bit (Nat.lt_succ_of_lt hi)).iff_mpr).cut_append_le
        (Γ₁ := [magSeq v i]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) (hE.zeroSeqs_bit (Nat.zero_le _) hi)
    /-- $\Rightarrow v_0,\dots,v_{B-1}$ by a cut of $\Rightarrow v^\pm$ with
    $\mathrm{Can}(v)$; then the magnitude bits are cut one by one. -/
    have hm0 : Derives H (e + 20) _ ([] ⟹ v.mags) :=
      hs.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := v.mags) hcan
    have final : DerivesEach H (e + 20) _ [([] : List (Formula V)) ⟹ []] :=
      DerivesEach.single (Derives.cut_succ_all_le v.mags hmag hm0 (m := m)
        (by rw [Cert.length_mags]; exact hBm) (size_nzSeq_le hM))
    exact final
  case hf => poly_bdd

/-! #### The four cases -/

@[blueprint "aux:arithimpl-slaw-unique-nonneg-nonneg"
  (statement := /-- \emph{Uniqueness, both sign bits false.} Let $w,w'$ be interfaces of size
    $\le M$ and depth $\le e$ and $\mathcal K$ a set of hypotheses that contains
    $w^\pm\Rightarrow$, $w'^\pm\Rightarrow$ and the sequents of
    $w^++w'^-\equiv_{m+1}w^-+w'^+$. Then $w^\pm\Leftrightarrow w'^\pm$ and
    $|w|\equiv_m|w'|$ are derivable from $\mathcal K$ with depth $e+20$ and size
    $c\,((m+1)(M+1))^c$. -/)]
theorem signedUnique_nonneg_nonneg : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (K : Set (Sequent V))
    (w : Interface V B) (w' : Interface V B') (m M e : ℕ), w.size ≤ M → w'.size ≤ M →
      w.depth ≤ e → w'.depth ≤ e → ([w.sign] ⟹ []) ∈ K → ([w'.sign] ⟹ []) ∈ K →
      (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
        (m + 1), S ∈ K) →
      DerivesEach K (e + 20) (c * ((m + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) := by
  obtain ⟨c₁, hNN⟩ := partsNonneg_derivesEach.{u}
  obtain ⟨c₂, hSame⟩ := sameSignLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V B B'} K w w' m M e hM hM' he he' h1 h2 hE =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    have hp := bounded_parts hM he (m + 1)
    have hp' := bounded_parts hM' he' (m + 1)
    have hs := size_depth_sign_le hM he
    have hs' := size_depth_sign_le hM' he'
    /-- $w^+\equiv|w|$, $w^-\equiv\underline0$, and the same for $w'$ (horizon $m+1$). -/
    have pn := (hNN K w (m + 1) M e hM he h1).mono_depth (d' := e + 20)
    have pn' := (hNN K w' (m + 1) M e hM' he' h2).mono_depth (d' := e + 20)
    have hE' : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
        (uadd (negPart w) (posPart w')) (m + 1)) :=
      (DerivesEach.eqSeqs_of_hyps hE (bounded_uadd hp.1 hp'.2)
        (bounded_uadd hp.2 hp'.1)).mono_depth
    /-- $w^+\equiv w'^+$ by the law of equal signs, hence $|w|\equiv|w'|$. -/
    have same : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (posPart w) (posPart w') (m + 1)) :=
      (hSame (posPart w) (negPart w) (posPart w') (negPart w') (m + 1) _ _ hp.1 hp.2 hp'.1
        hp'.2).apply (r := 4 * (m + 1)) (by omega) (length_sameSignLaw_hyps _ _ _ _ _)
        ((pn.right.append pn'.right).append hE')
    have hmag : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
      ((pn.left.eqSeqs_symm.eqSeqs_trans same).eqSeqs_trans pn'.left).eqSeqs_mono
        (Nat.le_succ m)
    /-- The sign bits are both false. -/
    have hsign : DerivesEach K (e + 20) _ (Formula.iffSeqs w.sign w'.sign) :=
      DerivesEach.iffSeqs_of_false (M := M)
        (Derives.hyp_le (L := M + 1) h1 (by seq_arith) (by seq_arith))
        (Derives.hyp_le (L := M + 1) h2 (by seq_arith) (by seq_arith))
        (bdd_mono hs) (bdd_mono hs')
    exact hsign.append hmag
  case hf => poly_bdd

@[blueprint "aux:arithimpl-slaw-unique-neg-neg"
  (statement := /-- \emph{Uniqueness, both sign bits true.} Let $w,w'$ be interfaces of size
    $\le M$ and depth $\le e$ and $\mathcal K$ a set of hypotheses that contains
    $\Rightarrow w^\pm$, $\Rightarrow w'^\pm$ and the sequents of
    $w^++w'^-\equiv_{m+1}w^-+w'^+$. Then $w^\pm\Leftrightarrow w'^\pm$ and
    $|w|\equiv_m|w'|$ are derivable from $\mathcal K$ with depth $e+20$ and size
    $c\,((m+1)(M+1))^c$. -/)]
theorem signedUnique_neg_neg : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (K : Set (Sequent V))
    (w : Interface V B) (w' : Interface V B') (m M e : ℕ), w.size ≤ M → w'.size ≤ M →
      w.depth ≤ e → w'.depth ≤ e → ([] ⟹ [w.sign]) ∈ K → ([] ⟹ [w'.sign]) ∈ K →
      (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
        (m + 1), S ∈ K) →
      DerivesEach K (e + 20) (c * ((m + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) := by
  obtain ⟨c₁, hNeg⟩ := partsNeg_derivesEach.{u}
  obtain ⟨c₂, hSame⟩ := sameSignLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V B B'} K w w' m M e hM hM' he he' h1 h2 hE =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    have hp := bounded_parts hM he (m + 1)
    have hp' := bounded_parts hM' he' (m + 1)
    have hs := size_depth_sign_le hM he
    have hs' := size_depth_sign_le hM' he'
    /-- $w^-\equiv|w|$, $w^+\equiv\underline0$, and the same for $w'$ (horizon $m+1$). -/
    have pg := (hNeg K w (m + 1) M e hM he h1).mono_depth (d' := e + 20)
    have pg' := (hNeg K w' (m + 1) M e hM' he' h2).mono_depth (d' := e + 20)
    have hE' : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
        (uadd (negPart w) (posPart w')) (m + 1)) :=
      (DerivesEach.eqSeqs_of_hyps hE (bounded_uadd hp.1 hp'.2)
        (bounded_uadd hp.2 hp'.1)).mono_depth
    /-- $w^-\equiv w'^-$ by the law of equal signs (with the hypothesis reversed), hence
    $|w|\equiv|w'|$. -/
    have same : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (negPart w) (negPart w') (m + 1)) :=
      (hSame (negPart w) (posPart w) (negPart w') (posPart w') (m + 1) _ _ hp.2 hp.1 hp'.2
        hp'.1).apply (r := 4 * (m + 1)) (by omega) (length_sameSignLaw_hyps _ _ _ _ _)
        ((pg.right.append pg'.right).append hE'.eqSeqs_symm)
    have hmag : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
      ((pg.left.eqSeqs_symm.eqSeqs_trans same).eqSeqs_trans pg'.left).eqSeqs_mono
        (Nat.le_succ m)
    /-- The sign bits are both true. -/
    have hsign : DerivesEach K (e + 20) _ (Formula.iffSeqs w.sign w'.sign) :=
      DerivesEach.iffSeqs_of_true (M := M)
        (Derives.hyp_le (L := M + 1) h1 (by seq_arith) (by seq_arith))
        (Derives.hyp_le (L := M + 1) h2 (by seq_arith) (by seq_arith))
        (bdd_mono hs) (bdd_mono hs')
    exact hsign.append hmag
  case hf => poly_bdd

@[blueprint "aux:arithimpl-slaw-unique-nonneg-neg"
  (statement := /-- \emph{Uniqueness, sign bits false and true: a contradiction.} Let $w$ be a
    $B$-interface and $w'$ a $B'$-interface of size $\le M$ and depth $\le e$,
    $B,B'\le m$, and $\mathcal K$ a set of hypotheses that contains $w^\pm\Rightarrow$,
    $\Rightarrow w'^\pm$, $\mathrm{Can}(w')$ and the sequents of
    $w^++w'^-\equiv_{m+1}w^-+w'^+$. Then $w^\pm\Leftrightarrow w'^\pm$ and
    $|w|\equiv_m|w'|$ are derivable from $\mathcal K$ with depth $e+20$ and size
    $c\,((m+1)(M+1))^c$ (from the empty sequent). -/)]
theorem signedUnique_nonneg_neg : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (K : Set (Sequent V))
    (w : Interface V B) (w' : Interface V B') (m M e : ℕ), B ≤ m → B' ≤ m → w.size ≤ M →
      w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → ([w.sign] ⟹ []) ∈ K →
      ([] ⟹ [w'.sign]) ∈ K → w'.canSeq ∈ K →
      (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
        (m + 1), S ∈ K) →
      DerivesEach K (e + 20) (c * ((m + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) := by
  obtain ⟨c₁, hNN⟩ := partsNonneg_derivesEach.{u}
  obtain ⟨c₂, hNeg⟩ := partsNeg_derivesEach.{u}
  obtain ⟨c₃, hHigh⟩ := partsHighLaw_derivable.{u}
  obtain ⟨c₄, hComm⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₅, hZero⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₆, hMixed⟩ := mixedSignLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V B B'} K w w' m M e hBm hB'm hM hM' he he' h1 h2 hcan' hE =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    have hp := bounded_parts hM he (m + 1)
    have hp' := bounded_parts hM' he' (m + 1)
    have hs := size_depth_sign_le hM he
    have hs' := size_depth_sign_le hM' he'
    have hcb' := size_depth_canSeq_le hM' he'
    have hmg := magSeq_bounded hM he m
    have hmg' := magSeq_bounded hM' he' m
    /-- $w^-\equiv\underline0$ and $w'^+\equiv\underline0$ (horizon $m+1$). -/
    have pn := (hNN K w (m + 1) M e hM he h1).mono_depth (d' := e + 20)
    have pg' := (hNeg K w' (m + 1) M e hM' he' h2).mono_depth (d' := e + 20)
    have hE' : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
        (uadd (negPart w) (posPart w')) (m + 1)) :=
      (DerivesEach.eqSeqs_of_hyps hE (bounded_uadd hp.1 hp'.2)
        (bounded_uadd hp.2 hp'.1)).mono_depth
    /-- $w'^-+w^+\equiv w^++w'^-\equiv w^-+w'^+\equiv w^-\equiv\underline0$: commutativity,
    the hypothesis, the zero law. -/
    have c1 : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (uadd (negPart w') (posPart w))
        (uadd (posPart w) (negPart w')) (m + 1)) :=
      ((hComm (negPart w') (posPart w) (m + 1) _ _ hp'.2 hp.1).apply_nil rfl).mono_depth
    have c2 : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (uadd (negPart w) (posPart w'))
        (negPart w) (m + 1)) :=
      ((hZero (negPart w) (posPart w') (m + 1) _ _ hp.2 hp'.1).apply (r := m + 1) (by omega)
        (length_uaddZeroLaw_hyps _ _ le_rfl) pg'.right).left
    have hz : DerivesEach K (e + 20) _
        (BitSeq.zeroSeqs (uadd (negPart w') (posPart w)) 0 (m + 1)) :=
      ((c1.eqSeqs_trans hE').eqSeqs_trans c2).zeroSeqs_of_eqSeqs_zeroSeqs pn.right
    have hpm : Derives K (e + 20) _ ([posPart w m] ⟹ []) :=
      ((((hHigh w (m + 1) M e hM he).apply_nil rfl).mono_depth).left).zeroSeqs_bit hBm
        (Nat.lt_succ_self m)
    /-- The law of different signs for $w'$ and $Y=w^+$ gives the empty sequent; every
    conclusion follows by weakening. -/
    have hempty : Derives K (e + 20) _ (([] : List (Formula V)) ⟹ []) :=
      ((hMixed w' (posPart w) m M e hB'm hM' he' hp.1).apply (r := m + 4) le_rfl
        (length_mixedSignLaw_hyps _ _ _)
        (((DerivesEach.cons (Derives.hyp_le (L := M + 1) h2 (by seq_arith) (by seq_arith))
          (DerivesEach.single (Derives.hyp_le hcan' (hcb'.2.trans (by omega)) hcb'.1))).append
          hz).append (DerivesEach.single hpm))).head
    have hmag : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
      DerivesEach.eqSeqs fun i hi => DerivesEach.iffSeqs_of_empty (M := M + 1) hempty
        (bdd_mono (hmg i hi)) (bdd_mono (hmg' i hi))
    have hsign : DerivesEach K (e + 20) _ (Formula.iffSeqs w.sign w'.sign) :=
      DerivesEach.iffSeqs_of_empty (M := M) hempty (bdd_mono hs) (bdd_mono hs')
    exact hsign.append hmag
  case hf => poly_bdd

@[blueprint "aux:arithimpl-slaw-unique-neg-nonneg"
  (statement := /-- \emph{Uniqueness, sign bits true and false: a contradiction.} Let $w$ be a
    $B$-interface and $w'$ a $B'$-interface of size $\le M$ and depth $\le e$,
    $B,B'\le m$, and $\mathcal K$ a set of hypotheses that contains $\Rightarrow w^\pm$,
    $w'^\pm\Rightarrow$, $\mathrm{Can}(w)$ and the sequents of
    $w^++w'^-\equiv_{m+1}w^-+w'^+$. Then $w^\pm\Leftrightarrow w'^\pm$ and
    $|w|\equiv_m|w'|$ are derivable from $\mathcal K$ with depth $e+20$ and size
    $c\,((m+1)(M+1))^c$ (from the empty sequent). -/)]
theorem signedUnique_neg_nonneg : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (K : Set (Sequent V))
    (w : Interface V B) (w' : Interface V B') (m M e : ℕ), B ≤ m → B' ≤ m → w.size ≤ M →
      w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → ([] ⟹ [w.sign]) ∈ K →
      ([w'.sign] ⟹ []) ∈ K → w.canSeq ∈ K →
      (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
        (m + 1), S ∈ K) →
      DerivesEach K (e + 20) (c * ((m + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) := by
  obtain ⟨c₁, hNN⟩ := partsNonneg_derivesEach.{u}
  obtain ⟨c₂, hNeg⟩ := partsNeg_derivesEach.{u}
  obtain ⟨c₃, hHigh⟩ := partsHighLaw_derivable.{u}
  obtain ⟨c₅, hZero⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₆, hMixed⟩ := mixedSignLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V B B'} K w w' m M e hBm hB'm hM hM' he he' h1 h2 hcan hE =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    have hp := bounded_parts hM he (m + 1)
    have hp' := bounded_parts hM' he' (m + 1)
    have hs := size_depth_sign_le hM he
    have hs' := size_depth_sign_le hM' he'
    have hcb := size_depth_canSeq_le hM he
    have hmg := magSeq_bounded hM he m
    have hmg' := magSeq_bounded hM' he' m
    /-- $w^+\equiv\underline0$ and $w'^-\equiv\underline0$ (horizon $m+1$). -/
    have pg := (hNeg K w (m + 1) M e hM he h1).mono_depth (d' := e + 20)
    have pn' := (hNN K w' (m + 1) M e hM' he' h2).mono_depth (d' := e + 20)
    have hE' : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
        (uadd (negPart w) (posPart w')) (m + 1)) :=
      (DerivesEach.eqSeqs_of_hyps hE (bounded_uadd hp.1 hp'.2)
        (bounded_uadd hp.2 hp'.1)).mono_depth
    /-- $w^-+w'^+\equiv w^++w'^-\equiv w^+\equiv\underline0$: the hypothesis and the zero
    law. -/
    have c2 : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
        (posPart w) (m + 1)) :=
      ((hZero (posPart w) (negPart w') (m + 1) _ _ hp.1 hp'.2).apply (r := m + 1) (by omega)
        (length_uaddZeroLaw_hyps _ _ le_rfl) pn'.right).left
    have hz : DerivesEach K (e + 20) _
        (BitSeq.zeroSeqs (uadd (negPart w) (posPart w')) 0 (m + 1)) :=
      (hE'.eqSeqs_symm.eqSeqs_trans c2).zeroSeqs_of_eqSeqs_zeroSeqs pg.right
    have hpm : Derives K (e + 20) _ ([posPart w' m] ⟹ []) :=
      ((((hHigh w' (m + 1) M e hM' he').apply_nil rfl).mono_depth).left).zeroSeqs_bit hB'm
        (Nat.lt_succ_self m)
    /-- The law of different signs for $w$ and $Y=w'^+$ gives the empty sequent; every
    conclusion follows by weakening. -/
    have hempty : Derives K (e + 20) _ (([] : List (Formula V)) ⟹ []) :=
      ((hMixed w (posPart w') m M e hBm hM he hp'.1).apply (r := m + 4) le_rfl
        (length_mixedSignLaw_hyps _ _ _)
        (((DerivesEach.cons (Derives.hyp_le (L := M + 1) h1 (by seq_arith) (by seq_arith))
          (DerivesEach.single (Derives.hyp_le hcan (hcb.2.trans (by omega)) hcb.1))).append
          hz).append (DerivesEach.single hpm))).head
    have hmag : DerivesEach K (e + 20) _ (BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
      DerivesEach.eqSeqs fun i hi => DerivesEach.iffSeqs_of_empty (M := M + 1) hempty
        (bdd_mono (hmg i hi)) (bdd_mono (hmg' i hi))
    have hsign : DerivesEach K (e + 20) _ (Formula.iffSeqs w.sign w'.sign) :=
      DerivesEach.iffSeqs_of_empty (M := M) hempty (bdd_mono hs) (bdd_mono hs')
    exact hsign.append hmag
  case hf => poly_bdd

/-! #### Uniqueness at a width `m` -/

section UniqueAt

variable {V : Type u} {B B' : ℕ}

/-- `signedUniqueLaw` with a width `m` in place of `max B B'`: the hypothesis at the horizon
`m + 1`, the conclusions `w^± ⟺ w'^±` and `|w| ≡ₘ |w'|`. -/
@[blueprint "aux:arithimpl-slaw-signeduniquelawat"
  (statement := /-- For a $B$-interface $w$, a $B'$-interface $w'$ and $m\in\mathbb N$: the law
    $\mathrm{Can}(w),\ \mathrm{Can}(w'),\ w^++w'^-\equiv_{m+1}w^-+w'^+\vdash
    w^\pm\Leftrightarrow w'^\pm,\ |w|\equiv_m|w'|$. For $m=\max(B,B')$ it has the hypotheses
    and (up to the passage to the equality judgement) the conclusions of the law of uniqueness
    of canonical codes. -/)]
def signedUniqueLawAt (w : Interface V B) (w' : Interface V B') (m : ℕ) : Law V where
  hyps := [w.canSeq, w'.canSeq] ++
    BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w')) (m + 1)
  concl := Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m

@[blueprint "aux:arithimpl-slaw-length-signeduniqueat-hyps"
  (statement := /-- The law of uniqueness at the width $m$ has at most $2m+4$ hypothesis
    sequents. -/)]
theorem length_signedUniqueLawAt_hyps (w : Interface V B) (w' : Interface V B') (m : ℕ) :
    (signedUniqueLawAt w w' m).hyps.length ≤ 2 * m + 4 := by
  simp only [signedUniqueLawAt, List.length_append, BitSeq.length_eqSeqs, List.length_cons,
    List.length_nil]
  omega

end UniqueAt

@[blueprint "aux:arithimpl-slaw-signeduniqueat-derivable"
  (statement := /-- \emph{Uniqueness of canonical codes at a width $m$.} For a $B$-interface
    $w$ and a $B'$-interface $w'$ of size $\le M$ and depth $\le e$ and $m\ge B,B'$: the law
    $\mathrm{Can}(w),\ \mathrm{Can}(w'),\ w^++w'^-\equiv_{m+1}w^-+w'^+\vdash
    w^\pm\Leftrightarrow w'^\pm,\ |w|\equiv_m|w'|$ is derivable with depth $e+20$ and size
    $c\,((m+1)(M+1))^c$. -/)]
theorem signedUniqueLawAt_derivable : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (w : Interface V B)
    (w' : Interface V B') (m M e : ℕ), B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M →
      w.depth ≤ e → w'.depth ≤ e →
      (signedUniqueLawAt w w' m).Derivable (e + 20) (c * ((m + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hPP⟩ := signedUnique_nonneg_nonneg.{u}
  obtain ⟨c₂, hNN⟩ := signedUnique_neg_neg.{u}
  obtain ⟨c₃, hPN⟩ := signedUnique_nonneg_neg.{u}
  obtain ⟨c₄, hNP⟩ := signedUnique_neg_nonneg.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V B B'} w w' m M e hBm hB'm hM hM' he he' =>
      Law.Derivable.of_le ?core le_rfl (hc m M)⟩
  case core =>
    /-- Notation: $\mathcal K_0$ is the set of the hypotheses of the law. The four cases on
    the sign bits $w^\pm$, $w'^\pm$ are derived from $\mathcal K_0$ and two additional
    hypothesis sequents each, and joined by two case distinctions. -/
    let K₀ : Set (Sequent V) := {H | H ∈ (signedUniqueLawAt w w' m).hyps}
    have hE₀ : ∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
        (uadd (negPart w) (posPart w')) (m + 1), S ∈ K₀ :=
      fun _ hS => List.mem_append_right _ hS
    have hc₀ : w.canSeq ∈ K₀ := List.mem_append_left _ List.mem_cons_self
    have hc₀' : w'.canSeq ∈ K₀ :=
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hs := size_depth_sign_le hM he
    have hs' := size_depth_sign_le hM' he'
    have final : DerivesEach K₀ (e + 20) _
        (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
      DerivesEach.by_cases_hyp_le (M := M) w.sign
        (DerivesEach.by_cases_hyp_le (M := M) w'.sign
          (hNN _ w w' m M e hM hM' he he' (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
            (Set.mem_insert _ _)
            fun S hS => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hE₀ S hS)))
          (hNP _ w w' m M e hBm hB'm hM hM' he he'
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc₀))
            fun S hS => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hE₀ S hS)))
          (bdd_mono hs'))
        (DerivesEach.by_cases_hyp_le (M := M) w'.sign
          (hPN _ w w' m M e hBm hB'm hM hM' he he'
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc₀'))
            fun S hS => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hE₀ S hS)))
          (hPP _ w w' m M e hM hM' he he' (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
            (Set.mem_insert _ _)
            fun S hS => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hE₀ S hS)))
          (bdd_mono hs'))
        (bdd_mono hs)
    exact final
  case hf => poly_bdd

@[blueprint "lem:arith-add-signedunique-derivable"
  (statement := /-- \emph{Uniqueness of canonical codes in PTK.} For a $B$-interface $w$ and a
    $B'$-interface $w'$ of size $\le M$ and depth $\le e$, with $n=\max(B,B')+1$: the law
    $\mathrm{Can}(w),\ \mathrm{Can}(w'),\ w^++w'^-\equiv_nw^-+w'^+\vdash w\doteq w'$ is
    derivable with depth $e+20$ and size $c\,((B+B'+1)(M+1))^c$. -/)]
theorem signedUniqueLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (w : Interface V B)
    (w' : Interface V B') (M e : ℕ), w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
      (signedUniqueLaw w w').Derivable (e + 20) (c * ((B + B' + 1) * (M + 1)) ^ c) := by
  obtain ⟨c, hc⟩ := signedUniqueLawAt_derivable.{u}
  refine ⟨c, fun {V B B'} w w' M e hM hM' he he' S hS => ?_⟩
  /-- The law at the width $m=\max(B,B')$; its conclusions are the sequents of
  $w\doteq w'$, and $\max(B,B')\le B+B'$. -/
  have key := hc w w' (max B B') M e (le_max_left _ _) (le_max_right _ _) hM hM' he he'
  exact (key S (List.mem_append.2 (mem_interface_eqSeqs_iff.1 hS))).mono_bounds le_rfl
    (polyBound_mono (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) le_rfl)

/-! ### Equal differences have equal canonical codes -/

section RepUniqueAux

variable {V : Type u} {B B' : ℕ}

/-- `repUniqueLaw` with a width `m` in place of `max B B'`: the hypotheses at the horizon
`m + 1`, the conclusions `w^± ⟺ w'^±` and `|w| ≡ₘ |w'|`. -/
@[blueprint "aux:arithimpl-slaw-repuniquelawat"
  (statement := /-- For a $B$-interface $w$, a $B'$-interface $w'$, bit sequences
    $P,N,P',N'$ and $m\in\mathbb N$: the law
    \[ \mathrm{Can}(w),\ \mathrm{Can}(w'),\ w^++N\equiv_{m+1}w^-+P,\
       w'^++N'\equiv_{m+1}w'^-+P',\ P+N'\equiv_{m+1}P'+N\ \vdash\
       w^\pm\Leftrightarrow w'^\pm,\ |w|\equiv_m|w'|. \]
    For $m=\max(B,B')$ it has the hypotheses and (up to the passage to the equality
    judgement) the conclusions of the law that equal differences have equal canonical
    codes. -/)]
def repUniqueLawAt (w : Interface V B) (w' : Interface V B') (P N P' N' : BitSeq V) (m : ℕ) :
    Law V where
  hyps := [w.canSeq, w'.canSeq] ++
    BitSeq.eqSeqs (uadd (posPart w) N) (uadd (negPart w) P) (m + 1) ++
    BitSeq.eqSeqs (uadd (posPart w') N') (uadd (negPart w') P') (m + 1) ++
    BitSeq.eqSeqs (uadd P N') (uadd P' N) (m + 1)
  concl := Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m

@[blueprint "aux:arithimpl-slaw-length-pairtrans-hyps"
  (statement := /-- The law of transitivity of difference pairs at the horizon $n$ has at
    most $4n$ hypothesis sequents. -/)]
theorem length_pairTransLaw_hyps (P N P' N' P'' N'' : BitSeq V) (n : ℕ) :
    (pairTransLaw P N P' N' P'' N'' n).hyps.length ≤ 4 * n := by
  simp only [pairTransLaw, List.length_append, BitSeq.length_eqSeqs]
  omega

end RepUniqueAux

@[blueprint "aux:arithimpl-slaw-repuniqueat-derivable"
  (statement := /-- \emph{Equal differences have equal canonical codes, at a width $m$.} For
    a $B$-interface $w$ and a $B'$-interface $w'$ of size $\le M$ and depth $\le e$,
    $m\ge B,B'$ and $(m+1,M,e)$-bounded $P,N,P',N'$: the law
    \[ \mathrm{Can}(w),\ \mathrm{Can}(w'),\ w^++N\equiv_{m+1}w^-+P,\
       w'^++N'\equiv_{m+1}w'^-+P',\ P+N'\equiv_{m+1}P'+N\ \vdash\
       w^\pm\Leftrightarrow w'^\pm,\ |w|\equiv_m|w'| \]
    is derivable with depth $e+38$ and size $c\,((m+1)(M+1))^c$. -/)]
theorem repUniqueLawAt_derivable : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (w : Interface V B)
    (w' : Interface V B') (P N P' N' : BitSeq V) (m M e : ℕ), B ≤ m → B' ≤ m → w.size ≤ M →
      w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → BitSeq.Bounded P (m + 1) M e →
      BitSeq.Bounded N (m + 1) M e → BitSeq.Bounded P' (m + 1) M e →
      BitSeq.Bounded N' (m + 1) M e →
      (repUniqueLawAt w w' P N P' N' m).Derivable (e + 38) (c * ((m + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hComm⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₂, hPT⟩ := pairTransLaw_derivable.{u}
  obtain ⟨c₃, hSU⟩ := signedUniqueLawAt_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V B B'} w w' P N P' N' m M e hBm hB'm hM hM' he he' hP hN hP' hN' =>
      Law.Derivable.of_le ?core le_rfl (hc m M)⟩
  case core =>
    /-- Notation: $\mathcal H$ is the set of the hypotheses of the law; $R$, $R'$, $E$ are its
    three equivalences (all at the horizon $m+1$). The parts of $w,w'$ and the sequences
    $P,N,P',N'$ are $(m+1,2M+2,e+2)$-bounded. -/
    let H : Set (Sequent V) := {H | H ∈ (repUniqueLawAt w w' P N P' N' m).hyps}
    have hp := bounded_parts hM he (m + 1)
    have hp' := bounded_parts hM' he' (m + 1)
    have hP₁ : BitSeq.Bounded P (m + 1) (2 * M + 2) (e + 2) := hP.mono_bdd
    have hN₁ : BitSeq.Bounded N (m + 1) (2 * M + 2) (e + 2) := hN.mono_bdd
    have hP₁' : BitSeq.Bounded P' (m + 1) (2 * M + 2) (e + 2) := hP'.mono_bdd
    have hN₁' : BitSeq.Bounded N' (m + 1) (2 * M + 2) (e + 2) := hN'.mono_bdd
    have hcb := size_depth_canSeq_le hM he
    have hcb' := size_depth_canSeq_le hM' he'
    have hcan : Derives H (e + 38) (M + 1) w.canSeq :=
      Derives.hyp_le (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ List.mem_cons_self))) (hcb.2.trans (by omega)) hcb.1
    have hcan' : Derives H (e + 38) (M + 1) w'.canSeq :=
      Derives.hyp_le (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (hcb'.2.trans (by omega)) hcb'.1
    have hR : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd (posPart w) N) (uadd (negPart w) P) (m + 1)) :=
      (DerivesEach.eqSeqs_of_hyps
        (fun _ hS => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hS)))
        (bounded_uadd hp.1 hN₁) (bounded_uadd hp.2 hP₁)).mono_depth
    have hR' : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd (posPart w') N') (uadd (negPart w') P') (m + 1)) :=
      (DerivesEach.eqSeqs_of_hyps
        (fun _ hS => List.mem_append_left _ (List.mem_append_right _ hS))
        (bounded_uadd hp'.1 hN₁') (bounded_uadd hp'.2 hP₁')).mono_depth
    have hE : DerivesEach H (e + 38) _ (BitSeq.eqSeqs (uadd P N') (uadd P' N) (m + 1)) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hS => List.mem_append_right _ hS)
        (bounded_uadd hP₁ hN₁') (bounded_uadd hP₁' hN₁)).mono_depth
    /-- Step 1: transitivity for the pairs $(w^+,w^-)$, $(P,N)$, $(P',N')$, with $R$ (right
    side commuted) and $E$: $w^++N'\equiv P'+w^-$. -/
    have a1 : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd (posPart w) N) (uadd P (negPart w)) (m + 1)) :=
      hR.eqSeqs_trans ((hComm (negPart w) P (m + 1) _ _ hp.2 hP₁).apply_nil rfl).mono_depth
    have t1 : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd (posPart w) N') (uadd P' (negPart w)) (m + 1)) :=
      (hPT (posPart w) (negPart w) P N P' N' (m + 1) _ _ hp.1 hp.2 hP₁ hN₁ hP₁' hN₁').apply
        (r := 4 * (m + 1)) (by omega) (length_pairTransLaw_hyps _ _ _ _ _ _ _) (a1.append hE)
    /-- Step 2: transitivity for the pairs $(w^+,w^-)$, $(P',N')$, $(w'^+,w'^-)$, with step 1
    and $R'$ (reversed, left side commuted): $w^++w'^-\equiv w'^++w^-$. -/
    have a2 : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd P' (negPart w')) (uadd (posPart w') N') (m + 1)) :=
      (((hComm P' (negPart w') (m + 1) _ _ hP₁' hp'.2).apply_nil rfl).mono_depth).eqSeqs_trans
        hR'.eqSeqs_symm
    have t2 : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (posPart w') (negPart w))
          (m + 1)) :=
      (hPT (posPart w) (negPart w) P' N' (posPart w') (negPart w') (m + 1) _ _ hp.1 hp.2 hP₁'
        hN₁' hp'.1 hp'.2).apply (r := 4 * (m + 1)) (by omega)
        (length_pairTransLaw_hyps _ _ _ _ _ _ _) (t1.append a2)
    /-- Step 3: commute the right side and apply uniqueness of canonical codes. -/
    have t3 : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
          (m + 1)) :=
      t2.eqSeqs_trans
        ((hComm (posPart w') (negPart w) (m + 1) _ _ hp'.1 hp.2).apply_nil rfl).mono_depth
    have final : DerivesEach H (e + 38) _
        (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
      (hSU w w' m M e hBm hB'm hM hM' he he').apply (r := 2 * m + 4) (by omega)
        (length_signedUniqueLawAt_hyps w w' m)
        ((DerivesEach.cons hcan (DerivesEach.single hcan')).append t3)
    exact final
  case hf => poly_bdd

@[blueprint "lem:arith-add-repunique-derivable"
  (statement := /-- \emph{Equal differences have equal canonical codes, in PTK.} For a
    $B$-interface $w$ and a $B'$-interface $w'$ of size $\le M$ and depth $\le e$, and bit
    sequences $P,N,P',N'$ that are $(n,M,e)$-bounded, $n=\max(B,B')+1$: the law
    \[ \mathrm{Can}(w),\ \mathrm{Can}(w'),\ w^++N\equiv_nw^-+P,\ w'^++N'\equiv_nw'^-+P',\
       P+N'\equiv_nP'+N\ \vdash\ w\doteq w' \]
    is derivable with depth $e+38$ and size $c\,((B+B'+1)(M+1))^c$. -/)]
theorem repUniqueLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (w : Interface V B)
    (w' : Interface V B') (P N P' N' : BitSeq V) (M e : ℕ), w.size ≤ M → w'.size ≤ M →
      w.depth ≤ e → w'.depth ≤ e → BitSeq.Bounded P (max B B' + 1) M e →
      BitSeq.Bounded N (max B B' + 1) M e → BitSeq.Bounded P' (max B B' + 1) M e →
      BitSeq.Bounded N' (max B B' + 1) M e →
      (repUniqueLaw w w' P N P' N').Derivable (e + 38) (c * ((B + B' + 1) * (M + 1)) ^ c) := by
  obtain ⟨c, hc⟩ := repUniqueLawAt_derivable.{u}
  refine ⟨c, fun {V B B'} w w' P N P' N' M e hM hM' he he' hP hN hP' hN' S hS => ?_⟩
  /-- The law at the width $m=\max(B,B')$; its conclusions are the sequents of
  $w\doteq w'$, and $\max(B,B')\le B+B'$. -/
  have key := hc w w' P N P' N' (max B B') M e (le_max_left _ _) (le_max_right _ _) hM hM' he
    he' hP hN hP' hN'
  exact (key S (List.mem_append.2 (mem_interface_eqSeqs_iff.1 hS))).mono_bounds le_rfl
    (polyBound_mono (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) le_rfl)

end ArithImpl

end TC0SubExp
