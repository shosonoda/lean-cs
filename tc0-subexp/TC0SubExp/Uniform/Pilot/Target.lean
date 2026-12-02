import TC0SubExp.Uniform.Defs

/-!
# The encodings of the uniformity theorem are injective (stage U1a, part D)

Theorem module for `TC0SubExp/Uniform/Defs.lean` (the statement `UniformMainTheorem`). The
statement is only as good as its encodings; this file proves the facts that make them honest:

* `encCNF_injective`: the input word determines the number of declared variables and the CNF;
* `encProof_injective`: the output word determines the list of lines;
* `length_encCNF_le`, `le_length_encCNF`: the word of a CNF has more than `|F|` and at most
  `(|F| + 2) ^ 2` tokens (`|F| = F.encLength`), so "polynomial in the length of the input word"
  and "polynomial in `|F|`" are the same;
* `size_le_length_encProof`: the word of a list of lines has at least as many tokens as the
  list has symbols, so a bound on the length of the output word bounds the size of the proof.

The proofs are unique readability arguments: a word of the form "encoding followed by anything"
determines the encoded object and the rest (`encNat_append_inj`, `encFormula_append_inj`, …).
-/

namespace TC0SubExp

namespace Uniform

open Formula

/-! ### Tokens and bits -/

theorem Tok.length_bits (t : Tok) : t.bits.length = 4 := by cases t <;> rfl

theorem Tok.bits_injective : Function.Injective Tok.bits := by
  intro a b
  cases a <;> cases b <;> decide

theorem Tok.digit_injective : Function.Injective Tok.digit := by
  intro a b
  cases a <;> cases b <;> decide

@[simp] theorem bitsOf_nil : bitsOf [] = [] := rfl

@[simp] theorem bitsOf_cons (t : Tok) (w : List Tok) : bitsOf (t :: w) = t.bits ++ bitsOf w := by
  simp [bitsOf]

@[simp] theorem bitsOf_append (w w' : List Tok) : bitsOf (w ++ w') = bitsOf w ++ bitsOf w' := by
  simp [bitsOf]

/-- Four bits per token. -/
@[simp] theorem length_bitsOf (w : List Tok) : (bitsOf w).length = 4 * w.length := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [bitsOf_cons, List.length_append, ih, Tok.length_bits, List.length_cons]
    omega

/-- The word of bits determines the word of tokens. -/
theorem bitsOf_injective : Function.Injective bitsOf := by
  intro w
  induction w with
  | nil =>
    intro w' h
    have h' := congrArg List.length h
    rw [length_bitsOf, length_bitsOf, List.length_nil] at h'
    exact (List.length_eq_zero_iff.1 (by omega)).symm
  | cons t w ih =>
    intro w' h
    cases w' with
    | nil =>
      have h' := congrArg List.length h
      rw [length_bitsOf, length_bitsOf, List.length_nil, List.length_cons] at h'
      omega
    | cons t' w' =>
      rw [bitsOf_cons, bitsOf_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [Tok.length_bits, Tok.length_bits])
      rw [Tok.bits_injective h1, ih h2]

/-! ### Numbers -/

/-- The binary digits determine the number. -/
theorem foldr_bit_bits (k : ℕ) : (Nat.bits k).foldr Nat.bit 0 = k := by
  induction k using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

theorem bits_injective : Function.Injective Nat.bits := fun a b h => by
  rw [← foldr_bit_bits a, h, foldr_bit_bits]

/-- A word of digits followed by `stop` determines the digits and the rest. -/
theorem digits_append_inj : ∀ (l l' : List Bool) (r r' : List Tok),
    l.map Tok.digit ++ Tok.stop :: r = l'.map Tok.digit ++ Tok.stop :: r' → l = l' ∧ r = r'
  | [], [], r, r' => by simp
  | [], b :: l', r, r' => by cases b <;> simp [Tok.digit]
  | b :: l, [], r, r' => by cases b <;> simp [Tok.digit]
  | b :: l, b' :: l', r, r' => by
    intro h
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := digits_append_inj l l' r r' h.2
    exact ⟨by rw [Tok.digit_injective h.1], rfl⟩

/-- **Numbers are uniquely readable**: the word of a number followed by anything determines the
number and the rest. -/
theorem encNat_append_inj (a b : ℕ) (r r' : List Tok) (h : encNat a ++ r = encNat b ++ r') :
    a = b ∧ r = r' := by
  simp only [encNat, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := digits_append_inj _ _ _ _ h
  exact ⟨bits_injective h1, h2⟩

/-- The word of a number begins with a digit or with `stop`. -/
theorem encNat_head (k : ℕ) (r : List Tok) :
    ∃ t s, encNat k ++ r = t :: s ∧ (t = Tok.zero ∨ t = Tok.one ∨ t = Tok.stop) := by
  unfold encNat
  cases Nat.bits k with
  | nil => exact ⟨_, _, rfl, Or.inr (Or.inr rfl)⟩
  | cons b l => cases b <;> exact ⟨_, _, rfl, by simp [Tok.digit]⟩

/-- The word of `k` has one token per binary digit, and `stop`. -/
theorem length_encNat (k : ℕ) : (encNat k).length = Nat.size k + 1 := by
  rw [encNat, List.length_append, List.length_map, Nat.size_eq_bits_len]
  rfl

theorem length_encNat_le {k n : ℕ} (h : k < n) : (encNat k).length ≤ n + 1 := by
  rw [length_encNat]
  have : Nat.size k ≤ n := Nat.size_le.2 (h.trans Nat.lt_two_pow_self)
  omega

/-! ### The input word -/

section CNF

variable {n : ℕ}

/-- Literals are uniquely readable. -/
theorem encLit_append_inj (l l' : Lit n) (r r' : List Tok)
    (h : encLit l ++ r = encLit l' ++ r') : l = l' ∧ r = r' := by
  simp only [encLit, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := encNat_append_inj _ _ _ _ h
  simp only [List.cons.injEq] at h2
  exact ⟨Prod.ext (Fin.ext h1) (Tok.digit_injective h2.1), h2.2⟩

/-- The word of a literal does not begin with `line`. -/
theorem encLit_ne_line (l : Lit n) (r r' : List Tok) : encLit l ++ r ≠ Tok.line :: r' := by
  intro h
  rw [encLit, List.append_assoc] at h
  obtain ⟨t, s, hts, ht⟩ := encNat_head l.1.val ([Tok.digit l.2] ++ r)
  rw [hts] at h
  obtain rfl : t = Tok.line := (List.cons.inj h).1
  simp at ht

/-- The literals of a clause, followed by `line`, determine the clause and the rest. -/
theorem lits_append_inj : ∀ (C C' : Clause n) (r r' : List Tok),
    C.flatMap encLit ++ Tok.line :: r = C'.flatMap encLit ++ Tok.line :: r' → C = C' ∧ r = r'
  | [], [], r, r' => by simp
  | [], l :: C', r, r' => by
    intro h
    rw [List.flatMap_cons, List.append_assoc] at h
    exact absurd h.symm (encLit_ne_line l _ _)
  | l :: C, [], r, r' => by
    intro h
    rw [List.flatMap_cons, List.append_assoc] at h
    exact absurd h (encLit_ne_line l _ _)
  | l :: C, l' :: C', r, r' => by
    intro h
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := encLit_append_inj _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := lits_append_inj C C' r r' h2
    exact ⟨rfl, rfl⟩

/-- The words of the clauses determine the list of clauses. -/
theorem clauses_inj : ∀ (F F' : CNF n), F.flatMap encClause = F'.flatMap encClause → F = F'
  | [], [] => fun _ => rfl
  | [], C :: F' => by simp [encClause]
  | C :: F, [] => by simp [encClause]
  | C :: F, C' :: F' => by
    intro h
    simp only [List.flatMap_cons, encClause, List.append_assoc, List.singleton_append] at h
    obtain ⟨rfl, h2⟩ := lits_append_inj _ _ _ _ h
    rw [clauses_inj F F' h2]

end CNF

/-- The number of declared variables in unary, followed by `stop`, determines the number and
the rest. -/
theorem replicate_one_append_inj : ∀ (n m : ℕ) (r r' : List Tok),
    List.replicate n Tok.one ++ Tok.stop :: r = List.replicate m Tok.one ++ Tok.stop :: r' →
      n = m ∧ r = r'
  | 0, 0, r, r' => by simp
  | 0, m + 1, r, r' => by simp [List.replicate_succ]
  | n + 1, 0, r, r' => by simp [List.replicate_succ]
  | n + 1, m + 1, r, r' => by
    intro h
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := replicate_one_append_inj n m r r' h
    exact ⟨rfl, rfl⟩

/-- **The input word determines the CNF**, including its number of declared variables. -/
@[blueprint "uni:enc-cnf-injective"
  (statement := /-- The input word determines the formula: if two CNFs, on $n$ and on $m$
    declared variables, have the same input word, then $n=m$ and the two CNFs are equal (as
    lists of clauses, each clause a list of literals). -/)]
theorem encCNF_injective :
    Function.Injective (fun p : (n : ℕ) × CNF n => encCNF p.2) := by
  rintro ⟨n, F⟩ ⟨m, G⟩ h
  have h' := bitsOf_injective h
  simp only [List.append_assoc, List.singleton_append] at h'
  obtain ⟨rfl, h2⟩ := replicate_one_append_inj _ _ _ _ h'
  rw [clauses_inj F G h2]

/-- The same for a fixed number of declared variables. -/
theorem encCNF_inj {n : ℕ} {F G : CNF n} (h : encCNF F = encCNF G) : F = G := by
  have := encCNF_injective (a₁ := ⟨n, F⟩) (a₂ := ⟨n, G⟩) h
  simpa using this

/-! ### The output word -/

section Proof

variable {n : ℕ}

/-- The word of a formula begins with `var`, `neg` or `thr`. -/
theorem encFormula_head (A : Formula (Fin n)) :
    ∃ t s, encFormula A = t :: s ∧ (t = Tok.var ∨ t = Tok.neg ∨ t = Tok.thr) := by
  cases A with
  | var v => exact ⟨_, _, by rw [encFormula], Or.inl rfl⟩
  | neg A => exact ⟨_, _, by rw [encFormula], Or.inr (Or.inl rfl)⟩
  | thr j As => exact ⟨_, _, by rw [encFormula], Or.inr (Or.inr rfl)⟩

/-- The tokens that end a list of formulas: `close`, `arrow`, `line`. -/
abbrev IsEnd (t : Tok) : Prop := t ≠ Tok.var ∧ t ≠ Tok.neg ∧ t ≠ Tok.thr

theorem encFormula_ne_end (A : Formula (Fin n)) {t : Tok} (ht : IsEnd t) (r r' : List Tok) :
    encFormula A ++ r ≠ t :: r' := by
  intro h
  obtain ⟨t', s, hts, ht'⟩ := encFormula_head A
  rw [hts] at h
  obtain rfl : t' = t := (List.cons.inj h).1
  rcases ht' with rfl | rfl | rfl
  · exact ht.1 rfl
  · exact ht.2.1 rfl
  · exact ht.2.2 rfl

mutual
/-- **Formulas are uniquely readable**: the word of a formula followed by anything determines
the formula and the rest. -/
@[blueprint "uni:enc-formula-unique-readability"
  (statement := /-- The words of formulas are uniquely readable: if the word of $A$ followed
    by a word $r$ equals the word of $B$ followed by a word $r'$, then $A=B$ and $r=r'$. The
    same holds for the words of numbers, of literals and of sequents, and for a list of
    formulas followed by one of the tokens \texttt{close}, \texttt{arrow}, \texttt{line}. -/)]
theorem encFormula_append_inj : ∀ (A B : Formula (Fin n)) (r r' : List Tok),
    encFormula A ++ r = encFormula B ++ r' → A = B ∧ r = r'
  | .var v, B, r, r' => by
    cases B with
    | var w =>
      intro h
      simp only [encFormula, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := encNat_append_inj _ _ _ _ h
      exact ⟨by rw [Fin.ext h1], h2⟩
    | _ => simp [encFormula]
  | .neg A, B, r, r' => by
    cases B with
    | neg B =>
      intro h
      simp only [encFormula, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := encFormula_append_inj A B r r' h
      exact ⟨rfl, rfl⟩
    | _ => simp [encFormula]
  | .thr j As, B, r, r' => by
    cases B with
    | thr k Bs =>
      intro h
      simp only [encFormula, List.cons_append, List.cons.injEq, true_and, List.append_assoc]
        at h
      obtain ⟨rfl, h2⟩ := encNat_append_inj _ _ _ _ h
      simp only [List.cons.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := encFormulas_append_inj As Bs Tok.close r r' (by decide) h2
      exact ⟨rfl, rfl⟩
    | _ => simp [encFormula]
/-- A list of formulas followed by an end token determines the list and the rest. -/
theorem encFormulas_append_inj : ∀ (As Bs : List (Formula (Fin n))) (t : Tok) (r r' : List Tok),
    IsEnd t → encFormulas As ++ t :: r = encFormulas Bs ++ t :: r' → As = Bs ∧ r = r'
  | [], [], t, r, r' => by simp [encFormulas]
  | [], B :: Bs, t, r, r' => by
    intro ht h
    rw [encFormulas, encFormulas, List.nil_append, List.append_assoc] at h
    exact absurd h.symm (encFormula_ne_end B ht _ _)
  | A :: As, [], t, r, r' => by
    intro ht h
    rw [encFormulas, encFormulas, List.nil_append, List.append_assoc] at h
    exact absurd h (encFormula_ne_end A ht _ _)
  | A :: As, B :: Bs, t, r, r' => by
    intro ht h
    rw [encFormulas, encFormulas, List.append_assoc, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := encFormula_append_inj A B _ _ h
    obtain ⟨rfl, rfl⟩ := encFormulas_append_inj As Bs t r r' ht h2
    exact ⟨rfl, rfl⟩
end

/-- Sequents are uniquely readable. -/
theorem encSequent_append_inj (S S' : Sequent (Fin n)) (r r' : List Tok)
    (h : encSequent S ++ r = encSequent S' ++ r') : S = S' ∧ r = r' := by
  obtain ⟨Γ, Δ⟩ := S
  obtain ⟨Γ', Δ'⟩ := S'
  simp only [encSequent, List.append_assoc, List.cons_append] at h
  obtain ⟨rfl, h2⟩ := encFormulas_append_inj Γ Γ' Tok.arrow _ _ (by decide) h
  obtain ⟨rfl, rfl⟩ := encFormulas_append_inj Δ Δ' Tok.line _ _ (by decide) h2
  exact ⟨rfl, rfl⟩

theorem encSequent_ne_nil (S : Sequent (Fin n)) : encSequent S ≠ [] := by
  simp [encSequent]

/-- The words of the lines determine the list of lines. -/
theorem sequents_inj : ∀ (π π' : PTK.Derivation (Fin n)),
    π.flatMap encSequent = π'.flatMap encSequent → π = π'
  | [], [] => fun _ => rfl
  | [], S :: π' => by simp [encSequent_ne_nil]
  | S :: π, [] => by simp [encSequent_ne_nil]
  | S :: π, S' :: π' => by
    intro h
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨rfl, h2⟩ := encSequent_append_inj _ _ _ _ h
    rw [sequents_inj π π' h2]

/-- **The output word determines the list of lines.** -/
@[blueprint "uni:enc-proof-injective"
  (statement := /-- The output word determines the proof: two lists of sequents over the
    variables $x_0,\dots,x_{n-1}$ with the same output word are equal. -/)]
theorem encProof_injective : Function.Injective (encProof (n := n)) := fun π π' h =>
  sequents_inj π π' (bitsOf_injective h)

end Proof

/-! ### Lengths -/

section Lengths

variable {n : ℕ}

theorem length_encLit_le (l : Lit n) : (encLit l).length ≤ n + 2 := by
  have := length_encNat_le l.1.isLt
  rw [encLit, List.length_append, List.length_singleton]
  omega

theorem one_le_length_encLit (l : Lit n) : 1 ≤ (encLit l).length := by
  rw [encLit, List.length_append, List.length_singleton]
  omega

theorem length_lits_le (C : Clause n) : (C.flatMap encLit).length ≤ C.length * (n + 2) := by
  induction C with
  | nil => simp
  | cons l C ih =>
    have := length_encLit_le l
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem le_length_lits (C : Clause n) : C.length ≤ (C.flatMap encLit).length := by
  induction C with
  | nil => simp
  | cons l C ih =>
    have := one_le_length_encLit l
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem length_clauses_le (F : CNF n) :
    (F.flatMap encClause).length ≤ F.numLits * (n + 2) + F.length := by
  induction F with
  | nil => simp
  | cons C F ih =>
    have h := length_lits_le C
    have e : CNF.numLits (C :: F) = C.length + CNF.numLits F := by
      simp [CNF.numLits, Clause.width]
    rw [List.flatMap_cons, List.length_append, List.length_cons, e, Nat.add_mul, encClause,
      List.length_append, List.length_singleton]
    omega

theorem le_length_clauses (F : CNF n) :
    F.numLits + F.length ≤ (F.flatMap encClause).length := by
  induction F with
  | nil => simp [CNF.numLits]
  | cons C F ih =>
    have h := le_length_lits C
    have e : CNF.numLits (C :: F) = C.length + CNF.numLits F := by
      simp [CNF.numLits, Clause.width]
    rw [List.flatMap_cons, List.length_append, List.length_cons, e, encClause,
      List.length_append, List.length_singleton]
    omega

/-- The number of tokens of the input word. -/
theorem length_encCNF (F : CNF n) :
    (encCNF F).length = 4 * (n + 1 + (F.flatMap encClause).length) := by
  rw [encCNF, length_bitsOf, List.length_append, List.length_append, List.length_replicate,
    List.length_singleton]

/-- **The input word is at most quadratic in `|F|`**: at most `(|F| + 2) ^ 2` tokens. -/
@[blueprint "uni:length-enc-cnf-le"
  (statement := /-- The input word of a CNF $F$ has more than $|F|$ and at most $(|F|+2)^2$
    tokens, that is, between $4(|F|+1)$ and $4(|F|+2)^2$ bits, where $|F|$ is the encoding
    length of $F$ (declared variables, clauses and literal occurrences). -/)]
theorem length_encCNF_le (F : CNF n) : (encCNF F).length ≤ 4 * (F.encLength + 2) ^ 2 := by
  have h := length_clauses_le F
  rw [length_encCNF, CNF.encLength, CNF.numVars, CNF.numClauses]
  refine Nat.mul_le_mul_left 4 ?_
  nlinarith [Nat.zero_le (F.numLits * (F.length + F.numLits)), Nat.zero_le F.length,
    Nat.zero_le n, Nat.zero_le F.numLits]

/-- The input word has more than `|F|` tokens. -/
theorem le_length_encCNF (F : CNF n) : 4 * (F.encLength + 1) ≤ (encCNF F).length := by
  have h := le_length_clauses F
  rw [length_encCNF, CNF.encLength, CNF.numVars, CNF.numClauses]
  omega

mutual
theorem size_le_length_encFormula : ∀ A : Formula (Fin n), A.size ≤ (encFormula A).length
  | .var v => by rw [Formula.size, encFormula, List.length_cons]; omega
  | .neg A => by
    have := size_le_length_encFormula A
    rw [Formula.size, encFormula, List.length_cons]
    omega
  | .thr j As => by
    have := sizeList_le_length_encFormulas As
    simp only [Formula.size, encFormula, List.length_cons, List.length_append]
    omega
theorem sizeList_le_length_encFormulas :
    ∀ As : List (Formula (Fin n)), sizeList As ≤ (encFormulas As).length
  | [] => by simp [sizeList]
  | A :: As => by
    have h1 := size_le_length_encFormula A
    have h2 := sizeList_le_length_encFormulas As
    rw [sizeList, encFormulas, List.length_append]
    omega
end

theorem size_le_length_encSequent (S : Sequent (Fin n)) : S.size ≤ (encSequent S).length := by
  have h1 := sizeList_le_length_encFormulas S.ante
  have h2 := sizeList_le_length_encFormulas S.succ
  simp only [Sequent.size, encSequent, List.length_append, List.length_cons]
  omega

/-- **The output word is at least as long as the proof is large**: four bits for every symbol
counted by `PTK.Derivation.size`. -/
@[blueprint "uni:size-le-length-enc-proof"
  (statement := /-- For a list $\pi$ of sequents, $4\,|\pi|$ is at most the length of the
    output word of $\pi$ in bits, where $|\pi|$ is the size of $\pi$ (the number of symbol
    occurrences). So a bound on the number of steps of a machine that writes the word of a
    refutation bounds the size of the refutation. -/)]
theorem size_le_length_encProof (π : PTK.Derivation (Fin n)) :
    4 * PTK.Derivation.size π ≤ (encProof π).length := by
  rw [encProof, length_bitsOf]
  refine Nat.mul_le_mul_left 4 ?_
  induction π with
  | nil => simp
  | cons S π ih =>
    have := size_le_length_encSequent S
    rw [PTK.Derivation.size_cons, List.flatMap_cons, List.length_append]
    omega

end Lengths

end Uniform

end TC0SubExp
