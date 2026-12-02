import TC0SubExp.ArithImpl.AddLawsUnsigned

/-!
# PTK derivations for subtraction and comparison

Theorem module: the derivability statements of the laws of the unsigned layer of
`TC0SubExp.ArithImpl.AddLawDefs` that concern the difference `usub` and the comparison `ult`:
`ultZeroLaw`, `ultAsymmLaw`, `usubAddLaw` (`(X - Y) + Y = X`, with the exact overflow
condition), `ultNonzeroLaw`. The form of the statements and the method are those of
`TC0SubExp.ArithImpl.AddLawsUnsigned` (the recipe is in the module docstring of
`TC0SubExp.ArithImpl.LawCalc`): each law is one unrolled induction over the bit positions
(`PTK.DerivesEach.of_invariant`) whose step is an instance of a valid law over at most six
abstract atoms; the borrows are seen only through the borrow recurrence
(`borrowRec_derivesEach`: the carry recurrence of `bnot X`, `Y`).

Each law is preceded by its auxiliary lemmas, of three kinds: (i) validity of the abstract step
laws (`…Law_valid`, by `decide`), (ii) sizes and depths (`…_atoms`, `…_bdd`), (iii)
identifications of instances (`…Law_subst`, by `rfl`). The main proofs contain the assembly of
the derivation only; their size functions are inferred (`PolyBdd.elim`, `poly_bdd`). The file
has no `sorry`.

| Law | Invariant at position `i` | Depth of the derivation |
| --- | --- | --- |
| `ultZeroLaw` | `B_i(X,Y) ⟹` | `e + 13` |
| `ultAsymmLaw` | `B_i(X,Y), B_i(Y,X) ⟹` | `e + 13` |
| `usubAddLaw` | `C_i(X-Y,Y) ⟺ B_i(X,Y)` | `e + 21` |
| `ultNonzeroLaw` | `B_i(X,Y) ⟹ (Y-X)_0,…,(Y-X)_{i-1}` and the same for `B_i(Y,X)` | `e + 13` |

The succedents of the last invariant grow with the position: its step is a schema over six
atoms followed by two cuts with the lines of the invariant (`ultNonzero_cut`).

Trichotomy, transitivity and monotonicity of the order are **not** needed for the addition
package: the signed operations are defined through normal forms of difference pairs, and the
only comparison in a derivation is the case distinction on the sign bit `P <ₙ N` of a normal
form. They will be needed for the magnitude bounds of iterated addition (`A5`) and for the
reduction modulo a constant (`A7`), and are proved by the same unrolled inductions.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### Nothing is below zero -/

section UltZero

variable {V : Type u}

/-- The step of the zero law of the order: from the borrow recurrence
`b' ⟺ maj(¬x, y, b)`, the hypothesis `y ⟹` and the invariant `b ⟹` conclude `b' ⟹`. -/
@[blueprint "aux:arithimpl-olaw-ultzerosteplaw"
  (statement := /-- The law $b'\Leftrightarrow\mathrm{maj}(\neg x,y,b),\ (y\Rightarrow),\
    (b\Rightarrow)\vdash(b'\Rightarrow)$ over four formulas ($x,y$: the bits at position $i$;
    $b,b'$: the borrows into $i$ and $i+1$). -/)]
def ultZeroStepLaw (x y b b' : Formula V) : Law V where
  hyps := Formula.iffSeqs b' (maj3 (neg x) y b) ++ [[y] ⟹ [], [b] ⟹ []]
  concl := [[b'] ⟹ []]

/-! #### (i) Validity -/

@[blueprint "aux:arithimpl-olaw-ultzerosteplaw-valid"
  (statement := /-- The step law of the zero law of the order is valid over four atoms. -/)]
theorem ultZeroStepLaw_valid :
    (ultZeroStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) Instances -/

@[blueprint "aux:arithimpl-olaw-ultzerosteplaw-subst"
  (statement := /-- The step law of the zero law of the order at the formulas $x,y,b,b'$ is the
    instance of the abstract law under the substitution of these formulas for the atoms
    $0,\dots,3$. -/)]
theorem ultZeroStepLaw_subst (x y b b' : Formula V) :
    (ultZeroStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![x, y, b, b'] =
      ultZeroStepLaw x y b b' := rfl

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-olaw-ultzerostep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the four formulas $X_i$, $Y_i$,
    $B_i(X,Y)$, $B_{i+1}(X,Y)$ have size $\le M+\mathrm{carrySize}(n,M+1)$ and depth
    $\le e+4$. -/)]
theorem ultZeroStep_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, borrow X Y i, borrow X Y (i + 1)] v).size ≤ M + carrySize n (M + 1) ∧
      (![X i, Y i, borrow X Y i, borrow X Y (i + 1)] v).depth ≤ e + 4 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_borrow_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_borrow_le hX hY hi)) bdd_vecEmpty

@[blueprint "aux:arithimpl-olaw-ultzeroinv-bdd"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i\le n$: the sequent
    $B_i(X,Y)\Rightarrow$ has depth $\le e+4$ and size $\le\mathrm{carrySize}(n,M+1)+1$. -/)]
theorem ultZeroInv_bdd {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i ≤ n) :
    ∀ P ∈ [[borrow X Y i] ⟹ ([] : List (Formula V))],
      P.depth ≤ e + 4 ∧ P.size ≤ carrySize n (M + 1) + 1 := by
  intro P hP
  have h := size_depth_borrow_le hX hY hi
  rw [List.mem_singleton.1 hP]
  exact ⟨by bit_arith, by bit_arith⟩

end UltZero

@[blueprint "lem:arith-add-ultzero-derivable"
  (statement := /-- \emph{Nothing is below zero, in PTK:}
    $Y\equiv_n\underline0\vdash\bigl((X<_nY)\Rightarrow\bigr)$ is derivable with depth $e+14$
    and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem ultZeroLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      (ultZeroLaw X Y n).Derivable (e + 14) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := borrowRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $B_i=B_i(X,Y)$. The invariant at position $i$ is the sequent
    $\mathrm{Inv}_i=(B_i\Rightarrow)$. The derivation has depth $e+13$ (the borrow
    recurrence). -/
    let H : Set (Sequent V) := {H | H ∈ (ultZeroLaw X Y n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i => [[borrow X Y i] ⟹ []]
    /-- The hypotheses $Y_i\Rightarrow$ of the law, and the lines of the invariants. -/
    have hY0 : ∀ k, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 14) _
        (BitSeq.zeroSeqs Y 0 n) := fun k =>
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl hP) (fun i _ hb => hY i hb)).mono_depth
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 14) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) hik
        (fun P hP => (ultZeroInv_bdd hX hY (hik.trans hk) P hP).1)
        (fun P hP => (ultZeroInv_bdd hX hY (hik.trans hk) P hP).2)).mono_depth
    /-- Base: $B_0$ is the empty disjunction. -/
    have h0 : DerivesEach H (e + 14) _ (Inv 0) :=
      DerivesEach.single (borrow_zero_derives X Y (by omega))
    /-- Step ($i<n$): the step law at $x=X_i$, $y=Y_i$, $b=B_i$, $b'=B_{i+1}$; its hypotheses
    are the borrow recurrence at $i$, the hypothesis $Y_i\Rightarrow$ of the law and the line
    of $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 14) _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ ultZeroStepLaw_valid (k := 4) (by decide) _
        (ultZeroStepLaw_subst (X i) (Y i) (borrow X Y i) (borrow X Y (i + 1)))
        (ultZeroStep_atoms hX hY hi) (by omega)
        ((hR _ X Y n M e i hX hY hi).mono_depth.append
          (DerivesEach.cons ((hY0 i).zeroSeqs_bit (Nat.zero_le i) hi) (hline i i le_rfl hi.le)))
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ with one sequent per invariant;
    the conclusion is the line of $\mathrm{Inv}_n$. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
      (hline n n le_rfl le_rfl)
  case hf => poly_bdd

/-! ### Asymmetry -/

section UltAsymm

variable {V : Type u}

/-- The step of asymmetry: from the two borrow recurrences `b' ⟺ maj(¬x, y, b)`,
`b₂' ⟺ maj(¬y, x, b₂)` and the invariant `b, b₂ ⟹` conclude `b', b₂' ⟹`. -/
@[blueprint "aux:arithimpl-olaw-ultasymmsteplaw"
  (statement := /-- The law $b'\Leftrightarrow\mathrm{maj}(\neg x,y,b),\
    b_2'\Leftrightarrow\mathrm{maj}(\neg y,x,b_2),\ (b,b_2\Rightarrow)\vdash
    (b',b_2'\Rightarrow)$ over six formulas ($x,y$: the bits at position $i$; $b,b_2$: the
    borrows of $X-Y$ and of $Y-X$ into $i$; $b',b_2'$: the borrows into $i+1$). -/)]
def ultAsymmStepLaw (x y b b₂ b' b₂' : Formula V) : Law V where
  hyps := Formula.iffSeqs b' (maj3 (neg x) y b) ++ Formula.iffSeqs b₂' (maj3 (neg y) x b₂) ++
    [[b, b₂] ⟹ []]
  concl := [[b', b₂'] ⟹ []]

/-! #### (i) Validity -/

@[blueprint "aux:arithimpl-olaw-ultasymmsteplaw-valid"
  (statement := /-- The step law of asymmetry is valid over six atoms. -/)]
theorem ultAsymmStepLaw_valid :
    (ultAsymmStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) Instances -/

@[blueprint "aux:arithimpl-olaw-ultasymmsteplaw-subst"
  (statement := /-- The step law of asymmetry at the formulas $x,y,b,b_2,b',b_2'$ is the
    instance of the abstract law under the substitution of these formulas for the atoms
    $0,\dots,5$. -/)]
theorem ultAsymmStepLaw_subst (x y b b₂ b' b₂' : Formula V) :
    (ultAsymmStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).subst
      ![x, y, b, b₂, b', b₂'] = ultAsymmStepLaw x y b b₂ b' b₂' := rfl

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-olaw-borrowpair-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the six formulas $X_i$, $Y_i$,
    $B_i(X,Y)$, $B_i(Y,X)$, $B_{i+1}(X,Y)$, $B_{i+1}(Y,X)$ have size
    $\le M+\mathrm{carrySize}(n,M+1)$ and depth $\le e+4$. -/)]
theorem borrowPair_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, borrow X Y i, borrow Y X i, borrow X Y (i + 1),
          borrow Y X (i + 1)] v).size ≤ M + carrySize n (M + 1) ∧
      (![X i, Y i, borrow X Y i, borrow Y X i, borrow X Y (i + 1),
          borrow Y X (i + 1)] v).depth ≤ e + 4 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_borrow_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_borrow_le hY hX hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_borrow_le hX hY hi)) <|
    bdd_vecCons (bdd_mono (size_depth_borrow_le hY hX hi)) bdd_vecEmpty

@[blueprint "aux:arithimpl-olaw-ultasymminv-bdd"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i\le n$: the sequent
    $B_i(X,Y),B_i(Y,X)\Rightarrow$ has depth $\le e+4$ and size
    $\le2\,\mathrm{carrySize}(n,M+1)+1$. -/)]
theorem ultAsymmInv_bdd {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i ≤ n) :
    ∀ P ∈ [[borrow X Y i, borrow Y X i] ⟹ ([] : List (Formula V))],
      P.depth ≤ e + 4 ∧ P.size ≤ 2 * carrySize n (M + 1) + 1 := by
  intro P hP
  have h₁ := size_depth_borrow_le hX hY hi
  have h₂ := size_depth_borrow_le hY hX hi
  rw [List.mem_singleton.1 hP]
  exact ⟨by bit_arith, by bit_arith⟩

end UltAsymm

@[blueprint "lem:arith-add-ultasymm-derivable"
  (statement := /-- \emph{Asymmetry of the order in PTK:}
    $\vdash\bigl((X<_nY),(Y<_nX)\Rightarrow\bigr)$ is derivable with depth $e+14$ and size
    $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem ultAsymmLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      (ultAsymmLaw X Y n).Derivable (e + 14) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := borrowRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $B_i=B_i(X,Y)$, $B'_i=B_i(Y,X)$. The invariant at position $i$ is the
    sequent $\mathrm{Inv}_i=(B_i,B'_i\Rightarrow)$. The derivation has depth $e+13$ (the
    borrow recurrence). -/
    let H : Set (Sequent V) := {H | H ∈ (ultAsymmLaw X Y n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i => [[borrow X Y i, borrow Y X i] ⟹ []]
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 14) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) hik
        (fun P hP => (ultAsymmInv_bdd hX hY (hik.trans hk) P hP).1)
        (fun P hP => (ultAsymmInv_bdd hX hY (hik.trans hk) P hP).2)).mono_depth
    /-- Base: $B_0$ is the empty disjunction; weakening. -/
    have h0 : DerivesEach H (e + 14) _ (Inv 0) :=
      DerivesEach.single ((borrow_zero_derives X Y (by omega)).weaken_le
        (Γ' := [borrow X Y 0, borrow Y X 0]) (Δ' := []) (L := 2 * carrySize n (M + 1) + 1)
        (by simp) (List.Subset.refl _)
        ((ultAsymmInv_bdd hX hY (Nat.zero_le n) _ (List.mem_singleton_self _)).1.trans
          (by omega))
        (ultAsymmInv_bdd hX hY (Nat.zero_le n) _ (List.mem_singleton_self _)).2)
    /-- Step ($i<n$): the step law at $x=X_i$, $y=Y_i$, $b=B_i$, $b_2=B'_i$, $b'=B_{i+1}$,
    $b_2'=B'_{i+1}$; its hypotheses are the borrow recurrences of $X,Y$ and of $Y,X$ at $i$
    and the line of $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 14) _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ ultAsymmStepLaw_valid (k := 4) (by decide) _
        (ultAsymmStepLaw_subst (X i) (Y i) (borrow X Y i) (borrow Y X i) (borrow X Y (i + 1))
          (borrow Y X (i + 1)))
        (borrowPair_atoms hX hY hi) (by omega)
        (((hR _ X Y n M e i hX hY hi).mono_depth.append
          (hR _ Y X n M e i hY hX hi).mono_depth).append (hline i i le_rfl hi.le))
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ with one sequent per invariant;
    the conclusion is the line of $\mathrm{Inv}_n$. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
      (hline n n le_rfl le_rfl)
  case hf => poly_bdd

/-! ### Subtraction and addition -/

section USubAdd

variable {V : Type u}

/-- The step of `(X - Y) + Y = X`: from the borrow recurrence `b' ⟺ maj(¬x, y, b)`, the carry
recurrence `c' ⟺ maj(d, y, c)` of `(X - Y) + Y` with the bit `d = x ⊕ y ⊕ b` of the
difference, and the invariant `c ⟺ b` conclude the invariant `c' ⟺ b'` at the next position. -/
@[blueprint "aux:arithimpl-olaw-usubaddsteplaw"
  (statement := /-- The law $b'\Leftrightarrow\mathrm{maj}(\neg x,y,b),\
    c'\Leftrightarrow\mathrm{maj}(x\oplus y\oplus b,\,y,\,c),\ c\Leftrightarrow b\vdash
    c'\Leftrightarrow b'$ over six formulas ($x,y$: the bits at position $i$; $b,b'$: the
    borrows of $X-Y$ into $i$ and $i+1$; $c,c'$: the carries of $(X-Y)+Y$ into $i$ and
    $i+1$). -/)]
def usubAddStepLaw (x y b c b' c' : Formula V) : Law V where
  hyps := Formula.iffSeqs b' (maj3 (neg x) y b) ++
    Formula.iffSeqs c' (maj3 (xor3 x y b) y c) ++ Formula.iffSeqs c b
  concl := Formula.iffSeqs c' b'

/-- The bits of `(X - Y) + Y` at one position: from `c ⟺ b` conclude
`(x ⊕ y ⊕ b) ⊕ y ⊕ c ⟺ x`. -/
@[blueprint "aux:arithimpl-olaw-usubaddbitlaw"
  (statement := /-- The law $c\Leftrightarrow b\vdash(x\oplus y\oplus b)\oplus y\oplus c
    \Leftrightarrow x$ over four formulas. -/)]
def usubAddBitLaw (x y b c : Formula V) : Law V where
  hyps := Formula.iffSeqs c b
  concl := Formula.iffSeqs (xor3 (xor3 x y b) y c) x

/-! #### (i) Validity -/

@[blueprint "aux:arithimpl-olaw-usubaddsteplaw-valid"
  (statement := /-- The step law of $(X-Y)+Y=X$ is valid over six atoms. -/)]
theorem usubAddStepLaw_valid :
    (usubAddStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-olaw-usubaddbitlaw-valid"
  (statement := /-- The bit law of $(X-Y)+Y=X$ is valid over four atoms. -/)]
theorem usubAddBitLaw_valid :
    (usubAddBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) Instances -/

@[blueprint "aux:arithimpl-olaw-usubaddsteplaw-subst"
  (statement := /-- The step law of $(X-Y)+Y=X$ at the formulas $x,y,b,c,b',c'$ is the
    instance of the abstract law under the substitution of these formulas for the atoms
    $0,\dots,5$. -/)]
theorem usubAddStepLaw_subst (x y b c b' c' : Formula V) :
    (usubAddStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).subst
      ![x, y, b, c, b', c'] = usubAddStepLaw x y b c b' c' := rfl

@[blueprint "aux:arithimpl-olaw-usubaddbitlaw-subst"
  (statement := /-- The bit law of $(X-Y)+Y=X$ at $x,y,b,c$ is the instance of the abstract
    law. -/)]
theorem usubAddBitLaw_subst (x y b c : Formula V) :
    (usubAddBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![x, y, b, c] =
      usubAddBitLaw x y b c := rfl

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-olaw-usubadd-bounded"
  (statement := /-- \emph{A common bound for the operands of $(X-Y)+Y$.} For
    $(n,M,e)$-bounded $X,Y$: the difference $X-Y$ and $Y$ are
    $(n,\ M+12(M+1)n^2,\ e+8)$-bounded. -/)]
theorem usubAdd_bounded {X Y : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) :
    BitSeq.Bounded (usub X Y) n (M + 12 * (M + 1) * n ^ 2) (e + 8) ∧
      BitSeq.Bounded Y n (M + 12 * (M + 1) * n ^ 2) (e + 8) :=
  ⟨(bounded_usub hX hY).mono_bdd, hY.mono_bdd⟩

@[blueprint "aux:arithimpl-olaw-usubaddstep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the six formulas $X_i$, $Y_i$,
    $B_i(X,Y)$, $C_i(X-Y,Y)$, $B_{i+1}(X,Y)$, $C_{i+1}(X-Y,Y)$ have size
    $\le M+\mathrm{carrySize}(n,M+1)+\mathrm{carrySize}(n,M+12(M+1)n^2)$ and depth
    $\le e+11$. -/)]
theorem usubAddStep_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, borrow X Y i, carry (usub X Y) Y i, borrow X Y (i + 1),
          carry (usub X Y) Y (i + 1)] v).size ≤
        M + carrySize n (M + 1) + carrySize n (M + 12 * (M + 1) * n ^ 2) ∧
      (![X i, Y i, borrow X Y i, carry (usub X Y) Y i, borrow X Y (i + 1),
          carry (usub X Y) Y (i + 1)] v).depth ≤ e + 11 := by
  have hD := (usubAdd_bounded hX hY).1
  have hY' := (usubAdd_bounded hX hY).2
  exact bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_borrow_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hD hY' hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_borrow_le hX hY hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hD hY' hi)) bdd_vecEmpty

@[blueprint "aux:arithimpl-olaw-usubaddbit-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the four formulas $X_i$, $Y_i$,
    $B_i(X,Y)$, $C_i(X-Y,Y)$ have size
    $\le M+\mathrm{carrySize}(n,M+1)+\mathrm{carrySize}(n,M+12(M+1)n^2)$ and depth
    $\le e+11$. -/)]
theorem usubAddBit_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, borrow X Y i, carry (usub X Y) Y i] v).size ≤
        M + carrySize n (M + 1) + carrySize n (M + 12 * (M + 1) * n ^ 2) ∧
      (![X i, Y i, borrow X Y i, carry (usub X Y) Y i] v).depth ≤ e + 11 := by
  have hb := size_depth_borrow_le hX hY hi.le
  have hc := size_depth_carry_le (usubAdd_bounded hX hY).1 (usubAdd_bounded hX hY).2 hi.le
  exact bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono hb) <| bdd_vecCons (bdd_mono hc) bdd_vecEmpty

@[blueprint "aux:arithimpl-olaw-usubaddinv-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i\le n$: the two formulas $C_i(X-Y,Y)$
    and $B_i(X,Y)$ of the invariant have size
    $\le\mathrm{carrySize}(n,M+1)+\mathrm{carrySize}(n,M+12(M+1)n^2)$ and depth
    $\le e+11$. -/)]
theorem usubAddInv_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i ≤ n) :
    ((carry (usub X Y) Y i).size ≤
          carrySize n (M + 1) + carrySize n (M + 12 * (M + 1) * n ^ 2) ∧
        (carry (usub X Y) Y i).depth ≤ e + 11) ∧
      ((borrow X Y i).size ≤ carrySize n (M + 1) + carrySize n (M + 12 * (M + 1) * n ^ 2) ∧
        (borrow X Y i).depth ≤ e + 11) := by
  have hc := size_depth_carry_le (usubAdd_bounded hX hY).1 (usubAdd_bounded hX hY).2 hi
  have hb := size_depth_borrow_le hX hY hi
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end USubAdd

@[blueprint "lem:arith-add-usubadd-derivable"
  (statement := /-- \emph{Subtraction and addition in PTK:} $\vdash(X-Y)+Y\equiv_nX$ and
    $C_n(X-Y,Y)\Leftrightarrow B_n(X,Y)$ are derivable with depth $e+23$ and size
    $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem usubAddLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      (usubAddLaw X Y n).Derivable (e + 23) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cB, hB⟩ := borrowRec_derivesEach.{u}
  obtain ⟨cC, hC⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $B_i=B_i(X,Y)$ (the borrows of the difference $D=X-Y$),
    $C_i=C_i(D,Y)$ (the carries of the sum $D+Y$). The invariant at position $i$ is
    $\mathrm{Inv}_i=(C_i\Leftrightarrow B_i)$ (two sequents): the carry of $(X-Y)+Y$ is the
    borrow of $X-Y$. The operands $D$ and $Y$ of the sum have the common bound
    $(n,\ M+12(M+1)n^2,\ e+8)$; the derivation has depth $e+21$ (the bit law, of depth $8$,
    at atoms of depth $e+11$). -/
    let H : Set (Sequent V) := {H | H ∈ (usubAddLaw X Y n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i =>
      Formula.iffSeqs (carry (usub X Y) Y i) (borrow X Y i)
    have hD := (usubAdd_bounded hX hY).1
    have hY' := (usubAdd_bounded hX hY).2
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 23) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
        (usubAddInv_atoms hX hY (hik.trans hk)).1
        (usubAddInv_atoms hX hY (hik.trans hk)).2).mono_depth
    /-- Base: $C_0$ and $B_0$ are the same formula (the empty disjunction). -/
    have h0 : DerivesEach H (e + 23) _ (Inv 0) :=
      (DerivesEach.iffSeqs_refl_le (usubAddInv_atoms hX hY (Nat.zero_le n)).2).mono_depth
    /-- Step ($i<n$): the step law at $x=X_i$, $y=Y_i$, $b=B_i$, $c=C_i$, $b'=B_{i+1}$,
    $c'=C_{i+1}$; its hypotheses are the borrow recurrence of $X,Y$ at $i$, the carry
    recurrence of $D,Y$ at $i$ (the bit $D_i$ is the formula $X_i\oplus Y_i\oplus B_i$) and
    the lines of $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 23) _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ usubAddStepLaw_valid (k := 7) (by decide) _
        (usubAddStepLaw_subst (X i) (Y i) (borrow X Y i) (carry (usub X Y) Y i)
          (borrow X Y (i + 1)) (carry (usub X Y) Y (i + 1)))
        (usubAddStep_atoms hX hY hi) (by omega)
        (((hB _ X Y n M e i hX hY hi).mono_depth.append
          (hC _ (usub X Y) Y n _ _ i hD hY' hi).mono_depth).append (hline i i le_rfl hi.le))
    /-- Bits ($i<n$): the bit law at $x=X_i$, $y=Y_i$, $b=B_i$, $c=C_i$ gives
    $((X-Y)+Y)_i\Leftrightarrow X_i$ from the lines of $\mathrm{Inv}_i$. -/
    have hbits : DerivesEach (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 23) _
        (BitSeq.eqSeqs (uadd (usub X Y) Y) X n) :=
      DerivesEach.eqSeqs fun i hi =>
        Law.step_of_abstract _ usubAddBitLaw_valid (k := 10) (by decide) _
          (usubAddBitLaw_subst (X i) (Y i) (borrow X Y i) (carry (usub X Y) Y i))
          (usubAddBit_atoms hX hY hi) (by omega) (hline i n hi.le le_rfl)
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ with two sequents per invariant;
    the conclusions are the bits and the lines of $\mathrm{Inv}_n$. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep
      (hbits.append (hline n n le_rfl le_rfl))
  case hf => poly_bdd

/-! ### A strict inequality has a nonzero difference -/

section UltNonzero

variable {V : Type u}

/-- The step of the nonzero difference: from the two borrow recurrences
`b' ⟺ maj(¬x, y, b)`, `b₂' ⟺ maj(¬y, x, b₂)` conclude `b' ⟹ b, b₂, y ⊕ x ⊕ b₂` and
`b₂' ⟹ b, b₂, y ⊕ x ⊕ b₂` (a new borrow comes from an old one or makes the bit of `Y - X`
true). -/
@[blueprint "aux:arithimpl-olaw-ultnonzerosteplaw"
  (statement := /-- The law $b'\Leftrightarrow\mathrm{maj}(\neg x,y,b),\
    b_2'\Leftrightarrow\mathrm{maj}(\neg y,x,b_2)\vdash
    (b'\Rightarrow b,\,b_2,\,y\oplus x\oplus b_2),\
    (b_2'\Rightarrow b,\,b_2,\,y\oplus x\oplus b_2)$ over six formulas ($x,y$: the bits at
    position $i$; $b,b_2$: the borrows of $X-Y$ and of $Y-X$ into $i$; $b',b_2'$: the borrows
    into $i+1$; $y\oplus x\oplus b_2$ is the bit $(Y-X)_i$). -/)]
def ultNonzeroStepLaw (x y b b₂ b' b₂' : Formula V) : Law V where
  hyps := Formula.iffSeqs b' (maj3 (neg x) y b) ++ Formula.iffSeqs b₂' (maj3 (neg y) x b₂)
  concl := [[b'] ⟹ [b, b₂, xor3 y x b₂], [b₂'] ⟹ [b, b₂, xor3 y x b₂]]

/-! #### (i) Validity -/

@[blueprint "aux:arithimpl-olaw-ultnonzerosteplaw-valid"
  (statement := /-- The step law of the nonzero difference is valid over six atoms. -/)]
theorem ultNonzeroStepLaw_valid :
    (ultNonzeroStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) Instances -/

@[blueprint "aux:arithimpl-olaw-ultnonzerosteplaw-subst"
  (statement := /-- The step law of the nonzero difference at the formulas
    $x,y,b,b_2,b',b_2'$ is the instance of the abstract law under the substitution of these
    formulas for the atoms $0,\dots,5$. -/)]
theorem ultNonzeroStepLaw_subst (x y b b₂ b' b₂' : Formula V) :
    (ultNonzeroStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).subst
      ![x, y, b, b₂, b', b₂'] = ultNonzeroStepLaw x y b b₂ b' b₂' := rfl

/-! #### The two cuts with the lines of the invariant -/

@[blueprint "aux:arithimpl-olaw-ultnonzero-cut"
  (statement := /-- \emph{The structural part of the step.} Let $F_0,F_1,\dots$ be formulas.
    From $\mathsf{PTK}[D,s_1]\vdash_{\mathcal H}a\Rightarrow b,b_2,F_i$,
    $\mathsf{PTK}[D,s_2]\vdash_{\mathcal H}b\Rightarrow F_0,\dots,F_{i-1}$ and
    $\mathsf{PTK}[D,s_3]\vdash_{\mathcal H}b_2\Rightarrow F_0,\dots,F_{i-1}$ infer
    $\mathsf{PTK}[D,\ s_1+s_2+s_3+10L]\vdash_{\mathcal H}a\Rightarrow F_0,\dots,F_i$, if the
    sequent $a\Rightarrow b_2,F_0,\dots,F_i$ has depth $\le D$ and size $\le L$ and
    $|b|\le L$ (two cuts, on $b$ and on $b_2$). -/)]
theorem ultNonzero_cut {hyps : Set (Sequent V)} {a b b₂ : Formula V} (F : ℕ → Formula V)
    (i : ℕ) {D s₁ s₂ s₃ L : ℕ} (h : Derives hyps D s₁ ([a] ⟹ [b, b₂, F i]))
    (h₁ : Derives hyps D s₂ ([b] ⟹ (List.range i).map F))
    (h₂ : Derives hyps D s₃ ([b₂] ⟹ (List.range i).map F))
    (hd : ([a] ⟹ b₂ :: (List.range (i + 1)).map F).depth ≤ D)
    (hL : ([a] ⟹ b₂ :: (List.range (i + 1)).map F).size ≤ L) (hb : b.size ≤ L) :
    Derives hyps D (s₁ + s₂ + 5 * L + s₃ + 5 * L) ([a] ⟹ (List.range (i + 1)).map F) := by
  have e : (List.range (i + 1)).map F = (List.range i).map F ++ [F i] := by
    rw [List.range_succ, List.map_append]
    rfl
  rw [e] at hd hL ⊢
  /-- Cut on $b$: $a\Rightarrow b_2,F_0,\dots,F_i$. -/
  have c₁ : Derives hyps D (s₁ + s₂ + 5 * L) ([a] ⟹ b₂ :: ((List.range i).map F ++ [F i])) :=
    Derives.cut_le (Γ₁ := [a]) (Δ₁ := [b₂, F i]) (Γ₂ := []) (Δ₂ := (List.range i).map F) h h₁
      (List.Subset.refl _) (List.nil_subset _) (by simp)
      (fun A hA => List.mem_cons_of_mem _ (List.mem_append_left _ hA)) hd hL hb
  /-- Cut on $b_2$. -/
  exact Derives.cut_le (Γ₁ := [a]) (Δ₁ := (List.range i).map F ++ [F i]) (Γ₂ := [])
    (Δ₂ := (List.range i).map F) c₁ h₂ (List.Subset.refl _) (List.nil_subset _)
    (List.Subset.refl _) (List.subset_append_left _ _) (by seq_arith) (by seq_arith)
    (by seq_arith)

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-olaw-ultnonzeroinv-bdd"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i\le n$: the two sequents
    $B_i(X,Y)\Rightarrow(Y-X)_0,\dots,(Y-X)_{i-1}$ and
    $B_i(Y,X)\Rightarrow(Y-X)_0,\dots,(Y-X)_{i-1}$ have depth $\le e+8$ and size
    $\le\mathrm{carrySize}(n,M+1)+n\cdot12(M+1)n^2+1$. -/)]
theorem ultNonzeroInv_bdd {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i ≤ n) :
    ∀ P ∈ [[borrow X Y i] ⟹ (List.range i).map (usub Y X),
        [borrow Y X i] ⟹ (List.range i).map (usub Y X)],
      P.depth ≤ e + 8 ∧ P.size ≤ carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1 := by
  intro P hP
  have h₁ := size_depth_borrow_le hX hY hi
  have h₂ := size_depth_borrow_le hY hX hi
  have h₃ := sizeList_depthList_range_map_le (bounded_usub hY hX) hi
  rcases List.mem_cons.1 hP with rfl | hP
  · exact ⟨by seq_arith, by seq_arith⟩
  · rw [List.mem_singleton.1 hP]
    exact ⟨by seq_arith, by seq_arith⟩

@[blueprint "aux:arithimpl-olaw-ultnonzerocut-bdd"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the sequent
    $B_{i+1}(X,Y)\Rightarrow B_i(Y,X),(Y-X)_0,\dots,(Y-X)_i$ has depth $\le e+8$ and size
    $\le L:=2\,\mathrm{carrySize}(n,M+1)+n\cdot12(M+1)n^2+1$, and $|B_i(X,Y)|\le L$ (the side
    conditions of the two cuts of the step for $B_{i+1}(X,Y)$). -/)]
theorem ultNonzeroCut_bdd {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ([borrow X Y (i + 1)] ⟹ borrow Y X i :: (List.range (i + 1)).map (usub Y X)).depth ≤
        e + 8 ∧
      ([borrow X Y (i + 1)] ⟹ borrow Y X i :: (List.range (i + 1)).map (usub Y X)).size ≤
        2 * carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1 ∧
      (borrow X Y i).size ≤ 2 * carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1 := by
  have h₁ := size_depth_borrow_le hX hY (show i + 1 ≤ n from hi)
  have h₂ := size_depth_borrow_le hY hX hi.le
  have h₃ := size_depth_borrow_le hX hY hi.le
  have h₄ := sizeList_depthList_range_map_le (bounded_usub hY hX) (show i + 1 ≤ n from hi)
  exact ⟨by seq_arith, by seq_arith, by seq_arith⟩

@[blueprint "aux:arithimpl-olaw-ultnonzerocut-bdd-swap"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the sequent
    $B_{i+1}(Y,X)\Rightarrow B_i(Y,X),(Y-X)_0,\dots,(Y-X)_i$ has depth $\le e+8$ and size
    $\le L:=2\,\mathrm{carrySize}(n,M+1)+n\cdot12(M+1)n^2+1$, and $|B_i(X,Y)|\le L$ (the side
    conditions of the two cuts of the step for $B_{i+1}(Y,X)$). -/)]
theorem ultNonzeroCut_bdd' {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ([borrow Y X (i + 1)] ⟹ borrow Y X i :: (List.range (i + 1)).map (usub Y X)).depth ≤
        e + 8 ∧
      ([borrow Y X (i + 1)] ⟹ borrow Y X i :: (List.range (i + 1)).map (usub Y X)).size ≤
        2 * carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1 ∧
      (borrow X Y i).size ≤ 2 * carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1 := by
  have h₁ := size_depth_borrow_le hY hX (show i + 1 ≤ n from hi)
  have h₂ := size_depth_borrow_le hY hX hi.le
  have h₃ := size_depth_borrow_le hX hY hi.le
  have h₄ := sizeList_depthList_range_map_le (bounded_usub hY hX) (show i + 1 ≤ n from hi)
  exact ⟨by seq_arith, by seq_arith, by seq_arith⟩

end UltNonzero

@[blueprint "lem:arith-add-ultnonzero-derivable"
  (statement := /-- \emph{A strict inequality has a nonzero difference, in PTK:}
    $\vdash\bigl((X<_nY)\Rightarrow(Y-X)_0,\dots,(Y-X)_{n-1}\bigr)$ is derivable with depth
    $e+16$ and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem ultNonzeroLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      (ultNonzeroLaw X Y n).Derivable (e + 16) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := borrowRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $B_i=B_i(X,Y)$, $B'_i=B_i(Y,X)$, $D_j=(Y-X)_j=Y_j\oplus X_j\oplus B'_j$.
    The invariant at position $i$ consists of the two sequents
    $B_i\Rightarrow D_0,\dots,D_{i-1}$ and $B'_i\Rightarrow D_0,\dots,D_{i-1}$: if the low
    parts differ, the low part of $Y-X$ is not zero. The succedents grow with $i$; all
    budgets are taken at the horizon $n$:
    $L=2\,\mathrm{carrySize}(n,M+1)+n\cdot12(M+1)n^2+1$. The derivation has depth $e+13$
    (the borrow recurrence). -/
    let H : Set (Sequent V) := {H | H ∈ (ultNonzeroLaw X Y n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i =>
      [[borrow X Y i] ⟹ (List.range i).map (usub Y X),
        [borrow Y X i] ⟹ (List.range i).map (usub Y X)]
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 16) _
          [[borrow X Y i] ⟹ (List.range i).map (usub Y X),
            [borrow Y X i] ⟹ (List.range i).map (usub Y X)] := fun i k hik hk =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) hik
        (fun P hP => (ultNonzeroInv_bdd hX hY (hik.trans hk) P hP).1)
        (fun P hP => (ultNonzeroInv_bdd hX hY (hik.trans hk) P hP).2)).mono_depth
    /-- Base: $B_0$ and $B'_0$ are the empty disjunction. -/
    have h0 : DerivesEach H (e + 16) _ (Inv 0) :=
      DerivesEach.cons (borrow_zero_derives X Y (by omega))
        (DerivesEach.single (borrow_zero_derives Y X (by omega)))
    /-- Step ($i<n$), propositional part: the step law at $x=X_i$, $y=Y_i$, $b=B_i$,
    $b_2=B'_i$, $b'=B_{i+1}$, $b_2'=B'_{i+1}$ gives $B_{i+1}\Rightarrow B_i,B'_i,D_i$ and
    $B'_{i+1}\Rightarrow B_i,B'_i,D_i$ from the borrow recurrences of $X,Y$ and of $Y,X$. -/
    have hS : ∀ i < n, DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _
        [[borrow X Y (i + 1)] ⟹ [borrow X Y i, borrow Y X i, usub Y X i],
          [borrow Y X (i + 1)] ⟹ [borrow X Y i, borrow Y X i, usub Y X i]] := fun i hi =>
      Law.step_of_abstract _ ultNonzeroStepLaw_valid (k := 6) (by decide) _
        (ultNonzeroStepLaw_subst (X i) (Y i) (borrow X Y i) (borrow Y X i) (borrow X Y (i + 1))
          (borrow Y X (i + 1)))
        (borrowPair_atoms hX hY hi) (by omega)
        ((hR _ X Y n M e i hX hY hi).mono_depth.append (hR _ Y X n M e i hY hX hi).mono_depth)
    /-- Step ($i<n$), structural part: $B_i$ and $B'_i$ are cut with the two lines of
    $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _ (Inv (i + 1)) := fun i hi =>
      DerivesEach.cons
        (ultNonzero_cut (usub Y X) i
          (L := 2 * carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1)
          (hS i hi).head (hline i i le_rfl hi.le).head (hline i i le_rfl hi.le).tail.head
          ((ultNonzeroCut_bdd hX hY hi).1.trans (by omega)) (ultNonzeroCut_bdd hX hY hi).2.1
          (ultNonzeroCut_bdd hX hY hi).2.2)
        (DerivesEach.single (ultNonzero_cut (usub Y X) i
          (L := 2 * carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1)
          (hS i hi).tail.head (hline i i le_rfl hi.le).head
          (hline i i le_rfl hi.le).tail.head
          ((ultNonzeroCut_bdd' hX hY hi).1.trans (by omega)) (ultNonzeroCut_bdd' hX hY hi).2.1
          (ultNonzeroCut_bdd' hX hY hi).2.2))
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ with two sequents per invariant;
    the conclusion is the first line of $\mathrm{Inv}_n$. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep
      (DerivesEach.single (hline n n le_rfl le_rfl).head)
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
