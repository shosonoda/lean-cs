import TC0SubExp.ArithImpl.LawCalc

/-!
# PTK derivations for unsigned addition

Theorem module: the derivability statements of the laws of the unsigned layer of
`TC0SubExp.ArithImpl.AddLawDefs` that concern addition: the carry recurrence, commutativity,
congruence, associativity, zero, cancellation, interchange, zero sums and high bits. All of
them are proved, with the toolkit of `TC0SubExp.ArithImpl.LawCalc`:

* the carry recurrence `carryRecLaw_derivable` (the one structural derivation; every other
  lemma sees the carries only through it, in the form `carryRec_derivesEach` /
  `borrowRec_derivesEach`);
* by one unrolled induction over the bit positions each: commutativity `uaddCommLaw_derivable`
  (the model), congruence `uaddCongrLaw_derivable` (used as a rule in the form
  `uaddCongr_derivesEach`), associativity `uaddAssocLaw_derivable` (the invariant says
  "`c₁ + c₂ = c₃ + c₄`" for the four carries; a step law over 11 atoms), zero
  `uaddZeroLaw_derivable`, cancellation `uaddCancelLaw_derivable` and zero sums
  `uaddEqZeroLaw_derivable` (a *downward* induction: no carry into the positions
  `n, n - 1, …, 0`);
* position by position, without induction: high bits `uaddHighLaw_derivable`;
* by an equational chain from associativity, commutativity and congruence at composite
  operands: interchange `uaddInterchangeLaw_derivable`.

The file has no `sorry`. Every law of this file is tested for validity on all assignments for
small parameters in `TC0SubExp.ArithImpl.AddTest`.

## Form of the statements

For bit sequences whose first `n` bits have size `≤ M` and depth `≤ e`
(`BitSeq.Bounded X n M e`), a law at horizon `n` is derivable with

* depth `e + K`, where `K` is an explicit constant of the law: an upper bound, with a margin
  of at least `2`, for the depth of the derivation at operands of depth `0` (the depth budget
  is a table of such constants), and
* size `c · ((n + 1)(M + 1))^c` for a constant `c` that depends on the law only (`∃ c`).

The laws are functions of arbitrary bit sequences; no hypothesis set occurs
(`Law.Derivable` derives each conclusion from the hypothesis sequents of the law, and
`Law.Derivable.apply` discharges them).

## Method (the recipe is in the module docstring of `TC0SubExp.ArithImpl.LawCalc`)

Except for the carry recurrence (a structural proof on the lookahead formula) and for
interchange (a composition of other laws), each law is obtained from instances of valid laws
over a bounded number of abstract atoms (the bits at position `i` and the carries into the
positions `i` and `i + 1`), by `Law.step_of_abstract` and the carry recurrence; in an
**unrolled induction over the bit positions** (`PTK.DerivesEach.of_invariant`) the invariant
at position `i` is a short list of sequents about the carries into position `i`. The depth of
such a step is `(depth of the abstract law) + 2 + (maximal depth of the formulas substituted
for the atoms)`.

Each law is preceded by its auxiliary lemmas, of three kinds:
(i) validity of the abstract step laws (`…Law_valid`: finite Boolean facts, by `decide`),
(ii) sizes and depths (`size_depth_…`, `…_atoms`, `bounded_…`, and the structural lemma
`carryTerm_derives`), (iii) identifications of instances (`…Law_subst`, by `rfl`, and the
syntactic form of the carries `carry_succ`, `carryTerm_succ_of_lt`). The main proofs contain
the assembly of the derivation only; their size functions are not written but inferred
(`PolyBdd.elim`, `poly_bdd`). Sums that occur as operands (associativity, interchange) are
brought to the common size bound `uaddSize n M = M + 12 (M + 1) n²` of the operands and their
sums (`uaddSize`, `BitSeq.Bounded.lift_uadd`, `bounded_uadd_common` of `LawCalc`; here
`bounded_uadd_uadd_left`, `bounded_uadd_uadd_right`, `BitSeq.Bounded.lift_uadd₂` for sums of
three operands).

The numbers of hypotheses of the laws of this file, as they are needed by
`Law.Derivable.apply`, are the lemmas `length_uaddCongrLaw_hyps`, `length_uaddCancelLaw_hyps`,
`length_uaddZeroLaw_hyps`, `length_uaddEqZeroLaw_hyps`, `length_uaddHighLaw_hyps`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### The carry recurrence -/

section CarryRec

variable {V : Type u}

/-! #### (iii) The syntactic form of the carries -/

@[blueprint "aux:arithimpl-ulaw-carry-succ"
  (statement := /-- The arguments of $C_{i+1}(X,Y)$ are the carry terms $T'_0,\dots,T'_{i-1}$
    of $C_{i+1}$ followed by $X_i\wedge Y_i$ (the $i$-th carry term of $C_{i+1}$). -/)]
theorem carry_succ (X Y : BitSeq V) (i : ℕ) :
    carry X Y (i + 1) = Formula.or ((List.range i).map (carryTerm X Y (i + 1)) ++
      [Formula.and [X i, Y i]]) := by
  rw [carry, List.range_succ, List.map_append]
  simp [carryTerm]

@[blueprint "aux:arithimpl-ulaw-carryterm-succ"
  (statement := /-- For $j<i$ the $j$-th carry terms $T_j$ of $C_i(X,Y)$ and $T'_j$ of
    $C_{i+1}(X,Y)$ are conjunctions $\bigwedge\mathbf A$ and
    $\bigwedge(\mathbf A,\ X_i\vee Y_i)$ with the same list $\mathbf A$. -/)]
theorem carryTerm_succ_of_lt (X Y : BitSeq V) {i j : ℕ} (h : j < i) :
    ∃ As : List (Formula V), carryTerm X Y i j = Formula.and As ∧
      carryTerm X Y (i + 1) j = Formula.and (As ++ [Formula.or [X i, Y i]]) := by
  refine ⟨X j :: Y j :: (List.range' (j + 1) (i - (j + 1))).map fun k => Formula.or [X k, Y k],
    rfl, ?_⟩
  have hr : i + 1 - (j + 1) = (i - (j + 1)) + 1 := by omega
  have hi : j + 1 + (i - (j + 1)) = i := by omega
  rw [carryTerm, hr, List.range'_concat]
  simp only [List.map_append, List.map_cons, List.map_nil, one_mul, hi]
  rfl

/-! #### The three propositional steps -/

/-- The step for one carry term `t'` of `C_{i+1}` with `j < i`: from `t' ⟹ t` (`t` the carry
term of `C_i`), `t ⟹ c` and `t' ⟹ a ∨ b` conclude `t' ⟹ maj(a, b, c)`. -/
@[blueprint "aux:arithimpl-ulaw-carrytermlaw"
  (statement := /-- The law $(t'\Rightarrow t),\ (t\Rightarrow c),\ (t'\Rightarrow a\vee b)
    \vdash(t'\Rightarrow\mathrm{maj}(a,b,c))$ over five formulas. -/)]
def carryTermLaw (a b c t t' : Formula V) : Law V where
  hyps := [[t'] ⟹ [t], [t] ⟹ [c], [t'] ⟹ [Formula.or [a, b]]]
  concl := [[t'] ⟹ [maj3 a b c]]

/-- The step for the last carry term of `C_{i+1}`: `a ∧ b ⟹ maj(a, b, c)`. -/
@[blueprint "aux:arithimpl-ulaw-carrygenlaw"
  (statement := /-- The law $\vdash(a\wedge b\Rightarrow\mathrm{maj}(a,b,c))$ over three
    formulas. -/)]
def carryGenLaw (a b c : Formula V) : Law V where
  hyps := []
  concl := [[Formula.and [a, b]] ⟹ [maj3 a b c]]

/-- The converse direction: from `a ∧ b ⟹ c'` and `a ∨ b, c ⟹ c'` conclude
`maj(a, b, c) ⟹ c'`. -/
@[blueprint "aux:arithimpl-ulaw-carrybacklaw"
  (statement := /-- The law $(a\wedge b\Rightarrow c'),\ (a\vee b,\,c\Rightarrow c')\vdash
    (\mathrm{maj}(a,b,c)\Rightarrow c')$ over four formulas. -/)]
def carryBackLaw (a b c c' : Formula V) : Law V where
  hyps := [[Formula.and [a, b]] ⟹ [c'], [Formula.or [a, b], c] ⟹ [c']]
  concl := [[maj3 a b c] ⟹ [c']]

/-! #### (i) Validity of the abstract laws -/

@[blueprint "aux:arithimpl-ulaw-carrytermlaw-valid"
  (statement := /-- The law of one carry term is valid over five atoms. -/)]
theorem carryTermLaw_valid :
    (carryTermLaw (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-carrygenlaw-valid"
  (statement := /-- The law of the last carry term is valid over three atoms. -/)]
theorem carryGenLaw_valid : (carryGenLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-carrybacklaw-valid"
  (statement := /-- The law of the converse direction is valid over four atoms. -/)]
theorem carryBackLaw_valid :
    (carryBackLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) The instances are substitution instances -/

@[blueprint "aux:arithimpl-ulaw-carrytermlaw-subst"
  (statement := /-- The law of one carry term at the formulas $a,b,c,t,t'$ is the instance of
    the abstract law under the substitution of $a,b,c,t,t'$ for the atoms $0,\dots,4$. -/)]
theorem carryTermLaw_subst (a b c t t' : Formula V) :
    (carryTermLaw (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).subst
      ![a, b, c, t, t'] = carryTermLaw a b c t t' := rfl

@[blueprint "aux:arithimpl-ulaw-carrygenlaw-subst"
  (statement := /-- The law of the last carry term at $a,b,c$ is the instance of the abstract
    law. -/)]
theorem carryGenLaw_subst (a b c : Formula V) :
    (carryGenLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![a, b, c] =
      carryGenLaw a b c := rfl

@[blueprint "aux:arithimpl-ulaw-carrybacklaw-subst"
  (statement := /-- The law of the converse direction at $a,b,c,c'$ is the instance of the
    abstract law. -/)]
theorem carryBackLaw_subst (a b c c' : Formula V) :
    (carryBackLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![a, b, c, c'] =
      carryBackLaw a b c c' := rfl

/-! #### (ii) Sizes and depths; the structural part -/

@[blueprint "aux:arithimpl-ulaw-size-depth-carryterm"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $j<i\le n$: the $j$-th carry term of
    $C_i(X,Y)$ has size $\le\mathrm{carrySize}(n,M)$ and depth $\le e+2$ (it is an argument of
    $C_i(X,Y)$). -/)]
theorem size_depth_carryTerm_le {X Y : BitSeq V} {n M e i j : ℕ}
    (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e) (hi : i ≤ n) (hj : j < i) :
    (carryTerm X Y i j).size ≤ carrySize n M ∧ (carryTerm X Y i j).depth ≤ e + 2 :=
  bdd_of_mem_thr (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) (size_depth_carry_le hX hY hi)

@[blueprint "aux:arithimpl-ulaw-carryterm-derives"
  (statement := /-- \emph{The structural part of the carry recurrence.} Let $X,Y$ be
    $(i+1,M,e)$-bounded, $j<i$, $T_j,T'_j$ the $j$-th carry terms of $C_i(X,Y)$,
    $C_{i+1}(X,Y)$, $p=X_i\vee Y_i$ and $N=2\,\mathrm{carrySize}(i+1,M)+2M+4$. With depth
    $D\ge e+3$: $T'_j\Rightarrow T_j$ and $T_j,p\Rightarrow T'_j$ are derivable with size
    $5N^2$, and $T'_j\Rightarrow p$ with size $6\,\mathrm{carrySize}(i+1,M)$ (conjunction
    rules; no cut). -/)]
theorem carryTerm_derives {hyps : Set (Sequent V)} {X Y : BitSeq V} {i j M e D : ℕ}
    (hX : BitSeq.Bounded X (i + 1) M e) (hY : BitSeq.Bounded Y (i + 1) M e) (hj : j < i)
    (hD : e + 3 ≤ D) :
    Derives hyps D (5 * (2 * carrySize (i + 1) M + 2 * M + 4) ^ 2)
        ([carryTerm X Y (i + 1) j] ⟹ [carryTerm X Y i j]) ∧
      Derives hyps D (6 * carrySize (i + 1) M)
        ([carryTerm X Y (i + 1) j] ⟹ [Formula.or [X i, Y i]]) ∧
      Derives hyps D (5 * (2 * carrySize (i + 1) M + 2 * M + 4) ^ 2)
        ([carryTerm X Y i j, Formula.or [X i, Y i]] ⟹ [carryTerm X Y (i + 1) j]) := by
  have hXi := hX i (Nat.lt_succ_self i)
  have hYi := hY i (Nat.lt_succ_self i)
  have h1 := size_depth_carryTerm_le hX hY (Nat.le_succ i) hj
  have h2 := size_depth_carryTerm_le hX hY le_rfl (Nat.lt_succ_of_lt hj)
  /-- $T_j=\bigwedge\mathbf A$ and $T'_j=\bigwedge(\mathbf A,p)$: conjunction left, then
  conjunction right on weakened initial sequents. -/
  obtain ⟨As, hT, hT'⟩ := carryTerm_succ_of_lt X Y hj
  rw [hT] at h1 ⊢
  rw [hT'] at h2 ⊢
  exact ⟨Derives.andL_and_of_subset (fun A hA => by simp [hA]) (by bit_arith) (by bit_arith)
      (by bit_arith) (by bit_arith),
    Derives.and_elim_le (by simp) (by bit_arith) h2.1,
    Derives.andL_and_of_subset (List.Subset.refl _) (by bit_arith) (by bit_arith)
      (by bit_arith) (by bit_arith)⟩

end CarryRec

@[blueprint "lem:arith-add-carryrec-derivable"
  (statement := /-- \emph{The carry recurrence in PTK.} There is a constant $c$ such that for
    all bit sequences $X,Y$ whose first $i+1$ bits have size $\le M$ and depth $\le e$, the two
    sequents of $C_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(X_i,Y_i,C_i(X,Y))$ have PTK
    derivations of depth $\le e+12$ and size $\le c\,((i+1)(M+1))^c$. -/)]
theorem carryRecLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (i M e : ℕ),
    BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
      (carryRecLaw X Y i).Derivable (e + 12) (c * ((i + 1) * (M + 1)) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y i M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc i M)⟩
  case core =>
    /-- Notation: $C=C_i(X,Y)$, $C'=C_{i+1}(X,Y)$, $p=X_i\vee Y_i$; $T_j,T'_j$ ($j<i$) are the
    carry terms of $C$, $C'$; the last argument of $C'$ is $X_i\wedge Y_i$. The formulas
    substituted for the atoms of the three step laws have size at most
    $\mathrm{carrySize}(i+1,M)+M$ and depth at most $e+3$; the derivation has depth
    $e+6\le e+12$. -/
    let H : Set (Sequent V) := {H | H ∈ (carryRecLaw X Y i).hyps}
    have hXi := hX i (Nat.lt_succ_self i)
    have hYi := hY i (Nat.lt_succ_self i)
    have hC := size_depth_carry_le hX hY (Nat.le_succ i)
    have hC' := size_depth_carry_le hX hY (le_refl (i + 1))
    have hT := fun j (hj : j < i) => size_depth_carryTerm_le hX hY (Nat.le_succ i) hj
    have hT' := fun j (hj : j < i) =>
      size_depth_carryTerm_le hX hY (le_refl (i + 1)) (Nat.lt_succ_of_lt hj)
    /-- Step 1 (structural): for $j<i$, $T'_j\Rightarrow T_j$, $T'_j\Rightarrow p$ and
    $T_j,p\Rightarrow T'_j$ (conjunction rules); $T_j\Rightarrow C$ and $T'_j\Rightarrow C'$
    (disjunction right). -/
    have hstr := fun j (hj : j < i) =>
      carryTerm_derives (hyps := H) (D := e + 12) hX hY hj (by omega)
    have hTC : ∀ j < i, Derives H (e + 12) _ ([carryTerm X Y i j] ⟹ [carry X Y i]) :=
      fun j hj => Derives.or_intro_le (N := carrySize (i + 1) M)
        (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) (hC.2.trans (by omega)) hC.1
    have hTC' : ∀ j < i,
        Derives H (e + 12) _ ([carryTerm X Y (i + 1) j] ⟹ [carry X Y (i + 1)]) :=
      fun j hj => Derives.or_intro_le (N := carrySize (i + 1) M)
        (List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_lt hj), rfl⟩)
        (hC'.2.trans (by omega)) hC'.1
    /-- Step 2 ($C'\Rightarrow\mathrm{maj}(X_i,Y_i,C)$): disjunction left over the $i+1$
    arguments of $C'$. For $T'_j$, $j<i$: the law of one carry term with the hypotheses
    $T'_j\Rightarrow T_j$, $T_j\Rightarrow C$, $T'_j\Rightarrow p$. For $X_i\wedge Y_i$: the
    law of the last carry term. -/
    have hfwd : ∀ j < i, Derives H (e + 12) _
        ([carryTerm X Y (i + 1) j] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) := fun j hj =>
      (Law.step_of_abstract _ carryTermLaw_valid (k := 3) (by decide) _
        (carryTermLaw_subst (X i) (Y i) (carry X Y i) (carryTerm X Y i j)
          (carryTerm X Y (i + 1) j))
        (M := carrySize (i + 1) M + M) (e := e + 3)
        (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
          bdd_vecCons (bdd_mono hC) <| bdd_vecCons (bdd_mono (hT j hj)) <|
          bdd_vecCons (bdd_mono (hT' j hj)) bdd_vecEmpty)
        (by omega)
        (DerivesEach.cons (hstr j hj).1 <| DerivesEach.cons (hTC j hj) <|
          DerivesEach.single (hstr j hj).2.1)).head
    have hgen : Derives H (e + 12) _
        ([Formula.and [X i, Y i]] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) :=
      (Law.step_of_abstract _ carryGenLaw_valid (k := 3) (by decide) _
        (carryGenLaw_subst (X i) (Y i) (carry X Y i))
        (M := carrySize (i + 1) M + M) (e := e + 3)
        (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
          bdd_vecCons (bdd_mono hC) bdd_vecEmpty)
        (by omega) DerivesEach.nil).head
    have fwd : Derives H (e + 12) _
        ([carry X Y (i + 1)] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) := (by
      rw [carry_succ]
      exact Derives.orL_append (m := i) (m' := 1) (N := 2 * carrySize (i + 1) M + 2 * M + 4)
        (fun A hA => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
          exact hfwd j (List.mem_range.1 hj))
        (fun B hB => by
          rw [List.mem_singleton.1 hB]
          exact hgen)
        (by simp) (by simp) (by rw [← carry_succ]; bit_arith) (by rw [← carry_succ]; bit_arith))
    /-- Step 3 ($\mathrm{maj}(X_i,Y_i,C)\Rightarrow C'$): the law of the converse direction
    with the hypotheses $X_i\wedge Y_i\Rightarrow C'$ (disjunction right) and
    $p,C\Rightarrow C'$; the latter by disjunction left over the arguments $T_j$ of $C$, each
    premise by a cut of $T_j,p\Rightarrow T'_j$ with $T'_j\Rightarrow C'$. -/
    have hand : Derives H (e + 12) _ ([Formula.and [X i, Y i]] ⟹ [carry X Y (i + 1)]) := (by
      rw [carry_succ]
      exact Derives.or_intro_le (N := carrySize (i + 1) M) (by simp)
        (by rw [← carry_succ]; exact hC'.2.trans (by omega)) (by rw [← carry_succ]; exact hC'.1))
    have hback : ∀ j < i, Derives H (e + 12) _
        ([carryTerm X Y i j, Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]) := fun j hj =>
      (hstr j hj).2.2.cut_append_le (Γ₁ := [carryTerm X Y i j, Formula.or [X i, Y i]])
        (Δ₁ := []) (Γ₂ := []) (Δ₂ := [carry X Y (i + 1)]) (hTC' j hj)
    have hpc : Derives H (e + 12) _
        ([Formula.or [X i, Y i], carry X Y i] ⟹ [carry X Y (i + 1)]) :=
      (Derives.orL_uniform (As := (List.range i).map (carryTerm X Y i))
        (Γ := [Formula.or [X i, Y i]]) (Δ := [carry X Y (i + 1)]) (m := i)
        (N := 2 * carrySize (i + 1) M + 2 * M + 4)
        (fun A hA => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
          exact hback j (List.mem_range.1 hj)) (by simp)
        (by
          change (carry X Y i :: [Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]).depth ≤ e + 12
          bit_arith)
        (by
          change (carry X Y i :: [Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]).size ≤ _
          bit_arith)).weaken_le (Γ' := [Formula.or [X i, Y i], carry X Y i])
        (L := 2 * carrySize (i + 1) M + 2 * M + 4)
        (List.cons_subset.2 ⟨by simp [carry], by simp⟩) (List.Subset.refl _) (by bit_arith)
        (by bit_arith)
    have back : Derives H (e + 12) _
        ([maj3 (X i) (Y i) (carry X Y i)] ⟹ [carry X Y (i + 1)]) :=
      (Law.step_of_abstract _ carryBackLaw_valid (k := 3) (by decide) _
        (carryBackLaw_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)))
        (M := carrySize (i + 1) M + M) (e := e + 3)
        (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
          bdd_vecCons (bdd_mono hC) <| bdd_vecCons (bdd_mono hC') bdd_vecEmpty)
        (by omega) (DerivesEach.cons hand (DerivesEach.single hpc))).head
    exact DerivesEach.iffSeqs fwd back
  case hf => poly_bdd

@[blueprint "aux:arithimpl-ulaw-carryrec-each"
  (statement := /-- \emph{The carry recurrence, as it is used.} There is a constant $c$ such
    that for $(n,M,e)$-bounded $X,Y$, every $i<n$ and every set $\mathcal H$ of hypotheses,
    the two sequents of $C_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(X_i,Y_i,C_i(X,Y))$ are
    derivable from $\mathcal H$ with depth $e+12$ and size $c\,((n+1)(M+1))^c$ (a bound that
    does not depend on the position $i$). -/)]
theorem carryRec_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X Y : BitSeq V) (n M e i : ℕ), BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → i < n →
      DerivesEach hyps (e + 12) (c * ((n + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i))) := by
  obtain ⟨c, hc⟩ := carryRecLaw_derivable.{u}
  exact ⟨c, fun hyps X Y n M e i hX hY hi =>
    ((hc X Y i M e (hX.mono hi le_rfl le_rfl) (hY.mono hi le_rfl le_rfl)).apply_nil
      rfl).mono_bounds le_rfl (polyBound_mono hi.le le_rfl)⟩

@[blueprint "lem:arith-add-borrowrec-derivable"
  (statement := /-- \emph{The borrow recurrence in PTK:} the two sequents of
    $B_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(\neg X_i,Y_i,B_i(X,Y))$ have PTK derivations of
    depth $\le e+13$ and size $\le c\,((i+1)(M+2))^c$ (the carry recurrence for
    $\overline X,Y$). -/)]
theorem borrowRecLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (i M e : ℕ),
    BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
      (carryRecLaw (bnot X) Y i).Derivable (e + 13) (c * ((i + 1) * (M + 2)) ^ c) := by
  obtain ⟨c, hc⟩ := carryRecLaw_derivable.{u}
  exact ⟨c, fun X Y i M e hX hY =>
    hc (bnot X) Y i (M + 1) (e + 1) (bounded_bnot hX) (hY.mono le_rfl (Nat.le_succ M)
      (Nat.le_succ e))⟩

@[blueprint "aux:arithimpl-ulaw-borrowrec-each"
  (statement := /-- \emph{The borrow recurrence, as it is used.} There is a constant $c$ such
    that for $(n,M,e)$-bounded $X,Y$, every $i<n$ and every set $\mathcal H$ of hypotheses,
    the two sequents of $B_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(\neg X_i,Y_i,B_i(X,Y))$ are
    derivable from $\mathcal H$ with depth $e+13$ and size $c\,((n+1)(M+2))^c$. -/)]
theorem borrowRec_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X Y : BitSeq V) (n M e i : ℕ), BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → i < n →
      DerivesEach hyps (e + 13) (c * ((n + 1) * (M + 2)) ^ c)
        (Formula.iffSeqs (borrow X Y (i + 1)) (maj3 (neg (X i)) (Y i) (borrow X Y i))) := by
  obtain ⟨c, hc⟩ := carryRec_derivesEach.{u}
  exact ⟨c, fun hyps X Y n M e i hX hY hi =>
    (hc hyps (bnot X) Y n (M + 1) (e + 1) i (bounded_bnot hX)
      (hY.mono le_rfl (Nat.le_succ M) (Nat.le_succ e)) hi).mono_depth⟩

/-! ### Commutativity -/

section Comm

variable {V : Type u}

/-! #### The two propositional steps of commutativity -/

/-- The step of commutativity: from the two carry recurrences `x ⟺ maj(a, b, c)`,
`x' ⟺ maj(b, a, c')` and the invariant `c ⟺ c'` conclude the invariant `x ⟺ x'` at the next
position. -/
@[blueprint "aux:arithimpl-ulaw-commsteplaw"
  (statement := /-- The law $x\Leftrightarrow\mathrm{maj}(a,b,c),\
    x'\Leftrightarrow\mathrm{maj}(b,a,c'),\ c\Leftrightarrow c'\vdash x\Leftrightarrow x'$ over
    six formulas ($a,b$: the bits at position $i$; $c,c'$: the carries into $i$; $x,x'$: the
    carries into $i+1$). -/)]
def commStepLaw (a b c c' x x' : Formula V) : Law V where
  hyps := Formula.iffSeqs x (maj3 a b c) ++ Formula.iffSeqs x' (maj3 b a c') ++
    Formula.iffSeqs c c'
  concl := Formula.iffSeqs x x'

/-- The bits of the two sums at one position: from `c ⟺ c'` conclude
`a ⊕ b ⊕ c ⟺ b ⊕ a ⊕ c'`. -/
@[blueprint "aux:arithimpl-ulaw-commbitlaw"
  (statement := /-- The law $c\Leftrightarrow c'\vdash a\oplus b\oplus c\Leftrightarrow
    b\oplus a\oplus c'$ over four formulas. -/)]
def commBitLaw (a b c c' : Formula V) : Law V where
  hyps := Formula.iffSeqs c c'
  concl := Formula.iffSeqs (xor3 a b c) (xor3 b a c')

/-! #### (i) Validity of the abstract laws -/

@[blueprint "aux:arithimpl-ulaw-commsteplaw-valid"
  (statement := /-- The step law of commutativity is valid over six atoms. -/)]
theorem commStepLaw_valid :
    (commStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-commbitlaw-valid"
  (statement := /-- The bit law of commutativity is valid over four atoms. -/)]
theorem commBitLaw_valid : (commBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) The instances are substitution instances -/

@[blueprint "aux:arithimpl-ulaw-commsteplaw-subst"
  (statement := /-- The step law of commutativity at the formulas $a,b,c,c',x,x'$ is the
    instance of the abstract law under the substitution of these formulas for the atoms
    $0,\dots,5$. -/)]
theorem commStepLaw_subst (a b c c' x x' : Formula V) :
    (commStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).subst
      ![a, b, c, c', x, x'] = commStepLaw a b c c' x x' := rfl

@[blueprint "aux:arithimpl-ulaw-commbitlaw-subst"
  (statement := /-- The bit law of commutativity at $a,b,c,c'$ is the instance of the abstract
    law. -/)]
theorem commBitLaw_subst (a b c c' : Formula V) :
    (commBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![a, b, c, c'] =
      commBitLaw a b c c' := rfl

/-! #### (ii) Sizes and depths of the substituted formulas -/

@[blueprint "aux:arithimpl-ulaw-commstep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the six formulas $X_i$, $Y_i$,
    $C_i(X,Y)$, $C_i(Y,X)$, $C_{i+1}(X,Y)$, $C_{i+1}(Y,X)$ have size
    $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem commStep_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, carry X Y i, carry Y X i, carry X Y (i + 1), carry Y X (i + 1)] v).size ≤
        M + carrySize n M ∧
      (![X i, Y i, carry X Y i, carry Y X i, carry X Y (i + 1), carry Y X (i + 1)] v).depth ≤
        e + 3 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hX hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hX hi)) bdd_vecEmpty

@[blueprint "aux:arithimpl-ulaw-commbit-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the four formulas $X_i$, $Y_i$,
    $C_i(X,Y)$, $C_i(Y,X)$ have size $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem commBit_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, carry X Y i, carry Y X i] v).size ≤ M + carrySize n M ∧
      (![X i, Y i, carry X Y i, carry Y X i] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hX hi.le)) bdd_vecEmpty

end Comm

@[blueprint "lem:arith-add-ucomm-derivable"
  (statement := /-- \emph{Unsigned commutativity in PTK:} $\vdash X+Y\equiv_nY+X$ is derivable
    with depth $e+15$ and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem uaddCommLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      (uaddCommLaw X Y n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $C_i=C_i(X,Y)$, $C'_i=C_i(Y,X)$. The invariant at position $i$ is
    $\mathrm{Inv}_i=(C_i\Leftrightarrow C'_i)$ (two sequents); its lines are hypotheses of the
    later steps. The derivation has depth $e+12$ (the carry recurrence). -/
    let H : Set (Sequent V) := {H | H ∈ (uaddCommLaw X Y n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i => Formula.iffSeqs (carry X Y i) (carry Y X i)
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
        (size_depth_carry_le hX hY (hik.trans hk))
        (size_depth_carry_le hY hX (hik.trans hk))).mono_depth
    /-- Base: $C_0$ and $C'_0$ are the same formula (the empty disjunction). -/
    have h0 : DerivesEach H (e + 15) _ (Inv 0) :=
      (DerivesEach.iffSeqs_refl_le (size_depth_carry_le hX hY (Nat.zero_le n))).mono_depth
    /-- Step ($i<n$): the step law at $a=X_i$, $b=Y_i$, $c=C_i$, $c'=C'_i$, $x=C_{i+1}$,
    $x'=C'_{i+1}$; its hypotheses are the carry recurrences of $X,Y$ and of $Y,X$ at $i$ and
    the lines of $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 15) _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ commStepLaw_valid (k := 3) (by decide) _
        (commStepLaw_subst (X i) (Y i) (carry X Y i) (carry Y X i) (carry X Y (i + 1))
          (carry Y X (i + 1)))
        (commStep_atoms hX hY hi) (by omega)
        (((hR _ X Y n M e i hX hY hi).mono_depth.append
          (hR _ Y X n M e i hY hX hi).mono_depth).append (hline i i le_rfl hi.le))
    /-- Bits ($i<n$): the bit law at $a=X_i$, $b=Y_i$, $c=C_i$, $c'=C'_i$ gives
    $(X+Y)_i\Leftrightarrow(Y+X)_i$ from the lines of $\mathrm{Inv}_i$. -/
    have hbits : DerivesEach (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
        (BitSeq.eqSeqs (uadd X Y) (uadd Y X) n) :=
      DerivesEach.eqSeqs fun i hi =>
        Law.step_of_abstract _ commBitLaw_valid (k := 6) (by decide) _
          (commBitLaw_subst (X i) (Y i) (carry X Y i) (carry Y X i))
          (commBit_atoms hX hY hi) (by omega) (hline i n hi.le le_rfl)
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ with two sequents per
    invariant. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep hbits
  case hf => poly_bdd

/-! ### Bounds shared by the inductions over the bit positions -/

section Tools

variable {V : Type u}

@[blueprint "aux:arithimpl-ulaw-carrystep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the four formulas $X_i$, $Y_i$,
    $C_i(X,Y)$, $C_{i+1}(X,Y)$ have size $\le M+\mathrm{carrySize}(n,M)$ and depth
    $\le e+3$. -/)]
theorem carryStep_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, carry X Y i, carry X Y (i + 1)] v).size ≤ M + carrySize n M ∧
      (![X i, Y i, carry X Y i, carry X Y (i + 1)] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi)) bdd_vecEmpty

@[blueprint "aux:arithimpl-ulaw-carrybit-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i<n$: the three formulas $X_i$, $Y_i$,
    $C_i(X,Y)$ have size $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem carryBit_atoms {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, carry X Y i] v).size ≤ M + carrySize n M ∧
      (![X i, Y i, carry X Y i] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi.le)) bdd_vecEmpty

end Tools

/-! ### Bounds for sums as operands -/

section SumBounds

variable {V : Type u}

@[blueprint "aux:arithimpl-ulaw-bounded-uadd-uadd-left"
  (statement := /-- If $A,B,C$ are $(n,M,e)$-bounded then $(A+B)+C$ is
    $(n,\mathrm{uaddSize}(n,\mathrm{uaddSize}(n,M)),e+14)$-bounded. -/)]
theorem bounded_uadd_uadd_left {A B C : BitSeq V} {n M e : ℕ} (hA : BitSeq.Bounded A n M e)
    (hB : BitSeq.Bounded B n M e) (hC : BitSeq.Bounded C n M e) :
    BitSeq.Bounded (uadd (uadd A B) C) n (uaddSize n (uaddSize n M)) (e + 14) :=
  (bounded_uadd_common (bounded_uadd_common hA hB) hC.lift_uadd).mono_bdd

@[blueprint "aux:arithimpl-ulaw-bounded-uadd-uadd-right"
  (statement := /-- If $A,B,C$ are $(n,M,e)$-bounded then $A+(B+C)$ is
    $(n,\mathrm{uaddSize}(n,\mathrm{uaddSize}(n,M)),e+14)$-bounded. -/)]
theorem bounded_uadd_uadd_right {A B C : BitSeq V} {n M e : ℕ} (hA : BitSeq.Bounded A n M e)
    (hB : BitSeq.Bounded B n M e) (hC : BitSeq.Bounded C n M e) :
    BitSeq.Bounded (uadd A (uadd B C)) n (uaddSize n (uaddSize n M)) (e + 14) :=
  (bounded_uadd_common hA.lift_uadd (bounded_uadd_common hB hC)).mono_bdd

@[blueprint "aux:arithimpl-ulaw-bounded-lift-uadd-two"
  (statement := /-- An $(n,M,e)$-bounded bit sequence is
    $(n,\mathrm{uaddSize}(n,\mathrm{uaddSize}(n,M)),e+14)$-bounded: the bounds of a sum of
    three such sequences. -/)]
theorem BitSeq.Bounded.lift_uadd₂ {X : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e) :
    BitSeq.Bounded X n (uaddSize n (uaddSize n M)) (e + 14) :=
  hX.lift_uadd.lift_uadd.mono_bdd

end SumBounds

/-! ### Congruence -/

section Congr

variable {V : Type u}

/-- The step of congruence: from the two carry recurrences, the equivalences of the bits at
position `i` and the invariant `c ⟺ c'` conclude the invariant `u ⟺ u'` at the next
position. -/
@[blueprint "aux:arithimpl-ulaw-congrsteplaw"
  (statement := /-- The law $u\Leftrightarrow\mathrm{maj}(a,b,c),\
    u'\Leftrightarrow\mathrm{maj}(a',b',c'),\ a\Leftrightarrow a',\ b\Leftrightarrow b',\
    c\Leftrightarrow c'\vdash u\Leftrightarrow u'$ over eight formulas. -/)]
def uaddCongrStepLaw (a a' b b' c c' u u' : Formula V) : Law V where
  hyps := Formula.iffSeqs u (maj3 a b c) ++ Formula.iffSeqs u' (maj3 a' b' c') ++
    Formula.iffSeqs a a' ++ Formula.iffSeqs b b' ++ Formula.iffSeqs c c'
  concl := Formula.iffSeqs u u'

/-- The bits of the two sums at one position: from `a ⟺ a'`, `b ⟺ b'`, `c ⟺ c'` conclude
`a ⊕ b ⊕ c ⟺ a' ⊕ b' ⊕ c'`. -/
@[blueprint "aux:arithimpl-ulaw-congrbitlaw"
  (statement := /-- The law $a\Leftrightarrow a',\ b\Leftrightarrow b',\ c\Leftrightarrow c'
    \vdash a\oplus b\oplus c\Leftrightarrow a'\oplus b'\oplus c'$ over six formulas. -/)]
def uaddCongrBitLaw (a a' b b' c c' : Formula V) : Law V where
  hyps := Formula.iffSeqs a a' ++ Formula.iffSeqs b b' ++ Formula.iffSeqs c c'
  concl := Formula.iffSeqs (xor3 a b c) (xor3 a' b' c')

@[blueprint "aux:arithimpl-ulaw-congrsteplaw-valid"
  (statement := /-- The step law of congruence is valid over eight atoms. -/)]
theorem uaddCongrStepLaw_valid :
    (uaddCongrStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      Law (Fin 8)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-ulaw-congrbitlaw-valid"
  (statement := /-- The bit law of congruence is valid over six atoms. -/)]
theorem uaddCongrBitLaw_valid :
    (uaddCongrBitLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-ulaw-congrsteplaw-subst"
  (statement := /-- The step law of congruence at the formulas $a,a',b,b',c,c',u,u'$ is the
    instance of the abstract law under the substitution of these formulas for the atoms
    $0,\dots,7$. -/)]
theorem uaddCongrStepLaw_subst (a a' b b' c c' u u' : Formula V) :
    (uaddCongrStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      Law (Fin 8)).subst ![a, a', b, b', c, c', u, u'] = uaddCongrStepLaw a a' b b' c c' u u' :=
  rfl

@[blueprint "aux:arithimpl-ulaw-congrbitlaw-subst"
  (statement := /-- The bit law of congruence at $a,a',b,b',c,c'$ is the instance of the
    abstract law. -/)]
theorem uaddCongrBitLaw_subst (a a' b b' c c' : Formula V) :
    (uaddCongrBitLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).subst
      ![a, a', b, b', c, c'] = uaddCongrBitLaw a a' b b' c c' := rfl

@[blueprint "aux:arithimpl-ulaw-congrstep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,X',Y,Y'$ and $i<n$: the eight formulas $X_i$,
    $X'_i$, $Y_i$, $Y'_i$, $C_i(X,Y)$, $C_i(X',Y')$, $C_{i+1}(X,Y)$, $C_{i+1}(X',Y')$ have size
    $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem uaddCongrStep_atoms {X X' Y Y' : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hX' : BitSeq.Bounded X' n M e) (hY : BitSeq.Bounded Y n M e)
    (hY' : BitSeq.Bounded Y' n M e) (hi : i < n) :
    ∀ v, (![X i, X' i, Y i, Y' i, carry X Y i, carry X' Y' i, carry X Y (i + 1),
        carry X' Y' (i + 1)] v).size ≤ M + carrySize n M ∧
      (![X i, X' i, Y i, Y' i, carry X Y i, carry X' Y' i, carry X Y (i + 1),
        carry X' Y' (i + 1)] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hX' i hi)) <|
    bdd_vecCons (bdd_mono (hY i hi)) <| bdd_vecCons (bdd_mono (hY' i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX' hY' hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX' hY' hi)) bdd_vecEmpty

@[blueprint "aux:arithimpl-ulaw-congrbit-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,X',Y,Y'$ and $i<n$: the six formulas $X_i$,
    $X'_i$, $Y_i$, $Y'_i$, $C_i(X,Y)$, $C_i(X',Y')$ have size $\le M+\mathrm{carrySize}(n,M)$
    and depth $\le e+3$. -/)]
theorem uaddCongrBit_atoms {X X' Y Y' : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hX' : BitSeq.Bounded X' n M e) (hY : BitSeq.Bounded Y n M e)
    (hY' : BitSeq.Bounded Y' n M e) (hi : i < n) :
    ∀ v, (![X i, X' i, Y i, Y' i, carry X Y i, carry X' Y' i] v).size ≤ M + carrySize n M ∧
      (![X i, X' i, Y i, Y' i, carry X Y i, carry X' Y' i] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hX' i hi)) <|
    bdd_vecCons (bdd_mono (hY i hi)) <| bdd_vecCons (bdd_mono (hY' i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX' hY' hi.le)) bdd_vecEmpty

end Congr

@[blueprint "lem:arith-add-ucongr-derivable"
  (statement := /-- \emph{Congruence of addition in PTK:} the law
    $X\equiv_nX',\ Y\equiv_nY'\vdash X+Y\equiv_nX'+Y',\ C_n(X,Y)\Leftrightarrow C_n(X',Y')$ is
    derivable with depth $e+15$ and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded
    operands. -/)]
theorem uaddCongrLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X X' Y Y' : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded X' n M e → BitSeq.Bounded Y n M e →
      BitSeq.Bounded Y' n M e →
      (uaddCongrLaw X X' Y Y' n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X X' Y Y' n M e hX hX' hY hY' =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $C_i=C_i(X,Y)$, $C'_i=C_i(X',Y')$. The invariant at position $i$ is
    $\mathrm{Inv}_i=(C_i\Leftrightarrow C'_i)$ (two sequents). The derivation has depth $e+12$
    (the carry recurrence). -/
    let H : Set (Sequent V) := {H | H ∈ (uaddCongrLaw X X' Y Y' n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i => Formula.iffSeqs (carry X Y i) (carry X' Y' i)
    /-- The hypotheses $X\equiv_nX'$, $Y\equiv_nY'$ of the law and the lines of the
    invariants. -/
    have hXX : ∀ k, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
        (BitSeq.eqSeqs X X' n) := fun k =>
      (DerivesEach.eqSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_left _ hP)) hX
        hX').mono_depth
    have hYY : ∀ k, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
        (BitSeq.eqSeqs Y Y' n) := fun k =>
      (DerivesEach.eqSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_right _ hP)) hY
        hY').mono_depth
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
        (size_depth_carry_le hX hY (hik.trans hk))
        (size_depth_carry_le hX' hY' (hik.trans hk))).mono_depth
    /-- Base: $C_0$ and $C'_0$ are the same formula (the empty disjunction). -/
    have h0 : DerivesEach H (e + 15) _ (Inv 0) :=
      (DerivesEach.iffSeqs_refl_le (size_depth_carry_le hX hY (Nat.zero_le n))).mono_depth
    /-- Step ($i<n$): the step law at $a=X_i$, $a'=X'_i$, $b=Y_i$, $b'=Y'_i$, $c=C_i$,
    $c'=C'_i$, $u=C_{i+1}$, $u'=C'_{i+1}$; its hypotheses are the two carry recurrences at
    $i$, the hypotheses of the law at $i$ and the lines of $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 15) _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ uaddCongrStepLaw_valid (k := 3) (by decide) _
        (uaddCongrStepLaw_subst (X i) (X' i) (Y i) (Y' i) (carry X Y i) (carry X' Y' i)
          (carry X Y (i + 1)) (carry X' Y' (i + 1)))
        (uaddCongrStep_atoms hX hX' hY hY' hi) (by omega)
        (((((hR _ X Y n M e i hX hY hi).mono_depth.append
          (hR _ X' Y' n M e i hX' hY' hi).mono_depth).append ((hXX i).eqSeqs_bit hi)).append
          ((hYY i).eqSeqs_bit hi)).append (hline i i le_rfl hi.le))
    /-- Bits ($i<n$): the bit law gives $(X+Y)_i\Leftrightarrow(X'+Y')_i$ from the hypotheses
    of the law at $i$ and the lines of $\mathrm{Inv}_i$. -/
    have hbits : DerivesEach (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
        (BitSeq.eqSeqs (uadd X Y) (uadd X' Y') n) :=
      DerivesEach.eqSeqs fun i hi =>
        Law.step_of_abstract _ uaddCongrBitLaw_valid (k := 6) (by decide) _
          (uaddCongrBitLaw_subst (X i) (X' i) (Y i) (Y' i) (carry X Y i) (carry X' Y' i))
          (uaddCongrBit_atoms hX hX' hY hY' hi) (by omega)
          ((((hXX n).eqSeqs_bit hi).append ((hYY n).eqSeqs_bit hi)).append
            (hline i n hi.le le_rfl))
    /-- Assembly: the unrolled induction; the second conclusion is the last invariant. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep
      (hbits.append (hline n n le_rfl le_rfl))
  case hf => poly_bdd

/-! ### (ii) The numbers of hypotheses of the laws of this file -/

section Lengths

variable {V : Type u}

@[blueprint "aux:arithimpl-ulaw-length-ucongr-hyps"
  (statement := /-- The congruence law at a horizon $n\le m$ has at most $4m$ hypothesis
    sequents. -/)]
theorem length_uaddCongrLaw_hyps (X X' Y Y' : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
    (uaddCongrLaw X X' Y Y' n).hyps.length ≤ 4 * m := by
  simp only [uaddCongrLaw, List.length_append, BitSeq.length_eqSeqs]
  omega

@[blueprint "aux:arithimpl-ulaw-length-ucancel-hyps"
  (statement := /-- The cancellation law at a horizon $n\le m$ has at most $2m$ hypothesis
    sequents. -/)]
theorem length_uaddCancelLaw_hyps (X Y Z : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
    (uaddCancelLaw X Y Z n).hyps.length ≤ 2 * m := by
  simp only [uaddCancelLaw, BitSeq.length_eqSeqs]
  omega

@[blueprint "aux:arithimpl-ulaw-length-uzero-hyps"
  (statement := /-- The zero law at a horizon $n\le m$ has at most $m$ hypothesis
    sequents. -/)]
theorem length_uaddZeroLaw_hyps (X Z : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
    (uaddZeroLaw X Z n).hyps.length ≤ m := by
  simp only [uaddZeroLaw, BitSeq.length_zeroSeqs]
  omega

@[blueprint "aux:arithimpl-ulaw-length-ueqzero-hyps"
  (statement := /-- The law of zero sums at the horizon $n$ has at most $n+3$ hypothesis
    sequents. -/)]
theorem length_uaddEqZeroLaw_hyps (X Y : BitSeq V) (n : ℕ) :
    (uaddEqZeroLaw X Y n).hyps.length ≤ n + 3 := by
  simp only [uaddEqZeroLaw, List.length_append, BitSeq.length_zeroSeqs, List.length_cons,
    List.length_nil]
  omega

@[blueprint "aux:arithimpl-ulaw-length-uhigh-hyps"
  (statement := /-- The law of the high bits of a sum at a horizon $n\le m$ has at most $2m$
    hypothesis sequents. -/)]
theorem length_uaddHighLaw_hyps (X Y : BitSeq V) (W : ℕ) {n m : ℕ} (hn : n ≤ m) :
    (uaddHighLaw X Y W n).hyps.length ≤ 2 * m := by
  simp only [uaddHighLaw, List.length_append, BitSeq.length_zeroSeqs]
  omega

end Lengths

@[blueprint "aux:arithimpl-ulaw-ucongr-each"
  (statement := /-- \emph{Congruence of addition, as it is used.} There is a constant $c$ such
    that for $(n,M,e)$-bounded $X,X',Y,Y'$, every depth $D\ge e+15$ and every set $\mathcal H$
    of hypotheses: if $X\equiv_nX'$ is derivable from $\mathcal H$ with depth $D$ and size
    $s_1$ and $Y\equiv_nY'$ with size $s_2$, then $X+Y\equiv_nX'+Y'$ is derivable from
    $\mathcal H$ with depth $D$ and size $4n(s_1+s_2)+c\,((n+1)(M+1))^c$. -/)]
theorem uaddCongr_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X X' Y Y' : BitSeq V) (n M e D s₁ s₂ : ℕ), BitSeq.Bounded X n M e →
      BitSeq.Bounded X' n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Y' n M e → e + 15 ≤ D →
      DerivesEach hyps D s₁ (BitSeq.eqSeqs X X' n) →
      DerivesEach hyps D s₂ (BitSeq.eqSeqs Y Y' n) →
      DerivesEach hyps D (4 * n * (s₁ + s₂) + c * ((n + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (uadd X Y) (uadd X' Y') n) := by
  obtain ⟨c, hc⟩ := uaddCongrLaw_derivable.{u}
  exact ⟨c, fun hyps X X' Y Y' n M e D s₁ s₂ hX hX' hY hY' hD h₁ h₂ =>
    ((hc X X' Y Y' n M e hX hX' hY hY').apply (r := 4 * n) hD
      (length_uaddCongrLaw_hyps X X' Y Y' le_rfl) (h₁.append h₂)).left⟩

/-! ### Associativity -/

section Assoc

variable {V : Type u}

/-- The invariant of associativity for four carries `a, b` (left bracketing) and `c, d` (right
bracketing): "`a + b = c + d` as numbers in `{0, 1, 2}`", as four sequents. -/
@[blueprint "aux:arithimpl-ulaw-associnv"
  (statement := /-- For four formulas $a,b,c,d$ the list of the four sequents of
    $T_{2,1}(a,b)\Leftrightarrow T_{2,1}(c,d)$ and $T_{2,2}(a,b)\Leftrightarrow T_{2,2}(c,d)$:
    the numbers of true formulas among $a,b$ and among $c,d$ are equal. -/)]
def uaddAssocInv (a b c d : Formula V) : List (Sequent V) :=
  Formula.iffSeqs (thr 1 [a, b]) (thr 1 [c, d]) ++ Formula.iffSeqs (thr 2 [a, b]) (thr 2 [c, d])

/-- The step of associativity over the bits `x, y, z` at position `i`, the four carries
`c₁, …, c₄` into `i` and the four carries `d₁, …, d₄` into `i + 1`: from the four carry
recurrences and the invariant at `i` conclude the invariant at `i + 1` and the equivalence of
the bits of the two sums at `i`. -/
@[blueprint "aux:arithimpl-ulaw-assocsteplaw"
  (statement := /-- The law over eleven formulas $x,y,z,c_1,\dots,c_4,d_1,\dots,d_4$ with the
    hypotheses $d_1\Leftrightarrow\mathrm{maj}(x,y,c_1)$,
    $d_2\Leftrightarrow\mathrm{maj}(x\oplus y\oplus c_1,z,c_2)$,
    $d_3\Leftrightarrow\mathrm{maj}(y,z,c_3)$,
    $d_4\Leftrightarrow\mathrm{maj}(x,y\oplus z\oplus c_3,c_4)$ and
    $\mathrm{Inv}(c_1,c_2,c_3,c_4)$, and the conclusions $\mathrm{Inv}(d_1,d_2,d_3,d_4)$ and
    $(x\oplus y\oplus c_1)\oplus z\oplus c_2\Leftrightarrow x\oplus(y\oplus z\oplus c_3)\oplus
    c_4$. (Both sides count $x+y+z$ plus the incoming carries.) -/)]
def uaddAssocStepLaw (x y z c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : Formula V) : Law V where
  hyps := Formula.iffSeqs d₁ (maj3 x y c₁) ++ Formula.iffSeqs d₂ (maj3 (xor3 x y c₁) z c₂) ++
    Formula.iffSeqs d₃ (maj3 y z c₃) ++ Formula.iffSeqs d₄ (maj3 x (xor3 y z c₃) c₄) ++
    uaddAssocInv c₁ c₂ c₃ c₄
  concl := uaddAssocInv d₁ d₂ d₃ d₄ ++
    Formula.iffSeqs (xor3 (xor3 x y c₁) z c₂) (xor3 x (xor3 y z c₃) c₄)

@[blueprint "aux:arithimpl-ulaw-assocsteplaw-valid"
  (statement := /-- The step law of associativity is valid over eleven atoms (a check of
    $2^{11}$ assignments). -/)]
theorem uaddAssocStepLaw_valid :
    (uaddAssocStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : Law (Fin 11)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-ulaw-assocsteplaw-subst"
  (statement := /-- The step law of associativity at eleven formulas is the instance of the
    abstract law under the substitution of these formulas for the atoms $0,\dots,10$. -/)]
theorem uaddAssocStepLaw_subst (x y z c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : Formula V) :
    (uaddAssocStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : Law (Fin 11)).subst ![x, y, z, c₁, c₂, c₃, c₄, d₁, d₂, d₃, d₄] =
      uaddAssocStepLaw x y z c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ := rfl

@[blueprint "aux:arithimpl-ulaw-associnv-bdd"
  (statement := /-- For $(n,M,e)$-bounded $X,Y,Z$, $i\le n$ and every $j$: the formulas
    $T_{2,j}(C_i(X,Y),C_i(X+Y,Z))$ and $T_{2,j}(C_i(Y,Z),C_i(X,Y+Z))$ of the invariant of
    associativity have size
    $\le2(\mathrm{carrySize}(n,M)+\mathrm{carrySize}(n,\mathrm{uaddSize}(n,M)))+1$ and depth
    $\le e+11$. -/)]
theorem uaddAssocInv_bdd {X Y Z : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e) (hi : i ≤ n) (j : ℕ) :
    ((thr j [carry X Y i, carry (uadd X Y) Z i]).size ≤
        2 * (carrySize n M + carrySize n (uaddSize n M)) + 1 ∧
      (thr j [carry X Y i, carry (uadd X Y) Z i]).depth ≤ e + 11) ∧
    ((thr j [carry Y Z i, carry X (uadd Y Z) i]).size ≤
        2 * (carrySize n M + carrySize n (uaddSize n M)) + 1 ∧
      (thr j [carry Y Z i, carry X (uadd Y Z) i]).depth ≤ e + 11) :=
  ⟨bdd_thr_pair (M := carrySize n M + carrySize n (uaddSize n M)) (e := e + 10) j
      (bdd_mono (size_depth_carry_le hX hY hi))
      (bdd_mono (size_depth_carry_le (bounded_uadd_common hX hY) hZ.lift_uadd hi)),
    bdd_thr_pair (M := carrySize n M + carrySize n (uaddSize n M)) (e := e + 10) j
      (bdd_mono (size_depth_carry_le hY hZ hi))
      (bdd_mono (size_depth_carry_le hX.lift_uadd (bounded_uadd_common hY hZ) hi))⟩

@[blueprint "aux:arithimpl-ulaw-assocstep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y,Z$ and $i<n$: the eleven formulas $X_i$, $Y_i$,
    $Z_i$, the carries $C_i(X,Y)$, $C_i(X+Y,Z)$, $C_i(Y,Z)$, $C_i(X,Y+Z)$ and the same four
    carries into $i+1$ have size
    $\le M+\mathrm{carrySize}(n,M)+\mathrm{carrySize}(n,\mathrm{uaddSize}(n,M))$ and depth
    $\le e+10$. -/)]
theorem uaddAssocStep_atoms {X Y Z : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, Z i, carry X Y i, carry (uadd X Y) Z i, carry Y Z i,
        carry X (uadd Y Z) i, carry X Y (i + 1), carry (uadd X Y) Z (i + 1), carry Y Z (i + 1),
        carry X (uadd Y Z) (i + 1)] v).size ≤
          M + carrySize n M + carrySize n (uaddSize n M) ∧
      (![X i, Y i, Z i, carry X Y i, carry (uadd X Y) Z i, carry Y Z i,
        carry X (uadd Y Z) i, carry X Y (i + 1), carry (uadd X Y) Z (i + 1), carry Y Z (i + 1),
        carry X (uadd Y Z) (i + 1)] v).depth ≤ e + 10 := by
  have hXY := bounded_uadd_common hX hY
  have hYZ := bounded_uadd_common hY hZ
  have hX' := hX.lift_uadd
  have hZ' := hZ.lift_uadd
  exact bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (hZ i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hXY hZ' hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hZ hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX' hYZ hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hY hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hXY hZ' hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hZ hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX' hYZ hi)) bdd_vecEmpty

end Assoc

@[blueprint "lem:arith-add-uassoc-derivable"
  (statement := /-- \emph{Unsigned associativity in PTK:} $\vdash(X+Y)+Z\equiv_nX+(Y+Z)$ is
    derivable with depth $e+22$ and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded
    operands. -/)]
theorem uaddAssocLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y Z : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Z n M e →
      (uaddAssocLaw X Y Z n).Derivable (e + 22) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y Z n M e hX hY hZ =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: the four carries $C^1_i=C_i(X,Y)$, $C^2_i=C_i(X+Y,Z)$, $C^3_i=C_i(Y,Z)$,
    $C^4_i=C_i(X,Y+Z)$. The invariant at position $i$ says $C^1_i+C^2_i=C^3_i+C^4_i$ (as
    numbers in $\{0,1,2\}$): four sequents. The operands $X+Y$, $Y+Z$ have depth $e+7$, the
    carries $C^2,C^4$ depth $e+10$; the derivation has depth $e+20$. -/
    let H : Set (Sequent V) := {H | H ∈ (uaddAssocLaw X Y Z n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i =>
      uaddAssocInv (carry X Y i) (carry (uadd X Y) Z i) (carry Y Z i) (carry X (uadd Y Z) i)
    have hXY := bounded_uadd_common hX hY
    have hYZ := bounded_uadd_common hY hZ
    have hX' := hX.lift_uadd
    have hZ' := hZ.lift_uadd
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 22) _ (Inv i) := fun i k hik hk =>
      ((DerivesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, List.mem_append_left _ hP⟩)
          (uaddAssocInv_bdd hX hY hZ (hik.trans hk) 1).1
          (uaddAssocInv_bdd hX hY hZ (hik.trans hk) 1).2).append
        (DerivesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, List.mem_append_right _ hP⟩)
          (uaddAssocInv_bdd hX hY hZ (hik.trans hk) 2).1
          (uaddAssocInv_bdd hX hY hZ (hik.trans hk) 2).2)).mono_depth
    /-- Base: the four carries into the position $0$ are the same formula (the empty
    disjunction). -/
    have h0 : DerivesEach H (e + 22) _ (Inv 0) :=
      ((DerivesEach.iffSeqs_refl_le (uaddAssocInv_bdd hX hY hZ (Nat.zero_le n) 1).1).append
        (DerivesEach.iffSeqs_refl_le (uaddAssocInv_bdd hX hY hZ (Nat.zero_le n) 2).1)).mono_depth
    /-- Position $i<n$: the step law at $x=X_i$, $y=Y_i$, $z=Z_i$, the four carries into $i$
    and into $i+1$; its hypotheses are the carry recurrences at $i$ of the four sums $X+Y$,
    $(X+Y)+Z$, $Y+Z$, $X+(Y+Z)$ and the lines of $\mathrm{Inv}_i$. Its conclusions are
    $\mathrm{Inv}_{i+1}$ and $((X+Y)+Z)_i\Leftrightarrow(X+(Y+Z))_i$. -/
    have hall : ∀ i k, i < n → i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 22) _
          (Inv (i + 1) ++ Formula.iffSeqs (uadd (uadd X Y) Z i) (uadd X (uadd Y Z) i)) :=
      fun i k hi hik hk =>
      Law.step_of_abstract _ uaddAssocStepLaw_valid (k := 10) (by decide) _
        (uaddAssocStepLaw_subst (X i) (Y i) (Z i) (carry X Y i) (carry (uadd X Y) Z i)
          (carry Y Z i) (carry X (uadd Y Z) i) (carry X Y (i + 1)) (carry (uadd X Y) Z (i + 1))
          (carry Y Z (i + 1)) (carry X (uadd Y Z) (i + 1)))
        (uaddAssocStep_atoms hX hY hZ hi) (by omega)
        (((((hR _ X Y n M e i hX hY hi).mono_depth.append
          (hR _ (uadd X Y) Z n _ _ i hXY hZ' hi).mono_depth).append
          (hR _ Y Z n M e i hY hZ hi).mono_depth).append
          (hR _ X (uadd Y Z) n _ _ i hX' hYZ hi).mono_depth).append (hline i k hik hk))
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ with four sequents per
    invariant. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 4) (fun _ _ => le_rfl) h0
      (fun i hi => (hall i i hi le_rfl hi.le).left)
      (DerivesEach.eqSeqs fun i hi => (hall i n hi hi.le le_rfl).right)
  case hf => poly_bdd

/-! ### Zero -/

section Zero

variable {V : Type u}

/-- The step of the zero law: from the carry recurrence `x ⟺ maj(a, z, c)`, `z ⟹` and the
invariant `c ⟹` conclude the invariant `x ⟹` at the next position. -/
@[blueprint "aux:arithimpl-ulaw-zerosteplaw"
  (statement := /-- The law $x\Leftrightarrow\mathrm{maj}(a,z,c),\ (z\Rightarrow),\
    (c\Rightarrow)\vdash(x\Rightarrow)$ over four formulas. -/)]
def uaddZeroStepLaw (a z c x : Formula V) : Law V where
  hyps := Formula.iffSeqs x (maj3 a z c) ++ [[z] ⟹ [], [c] ⟹ []]
  concl := [[x] ⟹ []]

/-- The bits of the sum with zero at one position: from `z ⟹` and `c ⟹` conclude
`a ⊕ z ⊕ c ⟺ a`. -/
@[blueprint "aux:arithimpl-ulaw-zerobitlaw"
  (statement := /-- The law $(z\Rightarrow),\ (c\Rightarrow)\vdash a\oplus z\oplus
    c\Leftrightarrow a$ over three formulas. -/)]
def uaddZeroBitLaw (a z c : Formula V) : Law V where
  hyps := [[z] ⟹ [], [c] ⟹ []]
  concl := Formula.iffSeqs (xor3 a z c) a

@[blueprint "aux:arithimpl-ulaw-zerosteplaw-valid"
  (statement := /-- The step law of the zero law is valid over four atoms. -/)]
theorem uaddZeroStepLaw_valid :
    (uaddZeroStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-zerobitlaw-valid"
  (statement := /-- The bit law of the zero law is valid over three atoms. -/)]
theorem uaddZeroBitLaw_valid : (uaddZeroBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-zerosteplaw-subst"
  (statement := /-- The step law of the zero law at $a,z,c,x$ is the instance of the abstract
    law. -/)]
theorem uaddZeroStepLaw_subst (a z c x : Formula V) :
    (uaddZeroStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![a, z, c, x] =
      uaddZeroStepLaw a z c x := rfl

@[blueprint "aux:arithimpl-ulaw-zerobitlaw-subst"
  (statement := /-- The bit law of the zero law at $a,z,c$ is the instance of the abstract
    law. -/)]
theorem uaddZeroBitLaw_subst (a z c : Formula V) :
    (uaddZeroBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![a, z, c] =
      uaddZeroBitLaw a z c := rfl

end Zero

@[blueprint "lem:arith-add-uzero-derivable"
  (statement := /-- \emph{Zero in PTK:} $Z\equiv_n\underline0\vdash X+Z\equiv_nX,\
    (C_n(X,Z)\Rightarrow)$ is derivable with depth $e+15$ and size $c\,((n+1)(M+1))^c$, for
    $(n,M,e)$-bounded operands. -/)]
theorem uaddZeroLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Z : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Z n M e →
      (uaddZeroLaw X Z n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Z n M e hX hZ =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $C_i=C_i(X,Z)$. The invariant at position $i$ is the one sequent
    $\mathrm{Inv}_i=(C_i\Rightarrow)$: no carry occurs. The derivation has depth $e+12$. -/
    let H : Set (Sequent V) := {H | H ∈ (uaddZeroLaw X Z n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i => [[carry X Z i] ⟹ []]
    /-- The hypotheses $Z_i\Rightarrow$ of the law and the lines of the invariants. -/
    have hZ0 : ∀ k, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
        (BitSeq.zeroSeqs Z 0 n) := fun k =>
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl hP) (fun i _ hb => hZ i hb)).mono_depth
    have hline : ∀ i k, i ≤ k → k ≤ n →
        Derives (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ ([carry X Z i] ⟹ []) :=
      fun i k hik hk => (derives_zero_of_hyp (Or.inr ⟨i, hik, List.mem_singleton_self _⟩)
        (size_depth_carry_le hX hZ (hik.trans hk))).mono_depth
    /-- Base: $C_0$ is the empty disjunction. -/
    have h0 : DerivesEach H (e + 15) _ (Inv 0) :=
      DerivesEach.single (carry_zero_derives X Z).mono_depth
    /-- Step ($i<n$): the step law at $a=X_i$, $z=Z_i$, $c=C_i$, $x=C_{i+1}$; its hypotheses
    are the carry recurrence at $i$, the hypothesis $Z_i\Rightarrow$ of the law and the line
    of $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 15) _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ uaddZeroStepLaw_valid (k := 3) (by decide) _
        (uaddZeroStepLaw_subst (X i) (Z i) (carry X Z i) (carry X Z (i + 1)))
        (carryStep_atoms hX hZ hi) (by omega)
        ((hR _ X Z n M e i hX hZ hi).mono_depth.append
          (DerivesEach.cons ((hZ0 i).zeroSeqs_bit (Nat.zero_le i) hi)
            (DerivesEach.single (hline i i le_rfl hi.le))))
    /-- Bits ($i<n$): the bit law gives $(X+Z)_i\Leftrightarrow X_i$ from $Z_i\Rightarrow$ and
    the line of $\mathrm{Inv}_i$. -/
    have hbits : DerivesEach (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
        (BitSeq.eqSeqs (uadd X Z) X n) :=
      DerivesEach.eqSeqs fun i hi =>
        Law.step_of_abstract _ uaddZeroBitLaw_valid (k := 6) (by decide) _
          (uaddZeroBitLaw_subst (X i) (Z i) (carry X Z i))
          (carryBit_atoms hX hZ hi) (by omega)
          (DerivesEach.cons ((hZ0 n).zeroSeqs_bit (Nat.zero_le i) hi)
            (DerivesEach.single (hline i n hi.le le_rfl)))
    /-- Assembly: the unrolled induction with one sequent per invariant; the second conclusion
    is the last invariant. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
      (hbits.append (DerivesEach.single (hline n n le_rfl le_rfl)))
  case hf => poly_bdd

/-! ### Cancellation -/

section Cancel

variable {V : Type u}

/-- The step of cancellation: from the two carry recurrences, the hypothesis of the law at
position `i` and the invariant `c ⟺ c'` conclude the invariant `u ⟺ u'` at the next
position. -/
@[blueprint "aux:arithimpl-ulaw-cancelsteplaw"
  (statement := /-- The law $u\Leftrightarrow\mathrm{maj}(x,z,c),\
    u'\Leftrightarrow\mathrm{maj}(y,z,c'),\ x\oplus z\oplus c\Leftrightarrow y\oplus z\oplus c',\
    c\Leftrightarrow c'\vdash u\Leftrightarrow u'$ over seven formulas. -/)]
def uaddCancelStepLaw (x y z c c' u u' : Formula V) : Law V where
  hyps := Formula.iffSeqs u (maj3 x z c) ++ Formula.iffSeqs u' (maj3 y z c') ++
    Formula.iffSeqs (xor3 x z c) (xor3 y z c') ++ Formula.iffSeqs c c'
  concl := Formula.iffSeqs u u'

/-- The bits at one position: from `x ⊕ z ⊕ c ⟺ y ⊕ z ⊕ c'` and `c ⟺ c'` conclude
`x ⟺ y`. -/
@[blueprint "aux:arithimpl-ulaw-cancelbitlaw"
  (statement := /-- The law $x\oplus z\oplus c\Leftrightarrow y\oplus z\oplus c',\
    c\Leftrightarrow c'\vdash x\Leftrightarrow y$ over five formulas. -/)]
def uaddCancelBitLaw (x y z c c' : Formula V) : Law V where
  hyps := Formula.iffSeqs (xor3 x z c) (xor3 y z c') ++ Formula.iffSeqs c c'
  concl := Formula.iffSeqs x y

@[blueprint "aux:arithimpl-ulaw-cancelsteplaw-valid"
  (statement := /-- The step law of cancellation is valid over seven atoms. -/)]
theorem uaddCancelStepLaw_valid :
    (uaddCancelStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-ulaw-cancelbitlaw-valid"
  (statement := /-- The bit law of cancellation is valid over five atoms. -/)]
theorem uaddCancelBitLaw_valid :
    (uaddCancelBitLaw (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-ulaw-cancelsteplaw-subst"
  (statement := /-- The step law of cancellation at $x,y,z,c,c',u,u'$ is the instance of the
    abstract law. -/)]
theorem uaddCancelStepLaw_subst (x y z c c' u u' : Formula V) :
    (uaddCancelStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).subst ![x, y, z, c, c', u, u'] = uaddCancelStepLaw x y z c c' u u' := rfl

@[blueprint "aux:arithimpl-ulaw-cancelbitlaw-subst"
  (statement := /-- The bit law of cancellation at $x,y,z,c,c'$ is the instance of the
    abstract law. -/)]
theorem uaddCancelBitLaw_subst (x y z c c' : Formula V) :
    (uaddCancelBitLaw (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).subst
      ![x, y, z, c, c'] = uaddCancelBitLaw x y z c c' := rfl

@[blueprint "aux:arithimpl-ulaw-cancelstep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y,Z$ and $i<n$: the seven formulas $X_i$, $Y_i$,
    $Z_i$, $C_i(X,Z)$, $C_i(Y,Z)$, $C_{i+1}(X,Z)$, $C_{i+1}(Y,Z)$ have size
    $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem uaddCancelStep_atoms {X Y Z : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, Z i, carry X Z i, carry Y Z i, carry X Z (i + 1),
        carry Y Z (i + 1)] v).size ≤ M + carrySize n M ∧
      (![X i, Y i, Z i, carry X Z i, carry Y Z i, carry X Z (i + 1),
        carry Y Z (i + 1)] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (hZ i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hZ hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hZ hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hZ hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hZ hi)) bdd_vecEmpty

@[blueprint "aux:arithimpl-ulaw-cancelbit-atoms"
  (statement := /-- For $(n,M,e)$-bounded $X,Y,Z$ and $i<n$: the five formulas $X_i$, $Y_i$,
    $Z_i$, $C_i(X,Z)$, $C_i(Y,Z)$ have size $\le M+\mathrm{carrySize}(n,M)$ and depth
    $\le e+3$. -/)]
theorem uaddCancelBit_atoms {X Y Z : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e) (hi : i < n) :
    ∀ v, (![X i, Y i, Z i, carry X Z i, carry Y Z i] v).size ≤ M + carrySize n M ∧
      (![X i, Y i, Z i, carry X Z i, carry Y Z i] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
    bdd_vecCons (bdd_mono (hZ i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hZ hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hZ hi.le)) bdd_vecEmpty

end Cancel

@[blueprint "lem:arith-add-ucancel-derivable"
  (statement := /-- \emph{Cancellation in PTK:} $X+Z\equiv_nY+Z\vdash X\equiv_nY$ is derivable
    with depth $e+15$ and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem uaddCancelLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y Z : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Z n M e →
      (uaddCancelLaw X Y Z n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y Z n M e hX hY hZ =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $C_i=C_i(X,Z)$, $C'_i=C_i(Y,Z)$. The invariant at position $i$ is
    $\mathrm{Inv}_i=(C_i\Leftrightarrow C'_i)$ (two sequents). The derivation has depth
    $e+12$. -/
    let H : Set (Sequent V) := {H | H ∈ (uaddCancelLaw X Y Z n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i => Formula.iffSeqs (carry X Z i) (carry Y Z i)
    /-- The hypotheses $(X+Z)_i\Leftrightarrow(Y+Z)_i$ of the law and the lines of the
    invariants. -/
    have hhyp : ∀ k, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
        (BitSeq.eqSeqs (uadd X Z) (uadd Y Z) n) := fun k =>
      (DerivesEach.eqSeqs_of_hyps (fun _ hP => Or.inl hP) (bounded_uadd hX hZ)
        (bounded_uadd hY hZ)).mono_depth
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
        (size_depth_carry_le hX hZ (hik.trans hk))
        (size_depth_carry_le hY hZ (hik.trans hk))).mono_depth
    /-- Base: $C_0$ and $C'_0$ are the same formula (the empty disjunction). -/
    have h0 : DerivesEach H (e + 15) _ (Inv 0) :=
      (DerivesEach.iffSeqs_refl_le (size_depth_carry_le hX hZ (Nat.zero_le n))).mono_depth
    /-- Step ($i<n$): the step law at $x=X_i$, $y=Y_i$, $z=Z_i$, $c=C_i$, $c'=C'_i$,
    $u=C_{i+1}$, $u'=C'_{i+1}$; its hypotheses are the two carry recurrences at $i$, the
    hypothesis of the law at $i$ and the lines of $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 15) _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ uaddCancelStepLaw_valid (k := 6) (by decide) _
        (uaddCancelStepLaw_subst (X i) (Y i) (Z i) (carry X Z i) (carry Y Z i)
          (carry X Z (i + 1)) (carry Y Z (i + 1)))
        (uaddCancelStep_atoms hX hY hZ hi) (by omega)
        ((((hR _ X Z n M e i hX hZ hi).mono_depth.append
          (hR _ Y Z n M e i hY hZ hi).mono_depth).append ((hhyp i).eqSeqs_bit hi)).append
          (hline i i le_rfl hi.le))
    /-- Bits ($i<n$): the bit law gives $X_i\Leftrightarrow Y_i$ from the hypothesis of the law
    at $i$ and the lines of $\mathrm{Inv}_i$. -/
    have hbits : DerivesEach (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
        (BitSeq.eqSeqs X Y n) :=
      DerivesEach.eqSeqs fun i hi =>
        Law.step_of_abstract _ uaddCancelBitLaw_valid (k := 6) (by decide) _
          (uaddCancelBitLaw_subst (X i) (Y i) (Z i) (carry X Z i) (carry Y Z i))
          (uaddCancelBit_atoms hX hY hZ hi) (by omega)
          (((hhyp n).eqSeqs_bit hi).append (hline i n hi.le le_rfl))
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ with two sequents per
    invariant. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep hbits
  case hf => poly_bdd

/-! ### Interchange -/

@[blueprint "lem:arith-add-uinterchange-derivable"
  (statement := /-- \emph{Interchange in PTK:} $\vdash(A+B)+(C+D)\equiv_n(A+C)+(B+D)$ is
    derivable with depth $e+32$ and size $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded
    operands. -/)]
theorem uaddInterchangeLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (A B C D : BitSeq V)
    (n M e : ℕ), BitSeq.Bounded A n M e → BitSeq.Bounded B n M e → BitSeq.Bounded C n M e →
      BitSeq.Bounded D n M e →
      (uaddInterchangeLaw A B C D n).Derivable (e + 32) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cA, hAs⟩ := uaddAssocLaw_derivable.{u}
  obtain ⟨cC, hCm⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨cG, hG⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} A B C D n M e hA hB hC hD =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- An equational chain of five steps (with $\equiv$ for $\equiv_n$). The sums of two
    operands are $(n,\mathrm{uaddSize}(n,M),e+7)$-bounded, the sums of three operands
    $(n,\mathrm{uaddSize}(n,\mathrm{uaddSize}(n,M)),e+14)$-bounded; associativity is used at
    depth $\le e+7+22$ and congruence at depth $\le e+14+15$. -/
    let H : Set (Sequent V) := {H | H ∈ (uaddInterchangeLaw A B C D n).hyps}
    have rA : DerivesEach H (e + 32) _ (BitSeq.eqSeqs A A n) :=
      (DerivesEach.eqSeqs_refl hA).mono_depth
    /-- Step 1: $(A+B)+(C+D)\equiv A+(B+(C+D))$, associativity at $A,B,C+D$. -/
    have s1 : DerivesEach H (e + 32) _
        (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd A (uadd B (uadd C D))) n) :=
      ((hAs A B (uadd C D) n _ _ hA.lift_uadd hB.lift_uadd
        (bounded_uadd_common hC hD)).apply_nil rfl).mono_depth
    /-- Step 2: $A+(B+(C+D))\equiv A+((B+C)+D)$, congruence with associativity at $B,C,D$
    (reversed). -/
    have t2 : DerivesEach H (e + 32) _
        (BitSeq.eqSeqs (uadd B (uadd C D)) (uadd (uadd B C) D) n) :=
      ((hAs B C D n M e hB hC hD).apply_nil rfl).mono_depth.eqSeqs_symm
    have s2 : DerivesEach H (e + 32) _
        (BitSeq.eqSeqs (uadd A (uadd B (uadd C D))) (uadd A (uadd (uadd B C) D)) n) :=
      hG H A A (uadd B (uadd C D)) (uadd (uadd B C) D) n _ _ (e + 32) _ _ hA.lift_uadd₂
        hA.lift_uadd₂ (bounded_uadd_uadd_right hB hC hD) (bounded_uadd_uadd_left hB hC hD)
        (by omega) rA t2
    /-- Step 3: $A+((B+C)+D)\equiv A+((C+B)+D)$, congruence twice with commutativity at
    $B,C$. -/
    have t3 : DerivesEach H (e + 32) _
        (BitSeq.eqSeqs (uadd (uadd B C) D) (uadd (uadd C B) D) n) :=
      hG H (uadd B C) (uadd C B) D D n _ _ (e + 32) _ _ (bounded_uadd_common hB hC)
        (bounded_uadd_common hC hB) hD.lift_uadd hD.lift_uadd (by omega)
        ((hCm B C n M e hB hC).apply_nil rfl).mono_depth (DerivesEach.eqSeqs_refl hD).mono_depth
    have s3 : DerivesEach H (e + 32) _
        (BitSeq.eqSeqs (uadd A (uadd (uadd B C) D)) (uadd A (uadd (uadd C B) D)) n) :=
      hG H A A (uadd (uadd B C) D) (uadd (uadd C B) D) n _ _ (e + 32) _ _ hA.lift_uadd₂
        hA.lift_uadd₂ (bounded_uadd_uadd_left hB hC hD) (bounded_uadd_uadd_left hC hB hD)
        (by omega) rA t3
    /-- Step 4: $A+((C+B)+D)\equiv A+(C+(B+D))$, congruence with associativity at
    $C,B,D$. -/
    have t4 : DerivesEach H (e + 32) _
        (BitSeq.eqSeqs (uadd (uadd C B) D) (uadd C (uadd B D)) n) :=
      ((hAs C B D n M e hC hB hD).apply_nil rfl).mono_depth
    have s4 : DerivesEach H (e + 32) _
        (BitSeq.eqSeqs (uadd A (uadd (uadd C B) D)) (uadd A (uadd C (uadd B D))) n) :=
      hG H A A (uadd (uadd C B) D) (uadd C (uadd B D)) n _ _ (e + 32) _ _ hA.lift_uadd₂
        hA.lift_uadd₂ (bounded_uadd_uadd_left hC hB hD) (bounded_uadd_uadd_right hC hB hD)
        (by omega) rA t4
    /-- Step 5: $A+(C+(B+D))\equiv(A+C)+(B+D)$, associativity at $A,C,B+D$ (reversed). -/
    have s5 : DerivesEach H (e + 32) _
        (BitSeq.eqSeqs (uadd A (uadd C (uadd B D))) (uadd (uadd A C) (uadd B D)) n) :=
      ((hAs A C (uadd B D) n _ _ hA.lift_uadd hC.lift_uadd
        (bounded_uadd_common hB hD)).apply_nil rfl).mono_depth.eqSeqs_symm
    /-- Transitivity, four times. -/
    exact (((s1.eqSeqs_trans s2).eqSeqs_trans s3).eqSeqs_trans s4).eqSeqs_trans s5
  case hf => poly_bdd

/-! ### Zero sums and high bits -/

section EqZero

variable {V : Type u}

/-- The step of the zero-sum law (downwards): from the carry recurrence `u ⟺ maj(a, b, c)`,
the hypothesis `a ⊕ b ⊕ c ⟹` and the invariant `u ⟹` conclude `a ⟹`, `b ⟹` and the invariant
`c ⟹` at the position below. -/
@[blueprint "aux:arithimpl-ulaw-eqzerosteplaw"
  (statement := /-- The law $u\Leftrightarrow\mathrm{maj}(a,b,c),\ (a\oplus b\oplus
    c\Rightarrow),\ (u\Rightarrow)\vdash(a\Rightarrow),\ (b\Rightarrow),\ (c\Rightarrow)$ over
    four formulas: if the sum bit and the outgoing carry are false, then both bits and the
    incoming carry are false. -/)]
def uaddEqZeroStepLaw (a b c u : Formula V) : Law V where
  hyps := Formula.iffSeqs u (maj3 a b c) ++ [[xor3 a b c] ⟹ [], [u] ⟹ []]
  concl := [[a] ⟹ [], [b] ⟹ [], [c] ⟹ []]

/-- The top position of the zero-sum law: from `a ⊕ b ⊕ c ⟹`, `a ⟹` and `b ⟹` conclude
`c ⟹`. -/
@[blueprint "aux:arithimpl-ulaw-eqzeroendlaw"
  (statement := /-- The law $(a\oplus b\oplus c\Rightarrow),\ (a\Rightarrow),\
    (b\Rightarrow)\vdash(c\Rightarrow)$ over three formulas. -/)]
def uaddEqZeroEndLaw (a b c : Formula V) : Law V where
  hyps := [[xor3 a b c] ⟹ [], [a] ⟹ [], [b] ⟹ []]
  concl := [[c] ⟹ []]

@[blueprint "aux:arithimpl-ulaw-eqzerosteplaw-valid"
  (statement := /-- The step law of the zero-sum law is valid over four atoms. -/)]
theorem uaddEqZeroStepLaw_valid :
    (uaddEqZeroStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-eqzeroendlaw-valid"
  (statement := /-- The law of the top position is valid over three atoms. -/)]
theorem uaddEqZeroEndLaw_valid :
    (uaddEqZeroEndLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-eqzerosteplaw-subst"
  (statement := /-- The step law of the zero-sum law at $a,b,c,u$ is the instance of the
    abstract law. -/)]
theorem uaddEqZeroStepLaw_subst (a b c u : Formula V) :
    (uaddEqZeroStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![a, b, c, u] =
      uaddEqZeroStepLaw a b c u := rfl

@[blueprint "aux:arithimpl-ulaw-eqzeroendlaw-subst"
  (statement := /-- The law of the top position at $a,b,c$ is the instance of the abstract
    law. -/)]
theorem uaddEqZeroEndLaw_subst (a b c : Formula V) :
    (uaddEqZeroEndLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![a, b, c] =
      uaddEqZeroEndLaw a b c := rfl

@[blueprint "aux:arithimpl-ulaw-eqzero-inv-mem"
  (statement := /-- For $m\le n$ the sequent $C_m(X,Y)\Rightarrow$ is the line of the
    invariant number $n-m$ of the downward induction (whose $k$-th invariant is
    $C_{n-k}(X,Y)\Rightarrow$). -/)]
theorem uaddEqZeroInv_mem (X Y : BitSeq V) {m n : ℕ} (hm : m ≤ n) :
    ([carry X Y m] ⟹ []) ∈ [[carry X Y (n - (n - m))] ⟹ ([] : List (Formula V))] := by
  rw [Nat.sub_sub_self hm]
  exact List.mem_singleton_self _

/-- The step of the high-bits law: from the carry recurrence `u ⟺ maj(a, b, c)`, `a ⟹` and
`b ⟹` conclude `u ⟹` (whatever the incoming carry `c`). -/
@[blueprint "aux:arithimpl-ulaw-highsteplaw"
  (statement := /-- The law $u\Leftrightarrow\mathrm{maj}(a,b,c),\ (a\Rightarrow),\
    (b\Rightarrow)\vdash(u\Rightarrow)$ over four formulas. -/)]
def uaddHighStepLaw (a b c u : Formula V) : Law V where
  hyps := Formula.iffSeqs u (maj3 a b c) ++ [[a] ⟹ [], [b] ⟹ []]
  concl := [[u] ⟹ []]

/-- The bits of the high-bits law: from `a ⟹`, `b ⟹`, `c ⟹` conclude `a ⊕ b ⊕ c ⟹`. -/
@[blueprint "aux:arithimpl-ulaw-highbitlaw"
  (statement := /-- The law $(a\Rightarrow),\ (b\Rightarrow),\ (c\Rightarrow)\vdash
    (a\oplus b\oplus c\Rightarrow)$ over three formulas. -/)]
def uaddHighBitLaw (a b c : Formula V) : Law V where
  hyps := [[a] ⟹ [], [b] ⟹ [], [c] ⟹ []]
  concl := [[xor3 a b c] ⟹ []]

@[blueprint "aux:arithimpl-ulaw-highsteplaw-valid"
  (statement := /-- The step law of the high-bits law is valid over four atoms. -/)]
theorem uaddHighStepLaw_valid :
    (uaddHighStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-highbitlaw-valid"
  (statement := /-- The bit law of the high-bits law is valid over three atoms. -/)]
theorem uaddHighBitLaw_valid : (uaddHighBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-ulaw-highsteplaw-subst"
  (statement := /-- The step law of the high-bits law at $a,b,c,u$ is the instance of the
    abstract law. -/)]
theorem uaddHighStepLaw_subst (a b c u : Formula V) :
    (uaddHighStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![a, b, c, u] =
      uaddHighStepLaw a b c u := rfl

@[blueprint "aux:arithimpl-ulaw-highbitlaw-subst"
  (statement := /-- The bit law of the high-bits law at $a,b,c$ is the instance of the
    abstract law. -/)]
theorem uaddHighBitLaw_subst (a b c : Formula V) :
    (uaddHighBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![a, b, c] =
      uaddHighBitLaw a b c := rfl

end EqZero

@[blueprint "lem:arith-add-ueqzero-derivable"
  (statement := /-- \emph{Zero sums in PTK:} the law
    $X+Y\equiv_{n+1}\underline0,\ (X_n\Rightarrow),\ (Y_n\Rightarrow)\vdash
    X\equiv_n\underline0$ is derivable with depth $e+15$ and size $c\,((n+1)(M+1))^c$, for
    $(n+1,M,e)$-bounded operands. -/)]
theorem uaddEqZeroLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
    BitSeq.Bounded X (n + 1) M e → BitSeq.Bounded Y (n + 1) M e →
      (uaddEqZeroLaw X Y n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $C_i=C_i(X,Y)$. The induction runs \emph{downwards} from the position $n$:
    the invariant number $k$ is the one sequent $\mathrm{Inv}_k=(C_{n-k}\Rightarrow)$ (no
    carry into the position $n-k$). The derivation has depth $e+12$. -/
    let H : Set (Sequent V) := {H | H ∈ (uaddEqZeroLaw X Y n).hyps}
    let Inv : ℕ → List (Sequent V) := fun k => [[carry X Y (n - k)] ⟹ []]
    /-- The hypotheses of the law: $(X+Y)_i\Rightarrow$ for $i\le n$, $X_n\Rightarrow$,
    $Y_n\Rightarrow$; and the lines of the invariants. -/
    have hS0 : DerivesEach H (e + 15) _ (BitSeq.zeroSeqs (uadd X Y) 0 (n + 1)) :=
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => List.mem_append_left _ hP)
        (fun i _ hb => bounded_uadd hX hY i hb)).mono_depth
    have hS : ∀ k, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
        (BitSeq.zeroSeqs (uadd X Y) 0 (n + 1)) := fun k =>
      hS0.mono_hyps Set.subset_union_left
    have hXn : Derives H (e + 15) _ ([X n] ⟹ []) :=
      (derives_zero_of_hyp (List.mem_append_right _ List.mem_cons_self)
        (hX n (Nat.lt_succ_self n))).mono_depth
    have hYn : Derives H (e + 15) _ ([Y n] ⟹ []) :=
      (derives_zero_of_hyp (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hY n (Nat.lt_succ_self n))).mono_depth
    have hline : ∀ m k, m ≤ n → n - m ≤ k →
        Derives (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ ([carry X Y m] ⟹ []) :=
      fun m k hm hk => (derives_zero_of_hyp (Or.inr ⟨n - m, hk, uaddEqZeroInv_mem X Y hm⟩)
        (size_depth_carry_le hX hY (Nat.le_succ_of_le hm))).mono_depth
    /-- Base ($\mathrm{Inv}_0$: no carry into the position $n$): the law of the top position
    at $a=X_n$, $b=Y_n$, $c=C_n$, from the hypotheses $(X+Y)_n\Rightarrow$, $X_n\Rightarrow$,
    $Y_n\Rightarrow$ of the law. -/
    have h0 : DerivesEach H (e + 15) _ (Inv 0) :=
      Law.step_of_abstract _ uaddEqZeroEndLaw_valid (k := 6) (by decide) _
        (uaddEqZeroEndLaw_subst (X n) (Y n) (carry X Y n))
        (carryBit_atoms hX hY (Nat.lt_succ_self n)) (by omega)
        (DerivesEach.cons (hS0.zeroSeqs_bit (Nat.zero_le n) (Nat.lt_succ_self n)) <|
          DerivesEach.cons hXn (DerivesEach.single hYn))
    /-- One position down ($i<n$): the step law at $a=X_i$, $b=Y_i$, $c=C_i$, $u=C_{i+1}$
    gives $X_i\Rightarrow$, $Y_i\Rightarrow$ and $C_i\Rightarrow$ from the carry recurrence at
    $i$, the hypothesis $(X+Y)_i\Rightarrow$ of the law and the line $C_{i+1}\Rightarrow$ of
    the invariant number $n-(i+1)$. -/
    have hdown : ∀ i k, i < n → n - (i + 1) ≤ k →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
          [[X i] ⟹ [], [Y i] ⟹ [], [carry X Y i] ⟹ []] := fun i k hi hk =>
      Law.step_of_abstract _ uaddEqZeroStepLaw_valid (k := 6) (by decide) _
        (uaddEqZeroStepLaw_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)))
        (carryStep_atoms hX hY (Nat.lt_succ_of_lt hi)) (by omega)
        ((hR _ X Y (n + 1) M e i hX hY (Nat.lt_succ_of_lt hi)).mono_depth.append
          (DerivesEach.cons ((hS k).zeroSeqs_bit (Nat.zero_le i) (Nat.lt_succ_of_lt hi))
            (DerivesEach.single (hline (i + 1) k hi hk))))
    /-- Step ($k<n$): $\mathrm{Inv}_{k+1}$ is the third conclusion at the position
    $i=n-(k+1)$. -/
    have hstep : ∀ k < n,
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ (Inv (k + 1)) := fun k hk =>
      (hdown (n - (k + 1)) k (by omega) (by omega)).tail.tail
    /-- Conclusions ($i<n$): $X_i\Rightarrow$ is the first conclusion at the position $i$. -/
    have hconcl : DerivesEach (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
        (BitSeq.zeroSeqs X 0 n) :=
      DerivesEach.zeroSeqs fun i _ hi => (hdown i n hi (Nat.sub_le _ _)).head
    /-- Assembly: the unrolled induction with one sequent per invariant. -/
    exact DerivesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep hconcl
  case hf => poly_bdd

@[blueprint "lem:arith-add-uhigh-derivable"
  (statement := /-- \emph{High bits of a sum in PTK:} if $X_i,Y_i$ are false for $W\le i<n$
    (hypotheses), then $(X+Y)_i\Rightarrow$ for $W<i<n$ and $C_i(X,Y)\Rightarrow$ for
    $W<i\le n$ are derivable with depth $e+15$ and size $c\,((n+1)(M+1))^c$, for
    $(n,M,e)$-bounded operands. -/)]
theorem uaddHighLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (W n M e : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      (uaddHighLaw X Y W n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y W n M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- No induction: every position is treated on its own. The derivation has depth
    $e+12$. -/
    let H : Set (Sequent V) := {H | H ∈ (uaddHighLaw X Y W n).hyps}
    /-- The hypotheses $X_i\Rightarrow$, $Y_i\Rightarrow$ ($W\le i<n$) of the law. -/
    have hX0 : DerivesEach H (e + 15) _ (BitSeq.zeroSeqs X W n) :=
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => List.mem_append_left _ hP)
        (fun i _ hb => hX i hb)).mono_depth
    have hY0 : DerivesEach H (e + 15) _ (BitSeq.zeroSeqs Y W n) :=
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => List.mem_append_right _ hP)
        (fun i _ hb => hY i hb)).mono_depth
    /-- Carries ($W\le i<n$): the step law at $a=X_i$, $b=Y_i$, $c=C_i$, $u=C_{i+1}$ gives
    $C_{i+1}\Rightarrow$ from the carry recurrence at $i$ and the two hypotheses at $i$. -/
    have hcar : DerivesEach H (e + 15) _ (BitSeq.zeroSeqs (carry X Y) (W + 1) (n + 1)) :=
      DerivesEach.zeroSeqs_succ fun i hW hi =>
        (Law.step_of_abstract _ uaddHighStepLaw_valid (k := 3) (by decide) _
          (uaddHighStepLaw_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)))
          (carryStep_atoms hX hY hi) (by omega)
          ((hR _ X Y n M e i hX hY hi).mono_depth.append
            (DerivesEach.cons (hX0.zeroSeqs_bit hW hi)
              (DerivesEach.single (hY0.zeroSeqs_bit hW hi))))).head
    /-- Bits ($W<i<n$): the bit law at $a=X_i$, $b=Y_i$, $c=C_i$ gives $(X+Y)_i\Rightarrow$
    from the two hypotheses at $i$ and $C_i\Rightarrow$. -/
    have hbit : DerivesEach H (e + 15) _ (BitSeq.zeroSeqs (uadd X Y) (W + 1) n) :=
      DerivesEach.zeroSeqs fun i hW hi =>
        (Law.step_of_abstract _ uaddHighBitLaw_valid (k := 6) (by decide) _
          (uaddHighBitLaw_subst (X i) (Y i) (carry X Y i))
          (carryBit_atoms hX hY hi) (by omega)
          (DerivesEach.cons (hX0.zeroSeqs_bit (Nat.le_of_succ_le hW) hi) <|
            DerivesEach.cons (hY0.zeroSeqs_bit (Nat.le_of_succ_le hW) hi) <|
            DerivesEach.single (hcar.zeroSeqs_bit hW (Nat.lt_succ_of_lt hi)))).head
    exact hbit.append hcar
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
