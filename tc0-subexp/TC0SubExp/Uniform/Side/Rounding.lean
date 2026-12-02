import Architect
import TC0SubExp.Uniform.Side.RoundMove

/-!
# The rounding walk as a function

The computable twin of the induction `Atlas.rounding_aux` (`Atlas/Rounding.lean`) for a
nonnegative **integer** matrix `A : R → C → ℤ` and points written with a common denominator,
`x_j = X_j / D` with `X : C → ℤ`, `0 < D`, `0 ≤ X ≤ D`.

* `fracCols`: the fractional coordinates of `X / D`, as a sublist of an enumeration of `C`.
* `lightRow`: the computable twin of `Atlas.exists_light_row`: a retained row of minimal weight
  on the fractional coordinates (one pass, `firstBy`); by the averaging lemma its weight is at
  most `d`.
* `roundWalk`: the walk with fuel. A step stops if no coordinate is fractional (case 1 of
  `rounding_aux`), moves along the integer kernel vector of the retained rows if there are fewer
  retained rows than fractional coordinates (case 2, `walkMove`), and drops the light row
  otherwise (case 3).
* `roundWalk_spec`: the conclusion of `rounding_aux` for the computed point **and** the bound
  `D' ≤ D · W ^ |fracSet x|` on the final common denominator, `W = m! (a+1)^m` for `m` columns
  and entries at most `a` (each move multiplies `D` by at most `W`, `walkMove_spec`; each move
  makes a fractional coordinate integral; a dropped row leaves `D` unchanged).
* `roundPoint`, `roundPoint_spec`: the walk from `x ≡ 1/2` with all rows retained: the
  conclusion of `Atlas.exists_integral_point` and `D ≤ 2 · W ^ m`.

The functions `C → ℤ` of the state are closures here; the certificate of polynomial time works
on lists over the enumeration `cols`.
-/

namespace TC0SubExp.Uniform.Side

open Finset TC0SubExp.Atlas

section Walk

variable {R C : Type*}

/-! ## The fractional columns and the light row -/

@[blueprint "uni:side-frac-cols"
  (statement := /-- The fractional coordinates of $X/D$ in the order of a list of columns:
    the $j$ of the list with $0<X_j<D$. -/)]
def fracCols (cols : List C) (D : ℕ) (X : C → ℤ) : List C :=
  cols.filter fun j => decide (0 < X j) && decide (X j < D)

@[blueprint "uni:side-mem-frac-cols"
  (statement := /-- If the list contains every column and $D>0$, $j$ is in the list of
    fractional columns iff $j$ is a fractional coordinate of $X/D$. -/)]
theorem mem_fracCols [Fintype C] (cols : List C) (hcc : ∀ j, j ∈ cols) (D : ℕ) (X : C → ℤ)
    (hD : 0 < D) (j : C) :
    j ∈ fracCols cols D X ↔ j ∈ fracSet (fun j => (X j : ℚ) / D) := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  rw [mem_fracSet, fracCols, List.mem_filter, Bool.and_eq_true, decide_eq_true_iff,
    decide_eq_true_iff, div_pos_iff_of_pos_right hDq, div_lt_one hDq]
  simp only [hcc, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

@[blueprint "uni:side-frac-cols-to-finset"
  (statement := /-- Under the same hypotheses the list of fractional columns, as a set, is the
    set of fractional coordinates of $X/D$; if the list of columns has no duplicates, its length
    is the number of fractional coordinates. -/)]
theorem fracCols_toFinset [Fintype C] [DecidableEq C] (cols : List C) (hcc : ∀ j, j ∈ cols)
    (D : ℕ) (X : C → ℤ) (hD : 0 < D) :
    (fracCols cols D X).toFinset = fracSet (fun j => (X j : ℚ) / D) := by
  ext j
  rw [List.mem_toFinset, mem_fracCols cols hcc D X hD]

@[blueprint "uni:side-card-frac-set"
  (statement := /-- The number of fractional coordinates of $X/D$ is the length of the list of
    fractional columns (duplicate-free list of all columns, $D>0$). -/)]
theorem card_fracSet [Fintype C] (cols : List C) (hcn : cols.Nodup)
    (hcc : ∀ j, j ∈ cols) (D : ℕ) (X : C → ℤ) (hD : 0 < D) :
    (fracSet (fun j => (X j : ℚ) / D)).card = (fracCols cols D X).length := by
  classical
  rw [← fracCols_toFinset cols hcc D X hD,
    List.toFinset_card_of_nodup (l := fracCols cols D X) (hcn.filter _)]

@[blueprint "uni:side-row-weight"
  (statement := /-- The weight $\sum_{j\in F}A_{ij}$ of a row on a list $F$ of columns. -/)]
def rowWeight (A : R → C → ℤ) (F : List C) (i : R) : ℤ := (F.map (A i)).sum

@[blueprint "uni:side-light-row"
  (statement := /-- The light row: the first retained row of minimal weight on the
    fractional columns (one pass). -/)]
def lightRow (A : R → C → ℤ) (F : List C) (S : List R) : Option R :=
  firstBy (fun _ => true) (fun i k => decide (rowWeight A F i < rowWeight A F k)) S

@[blueprint "uni:side-light-row-spec"
  (statement := /-- \textbf{The light row lemma, computed} (the conclusion of
    \texttt{exists\_light\_row}). Let $A\ge0$ have all column sums at most $d$, let $S$ be a
    nonempty duplicate-free list of rows and $F$ a nonempty duplicate-free list of columns with
    $|F|\le|S|$. Then the light row $i_0$ exists, lies in $S$, and
    $\sum_{j\in F}A_{i_0j}\le d$. -/)]
theorem lightRow_spec [Fintype R] [DecidableEq C] (A : R → C → ℤ)
    (hA : ∀ i j, 0 ≤ A i j) (d : ℚ) (hd : ∀ j, ∑ i, (A i j : ℚ) ≤ d) (F : List C)
    (S : List R) (hFn : F.Nodup) (hSn : S.Nodup) (hF : F ≠ []) (hFS : F.length ≤ S.length) :
    ∃ i₀, lightRow A F S = some i₀ ∧ i₀ ∈ S ∧ ∑ j ∈ F.toFinset, (A i₀ j : ℚ) ≤ d := by
  classical
  have hw : ∀ i, ((rowWeight A F i : ℤ) : ℚ) = ∑ j ∈ F.toFinset, (A i j : ℚ) := fun i => by
    rw [List.sum_toFinset _ hFn, rowWeight]
    push_cast
    rw [List.map_map]
    rfl
  have hlt : ∀ j k, (fun _ => true) j = true → (fun _ => true) k = true →
      (decide (rowWeight A F j < rowWeight A F k) = true ↔
        ((rowWeight A F j : ℤ) : ℚ) < ((rowWeight A F k : ℤ) : ℚ)) := fun j k _ _ => by
    rw [decide_eq_true_iff]
    exact_mod_cast Iff.rfl
  /- Step 1: the averaging lemma gives a row of weight at most `d`. -/
  have hSne : S.toFinset.Nonempty := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil S (by
      intro h; subst h; exact hF (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hFS)))
    exact ⟨i, List.mem_toFinset.mpr hi⟩
  have hFne : F.toFinset.Nonempty := by
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil F hF
    exact ⟨j, List.mem_toFinset.mpr hj⟩
  obtain ⟨i₁, hi₁, hlight⟩ := exists_light_row (fun i j => (A i j : ℚ))
    (fun i j => by exact_mod_cast hA i j) d hd S.toFinset F.toFinset hSne hFne
    (by rw [List.toFinset_card_of_nodup hFn, List.toFinset_card_of_nodup hSn]; exact hFS)
  /- Step 2: the pass finds a row of minimal weight, hence of weight at most `d`. -/
  cases hfirst : lightRow A F S with
  | none =>
    have := firstBy_none _ _ S hfirst i₁ (List.mem_toFinset.mp hi₁)
    simp at this
  | some i₀ =>
    obtain ⟨h₀, -, hmin⟩ := firstBy_some _ _ (fun i => ((rowWeight A F i : ℤ) : ℚ)) hlt S i₀
      hfirst
    refine ⟨i₀, rfl, h₀, ?_⟩
    rw [← hw]
    exact (hmin i₁ (List.mem_toFinset.mp hi₁) rfl).trans ((hw i₁).symm ▸ hlight)

/-! ## The walk -/

@[blueprint "uni:side-round-walk"
  (statement := /-- \textbf{The rounding walk with fuel.} State: a common denominator $D$,
    numerators $X$ and a list $S$ of retained rows. With $F$ the fractional columns: stop if
    $F=\emptyset$; if $|S|<|F|$ move along the integer kernel vector of the rows $S$ on the
    columns $F$ (\texttt{walkMove}); otherwise drop the light row from $S$. -/)]
def roundWalk [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (cols : List C) :
    ℕ → ℕ → (C → ℤ) → List R → ℕ × (C → ℤ)
  | 0, D, X, _ => (D, X)
  | n + 1, D, X, S =>
    if fracCols cols D X = [] then (D, X)
    else if S.length < (fracCols cols D X).length then
      match walkMove A S D X (fracCols cols D X) with
      | some (D', X') => roundWalk A cols n D' X' S
      | none => (D, X)
    else
      match lightRow A (fracCols cols D X) S with
      | some i => roundWalk A cols n D X (S.erase i)
      | none => (D, X)

@[blueprint "uni:side-walk-bound"
  (statement := /-- The factor $W=m!\,(a+1)^m$ that bounds the growth of the common
    denominator at one move ($m$ columns, entries at most $a$). -/)]
def walkBound (m a : ℕ) : ℕ := m.factorial * (a + 1) ^ m

@[blueprint "uni:side-walk-bound-mono"
  (statement := /-- If $s+1\le m$ then $(s+1)!\,(a+1)^{s+1}\le W$ and $W\ge1$. -/)]
theorem walkBound_mono {s m : ℕ} (a : ℕ) (h : s + 1 ≤ m) :
    (s + 1).factorial * (a + 1) ^ (s + 1) ≤ walkBound m a :=
  Nat.mul_le_mul (Nat.factorial_le h) (Nat.pow_le_pow_right (Nat.succ_pos a) h)

@[blueprint "uni:side-walk-bound-pos"
  (statement := /-- $W\ge1$. -/)]
theorem one_le_walkBound (m a : ℕ) : 1 ≤ walkBound m a :=
  Nat.mul_pos (Nat.factorial_pos m) (Nat.pow_pos (Nat.succ_pos a))

@[blueprint "uni:side-round-walk-spec"
  (statement := /-- \textbf{The rounding walk, computed} (the conclusion of
    \texttt{rounding\_aux} with a denominator bound). Let $A\in\mathbb Z_{\ge0}^{R\times C}$
    have column sums at most $d\ge0$ and entries at most $a$, and let the duplicate-free list
    $L$ contain every column, $m=|L|$. Let $D>0$, $0\le X\le D$, $x=X/D$, let $S$ be a
    duplicate-free list of rows and $n\ge|\{j:0<x_j<1\}|+|S|$. Then the walk with fuel $n$
    returns $(D',X')$ with $0<D'\le D\,W^{|\{j:0<x_j<1\}|}$ ($W=m!(a+1)^m$), $0\le X'\le D'$,
    and $y=X'/D'$ satisfies: $y\in\{0,1\}^C$, $y_j=x_j$ outside the fractional coordinates of
    $x$, and $\big|\sum_jA_{ij}(y_j-x_j)\big|\le d$ for every $i\in S$. -/)]
theorem roundWalk_spec [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ) (hd0 : 0 ≤ d)
    (hd : ∀ j, ∑ i, (A i j : ℚ) ≤ d) (cols : List C) (hcn : cols.Nodup) (hcc : ∀ j, j ∈ cols)
    {a : ℕ} (ha : ∀ i j, |A i j| ≤ a) :
    ∀ (n D : ℕ) (X : C → ℤ) (S : List R), 0 < D → (∀ j, 0 ≤ X j ∧ X j ≤ D) → S.Nodup →
      (fracSet (fun j => (X j : ℚ) / D)).card + S.length ≤ n →
      ∀ D' X', roundWalk A cols n D X S = (D', X') →
        0 < D' ∧ D' ≤ D * walkBound cols.length a ^ (fracSet (fun j => (X j : ℚ) / D)).card ∧
        (∀ j, 0 ≤ X' j ∧ X' j ≤ D') ∧
        (∀ j, (X' j : ℚ) / D' = 0 ∨ (X' j : ℚ) / D' = 1) ∧
        (∀ j, j ∉ fracSet (fun j => (X j : ℚ) / D) → (X' j : ℚ) / D' = (X j : ℚ) / D) ∧
        ∀ i ∈ S, |∑ j, (A i j : ℚ) * ((X' j : ℚ) / D' - (X j : ℚ) / D)| ≤ d := by
  intro n
  induction n with
  | zero =>
    intro D X S hD hX _ hn D' X' hw
    simp only [roundWalk, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hF : fracSet (fun j => (X j : ℚ) / D) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    have hx01 : ∀ j, 0 ≤ (X j : ℚ) / D ∧ (X j : ℚ) / D ≤ 1 := fun j =>
      ⟨div_nonneg (by exact_mod_cast (hX j).1) hDq.le,
        (div_le_one hDq).mpr (by exact_mod_cast (hX j).2)⟩
    refine ⟨hD, by simp [hF], hX, fun j => eq_zero_or_one_of_not_mem_fracSet _ hx01 j
      (by simp [hF]), fun _ _ => rfl, fun i hi => by simp [hS] at hi⟩
  | succ n ih =>
    intro D X S hD hX hSn hn D' X' hw
    set x : C → ℚ := fun j => (X j : ℚ) / D with hxdef
    set F := fracCols cols D X with hFdef
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    have hx01 : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := fun j =>
      ⟨div_nonneg (by exact_mod_cast (hX j).1) hDq.le,
        (div_le_one hDq).mpr (by exact_mod_cast (hX j).2)⟩
    have hFn : F.Nodup := hcn.filter _
    have hFmem : ∀ j, j ∈ F ↔ j ∈ fracSet x := mem_fracCols cols hcc D X hD
    have hcard : (fracSet x).card = F.length := card_fracSet cols hcn hcc D X hD
    have hFle : F.length ≤ cols.length := List.length_filter_le _ _
    have hW1 := one_le_walkBound cols.length a
    by_cases hF0 : F = []
    · /- Case 1: no fractional coordinate; the walk stops at `x`. -/
      simp only [roundWalk, ← hFdef, hF0, ↓reduceIte, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hF : fracSet x = ∅ := Finset.card_eq_zero.mp (by rw [hcard, hF0]; rfl)
      refine ⟨hD, Nat.le_mul_of_pos_right _ (Nat.pow_pos hW1), hX,
        fun j => eq_zero_or_one_of_not_mem_fracSet _ hx01 j (by simp [hF]), fun _ _ => rfl,
        fun i _ => by simpa using hd0⟩
    · by_cases hlt : S.length < F.length
      · /- Case 2: fewer retained rows than fractional coordinates; one move along the
        integer kernel vector (`walkMove_spec`), then the rest of the walk. -/
        obtain ⟨D₁, X₁, hmove, hD₁, hD₁le, hX₁, hoff, hss, hrow⟩ :=
          walkMove_spec A S D X F hD hX hFn hFmem hlt (a := a)
            fun i _ j _ => ha i j
        simp only [roundWalk, ← hFdef, hF0, ↓reduceIte, hlt, hmove] at hw
        change _ ⊂ fracSet x at hss
        have hss' := Finset.card_lt_card hss
        obtain ⟨hD', hD'le, hX', hy01, hyx, hyS⟩ :=
          ih D₁ X₁ S hD₁ hX₁ hSn (by omega) D' X' hw
        refine ⟨hD', ?_, hX', hy01, fun j hj => ?_, fun i hi => ?_⟩
        · /- the bound: one factor `W` for the move, `W ^ |fracSet x₁|` for the rest. -/
          have h1 : D₁ ≤ D * walkBound cols.length a :=
            hD₁le.trans (Nat.mul_le_mul_left D (walkBound_mono a (by omega)))
          calc D' ≤ D₁ * walkBound cols.length a ^
                (fracSet fun j => (X₁ j : ℚ) / D₁).card := hD'le
            _ ≤ D * walkBound cols.length a * walkBound cols.length a ^
                (fracSet fun j => (X₁ j : ℚ) / D₁).card := Nat.mul_le_mul_right _ h1
            _ = D * walkBound cols.length a ^
                ((fracSet fun j => (X₁ j : ℚ) / D₁).card + 1) := by ring
            _ ≤ D * walkBound cols.length a ^ (fracSet x).card :=
                Nat.mul_le_mul_left D (Nat.pow_le_pow_right hW1 (by omega))
        · rw [hyx j (fun h => hj (hss.subset h)), hoff j hj]
        · have e : ∑ j, (A i j : ℚ) * ((X' j : ℚ) / D' - x j)
              = ∑ j, (A i j : ℚ) * ((X' j : ℚ) / D' - (X₁ j : ℚ) / D₁)
                + ∑ j, (A i j : ℚ) * ((X₁ j : ℚ) / D₁ - x j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [e, hrow i hi, add_zero]
          exact hyS i hi
      · /- Case 3: at least as many retained rows as fractional coordinates; drop the light
        row (`lightRow_spec`); its error stays at most `d` whatever happens later. -/
        have hle : F.length ≤ S.length := not_lt.mp hlt
        obtain ⟨i₀, hi₀, hi₀S, hlight⟩ :=
          lightRow_spec A hA d hd F S hFn hSn hF0 hle
        simp only [roundWalk, ← hFdef, hF0, ↓reduceIte, hlt, hi₀] at hw
        have hlen : (S.erase i₀).length = S.length - 1 := List.length_erase_of_mem hi₀S
        have hSpos : 0 < S.length := List.length_pos_of_mem hi₀S
        have hc : (fracSet fun j => (X j : ℚ) / D).card = F.length := hcard
        obtain ⟨hD', hD'le, hX', hy01, hyx, hyS⟩ :=
          ih D X (S.erase i₀) hD hX (hSn.erase i₀) (by omega) D' X' hw
        refine ⟨hD', hD'le, hX', hy01, hyx, fun i hi => ?_⟩
        by_cases hii : i = i₀
        · subst hii
          have hFx : F.toFinset = fracSet x := fracCols_toFinset cols hcc D X hD
          rw [hFx] at hlight
          exact (abs_sum_mul_sub_le (fun j => (A i j : ℚ)) x _
            (fun j => by exact_mod_cast hA i j) hx01 hy01 hyx).trans hlight
        · exact hyS i ((hSn.mem_erase_iff).mpr ⟨hii, hi⟩)

/-! ## The walk from the centre -/

@[blueprint "uni:side-round-point"
  (statement := /-- The rounded point: the walk from $x\equiv\tfrac12$ ($D=2$, $X\equiv1$)
    with all rows retained and fuel $|C|+|R|$. -/)]
def roundPoint [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (rows : List R)
    (cols : List C) : ℕ × (C → ℤ) :=
  roundWalk A cols (cols.length + rows.length) 2 (fun _ => 1) rows

@[blueprint "uni:side-round-point-spec"
  (statement := /-- \textbf{The integral point, computed} (the conclusion of
    \texttt{exists\_integral\_point} with a denominator bound). Let
    $A\in\mathbb Z_{\ge0}^{R\times C}$ have column sums at most $d\ge0$ and entries at most
    $a$, and let duplicate-free lists contain every row and every column, $m$ columns. The
    rounded point $(D,X)$ has $0<D\le2\,W^m$ ($W=m!(a+1)^m$), $0\le X\le D$, and $y=X/D$
    satisfies $y\in\{0,1\}^C$ and $\big|\sum_jA_{ij}(y_j-\tfrac12)\big|\le d$ for every row
    $i$. -/)]
theorem roundPoint_spec [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ) (hd0 : 0 ≤ d)
    (hd : ∀ j, ∑ i, (A i j : ℚ) ≤ d) (rows : List R) (hrn : rows.Nodup) (hrc : ∀ i, i ∈ rows)
    (cols : List C) (hcn : cols.Nodup) (hcc : ∀ j, j ∈ cols) {a : ℕ}
    (ha : ∀ i j, |A i j| ≤ a) :
    0 < (roundPoint A rows cols).1 ∧
      (roundPoint A rows cols).1 ≤ 2 * walkBound cols.length a ^ cols.length ∧
      (∀ j, 0 ≤ (roundPoint A rows cols).2 j ∧
        (roundPoint A rows cols).2 j ≤ (roundPoint A rows cols).1) ∧
      (∀ j, ((roundPoint A rows cols).2 j : ℚ) / (roundPoint A rows cols).1 = 0 ∨
        ((roundPoint A rows cols).2 j : ℚ) / (roundPoint A rows cols).1 = 1) ∧
      ∀ i, |∑ j, (A i j : ℚ) *
        (((roundPoint A rows cols).2 j : ℚ) / (roundPoint A rows cols).1 - 1 / 2)| ≤ d := by
  have hcardC : (fracSet (fun _ : C => ((1 : ℤ) : ℚ) / (2 : ℕ))).card ≤ cols.length := by
    calc _ ≤ (univ : Finset C).card := Finset.card_le_univ _
      _ = cols.toFinset.card := by congr 1; ext j; simp [hcc j]
      _ = cols.length := List.toFinset_card_of_nodup hcn
  obtain ⟨hD, hDle, hX, hy01, -, hyS⟩ :=
    roundWalk_spec A hA d hd0 hd cols hcn hcc ha (cols.length + rows.length) 2 (fun _ => 1)
      rows (by norm_num) (fun _ => by norm_num) hrn (by omega) _ _ rfl
  refine ⟨hD, hDle.trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (one_le_walkBound _ _) hcardC)), hX, hy01, fun i => ?_⟩
  have := hyS i (hrc i)
  norm_num at this ⊢
  exact this

end Walk

end TC0SubExp.Uniform.Side
