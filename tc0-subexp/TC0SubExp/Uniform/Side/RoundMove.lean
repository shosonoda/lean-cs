import Architect
import TC0SubExp.Uniform.Side.Kernel

/-!
# One move of the rounding walk on a common denominator

The computable twin of `Atlas.exists_move` (`Atlas/Rounding.lean`) for points written with a
common denominator, `x_j = X_j / D` with `X : C → ℤ` and `0 < D`, and an integer direction `v`.
The time to the first wall is `N / (D |v_{j₀}|)` with an integer numerator `N`
(`wallNum`), so the new point is again a point with a common denominator:

  `D' = D |v_{j₀}|`,  `X'_j = X_j |v_{j₀}| + N v_j`.

* `firstBy`, `firstBy_spec`: the first coordinate to reach a wall, found by one pass over a list
  with integer comparisons (`hitsBefore`: cross-multiplied wall times).
* `roundMove`, `roundMove_spec`: the move satisfies the conclusion of `exists_move`, the new
  numerators lie in `[0, D']`, and the **denominator invariant** `D' ≤ D · B` holds for every
  bound `B` of the entries of `v`.
* `walkMove`, `walkMove_spec`: the move along the integer kernel vector `kerVecOn` of the
  retained rows on the fractional columns (case 2 of `Atlas.rounding_aux`): the row sums of the
  retained rows do not change, the fractional set shrinks strictly, the coordinates outside it
  do not move, and `D' ≤ D · (s+1)! (a+1)^(s+1)` for `s` retained rows and entries at most `a`.

No certificate of polynomial time is given here.
-/

namespace TC0SubExp.Uniform.Side

open Finset TC0SubExp.Atlas

/-! ## The first coordinate to reach a wall -/

section First

variable {C : Type*}

@[blueprint "uni:side-first-by"
  (statement := /-- One pass over a list: the first element among those with
    $\mathrm{mv}(j)$ that is minimal for a strict comparison $\mathrm{lt}$ (an earlier element is
    replaced only by a strictly smaller later one, scanning from the end). -/)]
def firstBy (mv : C → Bool) (lt : C → C → Bool) : List C → Option C
  | [] => none
  | j :: l =>
    if mv j then
      match firstBy mv lt l with
      | none => some j
      | some k => if lt k j then some k else some j
    else firstBy mv lt l

@[blueprint "uni:side-first-by-none"
  (statement := /-- If the pass finds nothing, no element of the list has $\mathrm{mv}$. -/)]
theorem firstBy_none (mv : C → Bool) (lt : C → C → Bool) :
    ∀ l : List C, firstBy mv lt l = none → ∀ j ∈ l, mv j = false
  | [], _, j, hj => by simp at hj
  | j :: l, h, j', hj' => by
    by_cases hm : mv j = true
    · simp only [firstBy, hm, ↓reduceIte] at h
      cases hk : firstBy mv lt l with
      | none => simp [hk] at h
      | some k =>
        simp only [hk] at h
        split_ifs at h
    · simp only [firstBy, hm, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hj' with rfl | hj'
      · simpa using hm
      · exact firstBy_none mv lt l h j' hj'

@[blueprint "uni:side-first-by-spec"
  (statement := /-- If $\mathrm{lt}$ agrees with the strict order of a key $f$ into
    $\mathbb Q$ on the elements with $\mathrm{mv}$, the element found by the pass lies in the
    list, has $\mathrm{mv}$, and minimises $f$ over the elements of the list with
    $\mathrm{mv}$. -/)]
theorem firstBy_some (mv : C → Bool) (lt : C → C → Bool) (f : C → ℚ)
    (hlt : ∀ j k, mv j = true → mv k = true → (lt j k = true ↔ f j < f k)) :
    ∀ (l : List C) (j₀ : C), firstBy mv lt l = some j₀ →
      j₀ ∈ l ∧ mv j₀ = true ∧ ∀ j ∈ l, mv j = true → f j₀ ≤ f j
  | [], _, h => by simp [firstBy] at h
  | j :: l, j₀, h => by
    by_cases hm : mv j = true
    · simp only [firstBy, hm, ↓reduceIte] at h
      cases hk : firstBy mv lt l with
      | none =>
        simp only [hk, Option.some.injEq] at h
        subst h
        have hnone := firstBy_none mv lt l hk
        refine ⟨List.mem_cons_self, hm, fun j' hj' hmj' => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hj'
        · exact le_rfl
        · simp [hnone j' hj'] at hmj'
      | some k =>
        obtain ⟨hkl, hmk, hkmin⟩ := firstBy_some mv lt f hlt l k hk
        simp only [hk] at h
        split_ifs at h with hkj
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨List.mem_cons_of_mem _ hkl, hmk, fun j' hj' hmj' => ?_⟩
          rcases List.mem_cons.mp hj' with rfl | hj'
          · exact ((hlt _ _ hmk hm).mp hkj).le
          · exact hkmin j' hj' hmj'
        · simp only [Option.some.injEq] at h
          subst h
          have hle : f j ≤ f k := not_lt.mp fun hc => hkj ((hlt _ _ hmk hm).mpr hc)
          refine ⟨List.mem_cons_self, hm, fun j' hj' hmj' => ?_⟩
          rcases List.mem_cons.mp hj' with rfl | hj'
          · exact le_rfl
          · exact hle.trans (hkmin j' hj' hmj')
    · simp only [firstBy, hm, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := firstBy_some mv lt f hlt l j₀ h
      refine ⟨List.mem_cons_of_mem _ h1, h2, fun j' hj' hmj' => ?_⟩
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact absurd hmj' hm
      · exact h3 j' hj' hmj'

end First

/-! ## Wall times on a common denominator -/

@[blueprint "uni:side-wall-num"
  (statement := /-- The numerator of the wall time of a coordinate $X/D$ moving with integer
    velocity $v$: $D-X$ if $v>0$ and $X$ otherwise. The wall time is
    $\mathrm{wallNum}/(D|v|)$. -/)]
def wallNum (D X v : ℤ) : ℤ := if 0 < v then D - X else X

@[blueprint "uni:side-wall-time-eq"
  (statement := /-- For $D>0$ and $v\neq0$ the wall time of $(X/D, v)$ is
    $\mathrm{wallNum}(D,X,v)/(D|v|)$. -/)]
theorem wallTime_eq (D X v : ℤ) (hD : 0 < D) (hv : v ≠ 0) :
    wallTime ((X : ℚ) / D) v = (wallNum D X v : ℚ) / (D * |v|) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold wallTime wallNum
  by_cases h : 0 < v
  · have h' : (0 : ℚ) < v := by exact_mod_cast h
    simp only [h, h', ↓reduceIte]
    rw [abs_of_pos h]
    push_cast
    field_simp
  · have h' : ¬ (0 : ℚ) < v := by exact_mod_cast h
    have hneg : v < 0 := lt_of_le_of_ne (not_lt.mp h) hv
    simp only [h, h', ↓reduceIte]
    rw [abs_of_neg hneg]
    push_cast
    have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv
    field_simp

variable {C : Type*}

@[blueprint "uni:side-hits-before"
  (statement := /-- Coordinate $j$ reaches its wall strictly before coordinate $k$:
    $\mathrm{wallNum}_j\,|v_k|<\mathrm{wallNum}_k\,|v_j|$ (integer comparison). -/)]
def hitsBefore (D : ℕ) (X v : C → ℤ) (j k : C) : Bool :=
  decide (wallNum D (X j) (v j) * |v k| < wallNum D (X k) (v k) * |v j|)

@[blueprint "uni:side-hits-before-iff"
  (statement := /-- For $D>0$ and $v_j,v_k\neq0$, $j$ hits before $k$ iff the wall time of
    $j$ is smaller. -/)]
theorem hitsBefore_iff (D : ℕ) (X v : C → ℤ) (hD : 0 < D) (j k : C) (hj : v j ≠ 0)
    (hk : v k ≠ 0) :
    hitsBefore D X v j k = true ↔
      wallTime ((X j : ℚ) / (D : ℤ)) (v j) < wallTime ((X k : ℚ) / (D : ℤ)) (v k) := by
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  rw [wallTime_eq _ _ _ hDz hj, wallTime_eq _ _ _ hDz hk, hitsBefore, decide_eq_true_iff]
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hj' : (0 : ℚ) < |(v j : ℚ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hk' : (0 : ℚ) < |(v k : ℚ)| := abs_pos.mpr (by exact_mod_cast hk)
  push_cast
  rw [div_lt_div_iff₀ (mul_pos hDq hj') (mul_pos hDq hk')]
  constructor
  · intro h
    have h' : ((wallNum D (X j) (v j) * |v k| : ℤ) : ℚ) <
        ((wallNum D (X k) (v k) * |v j| : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    nlinarith
  · intro h
    have h' : (wallNum D (X j) (v j) : ℚ) * |(v k : ℚ)| <
        (wallNum D (X k) (v k)) * |(v j : ℚ)| := by
      nlinarith
    exact_mod_cast h'

/-! ## One move -/

@[blueprint "uni:side-round-move"
  (statement := /-- One move of the rounding walk on a common denominator: with $j_0$ the first
    coordinate of the list to reach a wall and $N=\mathrm{wallNum}(D,X_{j_0},v_{j_0})$, the new
    point is $(D|v_{j_0}|,\ X|v_{j_0}|+Nv)$; none if no coordinate of the list moves. -/)]
def roundMove (D : ℕ) (X v : C → ℤ) (cols : List C) : Option (ℕ × (C → ℤ)) :=
  (firstBy (fun j => v j != 0) (hitsBefore D X v) cols).map fun j₀ =>
    (D * (v j₀).natAbs, fun j => X j * |v j₀| + wallNum D (X j₀) (v j₀) * v j)

@[blueprint "uni:side-round-move-spec"
  (statement := /-- \textbf{One move on a common denominator.} Let $D>0$,
    $X\in\mathbb Z^C$ with $0\le X_j\le D$, $x=X/D$, and let $v\in\mathbb Z^C$, $v\neq0$, be
    supported on the fractional coordinates of $x$ and on a list $L$ of coordinates. Then the
    move returns $(D',X')$ with $D'>0$, $0\le X'_j\le D'$, and a $t\in\mathbb Q$ with
    $X'/D'=x+tv$, $x+tv\in[0,1]^C$ and $x_j+tv_j\in\{0,1\}$ for some fractional coordinate $j$
    of $x$ (the conclusion of the move lemma). Moreover $D'\le D\,B$ whenever
    $|v_j|\le B$ for all $j$. -/)]
theorem roundMove_spec (D : ℕ) (X v : C → ℤ) (cols : List C) [Fintype C] (hD : 0 < D)
    (hX : ∀ j, 0 ≤ X j ∧ X j ≤ D) (hv : ∃ j, v j ≠ 0)
    (hsupp : ∀ j, j ∉ fracSet (fun j => (X j : ℚ) / D) → v j = 0)
    (hcols : ∀ j, v j ≠ 0 → j ∈ cols) :
    ∃ D' X', roundMove D X v cols = some (D', X') ∧ 0 < D' ∧ (∀ j, 0 ≤ X' j ∧ X' j ≤ D') ∧
      (∀ B : ℕ, (∀ j, |v j| ≤ B) → D' ≤ D * B) ∧
      ∃ t : ℚ, (∀ j, (X' j : ℚ) / D' = (X j : ℚ) / D + t * v j) ∧
        (∀ j, 0 ≤ (X j : ℚ) / D + t * v j ∧ (X j : ℚ) / D + t * v j ≤ 1) ∧
        ∃ j ∈ fracSet (fun j => (X j : ℚ) / D),
          (X j : ℚ) / D + t * v j = 0 ∨ (X j : ℚ) / D + t * v j = 1 := by
  set x : C → ℚ := fun j => (X j : ℚ) / D with hx
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hxD : ∀ j, x j = (X j : ℚ) / ((D : ℤ) : ℚ) := fun j => by simp [hx]
  have hx01 : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := fun j => by
    refine ⟨div_nonneg (by exact_mod_cast (hX j).1) hDq.le, ?_⟩
    rw [div_le_one hDq]
    exact_mod_cast (hX j).2
  /- Step 1: the pass finds `j₀`, the moving coordinate with the least wall time. -/
  have hmv : ∀ j, (v j != 0) = true ↔ v j ≠ 0 := fun j => by simp
  have hlt : ∀ j k, (v j != 0) = true → (v k != 0) = true →
      (hitsBefore D X v j k = true ↔ wallTime (x j) (v j) < wallTime (x k) (v k)) :=
    fun j k hj hk => by
      rw [hxD, hxD]
      exact hitsBefore_iff D X v hD j k ((hmv j).mp hj) ((hmv k).mp hk)
  obtain ⟨j₁, hj₁⟩ := hv
  cases hfirst : firstBy (fun j => v j != 0) (hitsBefore D X v) cols with
  | none =>
    exact absurd (firstBy_none _ _ cols hfirst j₁ (hcols j₁ hj₁)) (by simpa using hj₁)
  | some j₀ =>
  obtain ⟨-, hmv₀, hmin⟩ := firstBy_some _ _ (fun j => wallTime (x j) (v j)) hlt cols j₀ hfirst
  have hv₀ : v j₀ ≠ 0 := (hmv j₀).mp hmv₀
  have hF₀ : j₀ ∈ fracSet x := by
    by_contra h
    exact hv₀ (hsupp j₀ h)
  have hfr : 0 < x j₀ ∧ x j₀ < 1 := (mem_fracSet x j₀).mp hF₀
  have hv₀q : (v j₀ : ℚ) ≠ 0 := by exact_mod_cast hv₀
  set t := wallTime (x j₀) (v j₀) with ht
  have htpos : 0 < t := wallTime_pos _ _ hfr.1 hfr.2 hv₀q
  /- Step 2: the conclusion of `exists_move` for this time. -/
  have hunit : ∀ j, 0 ≤ x j + t * v j ∧ x j + t * v j ≤ 1 := fun j => by
    by_cases hvj : v j = 0
    · simpa [hvj] using hx01 j
    · have hvj' : (v j : ℚ) ≠ 0 := by exact_mod_cast hvj
      exact mem_unit_of_le_wallTime _ _ _ (hx01 j).1 (hx01 j).2 hvj' htpos.le
        (hmin j (hcols j hvj) ((hmv j).mpr hvj))
  have hhit := wallTime_hit (x j₀) (v j₀) hv₀q
  /- Step 3: the new point on the denominator `D |v j₀|`. -/
  have habs : (0 : ℚ) < |(v j₀ : ℚ)| := abs_pos.mpr hv₀q
  have hDpos : 0 < D * (v j₀).natAbs := Nat.mul_pos hD (Int.natAbs_pos.mpr hv₀)
  have hcastD : ((D * (v j₀).natAbs : ℕ) : ℚ) = D * |(v j₀ : ℚ)| := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  have ht' : t = (wallNum D (X j₀) (v j₀) : ℚ) / (D * |(v j₀ : ℚ)|) := by
    rw [ht, hxD, wallTime_eq _ _ _ (by exact_mod_cast hD) hv₀]
    push_cast
    rfl
  have hid : ∀ j, ((X j * |v j₀| + wallNum D (X j₀) (v j₀) * v j : ℤ) : ℚ) /
      ((D * (v j₀).natAbs : ℕ) : ℚ) = x j + t * v j := fun j => by
    rw [hcastD, ht', hx]
    push_cast
    field_simp
  refine ⟨_, _, by simp [roundMove, hfirst], hDpos, fun j => ?_, fun B hB => ?_,
    t, hid, hunit, j₀, hF₀, hhit⟩
  · have h1 := hid j
    have hD' : (0 : ℚ) < ((D * (v j₀).natAbs : ℕ) : ℚ) := by exact_mod_cast hDpos
    obtain ⟨hl, hu⟩ := hunit j
    rw [← h1] at hl hu
    constructor
    · have := (div_nonneg_iff.mp hl).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hD')
      exact_mod_cast this
    · rw [div_le_one hD', ← Int.cast_natCast (R := ℚ)] at hu
      exact Int.cast_le.mp hu
  · have := hB j₀
    have hn : (v j₀).natAbs ≤ B := by
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    exact Nat.mul_le_mul_left D hn

/-! ## The move along the integer kernel vector -/

section Walk

variable {R : Type*}

@[blueprint "uni:side-walk-move"
  (statement := /-- The move of case 2 of the rounding walk: the direction is the integer
    kernel vector of the retained rows on the fractional columns, and the move is
    $\mathrm{roundMove}$ along it. -/)]
def walkMove [DecidableEq C] (A : R → C → ℤ) (rows : List R) (D : ℕ) (X : C → ℤ)
    (cols : List C) : Option (ℕ × (C → ℤ)) :=
  roundMove D X (kerVecOn A rows cols) cols

@[blueprint "uni:side-walk-move-spec"
  (statement := /-- \textbf{One move of the walk with its denominator invariant.} Let
    $A\in\mathbb Z^{R\times C}$, $D>0$, $X\in\mathbb Z^C$ with $0\le X_j\le D$, $x=X/D$, let
    the duplicate-free list $L$ enumerate the fractional coordinates of $x$, and let
    $i_0,\dots,i_{s-1}$ be retained rows with $s<|L|$ and $|A_{i_aj}|\le a$ on $L$. Then the
    move returns $(D',X')$ with $0<D'\le D\,(s+1)!\,(a+1)^{s+1}$ and $0\le X'_j\le D'$; the
    point $x'=X'/D'$ agrees with $x$ outside the fractional coordinates of $x$, has strictly
    fewer fractional coordinates, and $\sum_jA_{i_aj}(x'_j-x_j)=0$ for every retained row. -/)]
theorem walkMove_spec [Fintype C] [DecidableEq C] (A : R → C → ℤ) (rows : List R) (D : ℕ)
    (X : C → ℤ) (cols : List C) (hD : 0 < D) (hX : ∀ j, 0 ≤ X j ∧ X j ≤ D)
    (hnd : cols.Nodup) (hcols : ∀ j, j ∈ cols ↔ j ∈ fracSet (fun j => (X j : ℚ) / D))
    (hlen : rows.length < cols.length) {a : ℕ} (ha : ∀ i ∈ rows, ∀ j ∈ cols, |A i j| ≤ a) :
    ∃ D' X', walkMove A rows D X cols = some (D', X') ∧ 0 < D' ∧
      D' ≤ D * ((rows.length + 1).factorial * (a + 1) ^ (rows.length + 1)) ∧
      (∀ j, 0 ≤ X' j ∧ X' j ≤ D') ∧
      (∀ j, j ∉ fracSet (fun j => (X j : ℚ) / D) → (X' j : ℚ) / D' = (X j : ℚ) / D) ∧
      fracSet (fun j => (X' j : ℚ) / D') ⊂ fracSet (fun j => (X j : ℚ) / D) ∧
      ∀ i ∈ rows, ∑ j, (A i j : ℚ) * ((X' j : ℚ) / D' - (X j : ℚ) / D) = 0 := by
  obtain ⟨hne, hoff, hrow, hbd⟩ := kerVecOn_spec A rows cols hnd hlen ha
  set v := kerVecOn A rows cols with hvdef
  have hsupp : ∀ j, j ∉ fracSet (fun j => (X j : ℚ) / D) → v j = 0 :=
    fun j hj => hoff j fun h => hj ((hcols j).mp h)
  have hcl : ∀ j, v j ≠ 0 → j ∈ cols := fun j hj => by
    by_contra h
    exact hj (hoff j h)
  obtain ⟨D', X', hmove, hDpos, hX', hDB, t, hid, hunit, j₀, hj₀, hhit⟩ :=
    roundMove_spec D X v cols hD hX hne hsupp hcl
  have hB : ∀ j, |v j| ≤ (((rows.length + 1).factorial * (a + 1) ^ (rows.length + 1) : ℕ) : ℤ) :=
    fun j => by
      push_cast
      exact hbd j
  refine ⟨D', X', hmove, hDpos, hDB _ hB, hX', fun j hj => ?_, ?_, fun i hi => ?_⟩
  · rw [hid j, hsupp j hj]
    simp
  · refine fracSet_ssubset _ _ (fun j hj => ?_) j₀ hj₀ ?_
    · rw [hid j, hsupp j hj]
      simp
    · rw [hid j₀]
      exact hhit
  · have e : ∀ j, (A i j : ℚ) * ((X' j : ℚ) / D' - (X j : ℚ) / D) = t * ((A i j * v j : ℤ) : ℚ) :=
      fun j => by
        rw [hid j]
        push_cast
        ring
    simp only [e, ← Finset.mul_sum]
    have := hrow i hi
    rw [← Int.cast_sum, this, Int.cast_zero, mul_zero]

end Walk

end TC0SubExp.Uniform.Side
