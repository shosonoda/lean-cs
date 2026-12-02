import TC0SubExp.Lift.Defs

/-!
# Values of the square-lifted functions (`lem:liftvaluebounds`)

For descent blocks `Bs = [D_1, …, D_k]` (level `i` of the paper: `[B_{i+1}, …, B_r]`) and an
integer-valued `P`:

* `sqLift_congr`: `sqLift P Bs x` depends only on the variables outside the blocks;
* `sqLift_cons_nonneg`, `sqLift_nonneg`: nonnegativity (for every `P` once a block is summed);
* `sqLift_eq_zero_iff`, `sqLift_ne_zero_iff`, `sqLift_pos_iff`: the lifted function vanishes
  at `x` iff `P` vanishes at every extension of the prefix of `x`;
* `abs_sqLift_le`, `sqLift_le_two_pow`, `sqLift_const`: the value bound
  `|sqLift P Bs x| ≤ 2 ^ liftExp Bs * M ^ 2 ^ k` for `|P| ≤ M`, an equality for constants;
* `liftExp_eq_sum`, `liftExp_drop`, `liftExp_le`: the exponent, in the paper's indexing
  `∑_{j=i+1}^r 2^{j-i-1} |B_j| ≤ b (2^{r-i} - 1)`;
* `forall_sqLift_eq_zero_iff`: `H_0 ≡ 0 ↔ P ≡ 0`;
* `liftLevel_values` (`lem:liftvaluebounds`): the lemma of the paper, in its indexing.

No statement needs the blocks to be disjoint or to cover the variables.
-/

namespace TC0SubExp

namespace Lift

open Finset

universe u

variable {X : Type u} [DecidableEq X]

/-! ## Extending an assignment on a block -/

@[blueprint "aux:lift-extend-by-mem"
  (statement := /-- $(x,a)(v)=a(v)$ for $v\in S$. -/)]
theorem extendBy_apply_mem (S : Finset X) (x : X → Bool) (a : S → Bool) {v : X} (h : v ∈ S) :
    extendBy S x a v = a ⟨v, h⟩ := by
  simp [extendBy, h]

@[blueprint "aux:lift-extend-by-not-mem"
  (statement := /-- $(x,a)(v)=x(v)$ for $v\notin S$. -/)]
theorem extendBy_apply_not_mem (S : Finset X) (x : X → Bool) (a : S → Bool) {v : X}
    (h : v ∉ S) : extendBy S x a v = x v := by
  simp [extendBy, h]

@[blueprint "aux:lift-extend-by-restrict"
  (statement := /-- Every total assignment is of the form $(\xi,a)$: $(x,x|_S)=x$. (This is
    how a zero at all constant restrictions of a block gives a zero at a symbolic assignment
    of the block.) -/)]
theorem extendBy_restrict (S : Finset X) (x : X → Bool) :
    extendBy S x (fun v => x v) = x := by
  funext v
  by_cases h : v ∈ S <;> simp [extendBy, h]

omit [DecidableEq X] in
@[blueprint "aux:lift-agree-off-refl"
  (statement := /-- Every assignment extends its own prefix. -/)]
theorem AgreeOff.refl (Bs : List (Finset X)) (x : X → Bool) : AgreeOff Bs x x :=
  fun _ _ => rfl

omit [DecidableEq X] in
@[blueprint "aux:lift-agree-off-nil"
  (statement := /-- With no block, $y$ extends the prefix of $x$ iff $y=x$. -/)]
theorem agreeOff_nil (x y : X → Bool) : AgreeOff [] x y ↔ y = x := by
  constructor
  · intro h
    funext v
    exact h v (by simp)
  · rintro rfl
    exact AgreeOff.refl _ _

omit [DecidableEq X] in
@[blueprint "aux:lift-agree-off-cover"
  (statement := /-- If the blocks cover all variables, every assignment extends every (empty)
    prefix. -/)]
theorem agreeOff_of_cover {Bs : List (Finset X)} (hcov : ∀ v, ∃ S ∈ Bs, v ∈ S)
    (x y : X → Bool) : AgreeOff Bs x y := by
  intro v hv
  obtain ⟨S, hS, hvS⟩ := hcov v
  exact absurd hvS (hv S hS)

@[blueprint "aux:lift-agree-off-extend"
  (statement := /-- If $y$ extends the prefix of $x$ over $S,D_2,\dots,D_k$, then $(y,a)$
    extends the prefix of $(x,a)$ over $D_2,\dots,D_k$. -/)]
theorem AgreeOff.extendBy {S : Finset X} {Bs : List (Finset X)} {x y : X → Bool}
    (h : AgreeOff (S :: Bs) x y) (a : S → Bool) :
    AgreeOff Bs (extendBy S x a) (extendBy S y a) := by
  intro v hv
  by_cases hS : v ∈ S
  · rw [extendBy_apply_mem S y a hS, extendBy_apply_mem S x a hS]
  · rw [extendBy_apply_not_mem S y a hS, extendBy_apply_not_mem S x a hS]
    refine h v ?_
    intro S' hS'
    rcases List.mem_cons.mp hS' with rfl | hS'
    · exact hS
    · exact hv S' hS'

@[blueprint "aux:lift-agree-off-cons"
  (statement := /-- $y$ extends the prefix of $x$ over $S,D_2,\dots,D_k$ iff for some
    $a\in\{0,1\}^S$ it extends the prefix of $(x,a)$ over $D_2,\dots,D_k$. -/)]
theorem agreeOff_cons_iff (S : Finset X) (Bs : List (Finset X)) (x y : X → Bool) :
    AgreeOff (S :: Bs) x y ↔ ∃ a : S → Bool, AgreeOff Bs (extendBy S x a) y := by
  constructor
  · intro h
    refine ⟨fun v => y v, ?_⟩
    intro v hv
    by_cases hS : v ∈ S
    · rw [extendBy_apply_mem S x _ hS]
    · rw [extendBy_apply_not_mem S x _ hS]
      refine h v ?_
      intro S' hS'
      rcases List.mem_cons.mp hS' with rfl | hS'
      · exact hS
      · exact hv S' hS'
  · rintro ⟨a, h⟩ v hv
    have hS : v ∉ S := hv S (by simp)
    rw [h v (fun S' hS' => hv S' (List.mem_cons_of_mem _ hS')), extendBy_apply_not_mem S x a hS]

@[blueprint "aux:lift-card-block-assign"
  (statement := /-- A block $S$ has $2^{|S|}$ assignments. -/)]
theorem card_blockAssign (S : Finset X) : Fintype.card (S → Bool) = 2 ^ S.card := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-! ## One step of square lifting -/

@[blueprint "aux:lift-sq-sum-nonneg"
  (statement := /-- $\mathrm{Sq}_SF\ge0$ for every integer-valued $F$. -/)]
theorem sqSum_nonneg (S : Finset X) (F : (X → Bool) → ℤ) (x : X → Bool) : 0 ≤ sqSum S F x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[blueprint "aux:lift-sq-sum-eq-zero"
  (statement := /-- $(\mathrm{Sq}_SF)(x)=0$ iff $F(x,a)=0$ for every $a\in\{0,1\}^S$ (a sum of
    squares of integers vanishes only if every term does). -/)]
theorem sqSum_eq_zero_iff (S : Finset X) (F : (X → Bool) → ℤ) (x : X → Bool) :
    sqSum S F x = 0 ↔ ∀ a : S → Bool, F (extendBy S x a) = 0 := by
  unfold sqSum
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

/-! ## The lifted functions: recursion, locality -/

@[blueprint "aux:lift-sq-lift-nil"
  (statement := /-- $H_{[\,]}=P$ (the paper's $H_r:=P$). -/)]
theorem sqLift_nil (P : (X → Bool) → ℤ) : sqLift P [] = P := rfl

@[blueprint "aux:lift-sq-lift-cons"
  (statement := /-- $H_{[S,D_2,\dots,D_k]}(\xi)=\sum_{a\in\{0,1\}^S}H_{[D_2,\dots,D_k]}(\xi,a)^2$
    (the paper's $H_i(\xi)=\sum_aH_{i+1}(\xi,a)^2$). -/)]
theorem sqLift_cons (P : (X → Bool) → ℤ) (S : Finset X) (Bs : List (Finset X))
    (x : X → Bool) :
    sqLift P (S :: Bs) x = ∑ a : S → Bool, sqLift P Bs (extendBy S x a) ^ 2 := rfl

@[blueprint "aux:lift-sq-lift-congr"
  (statement := /-- \textbf{Locality.} $H_{[D_1,\dots,D_k]}(x)$ depends only on the values of
    $x$ outside $D_1\cup\dots\cup D_k$ (it is a function of the retained prefix).
    (Tested: T1.6.) -/)]
theorem sqLift_congr (P : (X → Bool) → ℤ) (Bs : List (Finset X)) {x y : X → Bool}
    (h : AgreeOff Bs x y) : sqLift P Bs x = sqLift P Bs y := by
  induction Bs generalizing x y with
  | nil => rw [(agreeOff_nil x y).mp h]
  | cons S Bs ih =>
    rw [sqLift_cons, sqLift_cons]
    exact Finset.sum_congr rfl fun a _ => by rw [ih (h.extendBy a)]

@[blueprint "aux:lift-sq-lift-const-of-cover"
  (statement := /-- If the blocks cover all variables (in particular for an ordered partition
    $B_1,\dots,B_r$ and $i=0$), $H_{[D_1,\dots,D_k]}$ is a constant: the paper's $H_0$.
    (Tested: T1.5.) -/)]
theorem sqLift_eq_of_cover (P : (X → Bool) → ℤ) {Bs : List (Finset X)}
    (hcov : ∀ v, ∃ S ∈ Bs, v ∈ S) (x y : X → Bool) : sqLift P Bs x = sqLift P Bs y :=
  sqLift_congr P Bs (agreeOff_of_cover hcov x y)

/-! ## Nonnegativity and vanishing -/

@[blueprint "aux:lift-sq-lift-cons-nonneg"
  (statement := /-- For \emph{every} integer-valued $P$ and $k\ge1$ blocks,
    $H_{[D_1,\dots,D_k]}\ge0$. (Tested: T1.1.) -/)]
theorem sqLift_cons_nonneg (P : (X → Bool) → ℤ) (S : Finset X) (Bs : List (Finset X))
    (x : X → Bool) : 0 ≤ sqLift P (S :: Bs) x :=
  sqSum_nonneg S _ x

@[blueprint "aux:lift-sq-lift-nonneg"
  (statement := /-- If $P\ge0$ (in particular for a Boolean predicate), every lifted function
    is nonnegative. (Tested: T1.1.) -/)]
theorem sqLift_nonneg {P : (X → Bool) → ℤ} (hP : ∀ y, 0 ≤ P y) (Bs : List (Finset X))
    (x : X → Bool) : 0 ≤ sqLift P Bs x := by
  cases Bs with
  | nil => exact hP x
  | cons S Bs => exact sqLift_cons_nonneg P S Bs x

@[blueprint "aux:lift-sq-lift-eq-zero"
  (statement := /-- For every integer-valued $P$: $H_{[D_1,\dots,D_k]}(x)=0$ iff $P(y)=0$ for
    every assignment $y$ that agrees with $x$ outside $D_1\cup\dots\cup D_k$.
    (Tested: T1.2.) -/)]
theorem sqLift_eq_zero_iff (P : (X → Bool) → ℤ) (Bs : List (Finset X)) (x : X → Bool) :
    sqLift P Bs x = 0 ↔ ∀ y, AgreeOff Bs x y → P y = 0 := by
  induction Bs generalizing x with
  | nil =>
    constructor
    · intro h y hy
      rw [(agreeOff_nil x y).mp hy]
      exact h
    · intro h
      exact h x (AgreeOff.refl _ _)
  | cons S Bs ih =>
    /-- Step 1: a sum of squares vanishes iff every term does. -/
    have h1 : sqLift P (S :: Bs) x = 0 ↔ ∀ a : S → Bool, sqLift P Bs (extendBy S x a) = 0 :=
      sqSum_eq_zero_iff S _ x
    rw [h1]
    /-- Step 2: the extensions of the prefix of $x$ are the extensions of the prefixes of the
    $(x,a)$. -/
    constructor
    · intro h y hy
      obtain ⟨a, ha⟩ := (agreeOff_cons_iff S Bs x y).mp hy
      exact (ih (extendBy S x a)).mp (h a) y ha
    · intro h a
      exact (ih (extendBy S x a)).mpr fun y hy => h y ((agreeOff_cons_iff S Bs x y).mpr ⟨a, hy⟩)

@[blueprint "aux:lift-sq-lift-ne-zero"
  (statement := /-- For every integer-valued $P$: $H_{[D_1,\dots,D_k]}(x)\ne0$ iff the prefix of
    $x$ has an extension $y$ with $P(y)\ne0$. (Tested: T1.2.) -/)]
theorem sqLift_ne_zero_iff (P : (X → Bool) → ℤ) (Bs : List (Finset X)) (x : X → Bool) :
    sqLift P Bs x ≠ 0 ↔ ∃ y, AgreeOff Bs x y ∧ P y ≠ 0 := by
  rw [Ne, sqLift_eq_zero_iff]
  push Not
  rfl

@[blueprint "aux:lift-sq-lift-pos"
  (statement := /-- If $P\ge0$: $H_{[D_1,\dots,D_k]}(x)>0$ iff the prefix of $x$ has an
    extension $y$ with $P(y)>0$. (Tested: T1.2.) -/)]
theorem sqLift_pos_iff {P : (X → Bool) → ℤ} (hP : ∀ y, 0 ≤ P y) (Bs : List (Finset X))
    (x : X → Bool) : 0 < sqLift P Bs x ↔ ∃ y, AgreeOff Bs x y ∧ 0 < P y := by
  rw [(sqLift_nonneg hP Bs x).lt_iff_ne', sqLift_ne_zero_iff]
  exact exists_congr fun y => and_congr_right fun _ => ((hP y).lt_iff_ne').symm

@[blueprint "aux:lift-forall-sq-lift-eq-zero"
  (statement := /-- For every integer-valued $P$ and all blocks: the lifted function vanishes
    identically iff $P$ does. For the blocks $B_1,\dots,B_r$: $H_0\equiv0\iff P\equiv0$.
    (Tested: T1.5.) -/)]
theorem forall_sqLift_eq_zero_iff (P : (X → Bool) → ℤ) (Bs : List (Finset X)) :
    (∀ x, sqLift P Bs x = 0) ↔ ∀ y, P y = 0 := by
  constructor
  · intro h y
    exact (sqLift_eq_zero_iff P Bs y).mp (h y) y (AgreeOff.refl _ _)
  · intro h x
    exact (sqLift_eq_zero_iff P Bs x).mpr fun y _ => h y

@[blueprint "aux:lift-sq-lift-eq-zero-of-cover"
  (statement := /-- If the blocks cover all variables, the constant $H_0$ vanishes iff
    $P\equiv0$: one evaluation of $H_0$ decides. (Tested: T1.5.) -/)]
theorem sqLift_eq_zero_iff_of_cover (P : (X → Bool) → ℤ) {Bs : List (Finset X)}
    (hcov : ∀ v, ∃ S ∈ Bs, v ∈ S) (x : X → Bool) :
    sqLift P Bs x = 0 ↔ ∀ y, P y = 0 := by
  rw [sqLift_eq_zero_iff]
  exact ⟨fun h y => h y (agreeOff_of_cover hcov x y), fun h y _ => h y⟩

/-! ## The value bound -/

@[blueprint "aux:lift-abs-sq-lift-le"
  (statement := /-- \textbf{Value bound, integer form.} If $|P|\le M$ everywhere, then for
    $k$ blocks $$|H_{[D_1,\dots,D_k]}(x)|\le 2^{e}\,M^{2^k},\qquad
      e=e([D_1,\dots,D_k])=\sum_{j=1}^k2^{j-1}|D_j| .$$ (Tested: T1.3.) -/)]
theorem abs_sqLift_le {P : (X → Bool) → ℤ} {M : ℤ} (hP : ∀ y, |P y| ≤ M)
    (Bs : List (Finset X)) (x : X → Bool) :
    |sqLift P Bs x| ≤ 2 ^ liftExp Bs * M ^ 2 ^ Bs.length := by
  induction Bs generalizing x with
  | nil => simpa [sqLift, liftExp] using hP x
  | cons S Bs ih =>
    /-- Step 1: the value is a sum of $2^{|S|}$ squares, each at most the square of the bound
    of the next level. -/
    rw [abs_of_nonneg (sqLift_cons_nonneg P S Bs x)]
    have hterm : ∀ a : S → Bool, sqLift P Bs (extendBy S x a) ^ 2
        ≤ (2 ^ liftExp Bs * M ^ 2 ^ Bs.length) ^ 2 := by
      intro a
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ih _) 2
    /-- Step 2: $2^{|S|}\,(2^{e'}M^{2^{k-1}})^2=2^{|S|+2e'}M^{2^k}$. -/
    calc sqLift P (S :: Bs) x = ∑ a : S → Bool, sqLift P Bs (extendBy S x a) ^ 2 := rfl
      _ ≤ ∑ _a : S → Bool, (2 ^ liftExp Bs * M ^ 2 ^ Bs.length) ^ 2 :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = 2 ^ S.card * (2 ^ liftExp Bs * M ^ 2 ^ Bs.length) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_blockAssign, nsmul_eq_mul]
          push_cast
          ring
      _ = 2 ^ liftExp (S :: Bs) * M ^ 2 ^ (S :: Bs).length := by
          simp only [liftExp, List.length_cons]
          ring

@[blueprint "aux:lift-sq-lift-le-two-pow"
  (statement := /-- \textbf{Value bound.} If $P$ takes the values $0,1$ (more generally
    $|P|\le1$), then $H_{[D_1,\dots,D_k]}(x)\le 2^{e}$ with
    $e=\sum_{j=1}^k2^{j-1}|D_j|$. (Tested: T1.3.) -/)]
theorem sqLift_le_two_pow {P : (X → Bool) → ℤ} (hP : ∀ y, |P y| ≤ 1) (Bs : List (Finset X))
    (x : X → Bool) : sqLift P Bs x ≤ 2 ^ liftExp Bs := by
  have h := abs_sqLift_le hP Bs x
  rw [one_pow, mul_one] at h
  exact le_trans (le_abs_self _) h

@[blueprint "aux:lift-sq-lift-const"
  (statement := /-- The value bound is attained: for a constant $P\equiv c$,
    $H_{[D_1,\dots,D_k]}\equiv 2^{e}c^{2^k}$; for $P\equiv1$ the lifted function is $2^{e}$.
    (Tested: T1.3.) -/)]
theorem sqLift_const (c : ℤ) (Bs : List (Finset X)) (x : X → Bool) :
    sqLift (fun _ => c) Bs x = 2 ^ liftExp Bs * c ^ 2 ^ Bs.length := by
  induction Bs generalizing x with
  | nil => simp [sqLift, liftExp]
  | cons S Bs ih =>
    rw [sqLift_cons]
    simp only [ih, Finset.sum_const, Finset.card_univ, card_blockAssign, nsmul_eq_mul, liftExp,
      List.length_cons]
    push_cast
    ring

/-! ## The exponent -/

omit [DecidableEq X] in
@[blueprint "aux:lift-exp-eq-sum"
  (statement := /-- $e([D_0,\dots,D_{k-1}])=\sum_{j<k}2^{j}|D_j|$ (the block of the root has
    weight $1$, a block at depth $j$ has weight $2^j$: it is summed once at each of the $2^j$
    nodes of that depth). (Tested: T1.4.) -/)]
theorem liftExp_eq_sum (Bs : List (Finset X)) :
    liftExp Bs = ∑ j ∈ Finset.range Bs.length, 2 ^ j * (Bs.getD j ∅).card := by
  induction Bs with
  | nil => simp [liftExp]
  | cons S Bs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul, liftExp, ih,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq X] in
@[blueprint "aux:lift-exp-drop"
  (statement := /-- The exponent in the indexing of the paper: for the blocks $B_1,\dots,B_r$
    and a level $i$,
    $$e([B_{i+1},\dots,B_r])=\sum_{j=i+1}^{r}2^{\,j-i-1}|B_j| .$$ (Tested: T1.4.) -/)]
theorem liftExp_drop (Bs : List (Finset X)) (i : ℕ) :
    liftExp (Bs.drop i)
      = ∑ j ∈ Finset.Ioc i Bs.length, 2 ^ (j - i - 1) * (Bs.getD (j - 1) ∅).card := by
  rw [liftExp_eq_sum, ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range,
    List.length_drop, Nat.add_sub_add_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : i + 1 + j - i - 1 = j := by omega
  have h2 : i + 1 + j - 1 = i + j := by omega
  rw [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

omit [DecidableEq X] in
@[blueprint "aux:lift-exp-le"
  (statement := /-- If every block has at most $b$ variables,
    $e([D_1,\dots,D_k])\le b\,(2^k-1)$. (Tested: T1.4.) -/)]
theorem liftExp_le {Bs : List (Finset X)} {b : ℕ} (hb : ∀ S ∈ Bs, S.card ≤ b) :
    liftExp Bs ≤ b * (2 ^ Bs.length - 1) := by
  induction Bs with
  | nil => simp [liftExp]
  | cons S Bs ih =>
    have h1 : S.card ≤ b := hb S (by simp)
    have h2 := ih fun S' hS' => hb S' (List.mem_cons_of_mem _ hS')
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ Bs.length = m + 1 :=
      ⟨2 ^ Bs.length - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
    have h3 : 2 ^ (S :: Bs).length - 1 = 2 * m + 1 := by
      rw [List.length_cons, pow_succ, hm]
      omega
    rw [hm, Nat.add_sub_cancel] at h2
    rw [h3]
    calc liftExp (S :: Bs) = S.card + 2 * liftExp Bs := rfl
      _ ≤ b + 2 * (b * m) := Nat.add_le_add h1 (Nat.mul_le_mul_left 2 h2)
      _ = b * (2 * m + 1) := by ring

/-! ## The indexing of the paper -/

@[blueprint "aux:lift-level-top"
  (statement := /-- $H_r=P$. -/)]
theorem liftLevel_length (P : (X → Bool) → ℤ) (Bs : List (Finset X)) :
    liftLevel P Bs Bs.length = P := by
  simp [liftLevel, sqLift]

@[blueprint "aux:lift-level-step"
  (statement := /-- For the blocks $B_1,\dots,B_r$ and $0\le i<r$:
    $H_i(\xi)=\sum_{a\in\{0,1\}^{B_{i+1}}}H_{i+1}(\xi,a)^2$ (in Lean $B_{i+1}$ is the entry
    of index $i$ of the list). -/)]
theorem liftLevel_of_lt (P : (X → Bool) → ℤ) (Bs : List (Finset X)) {i : ℕ}
    (h : i < Bs.length) (x : X → Bool) :
    liftLevel P Bs i x
      = ∑ a : (Bs[i] : Finset X) → Bool, liftLevel P Bs (i + 1) (extendBy Bs[i] x a) ^ 2 := by
  unfold liftLevel
  rw [List.drop_eq_getElem_cons h]
  rfl

@[blueprint "lem:liftvaluebounds"
  (statement := /-- \textbf{Values of the square-lifted functions.} Let $P$ take the values
    $0,1$, let $B_1,\dots,B_r$ be finite sets of variables with $|B_j|\le b$, and let
    $0\le i$. For every assignment $x$ (a prefix $\xi$ and arbitrary values elsewhere):
    \begin{enumerate}
    \item $H_i(x)\ge0$;
    \item $H_i(x)>0$ iff some $y$ that agrees with $x$ outside $B_{i+1}\cup\dots\cup B_r$ has
      $P(y)=1$ (the prefix has an extension satisfying $P$);
    \item $H_i(x)\le 2^{E_i}$ with $E_i:=\sum_{j=i+1}^{r}2^{\,j-i-1}|B_j|$, and
      $E_i\le b\,(2^{r-i}-1)$.
    \end{enumerate}
    The exponent of the paper is correct and attained by $P\equiv1$
    (\texttt{sqLift\_const}); the blocks need not be disjoint or cover the variables. For an
    arbitrary integer-valued $P$: $H_i\ge0$ for $i<r$, $H_i(x)\ne0$ iff $P(y)\ne0$ for some
    extension $y$, and $|H_i|\le2^{E_i}M^{2^{r-i}}$ if $|P|\le M$.
    (Tested: T1.1--T1.5.) -/)]
theorem liftLevel_values {P : (X → Bool) → ℤ} (hP : ∀ y, P y = 0 ∨ P y = 1)
    (Bs : List (Finset X)) {b : ℕ} (hb : ∀ S ∈ Bs, S.card ≤ b) (i : ℕ) (x : X → Bool) :
    0 ≤ liftLevel P Bs i x ∧
    (0 < liftLevel P Bs i x ↔ ∃ y, AgreeOff (Bs.drop i) x y ∧ P y = 1) ∧
    liftLevel P Bs i x
      ≤ 2 ^ (∑ j ∈ Finset.Ioc i Bs.length, 2 ^ (j - i - 1) * (Bs.getD (j - 1) ∅).card) ∧
    ∑ j ∈ Finset.Ioc i Bs.length, 2 ^ (j - i - 1) * (Bs.getD (j - 1) ∅).card
      ≤ b * (2 ^ (Bs.length - i) - 1) := by
  /-- Step 1: a Boolean $P$ is nonnegative and $|P|\le1$. -/
  have hnn : ∀ y, 0 ≤ P y := fun y => by rcases hP y with h | h <;> simp [h]
  have habs : ∀ y, |P y| ≤ 1 := fun y => by rcases hP y with h | h <;> simp [h]
  refine ⟨sqLift_nonneg hnn _ x, ?_, ?_, ?_⟩
  · /-- Step 2: positivity is the existence of an extension with $P\ne0$, that is $P=1$. -/
    unfold liftLevel
    rw [sqLift_pos_iff hnn]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rcases hP y with h | h <;> simp [h]
  · /-- Step 3: the value bound $2^{e}$, with the exponent rewritten in the indexing of the
    paper. -/
    rw [← liftExp_drop]
    exact sqLift_le_two_pow habs _ x
  · /-- Step 4: the geometric sum, $e\le b(2^{r-i}-1)$. -/
    rw [← liftExp_drop, ← List.length_drop]
    exact liftExp_le fun S hS => hb S (List.mem_of_mem_drop hS)

/-! ## Ordered partitions -/

section Partition

variable [Fintype X] {r : ℕ}

omit [DecidableEq X] in
@[blueprint "aux:lift-descent-blocks-length"
  (statement := /-- An ordered partition $\mathrm{blk}:X\to\{0,\dots,r-1\}$ has $r$ descent
    blocks. -/)]
theorem length_descentBlocks (blk : X → Fin r) : (descentBlocks blk).length = r :=
  List.length_ofFn

omit [DecidableEq X] in
@[blueprint "aux:lift-descent-blocks-cover"
  (statement := /-- The descent blocks of an ordered partition cover the variables. -/)]
theorem descentBlocks_cover (blk : X → Fin r) (v : X) : ∃ S ∈ descentBlocks blk, v ∈ S :=
  ⟨_, List.mem_ofFn.mpr ⟨blk v, rfl⟩, by simp⟩

omit [DecidableEq X] in
@[blueprint "aux:lift-descent-blocks-disjoint"
  (statement := /-- The descent blocks of an ordered partition are pairwise disjoint. -/)]
theorem descentBlocks_pairwise_disjoint (blk : X → Fin r) :
    (descentBlocks blk).Pairwise Disjoint := by
  unfold descentBlocks
  rw [List.pairwise_ofFn]
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hi hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact absurd (hi.symm.trans hj) hij.ne

omit [DecidableEq X] in
@[blueprint "aux:lift-descent-blocks-prefix"
  (statement := /-- \textbf{Prefixes of an ordered partition.} For the descent blocks
    $B_1,\dots,B_r$ of an ordered partition and a level $i$: $y$ agrees with $x$ outside
    $B_{i+1}\cup\dots\cup B_r$ iff $y$ and $x$ have the same prefix on
    $B_1\cup\dots\cup B_i$, that is $y(v)=x(v)$ whenever $\mathrm{blk}(v)<i$. -/)]
theorem agreeOff_drop_descentBlocks (blk : X → Fin r) (i : ℕ) (x y : X → Bool) :
    AgreeOff ((descentBlocks blk).drop i) x y ↔ ∀ v, (blk v : ℕ) < i → y v = x v := by
  have hmem : ∀ v : X, (∀ S ∈ (descentBlocks blk).drop i, v ∉ S) ↔ (blk v : ℕ) < i := by
    intro v
    constructor
    · intro h
      by_contra hlt
      rw [not_lt] at hlt
      have hlen : (blk v : ℕ) - i + i < (descentBlocks blk).length := by
        rw [length_descentBlocks]
        have := (blk v).isLt
        omega
      refine h ((descentBlocks blk)[i + ((blk v : ℕ) - i)]'(by omega))
        (List.mem_drop_iff_getElem.mpr ⟨(blk v : ℕ) - i, hlen, rfl⟩) ?_
      unfold descentBlocks
      rw [List.getElem_ofFn]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.ext (by simp only; omega)
    · intro hlt S hS hv
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hS
      unfold descentBlocks at hv
      rw [List.getElem_ofFn] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have := congrArg Fin.val hv
      simp only at this
      omega
  exact forall_congr' fun v => by rw [hmem v]

@[blueprint "aux:lift-level-partition-congr"
  (statement := /-- For an ordered partition, $H_i$ is a function of the prefix: if $x$ and
    $y$ agree on $B_1\cup\dots\cup B_i$ then $H_i(x)=H_i(y)$. In particular $H_0$ is a
    constant. -/)]
theorem liftLevel_descentBlocks_congr (P : (X → Bool) → ℤ) (blk : X → Fin r) (i : ℕ)
    {x y : X → Bool} (h : ∀ v, (blk v : ℕ) < i → y v = x v) :
    liftLevel P (descentBlocks blk) i x = liftLevel P (descentBlocks blk) i y :=
  sqLift_congr P _ ((agreeOff_drop_descentBlocks blk i x y).mpr h)

@[blueprint "aux:lift-level-zero-partition"
  (statement := /-- \textbf{The consequence used by the lifting principle.} For an ordered
    partition and every integer-valued $P$, the constant $H_0$ vanishes iff $P\equiv0$. -/)]
theorem liftLevel_zero_descentBlocks (P : (X → Bool) → ℤ) (blk : X → Fin r) (x : X → Bool) :
    liftLevel P (descentBlocks blk) 0 x = 0 ↔ ∀ y, P y = 0 := by
  unfold liftLevel
  rw [List.drop_zero]
  exact sqLift_eq_zero_iff_of_cover P (descentBlocks_cover blk) x

end Partition

end Lift

end TC0SubExp
