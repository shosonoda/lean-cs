import TC0SubExp.Uniform.Pilot.CertFOModel

/-!
# The clamp of flat certificates by a unary pad (stage U4, part P0)

The compile generator must be polynomial-time in (certificate, pad) on **every** input, while a
truth-table axiom on `q` variables and a table term on `q` variables carry quantities `2 ^ q` that
are exponential in the input. This file bounds them by the pad `n`:

* `FCert.clamp c n t`: every step of `t` that is within the bounds `(c, n)` (operation depth at
  most `c`, full tables, cost at most `n`: `FCert.withinBounds c n [s]`) is kept, every other
  step is replaced by the trivial step `FStep.trivial` (the hypothesis `⟹`). It is the identity
  on certificates within the bounds (`FCert.clamp_eq`); its values elsewhere occur in no
  statement of correctness.
* For **every** `t`, every step of `clamp c n t` has depth at most `c`, full tables, cost at most
  `max n 1`, every table term on `q` variables in it has `2 ^ q ≤ n` (`FStep.tabsLe`), and every
  truth-table axiom in it on the variables `X` has `2 ^ |X| ≤ n` (`FCert.clamp_bounds`).
* `capVars n X`: the variables `X` if `2 ^ |X| ≤ n`, else `[]`; a cap that a generator applies
  where it reads the variables of a truth-table axiom inside a case distinction (where the
  connection to the clamped input is lost). It is the identity on clamped data.
* Certificates: `clampStep`, `clamp`, `capVars` are polynomial-time; `2 ^ q` is polynomial-time
  whenever `2 ^ q ≤ n` for a polynomial-time `n` (`PolyTime.pow2_of_le`, through `minPow2`),
  in particular for the variables of the truth-table axiom of a clamped step and for capped
  variables, and for the variables of a full table term (`PolyTime.pow2_of_full`).
-/

namespace TC0SubExp

namespace CertFO

universe u

variable {V : Type u}

/-! ### Tables bounded by the pad -/

mutual
/-- Every table term on `q` variables has `2 ^ q ≤ n`. -/
@[blueprint "uni:certfo-tabsle"
  (statement := /-- A first-order expression has \emph{tables bounded by $n$} if every table
    term $\mathrm{Tab}(x_1,\dots,x_q)$ in it has $2^q\le n$. -/)]
def FExpr.tabsLe (n : ℕ) : FExpr V → Bool
  | .const _ => true
  | .tab xs _ => decide (2 ^ xs.length ≤ n)
  | .neg a => FExpr.tabsLe n a
  | .add a b => FExpr.tabsLe n a && FExpr.tabsLe n b
  | .mul a b => FExpr.tabsLe n a && FExpr.tabsLe n b
  | .sum es => FExpr.tabsLeList n es
  | .prod es => FExpr.tabsLeList n es
/-- Every expression of the list has tables bounded by `n`. -/
def FExpr.tabsLeList (n : ℕ) : List (FExpr V) → Bool
  | [] => true
  | e :: es => FExpr.tabsLe n e && FExpr.tabsLeList n es
end

theorem FExpr.tabsLeList_eq_all (n : ℕ) (es : List (FExpr V)) :
    FExpr.tabsLeList n es = es.all (FExpr.tabsLe n) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [FExpr.tabsLeList, ih]

theorem FExpr.size_le_sizeList {es : List (FExpr V)} {e : FExpr V} (he : e ∈ es) :
    e.size ≤ FExpr.sizeList es := by
  rw [FExpr.sizeList_eq]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)

/-- A table term is at most as large as its size allows: an expression of size at most `n` has
tables bounded by `n`. -/
theorem FExpr.tabsLe_of_size_le (e : FExpr V) : ∀ {n : ℕ}, e.size ≤ n → e.tabsLe n = true := by
  induction e with
  | const c => intro n _; rfl
  | tab xs vals =>
    intro n h
    simp only [FExpr.size] at h
    simp only [FExpr.tabsLe, decide_eq_true_eq]
    exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) h
  | neg a ih =>
    intro n h
    simp only [FExpr.size] at h
    exact ih (by omega)
  | add a b iha ihb =>
    intro n h
    simp only [FExpr.size] at h
    simp only [FExpr.tabsLe, iha (by omega : a.size ≤ n), ihb (by omega : b.size ≤ n),
      Bool.and_self]
  | mul a b iha ihb =>
    intro n h
    simp only [FExpr.size] at h
    simp only [FExpr.tabsLe, iha (by omega : a.size ≤ n), ihb (by omega : b.size ≤ n),
      Bool.and_self]
  | sum es ih =>
    intro n h
    simp only [FExpr.size] at h
    simp only [FExpr.tabsLe, FExpr.tabsLeList_eq_all, List.all_eq_true]
    exact fun e he => ih e he ((FExpr.size_le_sizeList he).trans (by omega))
  | prod es ih =>
    intro n h
    simp only [FExpr.size] at h
    simp only [FExpr.tabsLe, FExpr.tabsLeList_eq_all, List.all_eq_true]
    exact fun e he => ih e he ((FExpr.size_le_sizeList he).trans (by omega))

/-- Every table term of the atom has `2 ^ q ≤ n`. -/
def FAtom.tabsLe (n : ℕ) : FAtom V → Bool
  | .lit _ _ => true
  | .eq a b => a.tabsLe n && b.tabsLe n
  | .nonneg a => a.tabsLe n

theorem FAtom.tabsLe_of_size_le {P : FAtom V} {n : ℕ} (h : P.size ≤ n) : P.tabsLe n = true := by
  cases P with
  | lit v b => rfl
  | eq a b =>
    simp only [FAtom.size] at h
    simp only [FAtom.tabsLe, FExpr.tabsLe_of_size_le a (by omega : a.size ≤ n),
      FExpr.tabsLe_of_size_le b (by omega : b.size ≤ n), Bool.and_self]
  | nonneg a =>
    simp only [FAtom.size] at h
    exact FExpr.tabsLe_of_size_le a (by omega)

/-- Every table term of the judgement has `2 ^ q ≤ n`. -/
def FJudgement.tabsLe (n : ℕ) (J : FJudgement V) : Bool :=
  J.ante.all (FAtom.tabsLe n) && J.succ.all (FAtom.tabsLe n)

theorem FAtom.size_le_sizeList {Ps : List (FAtom V)} {P : FAtom V} (hP : P ∈ Ps) :
    P.size ≤ FAtom.sizeList Ps :=
  List.le_sum_of_mem (List.mem_map.2 ⟨P, hP, rfl⟩)

theorem FJudgement.tabsLe_of_weight_le {J : FJudgement V} {n : ℕ} (h : J.weight ≤ n) :
    J.tabsLe n = true := by
  simp only [FJudgement.weight] at h
  simp only [FJudgement.tabsLe, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun P hP => FAtom.tabsLe_of_size_le ((FAtom.size_le_sizeList hP).trans (by omega)),
    fun P hP => FAtom.tabsLe_of_size_le ((FAtom.size_le_sizeList hP).trans (by omega))⟩

/-- Every table term written in the step has `2 ^ q ≤ n`. -/
@[blueprint "uni:certfo-fstep-tabsle"
  (statement := /-- A step has \emph{tables bounded by $n$} if every table term written in it
    (in its conclusion, its premise, its cut atom) has $2^q\le n$. -/)]
def FStep.tabsLe (n : ℕ) : FStep V → Bool
  | .hyp J => J.tabsLe n
  | .ax a => a.judgement.tabsLe n
  | .struct J₀ J => J₀.tabsLe n && J.tabsLe n
  | .cut P J => P.tabsLe n && J.tabsLe n

/-- The tables of a step are bounded by its cost. -/
theorem FStep.tabsLe_of_cost_le {s : FStep V} {n : ℕ} (h : s.cost ≤ n) : s.tabsLe n = true := by
  cases s with
  | hyp J => exact FJudgement.tabsLe_of_weight_le h
  | ax a => exact FJudgement.tabsLe_of_weight_le ((FAxiom.weight_le_cost a).trans h)
  | struct J₀ J =>
    simp only [FStep.cost] at h
    simp only [FStep.tabsLe, FJudgement.tabsLe_of_weight_le (by omega : J₀.weight ≤ n),
      FJudgement.tabsLe_of_weight_le (by omega : J.weight ≤ n), Bool.and_self]
  | cut P J =>
    simp only [FStep.cost] at h
    have hL : (FStep.cutLeft P J).weight ≤ n := by omega
    have hP : P.size ≤ n := by
      refine le_trans ?_ hL
      simp only [FStep.cutLeft, FJudgement.weight, FAtom.sizeList, List.map_cons, List.sum_cons]
      omega
    simp only [FStep.tabsLe, FAtom.tabsLe_of_size_le hP,
      FJudgement.tabsLe_of_weight_le (by omega : J.weight ≤ n), Bool.and_self]

/-! ### The variables of a truth-table axiom -/

/-- The variables `X` of a truth-table axiom `tt X Γ Δ`, and `[]` for the other kinds. -/
def FAxiom.ttVars : FAxiom V → List V
  | .tt X _ _ => X
  | _ => []

/-- The variables of the truth-table axiom of a step, and `[]` for the other steps. -/
@[blueprint "uni:certfo-fstep-ttvars"
  (statement := /-- The \emph{truth-table variables} of a step: the list $X$ if the step is a
    truth-table axiom $\mathrm{TT}(X;\Gamma\Rightarrow\Delta)$, and the empty list
    otherwise. -/)]
def FStep.ttVars : FStep V → List V
  | .ax a => a.ttVars
  | _ => []

theorem FJudgement.one_le_weight' (J : FJudgement V) : 1 ≤ J.weight := by
  simp [FJudgement.weight]

/-- `2 ^ |X|` is at most the cost of a step, for its truth-table variables `X`. -/
theorem FStep.pow_ttVars_le_cost (s : FStep V) : 2 ^ s.ttVars.length ≤ s.cost := by
  cases s with
  | hyp J => simpa [FStep.ttVars, FStep.cost] using FJudgement.one_le_weight' J
  | ax a =>
    cases a with
    | tt X Γ Δ =>
      simp only [FStep.ttVars, FAxiom.ttVars, FStep.cost, FAxiom.cost]
      exact Nat.le_mul_of_pos_right _ (FJudgement.one_le_weight' _)
    | _ =>
      simp only [FStep.ttVars, FAxiom.ttVars, FStep.cost, FAxiom.cost, List.length_nil,
        pow_zero]
      exact FJudgement.one_le_weight' _
  | struct J₀ J =>
    simp only [FStep.ttVars, FStep.cost, List.length_nil, pow_zero]
    have := FJudgement.one_le_weight' J
    omega
  | cut P J =>
    simp only [FStep.ttVars, FStep.cost, List.length_nil, pow_zero]
    have := FJudgement.one_le_weight' J
    omega

/-! ### The clamp -/

/-- The trivial step: the hypothesis `⟹` (depth `0`, no table, cost `1`). -/
def FStep.trivial : FStep V := .hyp ⟨[], []⟩

/-- One step clamped: kept if it is within the bounds `(c, n)`, the trivial step otherwise. -/
@[blueprint "uni:certfo-clampstep"
  (statement := /-- The \emph{clamp} of a step $s$ at the bounds $(c,n)$: $s$ itself if its
    operation depth is at most $c$, its tables are full and its cost is at most $n$; the
    trivial step (the hypothesis $\Rightarrow$) otherwise. -/)]
def clampStep (c n : ℕ) (s : FStep V) : FStep V :=
  bif FCert.withinBounds c n [s] then s else FStep.trivial

/-- **The clamp** of a flat certificate: every step clamped. -/
@[blueprint "uni:certfo-clamp"
  (statement := /-- The \emph{clamp} of a flat certificate $t$ at the bounds $(c,n)$: the list
    of the clamps of its steps. It is the identity on certificates of operation depth at most
    $c$, with full tables and of cost at most $n$. -/)]
def FCert.clamp (c n : ℕ) (t : List (FStep V)) : List (FStep V) := t.map (clampStep c n)

theorem FCert.withinBounds_singleton (c n : ℕ) (s : FStep V) :
    FCert.withinBounds c n [s] = (decide (s.depth ≤ c) && s.full && decide (s.cost ≤ n)) := by
  simp [FCert.withinBounds, FCert.depth_singleton, FCert.cost_singleton, FCert.full]

/-- A clamped step is the step itself, within the bounds, or the trivial step. -/
theorem clampStep_cases (c n : ℕ) (s : FStep V) :
    (s.depth ≤ c ∧ s.full = true ∧ s.cost ≤ n ∧ clampStep c n s = s) ∨
      clampStep c n s = FStep.trivial := by
  unfold clampStep
  rw [FCert.withinBounds_singleton]
  by_cases h : s.depth ≤ c ∧ s.full = true ∧ s.cost ≤ n
  · left
    simp [h.1, h.2.1, h.2.2]
  · right
    by_cases h1 : s.depth ≤ c
    · by_cases h2 : s.full = true
      · have h3 : ¬ s.cost ≤ n := fun h3 => h ⟨h1, h2, h3⟩
        simp [h3]
      · simp [h2]
    · simp [h1]

theorem clampStep_eq {c n : ℕ} {s : FStep V} (hd : s.depth ≤ c) (hf : s.full = true)
    (hn : s.cost ≤ n) : clampStep c n s = s := by
  simp [clampStep, FCert.withinBounds_singleton, hd, hf, hn]

/-- **The clamp is the identity on certificates within the bounds.** -/
@[blueprint "uni:certfo-clamp-eq"
  (statement := /-- If a flat certificate $t$ has operation depth at most $c$, full tables and
    cost at most $n$, then its clamp at $(c,n)$ is $t$. -/)]
theorem FCert.clamp_eq {c n : ℕ} {t : List (FStep V)} (hd : FCert.depth t ≤ c)
    (hf : FCert.full t = true) (hn : FCert.cost t ≤ n) : FCert.clamp c n t = t := by
  unfold FCert.clamp
  conv_rhs => rw [← List.map_id t]
  refine List.map_congr_left fun s hs => ?_
  have hc : s.cost ≤ FCert.cost t := List.le_sum_of_mem (List.mem_map.2 ⟨s, hs, rfl⟩)
  exact clampStep_eq ((FCert.depth_le_of_mem hs).trans hd) (List.all_eq_true.1 hf s hs)
    (hc.trans hn)

/-- The clamp is the identity on certificates within the bounds (the Boolean form). -/
theorem FCert.clamp_eq_of_withinBounds {c n : ℕ} {t : List (FStep V)}
    (h : FCert.withinBounds c n t = true) : FCert.clamp c n t = t := by
  simp only [FCert.withinBounds, Bool.and_eq_true, decide_eq_true_eq] at h
  exact FCert.clamp_eq h.1.1 h.1.2 h.2

theorem FStep.trivial_depth : (FStep.trivial : FStep V).depth = 0 := rfl

theorem FStep.trivial_full : (FStep.trivial : FStep V).full = true := rfl

theorem FStep.trivial_cost : (FStep.trivial : FStep V).cost = 1 := rfl

/-! #### What holds after the clamp, for every input -/

theorem clampStep_depth_le (c n : ℕ) (s : FStep V) : (clampStep c n s).depth ≤ c := by
  rcases clampStep_cases c n s with ⟨hd, -, -, h⟩ | h <;> rw [h]
  · exact hd
  · exact Nat.zero_le _

theorem clampStep_full (c n : ℕ) (s : FStep V) : (clampStep c n s).full = true := by
  rcases clampStep_cases c n s with ⟨-, hf, -, h⟩ | h <;> rw [h]
  · exact hf
  · rfl

theorem clampStep_cost_le (c n : ℕ) (s : FStep V) : (clampStep c n s).cost ≤ max n 1 := by
  rcases clampStep_cases c n s with ⟨-, -, hn, h⟩ | h <;> rw [h]
  · exact hn.trans (le_max_left _ _)
  · exact le_max_right _ _

/-- After the clamp, every table term on `q` variables has `2 ^ q ≤ n`. -/
theorem clampStep_tabsLe (c n : ℕ) (s : FStep V) : (clampStep c n s).tabsLe n = true := by
  rcases clampStep_cases c n s with ⟨-, -, hn, h⟩ | h <;> rw [h]
  · exact FStep.tabsLe_of_cost_le hn
  · rfl

/-- After the clamp, the truth-table variables `X` of a step have `2 ^ |X| ≤ max n 1`. -/
theorem clampStep_pow_ttVars_le (c n : ℕ) (s : FStep V) :
    2 ^ (clampStep c n s).ttVars.length ≤ max n 1 :=
  (FStep.pow_ttVars_le_cost _).trans (clampStep_cost_le c n s)

/-- After the clamp, a truth-table axiom on the variables `X` has `2 ^ |X| ≤ n`. -/
theorem clampStep_pow_tt_le {c n : ℕ} {s : FStep V} {X : List V} {Γ Δ : List (FAtom V)}
    (h : clampStep c n s = .ax (.tt X Γ Δ)) : 2 ^ X.length ≤ n := by
  rcases clampStep_cases c n s with ⟨-, -, hn, h'⟩ | h'
  · rw [h'] at h
    subst h
    exact (FStep.pow_ttVars_le_cost (.ax (.tt X Γ Δ) : FStep V)).trans hn
  · rw [h'] at h
    cases h

/-- The clamp is idempotent. -/
theorem clampStep_clampStep (c n : ℕ) (s : FStep V) :
    clampStep c n (clampStep c n s) = clampStep c n s := by
  rcases clampStep_cases c n s with ⟨hd, hf, hn, h⟩ | h <;> rw [h]
  · exact clampStep_eq hd hf hn
  · rcases clampStep_cases c n (FStep.trivial : FStep V) with ⟨-, -, -, h'⟩ | h' <;> exact h'

theorem FCert.mem_clamp {c n : ℕ} {t : List (FStep V)} {s : FStep V}
    (hs : s ∈ FCert.clamp c n t) : ∃ s₀ ∈ t, clampStep c n s₀ = s :=
  List.mem_map.1 hs

/-- **What holds after the clamp**, for every certificate: operation depth at most `c`, full
tables, every step of cost at most `max n 1`, every table term on `q` variables with `2 ^ q ≤ n`,
the truth-table variables `X` of every step with `2 ^ |X| ≤ max n 1`. -/
@[blueprint "uni:certfo-clamp-bounds"
  (statement := /-- For every flat certificate $t$ and all $c,n$: the clamp of $t$ at $(c,n)$
    has operation depth at most $c$ and full tables; each of its steps has cost at most
    $\max(n,1)$, every table term $\mathrm{Tab}(x_1,\dots,x_q)$ in it has $2^q\le n$, and
    every truth-table axiom $\mathrm{TT}(X;\Gamma\Rightarrow\Delta)$ in it has
    $2^{|X|}\le n$. -/)]
theorem FCert.clamp_bounds (c n : ℕ) (t : List (FStep V)) :
    FCert.depth (FCert.clamp c n t) ≤ c ∧ FCert.full (FCert.clamp c n t) = true ∧
      ∀ s ∈ FCert.clamp c n t, s.cost ≤ max n 1 ∧ s.tabsLe n = true ∧
        2 ^ s.ttVars.length ≤ max n 1 ∧
        ∀ (X : List V) (Γ Δ : List (FAtom V)), s = .ax (.tt X Γ Δ) → 2 ^ X.length ≤ n := by
  refine ⟨FCert.depth_le_iff.2 fun s hs => ?_, List.all_eq_true.2 fun s hs => ?_,
    fun s hs => ?_⟩ <;> obtain ⟨s₀, -, rfl⟩ := FCert.mem_clamp hs
  · exact clampStep_depth_le c n s₀
  · exact clampStep_full c n s₀
  · exact ⟨clampStep_cost_le c n s₀, clampStep_tabsLe c n s₀, clampStep_pow_ttVars_le c n s₀,
      fun X Γ Δ h => clampStep_pow_tt_le h⟩

/-- The clamp is idempotent. -/
theorem FCert.clamp_clamp (c n : ℕ) (t : List (FStep V)) :
    FCert.clamp c n (FCert.clamp c n t) = FCert.clamp c n t := by
  simp only [FCert.clamp, List.map_map]
  exact List.map_congr_left fun s _ => clampStep_clampStep c n s

/-! ### The cap of the variables of a truth-table axiom -/

/-- The variables `X` if `2 ^ |X| ≤ n`, else `[]`. -/
@[blueprint "uni:certfo-capvars"
  (statement := /-- The \emph{cap} of a list $X$ of variables at $n$: $X$ if $2^{|X|}\le n$, the
    empty list otherwise. Always $2^{|\mathrm{cap}_n X|}\le\max(n,1)$. -/)]
def capVars (n : ℕ) (X : List V) : List V := if 2 ^ X.length ≤ n then X else []

theorem capVars_eq {n : ℕ} {X : List V} (h : 2 ^ X.length ≤ n) : capVars n X = X := by
  simp [capVars, h]

theorem pow_capVars_le (n : ℕ) (X : List V) : 2 ^ (capVars n X).length ≤ max n 1 := by
  unfold capVars
  split_ifs with h
  · exact h.trans (le_max_left _ _)
  · simp

/-- The cap is the identity on the variables of a truth-table axiom of a clamped certificate. -/
theorem capVars_eq_of_mem_clamp {c n : ℕ} {t : List (FStep V)} {X : List V}
    {Γ Δ : List (FAtom V)} (h : FStep.ax (FAxiom.tt X Γ Δ) ∈ FCert.clamp c n t) :
    capVars n X = X :=
  capVars_eq (((FCert.clamp_bounds c n t).2.2 _ h).2.2.2 X Γ Δ rfl)

theorem FAxiom.ttVars_eq_elim (a : FAxiom V) :
    a.ttVars = Sum.elim (fun q => q.1) (fun _ => []) a.dest := by
  cases a <;> rfl

theorem FStep.ttVars_eq_elim (s : FStep V) :
    s.ttVars = Sum.elim (fun _ => []) (fun r => Sum.elim FAxiom.ttVars (fun _ => []) r) s.dest := by
  cases s <;> rfl

theorem capVars_eq_cond (n : ℕ) (X : List V) :
    capVars n X = bif decide (minPow2 (n + 1) X.length < n + 1) then X else [] := by
  unfold capVars minPow2
  by_cases h : 2 ^ X.length ≤ n
  · simp [h, show min (n + 1) (2 ^ X.length) < n + 1 by omega]
  · simp [h, show ¬ min (n + 1) (2 ^ X.length) < n + 1 by omega]

/-! ### Certificates -/

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-- `2 ^ q` is polynomial-time where it is bounded by a polynomial-time `n` (through
`minPow2`). -/
@[blueprint "uni:certfo-pow2-of-le"
  (statement := /-- If $n$ and $q$ are polynomial-time (in unary) and $2^{q(x)}\le n(x)$ for
    every $x$, then $x\mapsto2^{q(x)}$ is polynomial-time. -/)]
theorem PolyTime.pow2_of_le {n q : α → ℕ} (hn : PolyTime n) (hq : PolyTime q)
    (h : ∀ x, 2 ^ q x ≤ n x) : PolyTime fun x => 2 ^ q x :=
  (PolyTime.minPow2 hn hq).congr fun x => min_eq_right (h x)

/-- `2 ^ q` is polynomial-time for the number `q` of variables of a full table term (it is the
number of its values). -/
theorem PolyTime.pow2_of_full {vals : α → List ℤ} {q : α → ℕ} (hvals : PolyTime vals)
    (h : ∀ x, (vals x).length = 2 ^ q x) : PolyTime fun x => 2 ^ q x :=
  (show PolyTime fun x => (vals x).length by fun_prop).congr h

/-- The test `2 ^ q ≤ n` (through `minPow2`). -/
@[fun_prop] theorem PolyTime.decide_pow2_le {n q : α → ℕ} (hn : PolyTime n) (hq : PolyTime q) :
    PolyTime fun x => decide (2 ^ q x ≤ n x) :=
  (show PolyTime fun x => decide (minPow2 (n x + 1) (q x) < n x + 1) by fun_prop).congr
    fun x => by
      unfold minPow2
      by_cases h : 2 ^ q x ≤ n x
      · simp [h, show min (n x + 1) (2 ^ q x) < n x + 1 by omega]
      · simp [h, show ¬ min (n x + 1) (2 ^ q x) < n x + 1 by omega]

@[fun_prop] theorem FAxiom.ttVars_polyTime {a : α → FAxiom W} (ha : PolyTime a) :
    PolyTime fun x => (a x).ttVars :=
  (PolyTime.sumElim (s := fun x => (a x).dest) (f := fun _ q => q.1) (g := fun _ _ => [])
    (by fun_prop) (by fun_prop) (by fun_prop)).congr fun x => (FAxiom.ttVars_eq_elim (a x)).symm

@[fun_prop] theorem FStep.ttVars_polyTime {s : α → FStep W} (hs : PolyTime s) :
    PolyTime fun x => (s x).ttVars := by
  have hr : PolyTime fun p : α × (FAxiom W ⊕ (FJudgement W × FJudgement W) ⊕
      (FAtom W × FJudgement W)) => Sum.elim FAxiom.ttVars (fun _ => []) p.2 :=
    PolyTime.sumElim (s := fun p : α × (FAxiom W ⊕ (FJudgement W × FJudgement W) ⊕
      (FAtom W × FJudgement W)) => p.2) (by fun_prop) (by fun_prop) (by fun_prop)
  exact (PolyTime.sumElim (s := fun x => (s x).dest) (f := fun _ _ => [])
    (g := fun _ r => Sum.elim FAxiom.ttVars (fun _ => []) r) (by fun_prop) (by fun_prop)
    hr).congr fun x => (FStep.ttVars_eq_elim (s x)).symm

/-- **The clamp of a step is polynomial-time** in the step and the pad. -/
@[fun_prop] theorem clampStep_polyTime (c : ℕ) {s : α → FStep W} {n : α → ℕ}
    (hs : PolyTime s) (hn : PolyTime n) : PolyTime fun x => clampStep c (n x) (s x) := by
  unfold clampStep FStep.trivial
  fun_prop

/-- **The clamp is polynomial-time** in the certificate and the pad (`n` in unary). -/
@[fun_prop, blueprint "uni:certfo-clamp-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $c$ the clamp
    $(t,n)\mapsto$ the clamp of $t$ at $(c,n)$ is polynomial-time ($n$ in unary). -/)]
theorem FCert.clamp_polyTime (c : ℕ) {t : α → List (FStep W)} {n : α → ℕ}
    (ht : PolyTime t) (hn : PolyTime n) : PolyTime fun x => FCert.clamp c (n x) (t x) := by
  unfold FCert.clamp
  fun_prop

/-- **The power of two of the truth-table variables of a clamped step is polynomial-time** in
the step and the pad (it is at most `max n 1`). -/
@[fun_prop, blueprint "uni:certfo-clampstep-pow2-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $c$ the map
    $(s,n)\mapsto2^{|X|}$, $X$ the truth-table variables of the clamp of the step $s$ at
    $(c,n)$, is polynomial-time ($n$ in unary). -/)]
theorem clampStep_pow2_ttVars_polyTime (c : ℕ) {s : α → FStep W} {n : α → ℕ}
    (hs : PolyTime s) (hn : PolyTime n) :
    PolyTime fun x => 2 ^ (clampStep c (n x) (s x)).ttVars.length :=
  PolyTime.pow2_of_le (n := fun x => n x + 1) (by fun_prop) (by fun_prop) fun x =>
    (clampStep_pow_ttVars_le c (n x) (s x)).trans (by omega)

@[fun_prop] theorem capVars_polyTime {n : α → ℕ} {X : α → List W} (hn : PolyTime n)
    (hX : PolyTime X) : PolyTime fun x => capVars (n x) (X x) :=
  (show PolyTime fun x => bif decide (minPow2 (n x + 1) (X x).length < n x + 1) then X x
    else [] by fun_prop).congr fun x => (capVars_eq_cond (n x) (X x)).symm

/-- **The power of two of capped variables is polynomial-time.** -/
@[fun_prop, blueprint "uni:certfo-capvars-pow2-polytime"
  (statement := /-- In a model for first-order certificates, $(n,X)\mapsto2^{|\mathrm{cap}_n
    X|}$ is polynomial-time ($n$ in unary). -/)]
theorem capVars_pow2_polyTime {n : α → ℕ} {X : α → List W} (hn : PolyTime n)
    (hX : PolyTime X) : PolyTime fun x => 2 ^ (capVars (n x) (X x)).length :=
  PolyTime.pow2_of_le (n := fun x => n x + 1) (by fun_prop) (by fun_prop) fun x =>
    (pow_capVars_le (n x) (X x)).trans (by omega)

end Certs

end CertFO

end TC0SubExp
