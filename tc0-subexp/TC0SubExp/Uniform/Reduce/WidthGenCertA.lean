import TC0SubExp.Uniform.Reduce.WidthGen

/-!
# The width construction in the form of its certificate (stage P2, part TW, continued)

The width construction (`Reduce/WidthGen.lean`) is not polynomial-time as it is written: the
flower test computes `theta α i` exactly (a doubly exponential number in unary), the candidate
hearts are all sublists of a clause (`2 ^ k` of them), and a node of the tree may have
`2 ^ k |G|` clauses. Here every such quantity is **capped by the pad** and the capped functions
are proved equal to the exact ones where they are used (under the guard `2 ^ k₀ ≤ |pad|` of the
generator), so that the generator itself is equal, on every input and every pad, to a function
whose certificate is a composition of the closure properties (`WidthGenCert.lean`).

* `RawTree.thetaLe α i m`: the test `theta α i ≤ m` with `β` iterated under the cap `m + 1`;
  `RawTree.thetaLe_eq`: it **is** the exact test, for all `α i m` (deliverable 1).
* `RawTree.subsP U c`: the sublists of `c` by a fold whose state is cut at `U` lists;
  `RawTree.subsP_eq` (`= c.sublists` when `2 ^ |c| ≤ U`); the candidate hearts `candLP` and the
  hearts `heartsLP` from it, with the same members as `candL`, `heartsL` when `2 ^ j ≤ U`.
* `RawTree.firstFlowerLP` (options written as lists of length at most one, since the model has
  no code for options): `= (firstFlowerL …).toList` when `2 ^ k ≤ U`.
* **The size of a node** (deliverable 2), for every input: every node on lists reached from the
  root of a raw CNF `G` consists of canonical clauses without repetition, each contained in a
  clause of the root, so it has at most `|G| · 2 ^ (width G)` clauses
  (`RawTree.length_le_of_runL`).
-/

namespace TC0SubExp

namespace Uniform

namespace RawTree

open Sparsification

/-! ### The capped threshold test -/

/-- `β_i` capped at `M` (for `i ≥ 1`): the iteration of `c ↦ min M (4 α c²)` from `min M 1`. -/
@[blueprint "uni:twc-beta-cap"
  (statement := /-- The capped sequence $\beta$: for $i\ge1$, $i-1$ iterations of
    $c\mapsto\min(M,4\alpha c^2)$ from $\min(M,1)$. -/)]
def betaCap (α M i : ℕ) : ℕ := (fun c => min M (4 * α * (c * c)))^[i - 1] (min M 1)

/-- **The capped flower threshold test**: `theta α i ≤ m`, computed with numbers below
`m + 1` only. -/
@[blueprint "uni:twc-theta-le"
  (statement := /-- The capped threshold test: for $i=0$, $2\le m$; for $i\ge1$,
    $\min(m+1,\ \alpha\cdot\min(m+1,\beta_i))\le m$, with $\min(m+1,\beta_i)$ computed by the
    capped iteration. -/)]
def thetaLe (α i m : ℕ) : Bool :=
  if i = 0 then decide (2 ≤ m) else decide (min (m + 1) (α * betaCap α (m + 1) i) ≤ m)

@[blueprint "uni:twc-min-step-min"
  (statement := /-- $\min(M,4\alpha\min(M,b)^2)=\min(M,4\alpha b^2)$. -/)]
theorem min_step_min (α M b : ℕ) :
    min M (4 * α * (min M b * min M b)) = min M (4 * α * (b * b)) := by
  rcases le_total b M with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    rcases Nat.eq_zero_or_pos α with rfl | hα
    · simp
    · have h1 : M ≤ 4 * α * (M * M) ∨ M = 0 := by
        rcases Nat.eq_zero_or_pos M with h0 | h0
        · exact Or.inr h0
        · exact Or.inl (by nlinarith)
      have h2 : M ≤ 4 * α * (b * b) := by
        rcases Nat.eq_zero_or_pos b with h0 | h0
        · omega
        · nlinarith
      rcases h1 with h1 | h1
      · rw [min_eq_left h1, min_eq_left h2]
      · subst h1; simp

@[blueprint "uni:twc-beta-cap-eq"
  (statement := /-- For $i\ge1$ the capped sequence is $\min(M,\beta_i)$. -/)]
theorem betaCap_eq (α M : ℕ) : ∀ i, 1 ≤ i → betaCap α M i = min M (beta α i)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [betaCap, beta]
  | i + 2, _ => by
    have ih := betaCap_eq α M (i + 1) (by omega)
    have e : betaCap α M (i + 2) =
        min M (4 * α * (betaCap α M (i + 1) * betaCap α M (i + 1))) := by
      change (fun c => min M (4 * α * (c * c)))^[i + 1] (min M 1) = _
      rw [Function.iterate_succ_apply']
      rfl
    rw [e, ih, min_step_min, beta_succ α (by omega : 1 ≤ i + 1), sq]

/-- **The capped test is the exact test** (deliverable 1), for all arguments. -/
@[blueprint "uni:twc-theta-le-eq"
  (statement := /-- For all $\alpha,i,m$: the capped threshold test is true iff
    $\theta_i\le m$. -/)]
theorem thetaLe_eq (α i m : ℕ) : thetaLe α i m = decide (theta α i ≤ m) := by
  unfold thetaLe
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [theta]
  · have hi0 : i ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]
    rw [betaCap_eq α (m + 1) i hi, theta_of_pos α hi]
    apply decide_eq_decide.2
    set b := beta α i
    rcases le_total b (m + 1) with h | h
    · rw [min_eq_right h]
      constructor
      · intro h'
        rcases le_total (α * b) (m + 1) with h'' | h''
        · rwa [min_eq_right h''] at h'
        · rw [min_eq_left h''] at h'; omega
      · intro h'; exact (min_le_right _ _).trans h'
    · rw [min_eq_left h]
      rcases Nat.eq_zero_or_pos α with rfl | hα
      · simp
      · constructor
        · intro h'
          have : m + 1 ≤ α * (m + 1) := Nat.le_mul_of_pos_left _ hα
          rw [min_eq_left this] at h'; omega
        · intro h'
          have : b ≤ α * b := Nat.le_mul_of_pos_left _ hα
          omega

/-- The flower test with the capped threshold test. -/
@[blueprint "uni:twc-is-flower-lp"
  (statement := /-- The flower test on lists with the capped threshold test. -/)]
def isFlowerLP (α : ℕ) (N : RawCNF) (j i : ℕ) (h : List (ℕ × Bool)) : Bool :=
  decide (1 ≤ i) && decide (i < j) && decide (h.length = j - i) &&
    thetaLe α i (famL N j h).length && interOk h (famL N j h)

@[blueprint "uni:twc-is-flower-lp-eq"
  (statement := /-- The flower test with the capped threshold test is the flower test on lists. -/)]
theorem isFlowerLP_eq (α : ℕ) (N : RawCNF) (j i : ℕ) (h : List (ℕ × Bool)) :
    isFlowerLP α N j i h = isFlowerL α N j i h := by
  simp only [isFlowerLP, isFlowerL, thetaLe_eq]

/-! ### Candidate hearts with a capped enumeration -/

/-- The sublists of `c`, by a fold over `c` whose state is cut at `U` lists. -/
@[blueprint "uni:twc-subs-p"
  (statement := /-- The sublists of a clause $c$ by a left fold: from $[[\,]]$, at each literal
    $a$ the list $S$ becomes $S$ followed by the members of $S$ with $a$ appended, cut after $U$
    entries. -/)]
def subsP (U : ℕ) (c : List (ℕ × Bool)) : List (List (ℕ × Bool)) :=
  c.foldl (fun S a => (S ++ S.map (· ++ [a])).take U) [[]]

@[blueprint "uni:twc-subs-p-eq"
  (statement := /-- If $2^{|c|}\le U$, the capped enumeration of the sublists of $c$ is the list of
    all sublists of $c$. -/)]
theorem subsP_eq {U : ℕ} : ∀ {c : List (ℕ × Bool)}, 2 ^ c.length ≤ U → subsP U c = c.sublists
  | c, h => by
    induction c using List.reverseRecOn with
    | nil => simp [subsP]
    | append_singleton l a ih =>
      have hl : 2 ^ l.length ≤ U := by
        rw [List.length_append, List.length_singleton, pow_succ] at h
        omega
      rw [subsP, List.foldl_append, ← subsP, ih hl, List.foldl_cons, List.foldl_nil,
        ← List.sublists_concat]
      exact List.take_of_length_le (by rw [List.length_sublists]; exact h)

/-- The candidate hearts with the capped enumeration of sublists. -/
@[blueprint "uni:twc-cand-lp"
  (statement := /-- The candidate hearts of type $(j,i)$ with the sublists enumerated by the
    capped fold with the cap $U$. -/)]
def candLP (n : ℕ) (N : RawCNF) (j i U : ℕ) : List (List (ℕ × Bool)) :=
  (N.filter fun c => decide (c.length = j)).flatMap fun c =>
    ((subsP U c).filter fun s => decide (s.length = j - i)).map (canon n)

@[blueprint "uni:twc-mem-cand-lp"
  (statement := /-- If $2^j\le U$, the capped candidates of type $(j,i)$ are the candidates of type
    $(j,i)$ (as sets). -/)]
theorem mem_candLP {n : ℕ} {N : RawCNF} {j i U : ℕ} (hU : 2 ^ j ≤ U)
    {h : List (ℕ × Bool)} : h ∈ candLP n N j i U ↔ h ∈ candL n N j i := by
  simp only [candLP, candL, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
    List.mem_map]
  constructor
  · rintro ⟨c, ⟨hc, hj⟩, s, ⟨hs, hlen⟩, rfl⟩
    rw [subsP_eq (hj ▸ hU), List.mem_sublists] at hs
    exact ⟨c, ⟨hc, hj⟩, s, List.mem_sublistsLen.2 ⟨hs, hlen⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hj⟩, s, hs, rfl⟩
    obtain ⟨hs, hlen⟩ := List.mem_sublistsLen.1 hs
    refine ⟨c, ⟨hc, hj⟩, s, ⟨?_, hlen⟩, rfl⟩
    rw [subsP_eq (hj ▸ hU), List.mem_sublists]
    exact hs

/-- The hearts with the capped enumeration. -/
@[blueprint "uni:twc-hearts-lp"
  (statement := /-- The hearts of type $(j,i)$ on lists with the capped enumeration of the
    candidates. -/)]
def heartsLP (n α : ℕ) (N : RawCNF) (j i U : ℕ) : List (List (ℕ × Bool)) :=
  (candLP n N j i U).filter (isFlowerL α N j i)

@[blueprint "uni:twc-mem-hearts-lp"
  (statement := /-- If $2^j\le U$, the capped hearts of type $(j,i)$ are the hearts on lists (as
    sets). -/)]
theorem mem_heartsLP {n α : ℕ} {N : RawCNF} {j i U : ℕ} (hU : 2 ^ j ≤ U)
    {h : List (ℕ × Bool)} : h ∈ heartsLP n α N j i U ↔ h ∈ heartsL n α N j i := by
  simp only [heartsLP, heartsL, List.mem_filter, mem_candLP hU]

@[blueprint "uni:twc-is-canon-of-mem-hearts-lp"
  (statement := /-- Every capped heart is canonical. -/)]
theorem isCanon_of_mem_heartsLP {n α : ℕ} {N : RawCNF} {j i U : ℕ} {h : List (ℕ × Bool)}
    (hh : h ∈ heartsLP n α N j i U) : IsCanon n h := by
  simp only [heartsLP, candLP, List.mem_filter, List.mem_flatMap, List.mem_map] at hh
  obtain ⟨⟨_, _, _, _, rfl⟩, _⟩ := hh
  exact isCanon_canon n _

/-! ### The tie-breaking rule depends only on the members -/

/-- Two lists of canonical clauses with the same members have the same colexicographic
minimum. -/
@[blueprint "uni:twc-pick-heart-l-congr"
  (statement := /-- Two lists of canonical clauses with the same members have the same
    colexicographic minimum. -/)]
theorem pickHeartL_congr {n : ℕ} {s s' : List (List (ℕ × Bool))}
    (hs : ∀ g ∈ s, IsCanon n g) (hs' : ∀ g ∈ s', IsCanon n g) (h : ∀ g, g ∈ s ↔ g ∈ s') :
    pickHeartL s = pickHeartL s' := by
  cases s with
  | nil =>
    cases s' with
    | nil => rfl
    | cons g t => exact absurd ((h g).2 List.mem_cons_self) (by simp)
  | cons g t =>
    cases s' with
    | nil => exact absurd ((h g).1 List.mem_cons_self) (by simp)
    | cons g' t' =>
      obtain ⟨hm, hmin⟩ := foldl_colex_spec hs t g (fun x hx => List.mem_cons_of_mem _ hx)
        List.mem_cons_self
      obtain ⟨hm', hmin'⟩ := foldl_colex_spec hs' t' g' (fun x hx => List.mem_cons_of_mem _ hx)
        List.mem_cons_self
      simp only [pickHeartL, Option.some.injEq]
      have h1 := hmin _ ((h _).2 hm')
      have h2 := hmin' _ ((h _).1 hm)
      have e := le_antisymm h1 h2
      rw [toColex_inj] at e
      exact (setOf_inj (hs _ hm) (hs' _ hm')).1 e

/-- The tie-breaking rule with options written as lists. -/
@[blueprint "uni:twc-pick-heart-lp"
  (statement := /-- The tie-breaking rule on lists, its result written as a list of length at
    most one. -/)]
def pickHeartLP (s : List (List (ℕ × Bool))) : List (List (ℕ × Bool)) :=
  (s.take 1).map fun h => (s.drop 1).foldl (fun m g => if colexLtL g m then g else m) h

@[blueprint "uni:twc-pick-heart-lp-eq"
  (statement := /-- The tie-breaking rule as a list is the tie-breaking rule on lists. -/)]
theorem pickHeartLP_eq (s : List (List (ℕ × Bool))) : pickHeartLP s = (pickHeartL s).toList := by
  cases s <;> rfl

/-- The least `j < m` with `p j`, as a list of length at most one. -/
@[blueprint "uni:twc-first-sat"
  (statement := /-- The least $j<m$ with $p(j)$ true, as a list of length at most one. -/)]
def firstSat (p : ℕ → Bool) (m : ℕ) : List ℕ := ((List.range m).filter p).take 1

@[blueprint "uni:twc-first-sat-eq"
  (statement := /-- The least $j<m$ with $p(j)$, as a list, is the search of the library as a list.
    -/)]
theorem firstSat_eq (p : ℕ → Bool) : ∀ m, firstSat p m = (leastSat (fun j => p j = true) m).toList
  | 0 => rfl
  | m + 1 => by
    have ih := firstSat_eq p m
    unfold firstSat at ih ⊢
    rw [List.range_succ, List.filter_append]
    simp only [leastSat]
    cases hl : leastSat (fun j => p j = true) m with
    | some j =>
      rw [hl] at ih
      obtain ⟨t, ht⟩ : ∃ t, (List.range m).filter p = j :: t := by
        cases h' : (List.range m).filter p with
        | nil => rw [h'] at ih; simp at ih
        | cons a t =>
          rw [h'] at ih
          simp only [List.take_succ_cons, List.take_zero, Option.toList_some,
            List.cons.injEq, and_true] at ih
          exact ⟨t, by rw [ih]⟩
      simp [ht]
    | none =>
      rw [hl] at ih
      have h0 : (List.range m).filter p = [] := by
        cases h' : (List.range m).filter p with
        | nil => rfl
        | cons a t => rw [h'] at ih; simp at ih
      by_cases hp : p m = true <;> simp [h0, hp]

@[blueprint "uni:twc-least-sat-congr-lt"
  (statement := /-- The search for the least $j<m$ depends only on the predicate below $m$. -/)]
theorem leastSat_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ m, (∀ j < m, (p j ↔ q j)) → leastSat p m = leastSat q m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [leastSat, leastSat_congr_lt m fun j hj => h j (by omega)]
    by_cases hm : q m
    · simp [hm, (h m (by omega)).2 hm]
    · simp [hm, mt (h m (by omega)).1 hm]

/-- The first flower on lists with the capped enumeration and the options as lists. -/
@[blueprint "uni:twc-first-flower-lp"
  (statement := /-- The first flower on lists with the capped enumeration of the candidate
    hearts, as a list of length at most one. -/)]
def firstFlowerLP (n k α U : ℕ) (N : RawCNF) : List (ℕ × ℕ × List (ℕ × Bool)) :=
  (firstSat (fun j => (List.range j).any fun i => !(heartsLP n α N j i U).isEmpty) (k + 1)).flatMap
    fun j => (firstSat (fun i => !(heartsLP n α N j i U).isEmpty) j).flatMap fun i =>
      (pickHeartLP (heartsLP n α N j i U)).map fun h => (j, i, h)

/-- **The capped first flower is the first flower** when `2 ^ k ≤ U`. -/
@[blueprint "uni:twc-first-flower-lp-eq"
  (statement := /-- If $2^k\le U$, the first flower on lists with the capped enumeration is the
    first flower on lists (as a list of length at most one). -/)]
theorem firstFlowerLP_eq {n k α U : ℕ} (hU : 2 ^ k ≤ U) (N : RawCNF) :
    firstFlowerLP n k α U N = (firstFlowerL n k α N).toList := by
  have hj : ∀ j < k + 1, 2 ^ j ≤ U := fun j hj =>
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hU
  have hne : ∀ j < k + 1, ∀ i, (!(heartsLP n α N j i U).isEmpty) = true ↔
      heartsL n α N j i ≠ [] := by
    intro j hjk i
    rw [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, ne_eq,
      List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
    simp only [mem_heartsLP (hj j hjk)]
  have hpick : ∀ j < k + 1, ∀ i, pickHeartLP (heartsLP n α N j i U) =
      (pickHeartL (heartsL n α N j i)).toList := by
    intro j hjk i
    rw [pickHeartLP_eq, pickHeartL_congr (n := n) (fun g hg => isCanon_of_mem_heartsLP hg)
      (fun g hg => isCanon_of_mem_candL (List.mem_filter.1 hg).1)
      (fun g => mem_heartsLP (hj j hjk))]
    rfl
  unfold firstFlowerLP firstFlowerL
  rw [firstSat_eq, leastSat_congr_lt (q := fun j => ∃ i < j, heartsL n α N j i ≠ []) _
    (fun j hjk => by
      simp only [List.any_eq_true, List.mem_range]
      exact exists_congr fun i => and_congr_right fun _ => hne j hjk i)]
  cases hl : leastSat (fun j => ∃ i < j, heartsL n α N j i ≠ []) (k + 1) with
  | none => rfl
  | some j =>
    have hjk := (leastSat_eq_some hl).1
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Option.bind_some]
    rw [firstSat_eq, leastSat_congr_lt (q := fun i => heartsL n α N j i ≠ []) _
      (fun i _ => hne j hjk i)]
    cases leastSat (fun i => heartsL n α N j i ≠ []) j with
    | none => rfl
    | some i =>
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Option.bind_some, hpick j hjk i]
      cases pickHeartL (heartsL n α N j i) <;> rfl

/-! ### The size of a node, for every input (deliverable 2) -/

section NodeSize

variable {n : ℕ}

@[blueprint "uni:twc-is-canon-length-le"
  (statement := /-- A canonical clause has at most $2n$ literals. -/)]
theorem IsCanon.length_le {c : List (ℕ × Bool)} (hc : IsCanon n c) : c.length ≤ 2 * n := by
  rw [← hc, canon]
  refine (List.length_filter_le _ _).trans ?_
  simp [univLits, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

@[blueprint "uni:twc-length-canon-le"
  (statement := /-- The canonical form of a clause is not longer than the clause. -/)]
theorem length_canon_le (c : List (ℕ × Bool)) : (canon n c).length ≤ c.length := by
  have h := (nodup_canon n c).subperm (l₂ := c) fun l hl => (mem_canon.1 hl).2
  exact h.length_le

/-- The invariant of the nodes below the root on lists: no repetition, canonical clauses, each
contained in a clause of the root `R`. -/
@[blueprint "uni:twc-node-inv"
  (statement := /-- A list $N$ of raw clauses is \emph{below} a list $R$: it has no repetition,
    its clauses are canonical, and each of them is contained in a clause of $R$. -/)]
def NodeInv (n : ℕ) (R N : RawCNF) : Prop :=
  N.Nodup ∧ (∀ c ∈ N, IsCanon n c) ∧ ∀ c ∈ N, ∃ r ∈ R, c ⊆ r

@[blueprint "uni:twc-node-inv-branch-l"
  (statement := /-- The children of a node below $R$ (on its first flower) are below $R$. -/)]
theorem NodeInv.branchL {k α : ℕ} {R N : RawCNF} (hN : NodeInv n R N) {j i : ℕ}
    {h : List (ℕ × Bool)} (hf : firstFlowerL n k α N = some (j, i, h)) (b : Bool) :
    NodeInv n R (branchL N j h b) := by
  obtain ⟨-, hcan, -⟩ := firstFlowerL_spec hf
  /- the heart lies in a clause of `N` -/
  have hmem : h ∈ heartsL n α N j i := by
    simp only [RawTree.firstFlowerL, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.mk.injEq] at hf
    obtain ⟨j₀, -, i₀, -, h₀, hh, rfl, rfl, rfl⟩ := hf
    cases hs : heartsL n α N j₀ i₀ with
    | nil => rw [hs] at hh; simp [pickHeartL] at hh
    | cons g t =>
      rw [hs] at hh
      simp only [pickHeartL, Option.some.injEq] at hh
      have hc : ∀ g' ∈ g :: t, IsCanon n g' := fun g' hg' =>
        isCanon_of_mem_candL (List.mem_filter.1 (hs ▸ hg')).1
      rw [← hh, ← hs]
      exact hs ▸ (foldl_colex_spec hc t g (fun g' hg' => List.mem_cons_of_mem _ hg')
        List.mem_cons_self).1
  have hsub : ∃ c ∈ N, h ⊆ c := by
    have hc := (List.mem_filter.1 hmem).1
    simp only [candL, List.mem_flatMap, List.mem_filter, List.mem_map] at hc
    obtain ⟨c, ⟨hc, -⟩, s, hs, rfl⟩ := hc
    exact ⟨c, hc, fun l hl => (List.mem_sublistsLen.1 hs).1.subset (mem_canon.1 hl).2⟩
  refine ⟨List.nodup_dedup _, fun c hc => ?_, fun c hc => ?_⟩
  · rcases List.mem_append.1 (branchL_subset N j h b hc) with hc | hc
    · exact hN.2.1 c hc
    · cases b with
      | false =>
        simp only [addedL, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
        exact hc ▸ hcan
      | true =>
        simp only [addedL, ↓reduceIte, List.mem_map] at hc
        obtain ⟨c', hc', rfl⟩ := hc
        exact (hN.2.1 c' (mem_famL.1 hc').1).filter _
  · rcases List.mem_append.1 (branchL_subset N j h b hc) with hc | hc
    · exact hN.2.2 c hc
    · cases b with
      | false =>
        simp only [addedL, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
        obtain ⟨c', hc', hsub'⟩ := hsub
        obtain ⟨r, hr, hr'⟩ := hN.2.2 c' hc'
        exact ⟨r, hr, hc ▸ List.Subset.trans hsub' hr'⟩
      | true =>
        simp only [addedL, ↓reduceIte, List.mem_map] at hc
        obtain ⟨c', hc', rfl⟩ := hc
        obtain ⟨r, hr, hr'⟩ := hN.2.2 c' (mem_famL.1 hc').1
        exact ⟨r, hr, fun x hx => hr' (List.mem_of_mem_filter hx)⟩

@[blueprint "uni:twc-node-inv-run-l"
  (statement := /-- Every node reached from a node below $R$ is below $R$. -/)]
theorem NodeInv.runL {k α : ℕ} {R : RawCNF} :
    ∀ (w : List Bool) {N N' : RawCNF}, NodeInv n R N → runL n k α N w = some N' →
      NodeInv n R N'
  | [], _, _, hN, h => by rw [runL_nil, Option.some.injEq] at h; exact h ▸ hN
  | b :: w, N, N', hN, h => by
    cases hf : firstFlowerL n k α N with
    | none => rw [runL_cons_of_none hf] at h; simp at h
    | some t =>
      obtain ⟨j, i, hh⟩ := t
      rw [runL_cons_of_firstFlowerL hf] at h
      exact NodeInv.runL w (hN.branchL hf b) h

/-- A list below `R` has at most `|R| · 2 ^ K` clauses if the clauses of `R` have at most `K`
literals. -/
@[blueprint "uni:twc-node-inv-length-le"
  (statement := /-- A list below $R$ has at most $|R|\,2^K$ clauses if the clauses of $R$ have at
    most $K$ literals. -/)]
theorem NodeInv.length_le {R N : RawCNF} (hN : NodeInv n R N) {K : ℕ}
    (hR : ∀ r ∈ R, r.length ≤ K) : N.length ≤ R.length * 2 ^ K := by
  have hinj : Set.InjOn List.toFinset {c | c ∈ N} := fun c hc c' hc' e =>
    (hN.2.1 c hc).eq (hN.2.1 c' hc') fun l => by rw [← List.mem_toFinset, e, List.mem_toFinset]
  have h1 : N.length = (N.map List.toFinset).toFinset.card := by
    rw [List.toFinset_card_of_nodup ((List.nodup_map_iff_inj_on hN.1).2 hinj), List.length_map]
  have h2 : (N.map List.toFinset).toFinset ⊆ R.toFinset.biUnion fun r => r.toFinset.powerset := by
    intro C hC
    simp only [List.mem_toFinset, List.mem_map] at hC
    obtain ⟨c, hc, rfl⟩ := hC
    obtain ⟨r, hr, hsub⟩ := hN.2.2 c hc
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_powerset]
    exact ⟨r, hr, fun l hl => List.mem_toFinset.2 (hsub (List.mem_toFinset.1 hl))⟩
  rw [h1]
  refine (Finset.card_le_card h2).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ K) fun r hr => ?_).trans ?_
  · rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by norm_num)
      ((List.toFinset_card_le r).trans (hR r (List.mem_toFinset.1 hr)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (List.toFinset_card_le R)

@[blueprint "uni:twc-node-inv-root-l"
  (statement := /-- The root on lists is below itself. -/)]
theorem nodeInv_rootL (G : RawCNF) : NodeInv n (rootL n G) (rootL n G) :=
  ⟨List.nodup_dedup _, fun c hc => by
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 (mem_minimalL.1 hc).1
    exact isCanon_canon n c', fun c hc => ⟨c, hc, List.Subset.refl _⟩⟩

@[blueprint "uni:twc-length-root-l-le"
  (statement := /-- The root on lists of $G$ has at most $|G|$ clauses. -/)]
theorem length_rootL_le (G : RawCNF) : (rootL n G).length ≤ G.length := by
  unfold rootL minimalL
  refine (List.dedup_sublist _).length_le.trans ?_
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map]

@[blueprint "uni:twc-length-le-raw-width"
  (statement := /-- Every clause of a raw CNF is not longer than its width. -/)]
theorem length_le_rawWidth {G : RawCNF} {g : List (ℕ × Bool)} (hg : g ∈ G) :
    g.length ≤ rawWidth G := by
  unfold rawWidth
  induction G with
  | nil => simp at hg
  | cons a G ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · simp
    · simp only [List.map_cons, List.foldr_cons]
      exact (ih hg).trans (le_max_right _ _)

/-- **The size of a node on lists, for every input** (deliverable 2): every node reached from the
root on lists of a raw CNF `G` has at most `|G| · 2 ^ (width G)` clauses, each canonical (so with
at most `2 n` literals, each with a variable below `n`). No hypothesis on `n`, `k`, `α`, `G`. -/
@[blueprint "uni:twc-length-le-of-run-l"
  (statement := /-- For every raw CNF $G$, all $n,k,\alpha$ and every branch word $w$: the node
    on lists reached by $w$ from the root on lists of $G$ has at most $|G|\cdot2^{\mathrm{width}
    (G)}$ clauses, all canonical. -/)]
theorem length_le_of_runL {k α : ℕ} {G : RawCNF} {w : List Bool} {N : RawCNF}
    (h : runL n k α (rootL n G) w = some N) :
    N.length ≤ G.length * 2 ^ rawWidth G ∧ ∀ c ∈ N, IsCanon n c := by
  have hinv := NodeInv.runL w (nodeInv_rootL G) h
  refine ⟨(hinv.length_le (K := rawWidth G) fun r hr => ?_).trans
    (Nat.mul_le_mul_right _ (length_rootL_le G)), hinv.2.1⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (mem_minimalL.1 hr).1
  exact (length_canon_le g).trans (length_le_rawWidth hg)

end NodeSize

/-! ### The run with capped nodes -/

section Capped

variable {n : ℕ}

/-- The child of a node with the capped first flower, the node cut at `cap` clauses. -/
@[blueprint "uni:twc-child-lp"
  (statement := /-- The child of a node with the capped first flower, cut at $\mathit{cap}$ clauses,
    as a list. -/)]
def childLP (n k α U cap : ℕ) (N : RawCNF) (b : Bool) : List RawCNF :=
  (firstFlowerLP n k α U N).map fun t => (branchL N t.1 t.2.2 b).take cap

/-- The nodes reached by a word, as a fold over the word (a list of at most one node). -/
@[blueprint "uni:twc-run-from"
  (statement := /-- The node reached by a branch word from $N$ with the capped first flower and
    the nodes cut at $\mathit{cap}$ clauses, computed by a left fold over the word, as a list
    of length at most one. -/)]
def runFrom (n k α U cap : ℕ) (N : RawCNF) (w : List Bool) : List RawCNF :=
  w.foldl (fun acc b => acc.flatMap fun N => childLP n k α U cap N b) [N]

@[blueprint "uni:twc-foldl-flat-map-eq"
  (statement := /-- A left fold of flat maps over a list distributes over the start list. -/)]
theorem foldl_flatMap_eq {β γ : Type*} (g : γ → β → List β) :
    ∀ (w : List γ) (acc : List β),
      w.foldl (fun acc b => acc.flatMap fun N => g b N) acc =
        acc.flatMap fun N => w.foldl (fun acc b => acc.flatMap fun N => g b N) [N]
  | [], acc => by simp
  | b :: w, acc => by
    rw [List.foldl_cons, foldl_flatMap_eq g w, List.flatMap_assoc]
    congr 1
    funext N
    rw [List.foldl_cons, List.flatMap_singleton, foldl_flatMap_eq g w (g b N)]

/-- **The capped run is the run** when `2 ^ k ≤ U` and no node below is longer than `cap`. -/
@[blueprint "uni:twc-run-from-eq"
  (statement := /-- If $2^k\le U$ and no node below $N$ has more than $\mathit{cap}$ clauses, the
    capped run is the run (as a list). -/)]
theorem runFrom_eq {k α U cap : ℕ} (hU : 2 ^ k ≤ U) :
    ∀ (w : List Bool) (N : RawCNF),
      (∀ v N', runL n k α N v = some N' → N'.length ≤ cap) →
      runFrom n k α U cap N w = (runL n k α N w).toList
  | [], N, _ => rfl
  | b :: w, N, hcap => by
    rw [runFrom, List.foldl_cons, List.flatMap_singleton,
      foldl_flatMap_eq (fun b N => childLP n k α U cap N b), childLP, firstFlowerLP_eq hU]
    cases hf : firstFlowerL n k α N with
    | none => simp [runL_cons_of_none hf]
    | some t =>
      obtain ⟨j, i, h⟩ := t
      have hlen := hcap [b] _ (by rw [runL_cons_of_firstFlowerL hf]; rfl)
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.take_of_length_le hlen]
      rw [← runFrom, runFrom_eq hU w _ fun v N' h' => hcap (b :: v) N'
        (by rw [runL_cons_of_firstFlowerL hf]; exact h'), runL_cons_of_firstFlowerL hf]

/-- The capped run from a capped start. -/
@[blueprint "uni:twc-run-lp"
  (statement := /-- The capped run from the start node cut at $\mathit{cap}$ clauses. -/)]
def runLP (n k α U cap : ℕ) (N₀ : RawCNF) (w : List Bool) : List RawCNF :=
  runFrom n k α U cap (N₀.take cap) w

/-- The cap of the nodes of the width construction: `|G| · |pad|`. -/
@[blueprint "uni:twc-run-lp-eq"
  (statement := /-- If $2^k\le U$ and $\mathrm{width}(G)\le k$, the capped run from the root with
    the cap $|G|U$ is the run (as a list). -/)]
theorem runLP_eq {k α U : ℕ} (G : RawCNF) (hU : 2 ^ k ≤ U) (hk : rawWidth G ≤ k)
    (w : List Bool) :
    runLP n k α U (G.length * U) (rootL n G) w = (runL n k α (rootL n G) w).toList := by
  have hcap : G.length * 2 ^ rawWidth G ≤ G.length * U :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by norm_num) hk).trans hU)
  have h0 : (rootL n G).length ≤ G.length * U :=
    (length_rootL_le G).trans (Nat.le_mul_of_pos_right _ ((Nat.one_le_two_pow).trans hU))
  rw [runLP, List.take_of_length_le h0]
  exact runFrom_eq hU w _ fun v N' h => (length_le_of_runL h).1.trans hcap

end Capped

/-! ### The walk and the generator with the caps -/

section Walk

variable {n : ℕ}

/-- One step of the walk with the capped run (no pattern matching on the state). -/
@[blueprint "uni:twc-trav-next-p"
  (statement := /-- One step of the walk through the tree on lists, with the capped run and the
    capped first flower, written with case distinctions on the phase and on the first letter of
    the reversed word. -/)]
def travNextP (n k α U cap : ℕ) (N₀ : RawCNF) (st : List Bool × Bool) : List Bool × Bool :=
  if st.2 then
    (if st.1.isEmpty then ([], true) else
      if st.1.headD false then (false :: st.1.drop 1, false) else (st.1.drop 1, true))
  else
    (if ((runLP n k α U cap N₀ st.1.reverse).flatMap (firstFlowerLP n k α U)).isEmpty then
      (st.1, true) else (true :: st.1, false))

/-- The event written at a step of the walk with the capped run, as a list. -/
@[blueprint "uni:twc-trav-ev-p"
  (statement := /-- The event written at a step of the walk with the capped run, as a list of
    length at most one. -/)]
def travEvP (n k α U cap : ℕ) (N₀ : RawCNF) (st : List Bool × Bool) : List (ℕ × RawCNF) :=
  if st.2 then
    (if st.1.isEmpty then [] else
      (runLP n k α U cap N₀ (st.1.drop 1).reverse).map fun N =>
        (if st.1.headD false then 2 else 3, N))
  else
    (runLP n k α U cap N₀ st.1.reverse).map fun N =>
      (if (firstFlowerLP n k α U N).isEmpty then 0 else 1, N)

/-- The walk with the caps. -/
@[blueprint "uni:twc-walk-lp"
  (statement := /-- The events of the walk with the caps during $L$ steps. -/)]
def walkLP (n k α U cap : ℕ) (N₀ : RawCNF) (L : ℕ) : List (ℕ × RawCNF) :=
  ((List.range L).map fun i => (travNextP n k α U cap N₀)^[i] ([], false)).flatMap
    (travEvP n k α U cap N₀)

@[blueprint "uni:twc-filter-map-eq-flat-map"
  (statement := /-- A filter-map is a flat map of the options written as lists. -/)]
theorem filterMap_eq_flatMap {β γ : Type*} (f : β → Option γ) :
    ∀ l : List β, l.filterMap f = l.flatMap fun x => (f x).toList
  | [] => rfl
  | x :: l => by
    rw [List.filterMap_cons, List.flatMap_cons, filterMap_eq_flatMap f l]
    cases f x <;> rfl

@[blueprint "uni:twc-ite-to-list-is-empty"
  (statement := /-- A case distinction on the emptiness of an option written as a list. -/)]
theorem ite_toList_isEmpty {β γ : Type*} (o : Option β) (a b : γ) :
    (if o.toList.isEmpty = true then a else b) = if o.isSome = true then b else a := by
  cases o <;> rfl

@[blueprint "uni:twc-trav-next-p-eq"
  (statement := /-- Under the guard, one step of the capped walk is one step of the walk. -/)]
theorem travNextP_eq {k α U : ℕ} (G : RawCNF) (hU : 2 ^ k ≤ U) (hk : rawWidth G ≤ k)
    (st : List Bool × Bool) :
    travNextP n k α U (G.length * U) (rootL n G) st = travNext n k α (rootL n G) st := by
  obtain ⟨rw, b⟩ := st
  cases b with
  | false =>
    simp only [travNextP, Bool.false_eq_true, ↓reduceIte, travNext, runLP_eq G hU hk]
    cases runL n k α (rootL n G) rw.reverse with
    | none => rfl
    | some N =>
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        firstFlowerLP_eq hU, Option.bind_some]
      exact ite_toList_isEmpty _ _ _
  | true =>
    cases rw with
    | nil => rfl
    | cons c rw => cases c <;> rfl

@[blueprint "uni:twc-trav-ev-p-eq"
  (statement := /-- Under the guard, the event of the capped walk is the event of the walk (as a
    list). -/)]
theorem travEvP_eq {k α U : ℕ} (G : RawCNF) (hU : 2 ^ k ≤ U) (hk : rawWidth G ≤ k)
    (st : List Bool × Bool) :
    travEvP n k α U (G.length * U) (rootL n G) st =
      (travEv n k α (rootL n G) st).toList := by
  obtain ⟨rw, b⟩ := st
  cases b with
  | false =>
    simp only [travEvP, Bool.false_eq_true, ↓reduceIte, travEv, runLP_eq G hU hk]
    cases runL n k α (rootL n G) rw.reverse with
    | none => rfl
    | some N =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, Option.map_some,
        firstFlowerLP_eq hU]
      cases firstFlowerL n k α N <;> simp
  | true =>
    cases rw with
    | nil => rfl
    | cons c rw =>
      cases c <;>
      · simp only [travEvP, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, List.drop_succ_cons,
          List.drop_zero, List.headD_cons, travEv, runLP_eq G hU hk]
        cases runL n k α (rootL n G) rw.reverse <;> rfl

@[blueprint "uni:twc-walk-lp-eq"
  (statement := /-- Under the guard, the capped walk is the walk. -/)]
theorem walkLP_eq {k α U : ℕ} (G : RawCNF) (hU : 2 ^ k ≤ U) (hk : rawWidth G ≤ k) (L : ℕ) :
    walkLP n k α U (G.length * U) (rootL n G) L = walkL n k α (rootL n G) L := by
  have hS : travNextP n k α U (G.length * U) (rootL n G) = travNext n k α (rootL n G) :=
    funext (travNextP_eq G hU hk)
  rw [walkLP, walkL, hS, filterMap_eq_flatMap]
  exact List.flatMap_congr fun st _ => travEvP_eq G hU hk st

/-- The three chunks of a node with the capped first flower. -/
@[blueprint "uni:twc-pre-lp"
  (statement := /-- The first chunk of a node with the capped first flower. -/)]
def preLP (n k α U : ℕ) (N : RawCNF) : PTK.Derivation ℕ :=
  (firstFlowerLP n k α U N).flatMap fun t =>
    PTK.branchNode.pre t.2.2 (petalPairsL N t.1 t.2.2) (N.map Formula.clause)

@[blueprint "uni:twc-mid-lp"
  (statement := /-- The second chunk of a node with the capped first flower. -/)]
def midLP (n k α U : ℕ) (N : RawCNF) : PTK.Derivation ℕ :=
  (firstFlowerLP n k α U N).flatMap fun t =>
    PTK.branchNode.mid t.2.2 (petalPairsL N t.1 t.2.2) (N.map Formula.clause)

@[blueprint "uni:twc-post-lp"
  (statement := /-- The third chunk of a node with the capped first flower. -/)]
def postLP (n k α U : ℕ) (N : RawCNF) : PTK.Derivation ℕ :=
  (firstFlowerLP n k α U N).flatMap fun t => PTK.branchNode.post t.2.2 (N.map Formula.clause)

@[blueprint "uni:twc-pre-lp-eq"
  (statement := /-- If $2^k\le U$, the capped first chunk is the first chunk. -/)]
theorem preLP_eq {k α U : ℕ} (hU : 2 ^ k ≤ U) (N : RawCNF) : preLP n k α U N = preL n k α N := by
  rw [preLP, preL, firstFlowerLP_eq hU]
  cases firstFlowerL n k α N <;> simp

@[blueprint "uni:twc-mid-lp-eq"
  (statement := /-- If $2^k\le U$, the capped second chunk is the second chunk. -/)]
theorem midLP_eq {k α U : ℕ} (hU : 2 ^ k ≤ U) (N : RawCNF) : midLP n k α U N = midL n k α N := by
  rw [midLP, midL, firstFlowerLP_eq hU]
  cases firstFlowerL n k α N <;> simp

@[blueprint "uni:twc-post-lp-eq"
  (statement := /-- If $2^k\le U$, the capped third chunk is the third chunk. -/)]
theorem postLP_eq {k α U : ℕ} (hU : 2 ^ k ≤ U) (N : RawCNF) :
    postLP n k α U N = postL n k α N := by
  rw [postLP, postL, firstFlowerLP_eq hU]
  cases firstFlowerL n k α N <;> simp

end Walk

end RawTree

open RawTree Sparsification

/-- The tree part of the width construction with the caps (the pad length `U = |u|`, the node
cap `|G| · U`). -/
@[blueprint "uni:twc-width-tree-fp"
  (statement := /-- The tree part of the width construction with the caps: the chunks of the
    events of the capped walk during $|u|$ steps, with the caps $U=|u|$ for the enumerations and
    $|G|\cdot U$ for the nodes. -/)]
def widthTreeFP (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ) (n : ℕ) (G : RawCNF)
    (u : List Unit) : PTK.Derivation ℕ :=
  (walkLP n (widthK G) (widthAlpha n (widthK G)) u.length (G.length * u.length) (rootL n G)
    u.length).flatMap
    (chunk (leafGen boGen u) (preLP n (widthK G) (widthAlpha n (widthK G)) u.length)
      (midLP n (widthK G) (widthAlpha n (widthK G)) u.length)
      (postLP n (widthK G) (widthAlpha n (widthK G)) u.length))

/-- The width construction with the caps. -/
@[blueprint "uni:twc-width-gen-p"
  (statement := /-- The width construction with the caps: as the width construction, with the
    tree part with the caps. -/)]
def widthGenP (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ)
    (p : (ℕ × RawCNF) × List Unit) : PTK.Derivation ℕ :=
  if 2 ^ widthK p.1.2 ≤ p.2.length then
    PTK.Derivation.ren (PTK.clampNat p.1.1)
      (PTK.refutationOfClausesL (rootL p.1.1 p.1.2) (rootWit p.1.2)
        (widthTreeFP boGen p.1.1 p.1.2 p.2))
  else []

/-- **The width construction is its capped form, on every input and every pad.** -/
@[blueprint "uni:twc-width-gen-eq-p"
  (statement := /-- For every generator, every parsed input and every pad, the width
    construction equals the width construction with the caps. -/)]
theorem widthGen_eq_widthGenP (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ)
    (p : (ℕ × RawCNF) × List Unit) : widthGen boGen p = widthGenP boGen p := by
  unfold widthGen widthGenP
  by_cases hg : 2 ^ widthK p.1.2 ≤ p.2.length
  · simp only [hg, ↓reduceIte]
    have hk : rawWidth p.1.2 ≤ widthK p.1.2 := le_max_left _ _
    congr 2
    rw [widthTreeF, widthTreeFP, walkLP_eq p.1.2 hg hk]
    congr 1
    funext tG
    simp only [chunk, preLP_eq hg, midLP_eq hg, postLP_eq hg]
  · simp only [hg, ↓reduceIte]

end Uniform

end TC0SubExp
