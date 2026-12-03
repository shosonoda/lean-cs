import TC0SubExp.Uniform.Reduce.Tree
import TC0SubExp.Uniform.Reduce.SizeGen
import TC0SubExp.Uniform.Top.Params

/-!
# The width construction of the top level (stage P2, part TW)

The second of the two constructions of the top level, as one function of the parsed input and the
pad, relative to a generator `boGen` for the bounded-occurrence case (`Reduce/Spec.lean`). It is
the generator form of the library's `exists_refutation_dense_of_tree` (`Main/Transfer.lean`) at
the width `k₀ = max (width F) 2`:

* the leaves: the bounded-occurrence generator on the raw copy of the CNF of a leaf on lists,
  back through the erased copy reduction, then the deduction theorem on lists
  (`PTK.derivesFormulasL`, the twin of `derivesFormulas` for clause lists over any variable
  type);
* the tree on list nodes (`RawTree.treeGenL`, `Reduce/Tree.lean`) from the root on lists of the
  raw CNF, at the balanced threshold `α = alphaN (pk k₀) (ellN n)`. In the generator it is
  written in the form of its certificate (`Uniform.widthTreeF`): the chunks of the events of a
  **walk** through the tree during as many steps as the pad is long (`RawTree.walkL`, the
  iterates of `RawTree.travNext` on a state "reversed branch word, phase", the node recomputed
  from the root at each step); `RawTree.walkL_eq_trav` and `RawTree.treeGenL_eq_flatMap` give
  the recursive generator back when the pad is at least the number of events (at most four per
  leaf, `RawTree.trav_length_le`);
* the root: the clause formulas of the root are derived from the clause sequents and cut
  (`PTK.refutationOfClausesL`, the twin of `refutationOfClauses` over any variable type, with a
  clause of the CNF found by a search);
* the clamp of the variables to `n - 1`, as in the size construction.

The generator returns `[]` when `2 ^ k₀` exceeds the length of the pad (a guard of the
running time: the candidate hearts of a node are the sublists of its clauses); no statement
depends on that value.

`Uniform.widthGen_spec` is the specification of the design; `Uniform.widthComplete` is the
second completeness hypothesis of `uniformMainTheorem_of_verified` for the first accepted
candidate; `Uniform.topGen_complete` gives both hypotheses for the three candidates.
**Every statement about `widthGen boGen` assumes `BOGenSpec 4544 boGen` and is conditional**
until a polynomial-time generator with that specification is constructed.
-/

namespace TC0SubExp

open Formula Sparsification

/-! ### Two steps of the tree refutation on clause lists over any variable type -/

namespace PTK

variable {V : Type*} [DecidableEq V] {hyps : Set (Sequent V)} {d s : ℕ}

omit [DecidableEq V] in
@[blueprint "uni:tw-depth-list-map-clause-le-poly"
  (statement := /-- The clause formulas of a list of clauses over any variables have depth at
    most $2$. -/)]
theorem depthList_map_clause_le (Cs : List (List (V × Bool))) :
    depthList (Cs.map Formula.clause) ≤ 2 := by
  rw [depthList_le_iff]
  intro A hA
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hA
  exact Formula.depth_clause_le c

/-- The deduction theorem for the clause sequents of a list of clauses (the twin of
`derivesFormulas.gen` for clause lists over any variable type). -/
@[blueprint "uni:tw-derives-formulas-l"
  (statement := /-- For a list $C_1,\dots,C_m$ of clauses over any variables: the generator of
    the deduction theorem with the discharged hypotheses $\Rightarrow C_i$ and the context
    $\bigvee C_1,\dots,\bigvee C_m$, from no kept hypotheses. -/)]
def derivesFormulasL (Cs : List (List (V × Bool))) (π : Derivation V) : Derivation V :=
  orOfHyps.gen (Cs.map ofClause) [] [] [] π

/-- A refutation from the clause sequents of a list of clauses gives the antecedent form of the
clause formulas, from any hypotheses. -/
@[blueprint "uni:tw-realizes-derives-formulas-l"
  (statement := /-- If $\pi$ realizes $\mathsf{PTK}[d,s]\vdash\ \Rightarrow$ from the sequents
    $\Rightarrow C_1,\dots,\Rightarrow C_m$ and $d\ge2$, the generator of the deduction theorem
    realizes $\mathsf{PTK}[d,\ s\cdot6(\mu+1)^2]\vdash_{\mathcal H}\bigvee C_1,\dots,
    \bigvee C_m\Rightarrow$ from any $\mathcal H$, $\mu$ the total size of the
    $\bigvee C_i$. -/)]
theorem Realizes.derives_formulasL {Cs : List (List (V × Bool))} {π : Derivation V}
    (h : Realizes π {S | ∃ C ∈ Cs, S = ([] ⟹ ofClause C)} d s ([] ⟹ [])) (h2 : 2 ≤ d) :
    Realizes (derivesFormulasL Cs π) hyps d (s * (6 * (sizeList (Cs.map Formula.clause) + 1) ^ 2))
      (Cs.map Formula.clause ⟹ []) := by
  have e : (Cs.map ofClause).map Formula.or = Cs.map Formula.clause := by
    rw [List.map_map]
    rfl
  have h1 : Realizes π ((∅ : Set (Sequent V)) ∪
      {S | ∃ C ∈ Cs.map ofClause, S = ([] ⟹ C)}) d s ([] ⟹ []) := by
    refine h.mono_hyps ?_
    rintro S ⟨C, hC, rfl⟩
    exact Or.inr ⟨ofClause C, List.mem_map_of_mem hC, rfl⟩
  have key := Realizes.or_of_hyps (hyps := ∅) (Cs.map ofClause) (hs := ([] : List (Sequent V)))
    (fun T hT => absurd hT List.not_mem_nil) (fun T _ hH => absurd hH (Set.notMem_empty _))
    (by rw [e]; exact (depthList_map_clause_le Cs).trans h2) h1
  rw [e] at key
  exact key.mono_hyps (Set.empty_subset _)

/-- The sequent `⟹ C` from the hypothesis `⟹ C₀` with `C₀ ⊆ C`, by weakening. -/
@[blueprint "uni:tw-clause-step-l"
  (statement := /-- The lines of the weakening of the hypothesis $\Rightarrow C_0$ to $\Rightarrow
    C$. -/)]
def clauseStepL (C₀ C : List (V × Bool)) : Derivation V :=
  weakenLe.gen [] (ofClause C₀) [] (ofClause C) (hypLe.gen ([] ⟹ ofClause C₀))

omit [DecidableEq V] in
@[blueprint "uni:tw-realizes-clause-step-l"
  (statement := /-- If $\Rightarrow C_0$ is a hypothesis, $C_0\subseteq C$ and $d\ge2$, the
    weakening realizes $\mathsf{PTK}[d,|{\Rightarrow}C_0|+|{\Rightarrow}C|]\vdash\ \Rightarrow C$.
    -/)]
theorem Realizes.clause_stepL {C₀ C : List (V × Bool)} (hC₀ : ([] ⟹ ofClause C₀) ∈ hyps)
    (hsub : C₀ ⊆ C) (hd : 2 ≤ d) :
    Realizes (clauseStepL C₀ C) hyps d
      (Sequent.size ([] ⟹ ofClause C₀) + Sequent.size ([] ⟹ ofClause C)) ([] ⟹ ofClause C) := by
  have h₀ := depthList_ofClause_le C₀
  have h₁ := depthList_ofClause_le C
  have a0 : Realizes (hypLe.gen ([] ⟹ ofClause C₀)) hyps d (Sequent.size ([] ⟹ ofClause C₀))
      ([] ⟹ ofClause C₀) := Realizes.hyp_le hC₀ (by seq_arith) le_rfl
  exact a0.weaken_le (List.Subset.refl _) (ofClause_subset hsub) (by seq_arith) le_rfl

/-- The root step on clause lists over any variable type (the twin of
`refutationOfClauses.gen`): every `⟹ C` is derived from a hypothesis `⟹ W C` with
`W C ⊆ C`, and the disjunctions `⋁ C` are discharged. -/
@[blueprint "uni:tw-refutation-of-clauses-l"
  (statement := /-- For a list $\mathbf C$ of clauses over any variables and a map $W$: the
    generator of the discharge of the disjunctions $\bigvee C$, $C\in\mathbf C$, with the lines
    of the weakening of the hypothesis $\Rightarrow W(C)$ to $\Rightarrow C$. -/)]
def refutationOfClausesL (Cs : List (List (V × Bool))) (W : List (V × Bool) → List (V × Bool))
    (π : Derivation V) : Derivation V :=
  dischargeOr.gen Cs ofClause (fun C => clauseStepL (W C) C) [] [] π

@[blueprint "uni:tw-realizes-refutation-of-clauses-l"
  (statement := /-- Let $d\ge2$ and let $W(C)$ be a clause with $\Rightarrow W(C)\in\mathcal H$
    and $W(C)\subseteq C$ for every $C\in\mathbf C$. If $\pi$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\bigvee\mathbf C\Rightarrow$, the generator of the root
    step realizes $\mathsf{PTK}[d,s']\vdash_{\mathcal H}\ \Rightarrow$ for some $s'$. -/)]
theorem Realizes.refutation_of_clausesL {Cs : List (List (V × Bool))}
    {W : List (V × Bool) → List (V × Bool)} {π : Derivation V}
    (hCs : ∀ C ∈ Cs, ([] ⟹ ofClause (W C)) ∈ hyps ∧ W C ⊆ C) (hd : 2 ≤ d)
    (h : Realizes π hyps d s (Cs.map Formula.clause ⟹ [])) :
    ∃ s', Realizes (refutationOfClausesL Cs W π) hyps d s' ([] ⟹ []) := by
  set t := (Cs.map fun C =>
    Sequent.size ([] ⟹ ofClause (W C)) + Sequent.size ([] ⟹ ofClause C)).sum
  have hC : ∀ C ∈ Cs, Realizes (clauseStepL (W C) C) hyps d t ([] ⟹ ofClause C) := by
    intro C hC
    refine (Realizes.clause_stepL (hCs C hC).1 (hCs C hC).2 hd).mono_bounds le_rfl ?_
    exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun C =>
      Sequent.size ([] ⟹ ofClause (W C)) + Sequent.size ([] ⟹ ofClause C)) hC)
  have h' : Realizes π hyps d s (Cs.map (fun C => Formula.or (ofClause C)) ++ [] ⟹ []) := by
    rw [List.append_nil]
    exact h
  exact ⟨_, Realizes.discharge_or Cs hC h'⟩

end PTK


/-! ### The traversal of the tree on lists as an iteration with a bounded state -/

namespace Uniform

namespace RawTree

open TC0SubExp.Uniform.RawTree

variable {n : ℕ}

/-- The flat form of the generator of the tree on lists: the three chunks of an internal node
(empty at a leaf). -/
@[blueprint "uni:tw-pre-l"
  (statement := /-- The first chunk of a node on lists: the lines of the generator of one node
    before the lines of the petal child (empty at a leaf). -/)]
def preL (n k α : ℕ) (N : RawCNF) : PTK.Derivation ℕ :=
  match firstFlowerL n k α N with
  | none => []
  | some (j, _, h) => PTK.branchNode.pre h (petalPairsL N j h) (N.map Formula.clause)

@[blueprint "uni:tw-mid-l"
  (statement := /-- The second chunk of a node on lists: the lines of the generator of one node
    between the lines of the two children (empty at a leaf). -/)]
def midL (n k α : ℕ) (N : RawCNF) : PTK.Derivation ℕ :=
  match firstFlowerL n k α N with
  | none => []
  | some (j, _, h) => PTK.branchNode.mid h (petalPairsL N j h) (N.map Formula.clause)

@[blueprint "uni:tw-post-l"
  (statement := /-- The third chunk of a node on lists: the lines of the generator of one node
    after the lines of the heart child (empty at a leaf). -/)]
def postL (n k α : ℕ) (N : RawCNF) : PTK.Derivation ℕ :=
  match firstFlowerL n k α N with
  | none => []
  | some (_, _, h) => PTK.branchNode.post h (N.map Formula.clause)

/-- **The generator of the tree on lists in flat form**: one chunk per event of the traversal. -/
@[blueprint "uni:tw-tree-gen-l-flat"
  (statement := /-- The generator of the tree on list nodes, to depth $f$ from $N$, is the
    concatenation over the events of the traversal of the leaf generator at a leaf event and of
    the three chunks of a node at its three events. -/)]
theorem treeGenL_eq_flatMap (k α : ℕ) (leaf : RawCNF → PTK.Derivation ℕ) (fuel : ℕ)
    (N : RawCNF) :
    treeGenL n k α leaf fuel N = (trav (flowerStepL n k α) fuel N).flatMap
      (chunk leaf (preL n k α) (midL n k α) (postL n k α)) := by
  refine treeGen_eq_flatMap (fun G d G₀ G₁ h π₀ π₁ => ?_) fuel N
  cases hf : firstFlowerL n k α G with
  | none => rw [flowerStepL_eq_none hf] at h; exact absurd h (by simp)
  | some t =>
    obtain ⟨j, i, hh⟩ := t
    rw [flowerStepL_eq_some hf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [nodeGenL, preL, midL, postL, hf, PTK.branchNode.gen_eq_wrap]

/-- One step of the walk through the tree. The state is the word to the current node, reversed,
and a phase (`false`: the node is entered, `true`: its subtree is finished). The node is
recomputed from the root at every step. -/
@[blueprint "uni:tw-trav-next"
  (statement := /-- One step of the walk through the tree on lists from the root $N_0$, on a
    state (reversed branch word $r$, phase): on entering a node with a first flower, go to its
    petal child; on entering a leaf, leave it; on leaving the petal child of a node, enter its
    heart child; on leaving the heart child, leave the node; at the root left, stay. -/)]
def travNext (n k α : ℕ) (N₀ : RawCNF) : List Bool × Bool → List Bool × Bool
  | (rw, false) =>
    if ((runL n k α N₀ rw.reverse).bind (firstFlowerL n k α)).isSome then (true :: rw, false)
    else (rw, true)
  | ([], true) => ([], true)
  | (true :: rw, true) => (false :: rw, false)
  | (false :: rw, true) => (rw, true)

/-- The event written at a step of the walk. -/
@[blueprint "uni:tw-trav-ev"
  (statement := /-- The event written at a step of the walk: $(0,N)$ on entering a leaf $N$,
    $(1,N)$ on entering a node $N$ with a first flower, $(2,N)$ and $(3,N)$ on leaving its
    petal child and its heart child; nothing at the root left. -/)]
def travEv (n k α : ℕ) (N₀ : RawCNF) : List Bool × Bool → Option (ℕ × RawCNF)
  | (rw, false) => (runL n k α N₀ rw.reverse).map fun N =>
      (if (firstFlowerL n k α N).isSome then 1 else 0, N)
  | ([], true) => none
  | (true :: rw, true) => (runL n k α N₀ rw.reverse).map fun N => (2, N)
  | (false :: rw, true) => (runL n k α N₀ rw.reverse).map fun N => (3, N)

/-- **The traversal as an iteration over the pad**: the events of the first `L` states of the
walk from the root (the list of iterates is `iterList` of `Side/FoldTools.lean`). -/
@[blueprint "uni:tw-walk-l"
  (statement := /-- The events of the walk through the tree on lists from $N_0$ during $L$ steps:
    the events of the first $L$ iterates of one step from the root entered. -/)]
def walkL (n k α : ℕ) (N₀ : RawCNF) (L : ℕ) : List (ℕ × RawCNF) :=
  ((List.range L).map fun i => (travNext n k α N₀)^[i] ([], false)).filterMap
    (travEv n k α N₀)

/-- The events of `m` steps of an iteration. -/
@[blueprint "uni:tw-emit-l"
  (statement := /-- The events written by $m$ steps of an iteration of $S$ with the event map $E$,
    from a state. -/)]
def emitL {σ ε : Type*} (S : σ → σ) (E : σ → Option ε) : ℕ → σ → List ε
  | 0, _ => []
  | m + 1, st => (E st).toList ++ emitL S E m (S st)

@[blueprint "uni:tw-filter-map-range-iterate"
  (statement := /-- The events of the first $m$ iterates are the events written by $m$ steps. -/)]
theorem filterMap_range_iterate {σ ε : Type*} (S : σ → σ) (E : σ → Option ε) :
    ∀ (m : ℕ) (st : σ), ((List.range m).map fun i => S^[i] st).filterMap E = emitL S E m st
  | 0, _ => rfl
  | m + 1, st => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, emitL]
    have h : ((fun i => S^[i] st) ∘ Nat.succ) = fun i => S^[i] (S st) := by
      funext i
      exact Function.iterate_succ_apply S i st
    rw [h, ← filterMap_range_iterate S E m (S st), Function.iterate_zero_apply,
      List.filterMap_cons]
    cases hE : E st <;> simp

@[blueprint "uni:tw-emit-l-add"
  (statement := /-- The events of $a+b$ steps are those of $a$ steps followed by those of $b$ steps
    from the $a$-th iterate. -/)]
theorem emitL_add {σ ε : Type*} (S : σ → σ) (E : σ → Option ε) :
    ∀ (a b : ℕ) (st : σ), emitL S E (a + b) st = emitL S E a st ++ emitL S E b (S^[a] st)
  | 0, b, st => by simp [emitL]
  | a + 1, b, st => by
    rw [Nat.add_right_comm, emitL, emitL, emitL_add S E a b (S st), List.append_assoc,
      Function.iterate_succ_apply]

@[blueprint "uni:tw-iterate-add-apply"
  (statement := /-- $S^{a+b}(x)=S^b(S^a(x))$. -/)]
theorem iterate_add_apply' {σ : Type*} (S : σ → σ) (a b : ℕ) (x : σ) :
    S^[a + b] x = S^[b] (S^[a] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

@[blueprint "uni:tw-emit-l-fix"
  (statement := /-- From a fixed point without event, no step writes an event. -/)]
theorem emitL_fix {σ ε : Type*} {S : σ → σ} {E : σ → Option ε} {st : σ} (hS : S st = st)
    (hE : E st = none) : ∀ m, emitL S E m st = []
  | 0 => rfl
  | m + 1 => by rw [emitL, hS, hE, emitL_fix hS hE m]; rfl

@[blueprint "uni:tw-run-l-append-single"
  (statement := /-- The node reached by $w\,b$ on lists is the child in direction $b$ of the node
    reached by $w$. -/)]
theorem runL_append_single {k α : ℕ} (N₀ : RawCNF) (w : List Bool) (b : Bool) :
    runL n k α N₀ (w ++ [b]) = (runL n k α N₀ w).bind fun N => childL n k α N b := by
  induction w generalizing N₀ with
  | nil => simp [runL]
  | cons c w ih =>
    simp only [List.cons_append, runL]
    cases childL n k α N₀ c with
    | none => rfl
    | some N' => exact ih N'

/-- Every node at depth at least `f` below `N` is a leaf. -/
@[blueprint "uni:tw-fits-l"
  (statement := /-- The tree on lists below $N$ \emph{fits in depth} $f$: every node reached by a
    word of length at least $f$ is a leaf. -/)]
def FitsL (n k α : ℕ) (f : ℕ) (N : RawCNF) : Prop :=
  ∀ w N', runL n k α N w = some N' → f ≤ w.length → firstFlowerL n k α N' = none

/-- **The walk writes the traversal.** From a node `N` at the reversed word `rw` whose tree fits
in the depth `f`, the walk writes the events of the traversal of `N` to depth `f` in as many
steps as there are events, and ends with the subtree of `N` finished. -/
@[blueprint "uni:tw-walk-trav"
  (statement := /-- Let $N$ be the node on lists reached from $N_0$ by a word $w$, and let every
    node at depth at least $f$ below $N$ be a leaf. Started on entering $N$, the walk writes in
    $t$ steps exactly the $t$ events of the traversal of $N$ to depth $f$, and then is in the
    state "$N$ left". -/)]
theorem walk_trav {k α : ℕ} (N₀ : RawCNF) :
    ∀ (f : ℕ) (rw : List Bool) (N : RawCNF), runL n k α N₀ rw.reverse = some N →
      FitsL n k α f N →
      emitL (travNext n k α N₀) (travEv n k α N₀) (trav (flowerStepL n k α) f N).length
          (rw, false) = trav (flowerStepL n k α) f N ∧
        (travNext n k α N₀)^[(trav (flowerStepL n k α) f N).length] (rw, false) = (rw, true) := by
  intro f
  induction f with
  | zero =>
    intro rw N hN hfit
    have hl := hfit [] N rfl le_rfl
    simp [trav, emitL, travEv, travNext, hN, hl]
  | succ f ih =>
    intro rw N hN hfit
    cases hf : firstFlowerL n k α N with
    | none =>
      have ht : trav (flowerStepL n k α) (f + 1) N = [(0, N)] := by
        rw [trav, flowerStepL_eq_none hf]
      simp [ht, emitL, travEv, travNext, hN, hf]
    | some t =>
      obtain ⟨j, i, h⟩ := t
      have ht : trav (flowerStepL n k α) (f + 1) N =
          (1, N) :: (trav (flowerStepL n k α) f (branchL N j h true) ++
            (2, N) :: (trav (flowerStepL n k α) f (branchL N j h false) ++ [(3, N)])) := by
        rw [trav, flowerStepL_eq_some hf]
      have hchild : ∀ b, runL n k α N₀ (b :: rw).reverse = some (branchL N j h b) := by
        intro b
        rw [List.reverse_cons, runL_append_single, hN]
        simp [childL, hf]
      have hfit' : ∀ b, FitsL n k α f (branchL N j h b) := by
        intro b w N' hr hl
        exact hfit (b :: w) N' (by rw [runL_cons_of_firstFlowerL hf]; exact hr)
          (by simp only [List.length_cons]; omega)
      obtain ⟨e₁, s₁⟩ := ih (true :: rw) _ (hchild true) (hfit' true)
      obtain ⟨e₀, s₀⟩ := ih (false :: rw) _ (hchild false) (hfit' false)
      set T₁ := trav (flowerStepL n k α) f (branchL N j h true)
      set T₀ := trav (flowerStepL n k α) f (branchL N j h false)
      have hlen : ((1, N) :: (T₁ ++ (2, N) :: (T₀ ++ [(3, N)]))).length =
          1 + T₁.length + 1 + T₀.length + 1 := by
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      have hS0 : travNext n k α N₀ (rw, false) = (true :: rw, false) := by
        simp [travNext, hN, hf]
      have hE0 : travEv n k α N₀ (rw, false) = some (1, N) := by
        simp [travEv, hN, hf]
      have hS1 : travNext n k α N₀ (true :: rw, true) = (false :: rw, false) := rfl
      have hE1 : travEv n k α N₀ (true :: rw, true) = some (2, N) := by
        simp [travEv, hN]
      have hS2 : travNext n k α N₀ (false :: rw, true) = (rw, true) := rfl
      have hE2 : travEv n k α N₀ (false :: rw, true) = some (3, N) := by
        simp [travEv, hN]
      rw [ht, hlen]
      constructor
      · rw [emitL_add, emitL_add, emitL_add, emitL_add]
        simp only [iterate_add_apply', Function.iterate_one, hS0, s₁, hS1, s₀,
          emitL, hE0, hE1, hE2, Option.toList_some, e₁, e₀, List.append_nil, List.cons_append,
          List.nil_append, List.append_assoc]
      · simp only [iterate_add_apply', Function.iterate_one, hS0, s₁, hS1, s₀, hS2]

/-- **The walk over a long enough pad is the traversal.** -/
@[blueprint "uni:tw-walk-l-eq-trav"
  (statement := /-- If every node at depth at least $f$ below $N_0$ is a leaf and $L$ is at
    least the number of events of the traversal of $N_0$ to depth $f$, the events of the walk
    during $L$ steps are the events of the traversal. -/)]
theorem walkL_eq_trav {k α f L : ℕ} {N₀ : RawCNF} (hfit : FitsL n k α f N₀)
    (hL : (trav (flowerStepL n k α) f N₀).length ≤ L) :
    walkL n k α N₀ L = trav (flowerStepL n k α) f N₀ := by
  obtain ⟨e₁, s₁⟩ := walk_trav (n := n) (k := k) (α := α) N₀ f [] N₀ rfl hfit
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [walkL, filterMap_range_iterate, emitL_add, e₁, s₁,
    emitL_fix (S := travNext n k α N₀) (E := travEv n k α N₀) rfl rfl m, List.append_nil]

/-- The number of events of the traversal: at most four per leaf word. -/
@[blueprint "uni:tw-trav-length-le"
  (statement := /-- If the tree on lists below $N$ fits in depth $f$, its traversal has at most
    $4|W|-3$ events for a finite set $W$ of words reaching leaves. -/)]
theorem trav_length_le {k α : ℕ} :
    ∀ (f : ℕ) (N : RawCNF), FitsL n k α f N →
      ∃ W : Finset (List Bool), (∀ w ∈ W, ∃ N', runL n k α N w = some N' ∧
          firstFlowerL n k α N' = none) ∧
        (trav (flowerStepL n k α) f N).length + 3 ≤ 4 * W.card := by
  intro f
  induction f with
  | zero =>
    intro N hfit
    have hl := hfit [] N rfl le_rfl
    exact ⟨{[]}, fun w hw => by rw [Finset.mem_singleton.1 hw]; exact ⟨N, rfl, hl⟩,
      by simp [trav]⟩
  | succ f ih =>
    intro N hfit
    cases hf : firstFlowerL n k α N with
    | none =>
      exact ⟨{[]}, fun w hw => by rw [Finset.mem_singleton.1 hw]; exact ⟨N, rfl, hf⟩,
        by rw [trav, flowerStepL_eq_none hf]; simp⟩
    | some t =>
      obtain ⟨j, i, h⟩ := t
      have hfit' : ∀ b, FitsL n k α f (branchL N j h b) := by
        intro b w N' hr hl
        exact hfit (b :: w) N' (by rw [runL_cons_of_firstFlowerL hf]; exact hr)
          (by simp only [List.length_cons]; omega)
      obtain ⟨W₀, hW₀, h₀⟩ := ih _ (hfit' false)
      obtain ⟨W₁, hW₁, h₁⟩ := ih _ (hfit' true)
      refine ⟨W₀.image (List.cons false) ∪ W₁.image (List.cons true), fun w hw => ?_, ?_⟩
      · rcases Finset.mem_union.1 hw with hw | hw
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
          obtain ⟨N', h1, h2⟩ := hW₀ v hv
          exact ⟨N', by rw [runL_cons_of_firstFlowerL hf]; exact h1, h2⟩
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
          obtain ⟨N', h1, h2⟩ := hW₁ v hv
          exact ⟨N', by rw [runL_cons_of_firstFlowerL hf]; exact h1, h2⟩
      · rw [card_image_cons_union, trav, flowerStepL_eq_some hf]
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega

end RawTree

end Uniform

/-! ### Clause sequents of erased CNFs -/

@[blueprint "uni:tw-clause-to-sequent-erase"
  (statement := /-- The erasure of the clause sequent of $C$ is the clause sequent of the erasure of
    $C$. -/)]
theorem Clause.toSequent_erase {n : ℕ} (C : Clause n) :
    C.toSequent.erase = ([] ⟹ ofClause (C.map fun l => (l.1.val, l.2))) := by
  rw [Sequent.erase, Sequent.ren_eq_subst, Clause.toSequent, Sequent.subst_mk, List.map_nil,
    ofClause_map_subst_var]

/-- The erased clause sequents of a CNF are the clause sequents of its erasure. -/
@[blueprint "uni:tw-cnf-erase-image-hyps"
  (statement := /-- The erased clause sequents of a CNF are the clause sequents of its erasure. -/)]
theorem CNF.erase_image_hyps {n : ℕ} (F : CNF n) :
    Sequent.erase '' F.hyps = {S | ∃ C ∈ F.erase, S = ([] ⟹ ofClause C)} := by
  ext S
  simp only [Set.mem_image, CNF.mem_hyps_iff, Set.mem_ofPred_eq, CNF.erase, List.mem_map]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨_, ⟨C, hC, rfl⟩, Clause.toSequent_erase C⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨_, ⟨C, hC, rfl⟩, Clause.toSequent_erase C⟩

namespace Uniform

open PaddedDescent RawTree

/-! ### The data of the width construction -/

/-- The width of a raw CNF. -/
@[blueprint "uni:tw-raw-width"
  (statement := /-- The width of a raw CNF: the largest number of literals of a clause. -/)]
def rawWidth (G : RawCNF) : ℕ := (G.map List.length).foldr max 0

@[blueprint "uni:tw-raw-width-erase"
  (statement := /-- The width of the erasure of a CNF is its width. -/)]
theorem rawWidth_erase {n : ℕ} (F : CNF n) : rawWidth F.erase = F.width := by
  simp [rawWidth, CNF.width, CNF.erase, List.map_map, Function.comp_def]
  rfl

/-- The width bound of the construction, `k₀ = max (width) 2`. -/
@[blueprint "uni:tw-width-k"
  (statement := /-- The width bound of the width construction on a raw CNF $G$:
    $k_0=\max(\mathrm{width}(G),2)$. -/)]
def widthK (G : RawCNF) : ℕ := max (rawWidth G) 2

/-- The balanced flower threshold `α(p_k, ℓ_n)` as an integer function. -/
@[blueprint "uni:tw-width-alpha"
  (statement := /-- The flower threshold of the width construction: the integer
    $\alpha^{\mathbb N}(p_k,\ell^{\mathbb N}_n)$, equal to the balanced threshold
    $\alpha(p_k,\ell_n)$ of the library. -/)]
def widthAlpha (n k : ℕ) : ℕ := alphaN (pk k) (ellN n)

@[blueprint "uni:tw-width-alpha-eq"
  (statement := /-- $\alpha^{\mathbb N}(p_k,\ell^{\mathbb N}_n)=\alpha(p_k,\ell_n)$. -/)]
theorem widthAlpha_eq (n k : ℕ) : widthAlpha n k = denseAlpha (pk k) (ell n) := by
  rw [widthAlpha, denseAlpha_eq_alphaN, ell_eq_ellN]

/-- A clause of `G` all of whose literals are literals of `c` (found by a search; `c` itself if
there is none, a value that no statement uses). -/
@[blueprint "uni:tw-root-wit"
  (statement := /-- For a raw CNF $G$ and a clause $c$: the first clause of $G$ whose literals
    are literals of $c$. -/)]
def rootWit (G : RawCNF) (c : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (G.find? fun c₀ => c₀.all fun l => decide (l ∈ c)).getD c

@[blueprint "uni:tw-root-wit-spec"
  (statement := /-- If some clause of $G$ has all its literals in $c$, the search returns such a
    clause of $G$. -/)]
theorem rootWit_spec {G : RawCNF} {c : List (ℕ × Bool)} (h : ∃ c₀ ∈ G, c₀ ⊆ c) :
    rootWit G c ∈ G ∧ rootWit G c ⊆ c := by
  obtain ⟨c₀, hc₀, hsub⟩ := h
  cases hf : G.find? fun c₀ => c₀.all fun l => decide (l ∈ c) with
  | none =>
    have := List.find?_eq_none.1 hf c₀ hc₀
    exact absurd (List.all_eq_true.2 fun l hl => decide_eq_true (hsub hl)) this
  | some c₁ =>
    rw [rootWit, hf, Option.getD_some]
    refine ⟨List.mem_of_find?_eq_some hf, fun l hl => ?_⟩
    have := List.find?_some hf
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this l hl

/-- **The leaf generator**: the bounded-occurrence generator on the raw copy of a leaf on lists,
back through the erased copy reduction, then the deduction theorem on lists. -/
@[blueprint "uni:tw-leaf-gen"
  (statement := /-- The \emph{leaf generator} of the width construction, for a generator
    $\mathrm{boGen}$ and a pad $u$, at a list $N$ of raw clauses: the generator of the
    deduction theorem on $N$, applied to the erased generator of the copy reduction on $N$,
    applied to $\mathrm{boGen}$ on the number of occurrences of $N$, the raw copy of $N$ and
    $u$. -/)]
def leafGen (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ) (u : List Unit)
    (N : RawCNF) : PTK.Derivation ℕ :=
  PTK.derivesFormulasL N (PTK.ofCopyN N (boGen ((RawCNF.numLits N, RawCNF.copyN N), u)))

/-- The tree part of the width construction: the generator of the tree on list nodes from the
root on lists, with the leaf generator, to the depth bound `fuel`. -/
@[blueprint "uni:tw-width-tree"
  (statement := /-- The tree part of the width construction on $(n,G)$, a pad $u$ and a depth
    bound $f$: the generator of the tree on list nodes, at the width bound $k_0$ and the
    threshold $\alpha^{\mathbb N}(p_{k_0},\ell^{\mathbb N}_n)$, from the root on lists of $G$,
    with the leaf generator for $u$. -/)]
def widthTree (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ) (n : ℕ) (G : RawCNF)
    (u : List Unit) (fuel : ℕ) : PTK.Derivation ℕ :=
  treeGenL n (widthK G) (widthAlpha n (widthK G)) (leafGen boGen u) fuel (rootL n G)

/-- The tree part of the width construction in the form of its certificate: the chunks of the
events of the walk through the tree on lists during as many steps as the pad is long (an
iteration whose state is a branch word and a phase). -/
@[blueprint "uni:tw-width-tree-f"
  (statement := /-- The tree part of the width construction as an iteration: the concatenation
    of the chunks (leaf generator at a leaf event, the three chunks of a node at its events) of
    the events of the walk through the tree on lists from the root on lists of $G$ during $|u|$
    steps. -/)]
def widthTreeF (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ) (n : ℕ) (G : RawCNF)
    (u : List Unit) : PTK.Derivation ℕ :=
  (RawTree.walkL n (widthK G) (widthAlpha n (widthK G)) (rootL n G) u.length).flatMap
    (chunk (leafGen boGen u) (RawTree.preL n (widthK G) (widthAlpha n (widthK G)))
      (RawTree.midL n (widthK G) (widthAlpha n (widthK G)))
      (RawTree.postL n (widthK G) (widthAlpha n (widthK G))))

/-- The iteration is the recursive tree part when the tree fits in the depth bound and the pad
is at least as long as the traversal. -/
@[blueprint "uni:tw-width-tree-f-eq"
  (statement := /-- If the tree on lists fits in depth $f$ and the pad is at least as long as the
    traversal, the tree part as an iteration equals the recursive tree part with depth bound $f$.
    -/)]
theorem widthTreeF_eq {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ} {n : ℕ}
    {G : RawCNF} {u : List Unit} {f : ℕ}
    (hfit : RawTree.FitsL n (widthK G) (widthAlpha n (widthK G)) f (rootL n G))
    (hL : (trav (flowerStepL n (widthK G) (widthAlpha n (widthK G))) f (rootL n G)).length ≤
      u.length) :
    widthTreeF boGen n G u = widthTree boGen n G u f := by
  rw [widthTreeF, RawTree.walkL_eq_trav hfit hL, widthTree, RawTree.treeGenL_eq_flatMap]

/-- **The width construction over `ℕ`.** On `((n, G), pad)`: if `2 ^ k₀` is at most the length of
the pad, the tree part as an iteration over the pad, then the root step and the clamp of the
variables to `n - 1`; otherwise `[]`. -/
@[blueprint "uni:tw-width-gen"
  (statement := /-- The \emph{width construction} for a generator $\mathrm{boGen}$, on a parsed
    input $(n,G)$ and a pad $u$: if $2^{k_0}\le|u|$, the root step on the root on lists of $G$
    (with the clauses of $G$ as witnesses) applied to the tree part with depth bound $|u|$,
    every variable $x_v$ replaced by $x_{\min(v,n-1)}$; otherwise the empty list. -/)]
def widthGen (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ)
    (p : (ℕ × RawCNF) × List Unit) : PTK.Derivation ℕ :=
  if 2 ^ widthK p.1.2 ≤ p.2.length then
    PTK.Derivation.ren (PTK.clampNat p.1.1)
      (PTK.refutationOfClausesL (rootL p.1.1 p.1.2) (rootWit p.1.2)
        (widthTreeF boGen p.1.1 p.1.2 p.2))
  else []

/-! ### The leaves -/

/-- **A leaf on lists is refuted by the leaf generator** (relative to the specification of
`boGen` at the width `k`): if the CNF of the list `N` of canonical clauses is unsatisfiable, of
width at most `k`, and the pad is above the threshold of its copy, the leaf generator realizes
the antecedent form of the clause formulas of `N` with depth `4544`, from any hypotheses. -/
@[blueprint "uni:tw-leaf-gen-realizes"
  (statement := /-- \emph{(Relative to the specification of $\mathrm{boGen}$ at the width
    $k\ge2$, with the constant $c_0$.)} Let $N$ be a list of canonical raw clauses on $n$
    variables whose CNF $H$ is unsatisfiable and of width at most $k$, and let
    $2^{c_0m/\log_2\log_2(m+4)}(|H^{\mathrm{cp}}|+2)^{c_0}\le2^e$, $m$ the number of literal
    occurrences of $H$. Then the leaf generator on the pad $1^{2^e}$ realizes
    $\mathsf{PTK}[4544,s]\vdash_{\mathcal H}\Gamma_N\Rightarrow$ for some $s$, from any
    $\mathcal H$. -/)]
theorem leafGen_realizes {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ} {k c₀ : ℕ}
    (hc₀ : ∀ (m : ℕ) (H : CNF m), H.width ≤ k → H.maxOcc ≤ 5 → ¬ H.Satisfiable →
      ∀ e : ℕ, (2 : ℝ) ^ ((c₀ : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c₀ ≤
        ((2 ^ e : ℕ) : ℝ) →
      ∃ ρ : PTK.Refutation H, ρ.depth ≤ 4544 ∧
        boGen ((m, H.erase), pad e) = PTK.Derivation.erase ρ.lines)
    (hk : 2 ≤ k) {n : ℕ} {N : RawCNF} (hcan : ∀ c ∈ N, IsCanon n c)
    (hw : (liftCNF n N).width ≤ k) (hu : ¬ (liftCNF n N).Satisfiable) {e : ℕ}
    (he : (2 : ℝ) ^ ((c₀ : ℝ) * sparseExponent (liftCNF n N).numLits) *
      (((liftCNF n N).copy.encLength : ℝ) + 2) ^ c₀ ≤ ((2 ^ e : ℕ) : ℝ))
    (hyps : Set (Sequent ℕ)) :
    ∃ s, PTK.Realizes (leafGen boGen (pad e) N) hyps 4544 s (N.map Formula.clause ⟹ []) := by
  set H := liftCNF n N with hH
  have hHe : H.erase = N := erase_liftCNF hcan
  /- Step 1: the specification on the copy of the CNF of the leaf. -/
  obtain ⟨ρ₀, hd₀, hρ₀⟩ := hc₀ _ H.copy ((CNF.width_copy_le H).trans (max_le hw hk))
    (CNF.maxOcc_copy_le H) (fun hs => hu ((CNF.copy_satisfiable_iff H).1 hs)) e he
  /- Step 2: back through the erased copy reduction. -/
  obtain ⟨ρ₁, e₁, hd₁, -⟩ := PTK.ofCopyN_spec ρ₀
  have R1 := (ρ₁.realizes (d := 4544) (hd₁.trans hd₀) le_rfl).ren Fin.val
  have hhyps : Sequent.ren Fin.val '' H.hyps = {S | ∃ C ∈ N, S = ([] ⟹ ofClause C)} := by
    rw [← hHe]
    exact CNF.erase_image_hyps H
  rw [hhyps] at R1
  /- Step 3: the deduction theorem on lists. -/
  have R2 := PTK.Realizes.derives_formulasL (hyps := hyps) R1 (by norm_num)
  have hgen : leafGen boGen (pad e) N = PTK.derivesFormulasL N
      (PTK.Derivation.ren Fin.val ρ₁.lines) := by
    rw [leafGen, ← hHe, ← CNF.copy_erase, CNF.numLits_erase, hρ₀, ← e₁]
  rw [hgen]
  exact ⟨_, R2⟩

/-! ### The threshold -/

/-- The constant of the width construction at the width `k`, for the constant `c₀` of the
specification at the width `k`. -/
@[blueprint "uni:tw-width-const"
  (statement := /-- $c_W(k,c_0):=c_0\cdot3k^28^{p_k}+c_0(2k+4)+6(k-1)p_k+k$. -/)]
def widthConst (k c₀ : ℕ) : ℕ :=
  c₀ * (3 * k ^ 2 * 8 ^ pk k) + c₀ * (2 * k + 4) + 6 * (k - 1) * pk k + k

/-- **The threshold of a leaf is below the threshold of the CNF.** For a CNF `H` with the bounds
of a leaf of the tree of `F` (at the balanced threshold), the pad threshold of the
bounded-occurrence instance `H^cp` with the constant `c₀` is below
`2 ^ (c g_k(n)) (|F| + 2) ^ c` for `c = widthConst k c₀`. The library's lemmas of
`exists_refutation_dense_of_tree` (`sparseExponent_leaf_le`, `leaf_encLength_le`,
`two_pow_mul_le_pow`) and `CNF.size_copy_le`. -/
@[blueprint "uni:tw-leaf-threshold-le"
  (statement := /-- Let $k\ge2$ and let $H$ be a CNF on $n$ variables with at most
    $k\,B$ literal occurrences, $B=2n(2+(k-1)4^{p-1}\alpha^p)$ at the balanced threshold, and with
    at most $2^km$ clauses and $2^km\,k$ literal occurrences, $m$ the number of clauses of $F$.
    Then $2^{c_0m'/\log_2\log_2(m'+4)}(|H^{\mathrm{cp}}|+2)^{c_0}\le
    2^{c\,g_k(n)}(|F|+2)^{c}$ with $c=c_W(k,c_0)$, $m'$ the number of literal occurrences of
    $H$. -/)]
theorem leafThreshold_le {k n c₀ : ℕ} (hk : 2 ≤ k) (F H : CNF n)
    (hm : H.numLits ≤ leafBound k (denseAlpha (pk k) (ell n)) (2 * n) * k)
    (h1 : H.length ≤ nodeBound k F.length) (h2 : H.numLits ≤ nodeBound k F.length * k) :
    (2 : ℝ) ^ ((c₀ : ℝ) * sparseExponent H.numLits) * ((H.copy.encLength : ℝ) + 2) ^ c₀ ≤
      (2 : ℝ) ^ ((widthConst k c₀ : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ widthConst k c₀ := by
  have hg := g_nonneg k n
  have hs := sparseExponent_leaf_le hk n hm
  /- Step 1: the exponent. -/
  have hA : (2 : ℝ) ^ ((c₀ : ℝ) * sparseExponent H.numLits) ≤
      (2 : ℝ) ^ ((widthConst k c₀ : ℝ) * g k n) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hc : ((c₀ * (3 * k ^ 2 * 8 ^ pk k) : ℕ) : ℝ) ≤ (widthConst k c₀ : ℝ) := by
      exact_mod_cast (by unfold widthConst; omega)
    calc (c₀ : ℝ) * sparseExponent H.numLits
        ≤ (c₀ : ℝ) * (((3 * k ^ 2 * 8 ^ pk k : ℕ) : ℝ) * g k n) :=
          mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = ((c₀ * (3 * k ^ 2 * 8 ^ pk k) : ℕ) : ℝ) * g k n := by push_cast; ring
      _ ≤ (widthConst k c₀ : ℝ) * g k n := mul_le_mul_of_nonneg_right hc hg
  /- Step 2: the base, `|H^cp| + 2 ≤ 8 (|H| + 2) ≤ 2 ^ (2k+3) (|F| + 2) ≤ (|F| + 2) ^ (2k+4)`. -/
  have hx : (2 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  have hcp : H.copy.encLength + 2 ≤ 2 ^ (2 * k + 3) * (F.encLength + 2) := by
    have := (CNF.size_copy_le H).2.2.2
    have := leaf_encLength_le F H h1 h2
    have e : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by rw [pow_add]; ring
    rw [e]
    nlinarith
  have hcpr : (H.copy.encLength : ℝ) + 2 ≤ ((F.encLength : ℝ) + 2) ^ (2 * k + 4) := by
    have h := two_pow_mul_le_pow hx (2 * k + 3)
    have h' : (H.copy.encLength : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * k + 3) * ((F.encLength : ℝ) + 2) := by
      exact_mod_cast hcp
    exact h'.trans h
  have hB : ((H.copy.encLength : ℝ) + 2) ^ c₀ ≤ ((F.encLength : ℝ) + 2) ^ widthConst k c₀ := by
    calc ((H.copy.encLength : ℝ) + 2) ^ c₀ ≤ (((F.encLength : ℝ) + 2) ^ (2 * k + 4)) ^ c₀ :=
          pow_le_pow_left₀ (by positivity) hcpr c₀
      _ = ((F.encLength : ℝ) + 2) ^ ((2 * k + 4) * c₀) := by rw [pow_mul]
      _ ≤ ((F.encLength : ℝ) + 2) ^ widthConst k c₀ :=
          pow_le_pow_right₀ (by linarith) (by
            unfold widthConst
            have : (2 * k + 4) * c₀ = c₀ * (2 * k + 4) := Nat.mul_comm _ _
            omega)
  exact mul_le_mul hA hB (by positivity) (by positivity)

/-! ### The specification of the width construction -/

/-- The clauses of the root on lists are weakenings of clauses of the CNF. -/
@[blueprint "uni:tw-root-wit-root-l"
  (statement := /-- For every clause $c$ of the root on lists of the erasure of $F$, the search
    returns a clause of the erasure of $F$ contained in $c$, whose clause sequent is an erased
    hypothesis of $F$. -/)]
theorem rootWit_rootL {n : ℕ} (F : CNF n) {c : List (ℕ × Bool)} (hc : c ∈ rootL n F.erase) :
    ([] ⟹ ofClause (rootWit F.erase c)) ∈ Sequent.erase '' F.hyps ∧ rootWit F.erase c ⊆ c := by
  have hc' := (mem_minimalL.1 hc).1
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc'
  have hlt : ∀ l ∈ c₀, l.1 < n := by
    intro l hl
    simp only [CNF.erase, List.mem_map] at hc₀
    obtain ⟨C, -, rfl⟩ := hc₀
    obtain ⟨l', -, rfl⟩ := List.mem_map.1 hl
    exact l'.1.isLt
  obtain ⟨h1, h2⟩ := rootWit_spec ⟨c₀, hc₀, fun l hl => mem_canon.2 ⟨hlt l hl, hl⟩⟩
  refine ⟨?_, h2⟩
  rw [CNF.erase_image_hyps]
  exact ⟨_, h1, rfl⟩

/-- **The width construction writes refutations** (relative to `BOGenSpec`). From a generator
for the bounded-occurrence case with depth `4544`, for every width `k₀` there is `c` such that
for every unsatisfiable CNF `F` without the empty clause with `max (width F) 2 = k₀`, on every
pad of length `2 ^ e ≥ 2 ^ (c g_{k₀}(n)) (|F| + 2) ^ c` the width construction writes the erased
lines of a refutation of `F` of depth at most `4546`. **Conditional**: `BOGenSpec 4544 boGen`
for a polynomial-time `boGen` is not yet established. -/
@[blueprint "uni:tw-width-gen-spec"
  (statement := /-- \emph{(Conditional on $\mathrm{BOGenSpec}(4544,\mathrm{boGen})$.)} For every
    $k_0$ there is $c$ such that for every unsatisfiable CNF $F$ on $n$ declared variables
    without the empty clause with $\max(\mathrm{width}(F),2)=k_0$ and every $e$ with
    $2^{c\,g_{k_0}(n)}(|F|+2)^c\le2^e$, the width construction on $n$, the erasure of $F$ and the
    pad $1^{2^e}$ is the erasure of the lines of a PTK refutation of $F$ of depth at most
    $4546$ (in fact $4544$). ($c=c_W(k_0,c_0)$, $c_0$ the constant of the specification at the
    width $k_0$.) -/)]
theorem widthGen_spec {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (h : BOGenSpec 4544 boGen) :
    ∀ k₀ : ℕ, ∃ c : ℕ, ∀ (n : ℕ) (F : CNF n), max F.width 2 = k₀ → [] ∉ F →
      ¬ F.Satisfiable → ∀ e : ℕ,
      (2 : ℝ) ^ ((c : ℝ) * g k₀ n) * ((F.encLength : ℝ) + 2) ^ c ≤ ((2 ^ e : ℕ) : ℝ) →
      ∃ ρ : PTK.Refutation F, ρ.depth ≤ 4546 ∧
        widthGen boGen ((n, F.erase), pad e) = PTK.Derivation.erase ρ.lines := by
  intro k₀
  obtain ⟨c₀, hc₀⟩ := h k₀
  refine ⟨widthConst k₀ c₀, fun n F hk₀ h0 hF e he => ?_⟩
  have hk : 2 ≤ k₀ := hk₀ ▸ le_max_right _ _
  have hFk : F.width ≤ k₀ := hk₀ ▸ le_max_left _ _
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (TC0SubExp.Uniform.nil_mem_of_not_satisfiable_zero hF) h0
    · exact hn
  /- Step 0: the data. The tree of the library over `Lex (Lit n)` at the balanced threshold. -/
  set α := denseAlpha (pk k₀) (ell n) with hαdef
  have hα2 : 2 ≤ α := two_le_denseAlpha _ _
  have hα1 : 1 ≤ α := by omega
  set fam := famOfCNF (ofLex : Lex (Lit n) ≃ Lit n) F with hfam
  have hwF : ∀ C ∈ fam, C.card ≤ k₀ := fun C hC =>
    (card_le_width_of_mem_famOfCNF _ hC).trans hFk
  obtain ⟨hfin, hcard⟩ := card_leafWords_denseAlpha_le hk (card_eq_two_mul ofLex) fam
  have hx : (1 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  have hg := g_nonneg k₀ n
  have hP1 : (1 : ℝ) ≤ ((F.encLength : ℝ) + 2) ^ widthConst k₀ c₀ := one_le_pow₀ hx
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((widthConst k₀ c₀ : ℝ) * g k₀ n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hg)
  /- Step 1: the pad is long enough for the guard and for the depth of the tree. -/
  have hgate : 2 ^ k₀ ≤ 2 ^ e := by
    have h1 : (2 : ℝ) ^ k₀ ≤ ((F.encLength : ℝ) + 2) ^ widthConst k₀ c₀ :=
      (pow_le_pow_left₀ (by norm_num) (by linarith) k₀).trans
        (pow_le_pow_right₀ hx (by unfold widthConst; omega))
    have h2 : (2 : ℝ) ^ k₀ ≤ ((2 ^ e : ℕ) : ℝ) :=
      h1.trans ((le_mul_of_one_le_left (by positivity) hE1).trans he)
    exact_mod_cast h2
  have hleaves : 4 * (leafWords k₀ α fam).ncard ≤ 2 ^ e := by
    have h1 : (2 : ℝ) ^ (((6 * (k₀ - 1) * pk k₀ : ℕ) : ℝ) * g k₀ n) ≤
        (2 : ℝ) ^ ((widthConst k₀ c₀ : ℝ) * g k₀ n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by unfold widthConst; omega)) hg)
    have h4 : (4 : ℝ) ≤ ((F.encLength : ℝ) + 2) ^ widthConst k₀ c₀ := by
      have : (2 : ℝ) ^ 2 ≤ ((F.encLength : ℝ) + 2) ^ widthConst k₀ c₀ :=
        (pow_le_pow_left₀ (by norm_num) (by linarith) 2).trans
          (pow_le_pow_right₀ hx (by unfold widthConst; omega))
      norm_num at this
      exact this
    have h2 : ((4 * (leafWords k₀ α fam).ncard : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by
      push_cast
      calc 4 * ((leafWords k₀ α fam).ncard : ℝ)
          ≤ ((F.encLength : ℝ) + 2) ^ widthConst k₀ c₀ *
              (2 : ℝ) ^ ((widthConst k₀ c₀ : ℝ) * g k₀ n) :=
            mul_le_mul h4 (hcard.trans h1) (Nat.cast_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_comm]; exact_mod_cast he
    exact_mod_cast h2
  /- Step 2: the data of the generator are those of the library. -/
  have hK : widthK F.erase = k₀ := by rw [widthK, rawWidth_erase, hk₀]
  have hA : widthAlpha n k₀ = α := widthAlpha_eq n k₀
  have hroot := rootL_rep F
  set hyps := Sequent.erase '' F.hyps with hhyps
  /- Step 3: the tree part realizes the antecedent form of the root. -/
  have hfit : RawTree.FitsL n k₀ α (2 ^ e) (rootL n F.erase) := by
    intro w N' hr hl
    obtain ⟨G', hG', -⟩ := hroot.runL_some hα1 hr
    have := length_lt_ncard_leafWords hα1 hfin hG'
    omega
  have htrav : (trav (flowerStepL n k₀ α) (2 ^ e) (rootL n F.erase)).length ≤ 2 ^ e := by
    obtain ⟨W, hW, hlen⟩ := RawTree.trav_length_le (2 ^ e) _ hfit
    have hsub : (↑W : Set (List Bool)) ⊆ leafWords k₀ α fam := by
      intro w hw
      obtain ⟨N', hr, hl⟩ := hW w hw
      obtain ⟨G', hG', hrep⟩ := hroot.runL_some hα1 hr
      exact ⟨G', hG', (hrep.firstFlowerL_eq_none_iff hα1).1 hl⟩
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at this
    omega
  have htree : ∃ s, PTK.Realizes (treeGenL n k₀ α (leafGen boGen (pad e)) (2 ^ e)
      (rootL n F.erase)) hyps 4544 s ((rootL n F.erase).map Formula.clause ⟹ []) := by
    refine Realizes.treeL (by norm_num) _ _ _ hfit (fun w N' hr hl => ?_)
    · obtain ⟨G', hG', hrep⟩ := hroot.runL_some hα1 hr
      have hleaf : IsLeaf k₀ α G' := (hrep.firstFlowerL_eq_none_iff hα1).1 hl
      have hmem : G' ∈ leaves k₀ α fam := ⟨w, hG', hleaf⟩
      obtain ⟨hGM, hGk⟩ := node_bounds hα1 hwF hG'
      obtain ⟨hw', hlen, hnum⟩ := hrep.liftCNF_bounds hGk
      have hlb := (leaf_sparse hk hα2 fam (empty_notMem_famOfCNF _ h0) hwF hmem).2
      rw [card_eq_two_mul ofLex] at hlb
      have hGF : G'.card ≤ nodeBound k₀ F.length :=
        hGM.trans (Nat.mul_le_mul_left _ (card_famOfCNF_le _ F))
      have hu : ¬ (liftCNF n N').Satisfiable := by
        rintro ⟨σ, hσ⟩
        have h1 := (hrep.2.eval_liftCNF σ).1 hσ
        have h2 : Sat (litSat (ofLex : Lex (Lit n) ≃ Lit n) σ) fam :=
          (sat_iff_exists_leaf (k := k₀) hα1 fam _).2 ⟨G', hmem, h1⟩
        exact hF ⟨σ, (sat_litSat_famOfCNF_iff _ σ F).1 h2⟩
      have hth := leafThreshold_le (c₀ := c₀) hk F (liftCNF n N')
        (hnum.trans (Nat.mul_le_mul_right _ hlb)) (hlen ▸ hGF)
        (hnum.trans (Nat.mul_le_mul_right _ hGF))
      exact leafGen_realizes hc₀ hk hrep.2.1 hw' hu (hth.trans he) hyps
  obtain ⟨s, hs⟩ := htree
  /- Step 4: the root step. -/
  obtain ⟨s', hs'⟩ := PTK.Realizes.refutation_of_clausesL (W := rootWit F.erase)
    (fun c hc => rootWit_rootL F hc) (by norm_num) hs
  /- Step 5: the clamp gives a refutation of `F` whose erasure is the output. -/
  obtain ⟨π', e', hπ'⟩ := PTK.Realizes.realizesVia_clamp hn (S := Sequent.empty) hs'
  refine ⟨⟨π', hπ'.1, hπ'.2.1⟩, hπ'.2.2.1.trans (by norm_num), ?_⟩
  have hg' : 2 ^ widthK F.erase ≤ (pad e).length := by rw [length_pad, hK]; exact hgate
  simp only [widthGen, hg', ↓reduceIte]
  rw [widthTreeF_eq (f := 2 ^ e) (by rw [hK, hA]; exact hfit)
    (by rw [hK, hA, length_pad]; exact htrav)]
  simp only [widthTree, hK, hA]
  exact e'.symm

/-! ### Completeness for the width bound and the top-level generator -/

@[blueprint "uni:tw-one-le-width-bound"
  (statement := /-- The width bound is at least $1$. -/)]
theorem one_le_widthBound (C : ℕ → ℕ) (k : ℕ) {n : ℕ} (F : CNF n) : 1 ≤ widthBound C k F := by
  unfold widthBound
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (g_nonneg k n)))
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]))

/-- **Completeness for the width bound** (relative to `BOGenSpec`). There are constants `C k` such
that for every family of candidate lists that contains the trivial candidate and the width
construction, for every unsatisfiable CNF `F` and every `k ≥ width F` some pad of length
`2 ^ e ≤ widthBound C k F` makes the first accepted candidate the erasure of a refutation of `F`
of depth at most `4546`. This is the second completeness hypothesis of
`uniformMainTheorem_of_verified` for `G p = firstAccepted (cands p)`. **Conditional** on
`BOGenSpec 4544 boGen`. -/
@[blueprint "uni:tw-width-complete"
  (statement := /-- \emph{(Conditional on $\mathrm{BOGenSpec}(4544,\mathrm{boGen})$.)} There are
    constants $C(k)$ such that for every function $\mathrm{cands}$ from pairs (parsed input,
    pad) to lists of candidates that contain the trivial candidate and the value of the width
    construction, every unsatisfiable CNF $F$ on $n$ declared variables and every
    $k\ge\mathrm{width}(F)$ there is $e$ with $2^e\le2^{C(k)g_k(n)}(|F|+2)^{C(k)}$ at which the
    first accepted candidate of $\mathrm{cands}(d_F,1^{2^e})$ is the erasure of the lines of a
    PTK refutation of $F$ of depth at most $4546$. ($C(k)=\max_{j\le k+2}(c(\max(j,2))+2)$,
    $c$ the constants of the specification of the width construction.) -/)]
theorem widthComplete {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (h : BOGenSpec 4544 boGen) :
    ∃ C : ℕ → ℕ, ∀ (cands : (ℕ × RawCNF) × List Unit → List (PTK.Derivation ℕ)),
      (∀ p, trivialGen p ∈ cands p) → (∀ p, widthGen boGen p ∈ cands p) →
      ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable → ∀ k : ℕ, F.width ≤ k →
        ∃ (e : ℕ) (ρ : PTK.Refutation F), ρ.depth ≤ 4546 ∧
          firstAccepted n F.erase (cands ((n, F.erase), pad e)) = PTK.Derivation.erase ρ.lines ∧
          ((2 ^ e : ℕ) : ℝ) ≤ widthBound C k F := by
  choose c hc using widthGen_spec h
  refine ⟨fun k => (Finset.range (k + 3)).sup fun j => c (max j 2) + 2,
    fun cands htriv hmem n F hF k hk => ?_⟩
  by_cases h0 : [] ∈ F
  · /- Step 1: the empty clause: the trivial candidate at the pad `2 ^ 0`. -/
    obtain ⟨ρ, hd, hρ⟩ := trivialGen_spec h0 ((n, F.erase), pad 0)
    have hacc : Verifier.accept 4546 n F.erase (trivialGen ((n, F.erase), pad 0)) = true :=
      Verifier.accept_iff.2 ⟨ρ, by omega, hρ.symm⟩
    obtain ⟨ρ', hd', hρ'⟩ := Verifier.accept_iff.1 (firstAccepted_accept (htriv _) hacc)
    refine ⟨0, ρ', hd', hρ'.symm, ?_⟩
    simpa using one_le_widthBound _ k F
  /- Step 2: the threshold `B` at `k₀ = max (width F) 2` with the constant `c k₀`, rounded up to
  an integer, is below the threshold with `c k₀ + 1`; `pad_le_widthBound`. -/
  set k₀ := max F.width 2 with hk₀
  set c₀ := c k₀
  set B : ℝ := (2 : ℝ) ^ ((c₀ : ℝ) * g k₀ n) * ((F.encLength : ℝ) + 2) ^ c₀ with hB
  have hg := g_nonneg k₀ n
  have hx : (2 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  have hB1 : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (one_le_pow₀ (by linarith))
  have hT : ((⌈B⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((c₀ + 1 : ℕ) : ℝ) * g k₀ n) *
      ((F.encLength : ℝ) + 2) ^ (c₀ + 1) := by
    have h1 : ((⌈B⌉₊ : ℕ) : ℝ) ≤ 2 * B := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ B)
      linarith
    have h2 : (2 : ℝ) ^ ((c₀ : ℝ) * g k₀ n) ≤ (2 : ℝ) ^ (((c₀ + 1 : ℕ) : ℝ) * g k₀ n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) hg)
    have h3 : 2 * ((F.encLength : ℝ) + 2) ^ c₀ ≤ ((F.encLength : ℝ) + 2) ^ (c₀ + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < (F.encLength : ℝ) + 2) c₀]
    calc ((⌈B⌉₊ : ℕ) : ℝ) ≤ 2 * B := h1
      _ = (2 : ℝ) ^ ((c₀ : ℝ) * g k₀ n) * (2 * ((F.encLength : ℝ) + 2) ^ c₀) := by
          rw [hB]; ring
      _ ≤ _ := mul_le_mul h2 h3 (by positivity) (by positivity)
  obtain ⟨e, hTe, hbound⟩ := pad_le_widthBound F k₀ (c₀ + 1) ⌈B⌉₊ hT
  /- Step 3: at this pad the width construction writes a refutation; the verifier accepts it,
  so the first accepted candidate is accepted, and accepted lines are erased refutations. -/
  have hBe : B ≤ ((2 ^ e : ℕ) : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hTe)
  obtain ⟨ρ, hd, hρ⟩ := hc k₀ n F rfl h0 hF e hBe
  have hacc : Verifier.accept 4546 n F.erase (widthGen boGen ((n, F.erase), pad e)) = true :=
    Verifier.accept_iff.2 ⟨ρ, hd, hρ.symm⟩
  obtain ⟨ρ', hd', hρ'⟩ := Verifier.accept_iff.1 (firstAccepted_accept (hmem _) hacc)
  refine ⟨e, ρ', hd', hρ'.symm, hbound.trans ?_⟩
  /- Step 4: the monotone hull of the constants over the width bounds. -/
  exact widthBound_hull F (fun j => c j + 2) k hk

/-- **The top-level generator**: the first accepted of the trivial candidate, the size
construction and the width construction. -/
@[blueprint "uni:tw-top-gen"
  (statement := /-- The top-level generator for $\mathrm{boGen}$: on $(n,G)$ and a pad, the first
    candidate accepted by the verifier among the trivial candidate, the size construction and
    the width construction. -/)]
def topGen (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ)
    (p : (ℕ × RawCNF) × List Unit) : PTK.Derivation ℕ :=
  firstAccepted p.1.1 p.1.2 [trivialGen p, sizeGen boGen p, widthGen boGen p]

/-- **Both completeness hypotheses of `uniformMainTheorem_of_verified`** for the top-level
generator. **Conditional** on `BOGenSpec 4544 boGen`. -/
@[blueprint "uni:tw-top-gen-complete"
  (statement := /-- \emph{(Conditional on $\mathrm{BOGenSpec}(4544,\mathrm{boGen})$.)} There are
    $C_0$ and $C(k)$ such that every unsatisfiable CNF $F$ on $n$ declared variables has an $e$
    with $2^e\le2^{C_0m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ and, for every
    $k\ge\mathrm{width}(F)$, an $e$ with $2^e\le2^{C(k)g_k(n)}(|F|+2)^{C(k)}$, at which the
    top-level generator is the erasure of the lines of a PTK refutation of $F$ of depth at most
    $4546$. -/)]
theorem topGen_complete {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (h : BOGenSpec 4544 boGen) :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      (∃ (e : ℕ) (ρ : PTK.Refutation F), ρ.depth ≤ 4546 ∧
        topGen boGen ((n, F.erase), pad e) = PTK.Derivation.erase ρ.lines ∧
        ((2 ^ e : ℕ) : ℝ) ≤ sizeBound C₀ F) ∧
      ∀ k : ℕ, F.width ≤ k → ∃ (e : ℕ) (ρ : PTK.Refutation F), ρ.depth ≤ 4546 ∧
        topGen boGen ((n, F.erase), pad e) = PTK.Derivation.erase ρ.lines ∧
        ((2 ^ e : ℕ) : ℝ) ≤ widthBound C k F := by
  obtain ⟨C₀, hC₀⟩ := sizeComplete h
  obtain ⟨C, hC⟩ := widthComplete h
  let cands : (ℕ × RawCNF) × List Unit → List (PTK.Derivation ℕ) :=
    fun p => [trivialGen p, sizeGen boGen p, widthGen boGen p]
  exact ⟨C₀, C, fun n F hF =>
    ⟨hC₀ cands (fun p => by simp [cands]) n F hF,
      hC cands (fun p => by simp [cands]) (fun p => by simp [cands]) n F hF⟩⟩

open Groundwork in
/-- **The uniformity theorem from the top-level generator** (conditional twice): if the
top-level generator is polynomial-time in the bridge model and `boGen` meets `BOGenSpec 4544`,
the frozen uniformity theorem holds. The first hypothesis needs the certificate of the width
construction (not part of this stage); the second needs a polynomial-time generator for the
bounded-occurrence case. -/
@[blueprint "uni:tw-uniform-of-top-gen"
  (statement := /-- \emph{(Conditional.)} If the top-level generator for $\mathrm{boGen}$ is
    polynomial-time (bridge model) and $\mathrm{BOGenSpec}(4544,\mathrm{boGen})$ holds, then
    the uniformity theorem holds. -/)]
theorem uniformMainTheorem_of_topGen {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hG : PolyTime (topGen boGen)) (h : BOGenSpec 4544 boGen) : UniformMainTheorem := by
  obtain ⟨C₀, C, hC⟩ := topGen_complete h
  exact uniformMainTheorem_of_verified hG C₀ C hC

end Uniform

end TC0SubExp
