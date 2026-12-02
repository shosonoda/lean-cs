import TC0SubExp.Uniform.Pilot.TreeIndCert
import TC0SubExp.Uniform.Pilot.CopyUniform

/-!
# The branching tree on erased data (stage P2, part TW)

The branching tree of the library (`Sparsification/Defs.lean`) lives on finite sets of finite
sets of literals of a linearly ordered type; its CNF of a node (`Sparsification.nodeCNF`) lists
the clauses in the order of `Finset.toList`, which is a choice. A generator needs definite
lists. This file gives the **list twins** of the tree for the literal type
`Lex (Lit n)` of the library's width theorem, on raw clauses over `ℕ × Bool`:

* a clause is **canonical** (`RawTree.IsCanon n c`) when it is the list of its literals in the
  order of the literals `(0, false), (0, true), (1, false), …` below `n`
  (`RawTree.canon n c`); canonical clauses are determined by their sets of literals, so the
  list twins of the heart, the petals and the children are determined by the library's sets;
* a node is a list of canonical clauses without repetition; its order is **not** determined by
  the library's node (the twin keeps the order in which the clauses were produced). The
  relation `RawTree.Rep n N G` says that the list `N` represents the set `G`: this is the only
  place where an equation holds up to order. Nothing below needs the order: the hypotheses of a
  node are a set, and every statement about the node step uses list inclusion only;
* twins of `fam`, `minimal`, `branch`, the candidate hearts and `hearts`, the colexicographic
  minimum `pickHeart`, `firstFlower`, `child`, `run`, the root `minimal (famOfCNF ofLex F)`,
  each with its equation to the library under `Rep` (`RawTree.Rep.heartsL`,
  `RawTree.RepS.pickHeartL`, `RawTree.Rep.firstFlowerL` (an equation of options after replacing
  the heart by its set), `RawTree.Rep.branchL`, `RawTree.Rep.childL`, `RawTree.Rep.runL` (the
  options are related by `Rep`), `RawTree.rootL_rep`); the CNF of a node on lists,
  `RawTree.liftCNF`, is the library's `nodeCNF` up to the order of the clauses and of the
  literals (`RawTree.Rep.nodeCNF_erase_perm`), with the same satisfiability and sizes;
* the generator of the tree on list nodes over the variables `ℕ` (`RawTree.treeGenL`, an
  instance of the pilot's `Sparsification.treeGen` with the generator of one node of the pilot
  on the list data) and its realized statement `RawTree.Realizes.treeL`, proved on the lists
  directly (no transport from the typed statement `PTK.Realizes.tree`, which the order of
  `Finset.toList` prevents). The size is existential: the time of the top level comes from the
  pad, not from the size of the refutation. The depth bound of the recursion is the hypothesis
  that every node at that depth is a leaf; `RawTree.length_lt_ncard_leafWords` (every node lies
  at a depth below the number of leaves) discharges it from the library's count of leaves.
-/

namespace TC0SubExp

namespace Uniform

namespace RawTree

open Sparsification Formula

/-! ### Literals in the order of the library -/

/-- The literals `(v, b)` with `v < n`, in the lexicographic order of `Lex (Lit n)`. -/
@[blueprint "uni:tw-univ-lits"
  (statement := /-- The list of the raw literals $(v,b)$ with $v<n$ in the order
    $(0,\mathrm{false}),(0,\mathrm{true}),(1,\mathrm{false}),\dots$ (the lexicographic order
    of the literals of the library). -/)]
def univLits (n : ℕ) : List (ℕ × Bool) := (List.range n).flatMap fun v => [(v, false), (v, true)]

@[blueprint "uni:tw-univ-lits-mem"
  (statement := /-- $(v,b)$ is in the list of the literals below $n$ iff $v<n$. -/)]
theorem mem_univLits {n : ℕ} {l : ℕ × Bool} : l ∈ univLits n ↔ l.1 < n := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [univLits]

@[blueprint "uni:tw-univ-lits-nodup"
  (statement := /-- The list of the literals below $n$ has no repetition. -/)]
theorem nodup_univLits (n : ℕ) : (univLits n).Nodup := by
  unfold univLits
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => by simp, ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp only [Function.onFun, List.disjoint_cons_left, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false, List.disjoint_nil_left, and_true]
  constructor <;> intro h <;> rcases h with h | h <;> simp_all

/-- The canonical form of a raw clause: its literals below `n`, in the order of `univLits`. -/
@[blueprint "uni:tw-canon"
  (statement := /-- The \emph{canonical form} of a raw clause $c$: the literals of $c$ with a
    variable below $n$, without repetition, in the order of the literals of the library. -/)]
def canon (n : ℕ) (c : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (univLits n).filter fun l => decide (l ∈ c)

/-- A canonical clause. -/
@[blueprint "uni:tw-is-canon"
  (statement := /-- A raw clause is \emph{canonical} (for $n$) if it is equal to its canonical form.
    -/)]
def IsCanon (n : ℕ) (c : List (ℕ × Bool)) : Prop := canon n c = c

@[blueprint "uni:tw-canon-mem"
  (statement := /-- A literal is in the canonical form of $c$ iff its variable is below $n$ and it
    is in $c$. -/)]
theorem mem_canon {n : ℕ} {c : List (ℕ × Bool)} {l : ℕ × Bool} :
    l ∈ canon n c ↔ l.1 < n ∧ l ∈ c := by
  simp [canon, mem_univLits]

@[blueprint "uni:tw-canon-nodup"
  (statement := /-- The canonical form of a clause has no repetition. -/)]
theorem nodup_canon (n : ℕ) (c : List (ℕ × Bool)) : (canon n c).Nodup :=
  (nodup_univLits n).filter _

@[blueprint "uni:tw-canon-congr"
  (statement := /-- Two clauses with the same literals below $n$ have the same canonical form. -/)]
theorem canon_congr {n : ℕ} {c c' : List (ℕ × Bool)}
    (h : ∀ l : ℕ × Bool, l.1 < n → (l ∈ c ↔ l ∈ c')) : canon n c = canon n c' := by
  unfold canon
  refine List.filter_congr fun l hl => ?_
  simp only [h l (mem_univLits.1 hl)]

@[blueprint "uni:tw-canon-is-canon"
  (statement := /-- The canonical form of a clause is canonical. -/)]
theorem isCanon_canon (n : ℕ) (c : List (ℕ × Bool)) : IsCanon n (canon n c) :=
  canon_congr fun l hl => by
    rw [mem_canon]
    exact ⟨fun h => h.2, fun h => And.intro hl h⟩

@[blueprint "uni:tw-is-canon-lt"
  (statement := /-- Every literal of a canonical clause has a variable below $n$. -/)]
theorem IsCanon.lt {n : ℕ} {c : List (ℕ × Bool)} (hc : IsCanon n c) {l : ℕ × Bool}
    (hl : l ∈ c) : l.1 < n := by
  rw [← hc] at hl
  exact (mem_canon.1 hl).1

@[blueprint "uni:tw-is-canon-nodup"
  (statement := /-- A canonical clause has no repetition. -/)]
theorem IsCanon.nodup {n : ℕ} {c : List (ℕ × Bool)} (hc : IsCanon n c) : c.Nodup :=
  hc ▸ nodup_canon n c

/-- Two canonical clauses with the same literals are equal. -/
@[blueprint "uni:tw-is-canon-eq"
  (statement := /-- Two canonical clauses with the same literals are equal. -/)]
theorem IsCanon.eq {n : ℕ} {c c' : List (ℕ × Bool)} (hc : IsCanon n c) (hc' : IsCanon n c')
    (h : ∀ l, l ∈ c ↔ l ∈ c') : c = c' := by
  rw [← hc, ← hc']
  exact canon_congr fun l _ => h l

@[blueprint "uni:tw-is-canon-filter"
  (statement := /-- Removing literals from a canonical clause (by a test) gives a canonical clause.
    -/)]
theorem IsCanon.filter {n : ℕ} {c : List (ℕ × Bool)} (hc : IsCanon n c) (p : ℕ × Bool → Bool) :
    IsCanon n (c.filter p) := by
  refine (canon_congr (c' := c.filter p) fun l _ => Iff.rfl).trans ?_
  unfold canon
  conv_rhs => rw [← hc]
  unfold canon
  rw [List.filter_filter]
  refine List.filter_congr fun l _ => ?_
  simp only [List.mem_filter, Bool.decide_and, Bool.decide_eq_true, Bool.and_comm]

/-! ### Raw literals and the literals of the library -/

section Typed

variable {n : ℕ}

/-- The raw literal `(v, b)` of a literal of the library's type `Lex (Lit n)`. -/
@[blueprint "uni:tw-raw-lit"
  (statement := /-- The raw literal $(v,b)\in\mathbb N\times\mathrm{Bool}$ of a literal of the
    library (a variable $x_v$, $v<n$, with a sign $b$). -/)]
def rawLit (x : Lex (Lit n)) : ℕ × Bool := ((ofLex x).1.val, (ofLex x).2)

@[blueprint "uni:tw-raw-lit-injective"
  (statement := /-- Different literals of the library have different raw literals. -/)]
theorem rawLit_injective : Function.Injective (rawLit (n := n)) := by
  intro x y h
  simp only [rawLit, Prod.mk.injEq] at h
  apply ofLex.injective
  exact Prod.ext (Fin.ext h.1) h.2

@[blueprint "uni:tw-raw-lit-lt"
  (statement := /-- The variable of the raw literal of a literal of the library is below $n$. -/)]
theorem rawLit_lt (x : Lex (Lit n)) : (rawLit x).1 < n := (ofLex x).1.isLt

/-- The literal of the library with a given raw literal (variable below `n`). -/
@[blueprint "uni:tw-lift-lit"
  (statement := /-- The literal of the library with a given raw literal $(v,b)$, $v<n$. -/)]
def liftLit (l : ℕ × Bool) (h : l.1 < n) : Lex (Lit n) := toLex (⟨l.1, h⟩, l.2)

@[simp, blueprint "uni:tw-raw-lit-lift-lit"
  (statement := /-- The raw literal of the literal with raw literal $(v,b)$ is $(v,b)$. -/)]
theorem rawLit_liftLit (l : ℕ × Bool) (h : l.1 < n) : rawLit (liftLit l h) = l := rfl

/-- The order of raw literals: the variable first, then the sign (`false` first). -/
@[blueprint "uni:tw-raw-lt"
  (statement := /-- The order of raw literals: $(v,b)<(v',b')$ iff $v<v'$, or $v=v'$,
    $b=\mathrm{false}$ and $b'=\mathrm{true}$. -/)]
def rawLt (a b : ℕ × Bool) : Bool := decide (a.1 < b.1) || (decide (a.1 = b.1) && (!a.2 && b.2))

/-- `rawLt` is the order of the library's literals. -/
@[blueprint "uni:tw-raw-lt-iff"
  (statement := /-- The order of raw literals is the order of the literals of the library:
    $\mathrm{raw}(x)<\mathrm{raw}(y)$ iff $x<y$. -/)]
theorem rawLt_iff (x y : Lex (Lit n)) : rawLt (rawLit x) (rawLit y) = true ↔ x < y := by
  have hb : ∀ b c : Bool, b < c ↔ b = false ∧ c = true := by decide
  rw [Prod.Lex.lt_iff, hb, Fin.lt_def, Fin.ext_iff]
  simp only [rawLt, rawLit, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl (of_decide_eq_true h)
    · exact Or.inr ⟨of_decide_eq_true h1, h2, h3⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr ⟨decide_eq_true h1, h2, h3⟩

/-- The set of literals of the library of a raw clause (literals with a variable below `n`). -/
@[blueprint "uni:tw-set-of"
  (statement := /-- The set of the literals of the library whose raw literals occur in a raw
    clause $c$. -/)]
def setOf (n : ℕ) (c : List (ℕ × Bool)) : Finset (Lex (Lit n)) :=
  Finset.univ.filter fun x => rawLit x ∈ c

@[simp, blueprint "uni:tw-set-of-mem"
  (statement := /-- A literal is in the set of a raw clause $c$ iff its raw literal is in $c$. -/)]
theorem mem_setOf {c : List (ℕ × Bool)} {x : Lex (Lit n)} :
    x ∈ setOf n c ↔ rawLit x ∈ c := by
  simp [setOf]

@[blueprint "uni:tw-is-canon-mem-iff"
  (statement := /-- The raw literals of a canonical clause are the raw literals of the members of
    its set. -/)]
theorem IsCanon.mem_iff {c : List (ℕ × Bool)} (hc : IsCanon n c) {l : ℕ × Bool} :
    l ∈ c ↔ ∃ x ∈ setOf n c, rawLit x = l := by
  constructor
  · intro hl
    exact ⟨liftLit l (hc.lt hl), by simpa using hl, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_setOf.1 hx

@[blueprint "uni:tw-set-of-subset-iff"
  (statement := /-- For a canonical clause $c$: the set of $c$ is contained in the set of $c'$ iff
    every literal of $c$ is a literal of $c'$. -/)]
theorem setOf_subset_iff {c c' : List (ℕ × Bool)} (hc : IsCanon n c) :
    setOf n c ⊆ setOf n c' ↔ c ⊆ c' := by
  constructor
  · intro h l hl
    obtain ⟨x, hx, rfl⟩ := hc.mem_iff.1 hl
    exact mem_setOf.1 (h hx)
  · intro h x hx
    exact mem_setOf.2 (h (mem_setOf.1 hx))

@[blueprint "uni:tw-set-of-inj"
  (statement := /-- Two canonical clauses have the same set iff they are equal. -/)]
theorem setOf_inj {c c' : List (ℕ × Bool)} (hc : IsCanon n c) (hc' : IsCanon n c') :
    setOf n c = setOf n c' ↔ c = c' := by
  refine ⟨fun h => hc.eq hc' fun l => ?_, fun h => h ▸ rfl⟩
  rw [hc.mem_iff, hc'.mem_iff, h]

@[blueprint "uni:tw-set-of-map-raw-lit"
  (statement := /-- The raw literals of the set of a canonical clause $c$ are the literals of $c$.
    -/)]
theorem setOf_map_rawLit {c : List (ℕ × Bool)} (hc : IsCanon n c) :
    (setOf n c).map ⟨rawLit, rawLit_injective⟩ = c.toFinset := by
  ext l
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, List.mem_toFinset]
  exact (hc.mem_iff).symm

@[blueprint "uni:tw-card-set-of"
  (statement := /-- The set of a canonical clause has as many members as the clause has literals.
    -/)]
theorem card_setOf {c : List (ℕ × Bool)} (hc : IsCanon n c) : (setOf n c).card = c.length := by
  rw [← Finset.card_map ⟨rawLit, rawLit_injective⟩, setOf_map_rawLit hc,
    List.toFinset_card_of_nodup hc.nodup]

/-- The canonical clause of a set of literals of the library. -/
@[blueprint "uni:tw-list-of"
  (statement := /-- The canonical raw clause of a finite set $C$ of literals of the library:
    the raw literals of the members of $C$ in the order of the literals. -/)]
def listOf (C : Finset (Lex (Lit n))) : List (ℕ × Bool) :=
  (univLits n).filter fun l => decide (l ∈ C.image rawLit)

@[blueprint "uni:tw-list-of-is-canon"
  (statement := /-- The canonical clause of a set of literals is canonical. -/)]
theorem isCanon_listOf (C : Finset (Lex (Lit n))) : IsCanon n (listOf C) := by
  have h : listOf C = canon n (listOf C) := by
    unfold canon
    conv_lhs => unfold listOf
    refine List.filter_congr fun l hl => ?_
    simp [listOf, List.mem_filter, hl]
  exact h.symm

@[blueprint "uni:tw-set-of-list-of"
  (statement := /-- The set of the canonical clause of a set $C$ is $C$. -/)]
theorem setOf_listOf (C : Finset (Lex (Lit n))) : setOf n (listOf C) = C := by
  ext x
  simp only [mem_setOf, listOf, List.mem_filter, mem_univLits, decide_eq_true_eq,
    Finset.mem_image]
  constructor
  · rintro ⟨-, y, hy, e⟩
    rwa [← rawLit_injective e]
  · intro hx
    exact ⟨rawLit_lt x, x, hx, rfl⟩

@[blueprint "uni:tw-list-of-set-of"
  (statement := /-- The canonical clause of the set of a canonical clause $c$ is $c$. -/)]
theorem listOf_setOf {c : List (ℕ × Bool)} (hc : IsCanon n c) : listOf (setOf n c) = c :=
  ((setOf_inj (isCanon_listOf _) hc).1 (setOf_listOf _))

end Typed

/-! ### Nodes as lists of canonical clauses -/

section Node

variable {n : ℕ}

/-- The list `N` of canonical clauses has the sets of literals of `G` as the sets of its clauses
(repetitions allowed). -/
@[blueprint "uni:tw-rep-set"
  (statement := /-- A list $N$ of raw clauses \emph{covers} a node $\mathcal G$ of the library
    (a finite set of finite sets of literals) if every clause of $N$ is canonical and the sets of
    literals of the clauses of $N$ are exactly the members of $\mathcal G$. -/)]
def RepS (n : ℕ) (N : RawCNF) (G : Finset (Finset (Lex (Lit n)))) : Prop :=
  (∀ c ∈ N, IsCanon n c) ∧ ∀ C, C ∈ G ↔ ∃ c ∈ N, setOf n c = C

/-- **The list `N` represents the node `G`**: it covers `G` without repetition. The order of
`N` is not determined by `G`; this is the only relation between the list twins and the
library that holds up to order. -/
@[blueprint "uni:tw-rep"
  (statement := /-- A list $N$ of raw clauses \emph{represents} a node $\mathcal G$ if it has no
    repetition and covers $\mathcal G$: the clauses of $N$ are canonical and their sets of
    literals are exactly the members of $\mathcal G$. The order of $N$ is arbitrary. -/)]
def Rep (n : ℕ) (N : RawCNF) (G : Finset (Finset (Lex (Lit n)))) : Prop :=
  N.Nodup ∧ RepS n N G

@[blueprint "uni:tw-rep-s-canon"
  (statement := /-- The clauses of a list that covers a node are canonical. -/)]
theorem RepS.canon {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (h : RepS n N G)
    {c : List (ℕ × Bool)} (hc : c ∈ N) : IsCanon n c := h.1 c hc

@[blueprint "uni:tw-rep-s-mem"
  (statement := /-- The set of a clause of a list that covers $\mathcal G$ is a member of $\mathcal
    G$. -/)]
theorem RepS.mem {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (h : RepS n N G)
    {c : List (ℕ × Bool)} (hc : c ∈ N) : setOf n c ∈ G := (h.2 _).2 ⟨c, hc, rfl⟩

@[blueprint "uni:tw-rep-s-exists"
  (statement := /-- Every member of $\mathcal G$ is the set of a clause of a list that covers
    $\mathcal G$. -/)]
theorem RepS.exists {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (h : RepS n N G)
    {C : Finset (Lex (Lit n))} (hC : C ∈ G) : ∃ c ∈ N, setOf n c = C := (h.2 C).1 hC

/-- A canonical clause is a clause of `N` iff its set is a member of `G`. -/
@[blueprint "uni:tw-rep-s-mem-iff"
  (statement := /-- A canonical clause is a clause of a list that covers $\mathcal G$ iff its set is
    a member of $\mathcal G$. -/)]
theorem RepS.mem_iff {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (h : RepS n N G)
    {c : List (ℕ × Bool)} (hc : IsCanon n c) : c ∈ N ↔ setOf n c ∈ G := by
  refine ⟨h.mem, fun hG => ?_⟩
  obtain ⟨c', hc', e⟩ := h.exists hG
  rwa [← (setOf_inj (h.canon hc') hc).1 e]

@[blueprint "uni:tw-rep-card"
  (statement := /-- If $N$ represents $\mathcal G$, then $\mathcal G$ has as many members as $N$ has
    clauses. -/)]
theorem Rep.card {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (h : Rep n N G) :
    G.card = N.length := by
  have hG : G = (N.map (setOf n)).toFinset := by
    ext C
    rw [h.2.2 C, List.mem_toFinset, List.mem_map]
  rw [hG, List.toFinset_card_of_nodup, List.length_map]
  refine (List.nodup_map_iff_inj_on h.1).2 fun c hc c' hc' e => ?_
  exact (setOf_inj (h.2.canon hc) (h.2.canon hc')).1 e

/-- The clauses of size `j` that contain `h`. -/
@[blueprint "uni:tw-fam-l"
  (statement := /-- The list twin of $\mathcal G^{(j)}_H$: the clauses of $N$ of length $j$
    that contain all literals of $h$. -/)]
def famL (N : RawCNF) (j : ℕ) (h : List (ℕ × Bool)) : RawCNF :=
  N.filter fun c => decide (c.length = j) && h.all fun l => decide (l ∈ c)

@[blueprint "uni:tw-fam-l-mem"
  (statement := /-- $c$ is in the twin of $\mathcal G^{(j)}_h$ iff $c\in N$, $c$ has $j$ literals
    and every literal of $h$ is in $c$. -/)]
theorem mem_famL {N : RawCNF} {j : ℕ} {h c : List (ℕ × Bool)} :
    c ∈ famL N j h ↔ c ∈ N ∧ c.length = j ∧ h ⊆ c := by
  simp only [famL, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  rfl

@[blueprint "uni:tw-rep-fam-l"
  (statement := /-- If $N$ represents $\mathcal G$ and $h$ is canonical, the twin of $\mathcal
    G^{(j)}_h$ represents $\mathcal G^{(j)}_H$, $H$ the set of $h$. -/)]
theorem Rep.famL {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (hN : Rep n N G) {j : ℕ}
    {h : List (ℕ × Bool)} (hh : IsCanon n h) :
    Rep n (famL N j h) (fam G j (setOf n h)) := by
  refine ⟨hN.1.filter _, fun c hc => hN.2.canon (mem_famL.1 hc).1, fun C => ?_⟩
  rw [mem_fam]
  constructor
  · rintro ⟨hC, hj, hsub⟩
    obtain ⟨c, hc, rfl⟩ := hN.2.exists hC
    refine ⟨c, mem_famL.2 ⟨hc, ?_, (setOf_subset_iff hh).1 hsub⟩, rfl⟩
    rwa [← card_setOf (hN.2.canon hc)]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc, hj, hsub⟩ := mem_famL.1 hc
    exact ⟨hN.2.mem hc, by rw [card_setOf (hN.2.canon hc), hj], (setOf_subset_iff hh).2 hsub⟩

/-- The sets added in a branching step: the heart, or the petals of the clauses of the flower
(each clause with the literals of the heart removed). -/
@[blueprint "uni:tw-added-l"
  (statement := /-- The list twin of the sets added by a branching step on the heart $h$: the
    list $[h]$ (heart child), or the list of the clauses of $\mathcal G^{(j)}_h$ with the
    literals of $h$ removed (petal child). -/)]
def addedL (N : RawCNF) (j : ℕ) (h : List (ℕ × Bool)) (b : Bool) : RawCNF :=
  if b then (famL N j h).map fun c => c.filter fun l => decide (l ∉ h) else [h]

@[blueprint "uni:tw-set-of-filter-not-mem"
  (statement := /-- The set of $c$ with the literals of $h$ removed is the set of $c$ minus the set
    of $h$. -/)]
theorem setOf_filter_not_mem {c h : List (ℕ × Bool)} :
    setOf n (c.filter fun l => decide (l ∉ h)) = setOf n c \ setOf n h := by
  ext x
  simp [List.mem_filter]

@[blueprint "uni:tw-rep-added-l"
  (statement := /-- If $N$ represents $\mathcal G$ and $h$ is canonical, the twin of the added sets
    covers the added sets of the library. -/)]
theorem Rep.addedL {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (hN : Rep n N G) {j : ℕ}
    {h : List (ℕ × Bool)} (hh : IsCanon n h) (b : Bool) :
    RepS n (addedL N j h b) (added G j (setOf n h) b) := by
  cases b with
  | false =>
    refine ⟨fun c hc => by simp only [RawTree.addedL] at hc; simp_all, fun C => ?_⟩
    simp only [added_false, Finset.mem_singleton, RawTree.addedL, Bool.false_eq_true,
      ↓reduceIte, List.mem_singleton, exists_eq_left]
    exact eq_comm
  | true =>
    have hF := hN.famL (j := j) hh
    refine ⟨fun c hc => ?_, fun C => ?_⟩
    · simp only [RawTree.addedL, ↓reduceIte, List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact (hF.2.canon hc').filter _
    · simp only [added_true, petals, Finset.mem_image, RawTree.addedL, ↓reduceIte,
        List.mem_map]
      constructor
      · rintro ⟨C', hC', rfl⟩
        obtain ⟨c, hc, rfl⟩ := hF.2.exists hC'
        exact ⟨_, ⟨c, hc, rfl⟩, setOf_filter_not_mem⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨setOf n c, hF.2.mem hc, setOf_filter_not_mem.symm⟩

@[blueprint "uni:tw-rep-s-append"
  (statement := /-- If $N$ covers $\mathcal G$ and $N'$ covers $\mathcal G'$, then $N$ followed by
    $N'$ covers $\mathcal G\cup\mathcal G'$. -/)]
theorem RepS.append {N N' : RawCNF} {G G' : Finset (Finset (Lex (Lit n)))} (h : RepS n N G)
    (h' : RepS n N' G') : RepS n (N ++ N') (G ∪ G') := by
  refine ⟨fun c hc => ?_, fun C => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.canon hc
    · exact h'.canon hc
  · rw [Finset.mem_union, h.2, h'.2]
    simp only [List.mem_append]
    constructor
    · rintro (⟨c, hc, e⟩ | ⟨c, hc, e⟩)
      · exact ⟨c, Or.inl hc, e⟩
      · exact ⟨c, Or.inr hc, e⟩
    · rintro ⟨c, hc | hc, e⟩
      · exact Or.inl ⟨c, hc, e⟩
      · exact Or.inr ⟨c, hc, e⟩

/-- The inclusion-minimal clauses, without repetition. -/
@[blueprint "uni:tw-minimal-l"
  (statement := /-- The list twin of $\min(F)$: the clauses $c$ of $F$ such that every clause
    of $F$ whose literals are literals of $c$ is equal to $c$, without repetition (first
    occurrences kept). -/)]
def minimalL (F : RawCNF) : RawCNF :=
  (F.filter fun c => F.all fun d => !(d.all fun l => decide (l ∈ c)) || decide (d = c)).dedup

@[blueprint "uni:tw-minimal-l-mem"
  (statement := /-- $c$ is in the twin of $\min(F)$ iff $c\in F$ and every clause of $F$ whose
    literals are literals of $c$ is equal to $c$. -/)]
theorem mem_minimalL {F : RawCNF} {c : List (ℕ × Bool)} :
    c ∈ minimalL F ↔ c ∈ F ∧ ∀ d ∈ F, d ⊆ c → d = c := by
  simp only [minimalL, List.mem_dedup, List.mem_filter, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  refine and_congr_right fun _ => forall₂_congr fun d _ => ?_
  rw [← Bool.not_eq_true, List.all_eq_true]
  constructor
  · intro h hsub
    rcases h with h | h
    · exact absurd (fun l hl => decide_eq_true (hsub hl)) h
    · exact h
  · intro h
    by_cases hsub : d ⊆ c
    · exact Or.inr (h hsub)
    · refine Or.inl fun hall => hsub fun l hl => of_decide_eq_true (hall l hl)

@[blueprint "uni:tw-minimal-l-subset"
  (statement := /-- Every clause of the twin of $\min(F)$ is a clause of $F$. -/)]
theorem minimalL_subset (F : RawCNF) : minimalL F ⊆ F := fun _ hc => (mem_minimalL.1 hc).1

@[blueprint "uni:tw-rep-s-minimal-l"
  (statement := /-- If $F$ covers $\mathcal F$, the twin of $\min(F)$ represents $\min(\mathcal F)$.
    -/)]
theorem RepS.minimalL {F : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (h : RepS n F G) :
    Rep n (minimalL F) (minimal G) := by
  refine ⟨List.nodup_dedup _, fun c hc => h.canon (mem_minimalL.1 hc).1, fun C => ?_⟩
  rw [mem_minimal]
  constructor
  · rintro ⟨hC, hmin⟩
    obtain ⟨c, hc, rfl⟩ := h.exists hC
    refine ⟨c, mem_minimalL.2 ⟨hc, fun d hd hsub => ?_⟩, rfl⟩
    have := hmin (setOf n d) (h.mem hd) ((setOf_subset_iff (h.canon hd)).2 hsub)
    exact (setOf_inj (h.canon hd) (h.canon hc)).1 this
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc, hmin⟩ := mem_minimalL.1 hc
    refine ⟨h.mem hc, fun D hD hsub => ?_⟩
    obtain ⟨d, hd, rfl⟩ := h.exists hD
    rw [hmin d hd ((setOf_subset_iff (h.canon hd)).1 hsub)]

/-- The child of a node on the flower of heart `h` in the layer `j`. -/
@[blueprint "uni:tw-branch-l"
  (statement := /-- The list twin of the child $\min(\mathcal G\cup\text{added})$ of a
    branching step: the twin of $\min$ applied to $N$ followed by the added sets. -/)]
def branchL (N : RawCNF) (j : ℕ) (h : List (ℕ × Bool)) (b : Bool) : RawCNF :=
  minimalL (N ++ addedL N j h b)

/-- **The twin of a branching step represents the library's child.** -/
@[blueprint "uni:tw-branch-l-rep"
  (statement := /-- If $N$ represents $\mathcal G$ and $h$ is canonical with set of literals
    $H$, then the list twin of the child in direction $b$ represents the library's child
    $\min(\mathcal G\cup\text{added}(\mathcal G,j,H,b))$. -/)]
theorem Rep.branchL {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (hN : Rep n N G) {j : ℕ}
    {h : List (ℕ × Bool)} (hh : IsCanon n h) (b : Bool) :
    Rep n (branchL N j h b) (branch G j (setOf n h) b) :=
  (hN.2.append (hN.addedL hh b)).minimalL

/-- Every clause of a child is a clause of the node or an added set (as lists). -/
@[blueprint "uni:tw-branch-l-subset"
  (statement := /-- Every clause of the twin of a child is a clause of the node or an added set.
    -/)]
theorem branchL_subset (N : RawCNF) (j : ℕ) (h : List (ℕ × Bool)) (b : Bool) :
    branchL N j h b ⊆ N ++ addedL N j h b :=
  minimalL_subset _

end Node

/-! ### Flowers and the first flower -/

section Flower

variable {n : ℕ}

@[blueprint "uni:tw-mem-inf-id"
  (statement := /-- A literal is in the intersection of a family of sets iff it is in every member.
    -/)]
theorem mem_inf_id {L : Type*} [DecidableEq L] [Fintype L] {T : Finset (Finset L)} {x : L} :
    x ∈ T.inf id ↔ ∀ C ∈ T, x ∈ C := by
  rw [← Finset.singleton_subset_iff, Finset.le_inf_iff]
  simp

/-- The intersection test of a flower on lists: every literal of the first clause that lies in
all clauses lies in `h` (false on the empty list, where the theta test fails anyway). -/
@[blueprint "uni:tw-inter-ok"
  (statement := /-- For a nonempty list of clauses $c_0,c_1,\dots$ and a clause $h$: every
    literal of $c_0$ that occurs in all $c_i$ occurs in $h$; false on the empty list. -/)]
def interOk (h : List (ℕ × Bool)) : RawCNF → Bool
  | [] => false
  | c :: F => c.all fun l => !((c :: F).all fun c' => decide (l ∈ c')) || decide (l ∈ h)

/-- The flower test on lists. -/
@[blueprint "uni:tw-is-flower-l"
  (statement := /-- The list twin of the flower test: $1\le i<j$, $h$ has $j-i$ literals, the
    list twin of $\mathcal G^{(j)}_h$ has at least $\theta_i$ clauses, and every literal common
    to all of them is a literal of $h$. -/)]
def isFlowerL (α : ℕ) (N : RawCNF) (j i : ℕ) (h : List (ℕ × Bool)) : Bool :=
  decide (1 ≤ i) && decide (i < j) && decide (h.length = j - i) &&
    decide (theta α i ≤ (famL N j h).length) && interOk h (famL N j h)

@[blueprint "uni:tw-rep-is-flower-l-iff"
  (statement := /-- If $\alpha\ge1$, $N$ represents $\mathcal G$ and $h$ is canonical, the flower
    test on lists holds iff the set of $h$ is a flower of type $(j,i)$ of $\mathcal G$. -/)]
theorem Rep.isFlowerL_iff {α : ℕ} (hα : 1 ≤ α) {N : RawCNF}
    {G : Finset (Finset (Lex (Lit n)))} (hN : Rep n N G) {j i : ℕ} {h : List (ℕ × Bool)}
    (hh : IsCanon n h) : isFlowerL α N j i h = true ↔ IsFlower α G j i (setOf n h) := by
  have hF := hN.famL (j := j) hh
  have hcard := hF.card
  simp only [isFlowerL, Bool.and_eq_true, decide_eq_true_eq, IsFlower, card_setOf hh, ← hcard,
    and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hθ, hint⟩
    refine ⟨hθ, ?_⟩
    obtain ⟨c₀, F, hcF⟩ : ∃ c₀ F, RawTree.famL N j h = c₀ :: F := by
      cases hc : RawTree.famL N j h with
      | nil => rw [hc] at hint; simp [interOk] at hint
      | cons c₀ F => exact ⟨c₀, F, rfl⟩
    rw [hcF] at hint hF
    simp only [interOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hint
    refine Finset.Subset.antisymm (fun x hx => ?_) (subset_inf_fam G j (setOf n h))
    rw [mem_inf_id] at hx
    have hx₀ : rawLit x ∈ c₀ := mem_setOf.1 (hx _ (hF.2.mem List.mem_cons_self))
    rcases hint (rawLit x) hx₀ with hn | hh'
    · rw [← Bool.not_eq_true, List.all_eq_true] at hn
      exact absurd (fun c hc => decide_eq_true (mem_setOf.1 (hx _ (hF.2.mem hc)))) hn
    · exact mem_setOf.2 hh'
  · rintro ⟨hθ, hinf⟩
    refine ⟨hθ, ?_⟩
    have hpos : 0 < (fam G j (setOf n h)).card := lt_of_lt_of_le (theta_pos hα i) hθ
    obtain ⟨c₀, F, hcF⟩ : ∃ c₀ F, RawTree.famL N j h = c₀ :: F := by
      cases hc : RawTree.famL N j h with
      | nil => rw [hcard, hc] at hpos; simp at hpos
      | cons c₀ F => exact ⟨c₀, F, rfl⟩
    rw [hcF] at hF ⊢
    unfold interOk
    rw [List.all_eq_true]
    intro l hl
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases hall : ∀ c' ∈ c₀ :: F, l ∈ c'
    · refine Or.inr ?_
      obtain ⟨x, -, rfl⟩ := (hF.2.canon List.mem_cons_self).mem_iff.1 hl
      refine mem_setOf.1 ?_
      rw [← hinf, mem_inf_id]
      intro C hC
      obtain ⟨c, hc, rfl⟩ := hF.2.exists hC
      exact mem_setOf.2 (hall c hc)
    · refine Or.inl ?_
      rw [← Bool.not_eq_true, List.all_eq_true]
      exact fun h' => hall fun c hc => of_decide_eq_true (h' c hc)

/-- The candidate hearts of type `(j, i)`: the canonical forms of the sublists of length
`j - i` of the clauses of length `j`. -/
@[blueprint "uni:tw-cand-l"
  (statement := /-- The candidate hearts of type $(j,i)$: the canonical forms of the sublists
    with $j-i$ literals of the clauses of $N$ with $j$ literals. Every flower of type $(j,i)$
    is among them (its heart lies in a clause of the flower). -/)]
def candL (n : ℕ) (N : RawCNF) (j i : ℕ) : List (List (ℕ × Bool)) :=
  (N.filter fun c => decide (c.length = j)).flatMap fun c => (c.sublistsLen (j - i)).map (canon n)

/-- The hearts of type `(j, i)` on lists. -/
@[blueprint "uni:tw-hearts-l"
  (statement := /-- The list twin of the set of hearts of type $(j,i)$: the candidate hearts
    that pass the flower test. -/)]
def heartsL (n α : ℕ) (N : RawCNF) (j i : ℕ) : List (List (ℕ × Bool)) :=
  (candL n N j i).filter (isFlowerL α N j i)

@[blueprint "uni:tw-cand-l-is-canon"
  (statement := /-- Every candidate heart is canonical. -/)]
theorem isCanon_of_mem_candL {N : RawCNF} {j i : ℕ} {h : List (ℕ × Bool)}
    (hh : h ∈ candL n N j i) : IsCanon n h := by
  simp only [candL, List.mem_flatMap, List.mem_map] at hh
  obtain ⟨_, _, s, _, rfl⟩ := hh
  exact isCanon_canon n s

/-- **The hearts on lists cover the library's hearts.** -/
@[blueprint "uni:tw-hearts-l-rep"
  (statement := /-- If $\alpha\ge1$ and $N$ represents $\mathcal G$, the list twin of the
    hearts of type $(j,i)$ covers the set of hearts of type $(j,i)$ of $\mathcal G$. -/)]
theorem Rep.heartsL {α : ℕ} (hα : 1 ≤ α) {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))}
    (hN : Rep n N G) (j i : ℕ) : RepS n (heartsL n α N j i) (hearts α G j i) := by
  refine ⟨fun h hh => isCanon_of_mem_candL (List.mem_filter.1 hh).1, fun H => ?_⟩
  rw [mem_hearts]
  constructor
  · intro hfl
    obtain ⟨C, hC⟩ := fam_nonempty_of_isFlower hα hfl
    obtain ⟨hCG, hCj, hHC⟩ := mem_fam.1 hC
    obtain ⟨c, hc, rfl⟩ := hN.2.exists hCG
    have hcc := hN.2.canon hc
    let s := c.filter fun l => decide (l ∈ listOf H)
    have hsH : setOf n s = H := by
      ext x
      simp only [s, mem_setOf, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨-, hx⟩
        rw [← setOf_listOf H]
        exact mem_setOf.2 hx
      · intro hx
        refine ⟨mem_setOf.1 (hHC hx), ?_⟩
        rw [← mem_setOf, setOf_listOf]
        exact hx
    have hscan : IsCanon n s := hcc.filter _
    have hslen : s.length = j - i := by
      rw [← card_setOf hscan, hsH, hfl.2.2.1]
    have hmem : canon n s ∈ candL n N j i := by
      simp only [candL, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map]
      refine ⟨c, ⟨hc, ?_⟩, s, List.mem_sublistsLen.2 ⟨List.filter_sublist, hslen⟩, rfl⟩
      rw [← card_setOf hcc, hCj]
    refine ⟨canon n s, List.mem_filter.2 ⟨hmem, ?_⟩, by rw [hscan, hsH]⟩
    rw [hN.isFlowerL_iff hα (isCanon_canon n s), hscan, hsH]
    exact hfl
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨hc, hfl⟩ := List.mem_filter.1 hh
    exact (hN.isFlowerL_iff hα (isCanon_of_mem_candL hc)).1 hfl

/-- The colexicographic order on canonical clauses: `h < b` iff some literal of `b` outside
`h` is above every literal of `h` outside `b`. -/
@[blueprint "uni:tw-colex-lt-l"
  (statement := /-- The colexicographic comparison of two raw clauses: $h<b$ iff some literal
    $a$ of $b$ that is not in $h$ is above every literal of $h$ that is not in $b$. -/)]
def colexLtL (h b : List (ℕ × Bool)) : Bool :=
  b.any fun a => decide (a ∉ h) && h.all fun x => decide (x ∈ b) || rawLt x a

@[blueprint "uni:tw-colex-lt-l-iff"
  (statement := /-- For canonical clauses, the colexicographic comparison on lists is the
    colexicographic order of their sets. -/)]
theorem colexLtL_iff {h b : List (ℕ × Bool)} (hh : IsCanon n h) (hb : IsCanon n b) :
    colexLtL h b = true ↔ toColex (setOf n h) < toColex (setOf n b) := by
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  simp only [colexLtL, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true]
  constructor
  · rintro ⟨a, ha, hah, hall⟩
    obtain ⟨y, hy, rfl⟩ := hb.mem_iff.1 ha
    refine ⟨y, hy, fun hy' => hah (mem_setOf.1 hy'), fun x hx hxb => ?_⟩
    rcases hall (rawLit x) (mem_setOf.1 hx) with h1 | h1
    · exact absurd (mem_setOf.2 h1) hxb
    · exact (rawLt_iff x y).1 h1
  · rintro ⟨y, hy, hyh, hall⟩
    refine ⟨rawLit y, mem_setOf.1 hy, fun h' => hyh (mem_setOf.2 h'), fun l hl => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hh.mem_iff.1 hl
    by_cases hxb : rawLit x ∈ b
    · exact Or.inl hxb
    · exact Or.inr ((rawLt_iff x y).2 (hall x hx fun h' => hxb (mem_setOf.1 h')))

/-- The colexicographic minimum of a nonempty list of clauses (the first one among equal
ones); `none` for the empty list. -/
@[blueprint "uni:tw-pick-heart-l"
  (statement := /-- The list twin of the tie-breaking rule: the least clause of a list in the
    colexicographic order (scanning the list), nothing for the empty list. -/)]
def pickHeartL : List (List (ℕ × Bool)) → Option (List (ℕ × Bool))
  | [] => none
  | h :: t => some (t.foldl (fun m g => if colexLtL g m then g else m) h)

@[blueprint "uni:tw-foldl-colex-spec"
  (statement := /-- The scan for the colexicographic minimum returns a member of the list whose set
    is at most the set of every member. -/)]
theorem foldl_colex_spec {s : List (List (ℕ × Bool))} (hs : ∀ g ∈ s, IsCanon n g) :
    ∀ (t : List (List (ℕ × Bool))) (m : List (ℕ × Bool)), (∀ g ∈ t, g ∈ s) → m ∈ s →
      t.foldl (fun m g => if colexLtL g m then g else m) m ∈ s ∧
        ∀ g ∈ m :: t, toColex (setOf n (t.foldl (fun m g => if colexLtL g m then g else m) m)) ≤
          toColex (setOf n g) := by
  intro t
  induction t with
  | nil => intro m _ hm; exact ⟨hm, fun g hg => by rw [List.mem_singleton.1 hg]; rfl⟩
  | cons g t ih =>
    intro m ht hm
    have hg := ht g List.mem_cons_self
    rw [List.foldl_cons]
    by_cases hlt : colexLtL g m = true
    · simp only [hlt, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih g (fun g' hg' => ht g' (List.mem_cons_of_mem _ hg')) hg
      refine ⟨h1, fun g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact (h2 g List.mem_cons_self).trans
          ((colexLtL_iff (hs g hg) (hs g' hm)).1 hlt).le
      · exact h2 g' hg'
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih m (fun g' hg' => ht g' (List.mem_cons_of_mem _ hg')) hm
      refine ⟨h1, fun g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact h2 g' List.mem_cons_self
      · rcases List.mem_cons.1 hg' with rfl | hg'
        · refine (h2 m List.mem_cons_self).trans (not_lt.1 fun h' => hlt ?_)
          exact (colexLtL_iff (hs g' hg) (hs m hm)).2 h'
        · exact h2 g' (List.mem_cons_of_mem _ hg')

/-- **The twin of the tie-breaking rule.** -/
@[blueprint "uni:tw-pick-heart-l-rep"
  (statement := /-- If a list $s$ of canonical clauses covers a set $S$ of hearts, the set of
    literals of the colexicographic minimum of $s$ is the heart chosen by the tie-breaking
    rule from $S$ (and both are nothing if $S$ is empty). -/)]
theorem RepS.pickHeartL {s : List (List (ℕ × Bool))} {S : Finset (Finset (Lex (Lit n)))}
    (h : RepS n s S) : (pickHeartL s).map (setOf n) = pickHeart S := by
  cases s with
  | nil =>
    have hS : S = ∅ := by
      ext C
      rw [h.2 C]
      simp
    simp [RawTree.pickHeartL, hS, pickHeart]
  | cons g t =>
    have hne : S.Nonempty := ⟨_, h.mem List.mem_cons_self⟩
    obtain ⟨hmem, hmin⟩ := foldl_colex_spec h.1 t g
      (fun g' hg' => List.mem_cons_of_mem _ hg') List.mem_cons_self
    simp only [RawTree.pickHeartL, Option.map_some, pickHeart, hne, ↓reduceDIte, Option.some.injEq]
    set m := t.foldl (fun m g => if colexLtL g m then g else m) g
    have h1 : (S.image toColex).min' (hne.image _) ≤ toColex (setOf n m) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (h.mem hmem))
    have h2 : toColex (setOf n m) ≤ (S.image toColex).min' (hne.image _) := by
      obtain ⟨C, hC, e⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image toColex) (hne.image _))
      obtain ⟨g', hg', rfl⟩ := h.exists hC
      rw [← e]
      exact hmin g' hg'
    rw [← le_antisymm h2 h1, ofColex_toColex]

@[blueprint "uni:tw-least-sat-congr"
  (statement := /-- The search for the least $j<m$ with $p(j)$ depends only on the predicate up to
    equivalence. -/)]
theorem leastSat_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ j, p j ↔ q j) : ∀ m, leastSat p m = leastSat q m
  | 0 => rfl
  | m + 1 => by
    simp only [leastSat, leastSat_congr h m]
    by_cases hm : q m
    · simp [hm, (h m).2 hm]
    · simp [hm, mt (h m).1 hm]

/-- The first flower on lists: the least `j ≤ k` with a heart, the least `i < j`, the
colexicographic least heart. -/
@[blueprint "uni:tw-first-flower-l"
  (statement := /-- The list twin of the first flower: the least $j\le k$ for which some
    $i<j$ has a heart of type $(j,i)$, the least such $i$, and the colexicographic least
    heart of type $(j,i)$ (as a canonical clause); nothing if there is none. -/)]
def firstFlowerL (n k α : ℕ) (N : RawCNF) : Option (ℕ × ℕ × List (ℕ × Bool)) :=
  (leastSat (fun j => ∃ i < j, heartsL n α N j i ≠ []) (k + 1)).bind fun j =>
    (leastSat (fun i => heartsL n α N j i ≠ []) j).bind fun i =>
      (pickHeartL (heartsL n α N j i)).map fun h => (j, i, h)

/-- **The twin of the first flower.** The library's first flower of `G` is the first flower on
lists of `N` with the heart replaced by its set of literals. -/
@[blueprint "uni:tw-first-flower-l-rep"
  (statement := /-- If $\alpha\ge1$ and $N$ represents $\mathcal G$: the first flower of
    $\mathcal G$ is the first flower on lists of $N$ with its heart $h$ replaced by the set of
    literals of $h$ (and both are nothing if $\mathcal G$ is a leaf). -/)]
theorem Rep.firstFlowerL {α : ℕ} (hα : 1 ≤ α) {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))}
    (hN : Rep n N G) (k : ℕ) :
    (firstFlowerL n k α N).map (fun t => (t.1, t.2.1, setOf n t.2.2)) = firstFlower k α G := by
  have hne : ∀ j i, RawTree.heartsL n α N j i ≠ [] ↔ (hearts α G j i).Nonempty := by
    intro j i
    have h := hN.heartsL hα j i
    constructor
    · intro hl
      obtain ⟨g, t, e⟩ := List.exists_cons_of_ne_nil hl
      exact ⟨_, h.mem (e ▸ List.mem_cons_self)⟩
    · rintro ⟨C, hC⟩ hl
      obtain ⟨c, hc, -⟩ := h.exists hC
      rw [hl] at hc
      simp at hc
  unfold RawTree.firstFlowerL firstFlower
  rw [leastSat_congr (q := fun j => ∃ i < j, (hearts α G j i).Nonempty)
    (fun j => exists_congr fun i => and_congr_right fun _ => hne j i)]
  cases (leastSat (fun j => ∃ i < j, (hearts α G j i).Nonempty) (k + 1)) with
  | none => rfl
  | some j =>
    simp only [Option.bind_some]
    rw [leastSat_congr (q := fun i => (hearts α G j i).Nonempty) (fun i => hne j i)]
    cases (leastSat (fun i => (hearts α G j i).Nonempty) j) with
    | none => rfl
    | some i =>
      simp only [Option.bind_some, ← (hN.heartsL hα j i).pickHeartL, Option.map_map]
      rfl

/-- The heart of the first flower on lists is canonical, and the flower test holds. -/
@[blueprint "uni:tw-first-flower-l-spec"
  (statement := /-- If the first flower on lists is $(j,i,h)$, then $j\le k$, $h$ is canonical and
    the flower test holds. -/)]
theorem firstFlowerL_spec {k α : ℕ} {N : RawCNF} {j i : ℕ} {h : List (ℕ × Bool)}
    (hf : firstFlowerL n k α N = some (j, i, h)) :
    j ≤ k ∧ IsCanon n h ∧ isFlowerL α N j i h = true := by
  simp only [RawTree.firstFlowerL, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hf
  obtain ⟨j₀, hj, i₀, -, h₀, hh, rfl, rfl, rfl⟩ := hf
  obtain ⟨hjk, -, -⟩ := leastSat_eq_some hj
  have hmem : h₀ ∈ heartsL n α N j₀ i₀ := by
    cases hs : heartsL n α N j₀ i₀ with
    | nil => rw [hs] at hh; simp [RawTree.pickHeartL] at hh
    | cons g t =>
      rw [hs] at hh
      simp only [RawTree.pickHeartL, Option.some.injEq] at hh
      have hc : ∀ g' ∈ g :: t, IsCanon n g' := fun g' hg' =>
        isCanon_of_mem_candL (List.mem_filter.1 (hs ▸ hg')).1
      rw [← hh]
      exact (foldl_colex_spec hc t g (fun g' hg' => List.mem_cons_of_mem _ hg')
        List.mem_cons_self).1
  obtain ⟨hc, hfl⟩ := List.mem_filter.1 hmem
  exact ⟨by omega, isCanon_of_mem_candL hc, hfl⟩

end Flower

/-! ### Children, runs and the root -/

section Run

variable {n : ℕ}

/-- The child of a node on lists. -/
@[blueprint "uni:tw-child-l"
  (statement := /-- The list twin of the child of a node in direction $b$: the twin of the
    branching step on the first flower on lists; nothing if there is none. -/)]
def childL (n k α : ℕ) (N : RawCNF) (b : Bool) : Option RawCNF :=
  (firstFlowerL n k α N).map fun t => branchL N t.1 t.2.2 b

/-- The node reached by a branch word on lists. -/
@[blueprint "uni:tw-run-l"
  (statement := /-- The list twin of the node reached from $N$ by the branch word $w$. -/)]
def runL (n k α : ℕ) : RawCNF → List Bool → Option RawCNF
  | N, [] => some N
  | N, b :: w => (childL n k α N b).bind fun N' => runL n k α N' w

@[simp, blueprint "uni:tw-run-l-nil"
  (statement := /-- The empty word reaches the node itself. -/)]
theorem runL_nil (k α : ℕ) (N : RawCNF) : runL n k α N [] = some N := rfl

@[blueprint "uni:tw-run-l-cons"
  (statement := /-- At a node with first flower $(j,i,h)$ on lists, the word $b\,w$ reaches the node
    reached by $w$ from the child in direction $b$. -/)]
theorem runL_cons_of_firstFlowerL {k α : ℕ} {N : RawCNF} {j i : ℕ} {h : List (ℕ × Bool)}
    (hf : firstFlowerL n k α N = some (j, i, h)) (b : Bool) (w : List Bool) :
    runL n k α N (b :: w) = runL n k α (branchL N j h b) w := by
  simp [runL, childL, hf]

@[blueprint "uni:tw-run-l-cons-none"
  (statement := /-- At a node without first flower on lists no nonempty word reaches a node. -/)]
theorem runL_cons_of_none {k α : ℕ} {N : RawCNF} (hf : firstFlowerL n k α N = none) (b : Bool)
    (w : List Bool) : runL n k α N (b :: w) = none := by
  simp [runL, childL, hf]

/-- A node on lists has no first flower iff the library's node is a leaf. -/
@[blueprint "uni:tw-rep-first-flower-l-none"
  (statement := /-- If $\alpha\ge1$ and $N$ represents $\mathcal G$, $N$ has no first flower on
    lists iff $\mathcal G$ is a leaf. -/)]
theorem Rep.firstFlowerL_eq_none_iff {k α : ℕ} (hα : 1 ≤ α) {N : RawCNF}
    {G : Finset (Finset (Lex (Lit n)))} (hN : Rep n N G) :
    RawTree.firstFlowerL n k α N = none ↔ IsLeaf k α G := by
  rw [← firstFlower_eq_none_iff, ← hN.firstFlowerL hα k, Option.map_eq_none_iff]

/-- **The twin of the child.** -/
@[blueprint "uni:tw-child-l-rep"
  (statement := /-- If $\alpha\ge1$ and $N$ represents $\mathcal G$, the list twin of the child
    in direction $b$ represents the library's child (and both are nothing at a leaf). -/)]
theorem Rep.childL {k α : ℕ} (hα : 1 ≤ α) {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))}
    (hN : Rep n N G) (b : Bool) : Option.Rel (Rep n) (childL n k α N b) (child k α G b) := by
  unfold RawTree.childL child
  rw [← hN.firstFlowerL hα k]
  cases hf : RawTree.firstFlowerL n k α N with
  | none => exact Option.Rel.none
  | some t =>
    obtain ⟨j, i, h⟩ := t
    exact Option.Rel.some (hN.branchL (firstFlowerL_spec hf).2.1 b)

/-- **The twin of the run.** -/
@[blueprint "uni:tw-run-l-rep"
  (statement := /-- If $\alpha\ge1$ and $N$ represents $\mathcal G$, then for every branch word
    $w$ the list twin of the node reached by $w$ from $N$ represents the library's node reached
    by $w$ from $\mathcal G$ (and both are nothing if $w$ leaves the tree). -/)]
theorem Rep.runL {k α : ℕ} (hα : 1 ≤ α) :
    ∀ (w : List Bool) {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))}, Rep n N G →
      Option.Rel (Rep n) (runL n k α N w) (run k α G w)
  | [], _, _, hN => Option.Rel.some hN
  | b :: w, N, G, hN => by
    have hc := hN.childL (k := k) hα b
    change Option.Rel (Rep n) ((RawTree.childL n k α N b).bind fun N' => RawTree.runL n k α N' w)
      ((child k α G b).bind fun G' => run k α G' w)
    revert hc
    generalize RawTree.childL n k α N b = x
    generalize child k α G b = y
    rintro (⟨h'⟩ | _)
    · exact Rep.runL hα w h'
    · exact Option.Rel.none

/-- The node reached on lists, from the library's node: a word that reaches a node on lists
reaches a represented node of the library. -/
@[blueprint "uni:tw-rep-run-l-some"
  (statement := /-- If $\alpha\ge1$, $N$ represents $\mathcal G$ and $w$ reaches $N'$ on lists, then
    $w$ reaches a node of the library that $N'$ represents. -/)]
theorem Rep.runL_some {k α : ℕ} (hα : 1 ≤ α) {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))}
    (hN : Rep n N G) {w : List Bool} {N' : RawCNF} (h : RawTree.runL n k α N w = some N') :
    ∃ G', run k α G w = some G' ∧ Rep n N' G' := by
  have hr := hN.runL (k := k) hα w
  rw [h] at hr
  revert hr
  generalize run k α G w = y
  rintro ⟨h'⟩
  exact ⟨_, rfl, h'⟩

/-- The root of the tree of a raw CNF: the twin of `minimal (famOfCNF ofLex F)`. -/
@[blueprint "uni:tw-root-l"
  (statement := /-- The root of the tree on lists of a raw CNF $G$ on $n$ variables: the twin
    of $\min$ applied to the canonical forms of the clauses of $G$. -/)]
def rootL (n : ℕ) (G : RawCNF) : RawCNF := minimalL (G.map (canon n))

@[blueprint "uni:tw-set-of-canon-erase"
  (statement := /-- The set of the canonical form of the erasure of a clause $C$ is the set of the
    literals of $C$. -/)]
theorem setOf_canon_erase (C : Clause n) :
    setOf n (canon n (C.map fun l => (l.1.val, l.2))) = (C.map ofLex.symm).toFinset := by
  ext x
  simp only [mem_setOf, mem_canon, rawLit_lt, true_and, List.mem_map, List.mem_toFinset]
  constructor
  · rintro ⟨l, hl, e⟩
    refine ⟨l, hl, ?_⟩
    apply rawLit_injective
    rw [← e]
    rfl
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩

/-- **The twin of the root.** -/
@[blueprint "uni:tw-root-l-rep"
  (statement := /-- For every CNF $F$ on $n$ variables, the root on lists of the erasure of $F$
    represents the root $\min(\mathcal F)$ of the library's tree, $\mathcal F$ the set system
    of $F$ over the literals in lexicographic order. -/)]
theorem rootL_rep (F : CNF n) :
    Rep n (rootL n F.erase) (minimal (famOfCNF (ofLex : Lex (Lit n) ≃ Lit n) F)) := by
  refine RepS.minimalL ⟨fun c hc => ?_, fun C => ?_⟩
  · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
    exact isCanon_canon n c'
  · rw [mem_famOfCNF]
    simp only [CNF.erase, List.map_map, List.mem_map, Function.comp_apply]
    constructor
    · rintro ⟨C₀, hC₀, rfl⟩
      exact ⟨_, ⟨C₀, hC₀, rfl⟩, setOf_canon_erase C₀⟩
    · rintro ⟨_, ⟨C₀, hC₀, rfl⟩, rfl⟩
      exact ⟨C₀, hC₀, (setOf_canon_erase C₀).symm⟩

end Run

/-! ### The CNF of a node -/

section NodeCNF

variable {n : ℕ}

/-- A raw clause as a clause on `n` variables (literals with a variable below `n`). -/
@[blueprint "uni:tw-lift-clause"
  (statement := /-- A raw clause as a clause of a CNF on $n$ variables: its literals with a
    variable below $n$, in their order. -/)]
def liftClause (n : ℕ) (c : List (ℕ × Bool)) : Clause n :=
  c.filterMap fun l => if h : l.1 < n then some (⟨l.1, h⟩, l.2) else none

/-- **The CNF of a node on lists**: the clauses of the list, in the order of the list. -/
@[blueprint "uni:tw-lift-cnf"
  (statement := /-- The CNF on $n$ variables of a list $N$ of raw clauses: its clauses, in the
    order of $N$. For a list that represents a node $\mathcal G$ it is the CNF of $\mathcal G$
    up to the order of the clauses and of the literals in each clause
    (`nodeCNF_erase_perm`). -/)]
def liftCNF (n : ℕ) (N : RawCNF) : CNF n := N.map (liftClause n)

@[blueprint "uni:tw-erase-lift-clause"
  (statement := /-- For a raw clause with variables below $n$, the erasure of its clause on $n$
    variables is the raw clause. -/)]
theorem erase_liftClause {c : List (ℕ × Bool)} (hc : ∀ l ∈ c, l.1 < n) :
    (liftClause n c).map (fun l => (l.1.val, l.2)) = c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hl := hc l List.mem_cons_self
    simp only [liftClause, List.filterMap_cons, hl, ↓reduceDIte, List.map_cons]
    exact congrArg _ (ih fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))

@[blueprint "uni:tw-erase-lift-cnf"
  (statement := /-- For a list of canonical clauses, the erasure of its CNF on $n$ variables is the
    list. -/)]
theorem erase_liftCNF {N : RawCNF} (hN : ∀ c ∈ N, IsCanon n c) : (liftCNF n N).erase = N := by
  unfold CNF.erase liftCNF
  rw [List.map_map]
  refine (List.map_congr_left fun c hc => ?_).trans (List.map_id N)
  exact erase_liftClause fun l hl => (hN c hc).lt hl

@[blueprint "uni:tw-length-lift-clause"
  (statement := /-- For a raw clause with variables below $n$, its clause on $n$ variables has as
    many literals. -/)]
theorem length_liftClause {c : List (ℕ × Bool)} (hc : ∀ l ∈ c, l.1 < n) :
    (liftClause n c).length = c.length := by
  rw [← erase_liftClause hc, List.length_map, erase_liftClause hc]

@[blueprint "uni:tw-eval-lift-clause"
  (statement := /-- An assignment satisfies the clause of a canonical raw clause $c$ iff it makes a
    literal of the set of $c$ true. -/)]
theorem eval_liftClause {c : List (ℕ × Bool)} (hc : IsCanon n c) (σ : Fin n → Bool) :
    Clause.eval σ (liftClause n c) = true ↔ ∃ x ∈ setOf n c, Lit.eval σ (ofLex x) = true := by
  simp only [Clause.eval, List.any_eq_true, liftClause, List.mem_filterMap, mem_setOf]
  constructor
  · rintro ⟨y, ⟨l, hl, hy⟩, he⟩
    have hl' := hc.lt hl
    simp only [hl', ↓reduceDIte, Option.some.injEq] at hy
    subst hy
    exact ⟨toLex (⟨l.1, hl'⟩, l.2), hl, he⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨ofLex x, ⟨rawLit x, hx, ?_⟩, he⟩
    simp only [rawLit, (ofLex x).1.isLt, ↓reduceDIte]

/-- A list that covers a node is satisfied by an assignment iff the node is (as a set system). -/
@[blueprint "uni:tw-rep-s-eval-lift-cnf"
  (statement := /-- If $N$ covers $\mathcal G$, an assignment satisfies the CNF of $N$ iff the
    induced predicate on literals satisfies $\mathcal G$. -/)]
theorem RepS.eval_liftCNF {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (hN : RepS n N G)
    (σ : Fin n → Bool) :
    (liftCNF n N).eval σ = true ↔ Sat (litSat (ofLex : Lex (Lit n) ≃ Lit n) σ) G := by
  rw [CNF.eval_eq_true_iff]
  simp only [liftCNF, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h C hC
    obtain ⟨c, hc, rfl⟩ := hN.exists hC
    obtain ⟨l, hl, he⟩ := h c hc
    obtain ⟨x, hx, hxe⟩ := (eval_liftClause (hN.canon hc) σ).1
      (List.any_eq_true.2 ⟨l, hl, (Lit.eval_eq_true_iff σ l).2 he⟩)
    exact ⟨x, hx, hxe⟩
  · intro h c hc
    obtain ⟨x, hx, hxe⟩ := h _ (hN.mem hc)
    obtain ⟨l, hl, he⟩ := List.any_eq_true.1 ((eval_liftClause (hN.canon hc) σ).2 ⟨x, hx, hxe⟩)
    exact ⟨l, hl, (Lit.eval_eq_true_iff σ l).1 he⟩

/-- The sizes of the CNF of a node on lists are those of the node. -/
@[blueprint "uni:tw-rep-lift-cnf-bounds"
  (statement := /-- If $N$ represents $\mathcal G$ and the members of $\mathcal G$ have at most $k$
    elements, the CNF of $N$ has width at most $k$, $|\mathcal G|$ clauses and at most $|\mathcal
    G|\,k$ literal occurrences. -/)]
theorem Rep.liftCNF_bounds {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))} (hN : Rep n N G)
    {k : ℕ} (hk : ∀ C ∈ G, C.card ≤ k) :
    (liftCNF n N).width ≤ k ∧ (liftCNF n N).length = G.card ∧
      (liftCNF n N).numLits ≤ G.card * k := by
  have hlen : ∀ c ∈ N, (liftClause n c).length ≤ k := fun c hc => by
    rw [length_liftClause fun l hl => (hN.2.canon hc).lt hl, ← card_setOf (hN.2.canon hc)]
    exact hk _ (hN.2.mem hc)
  have hw : (liftCNF n N).width ≤ k := by
    rw [CNF.width_le_iff]
    intro D hD
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hD
    exact hlen c hc
  refine ⟨hw, by rw [liftCNF, List.length_map, hN.card], ?_⟩
  have h1 : ∀ x ∈ (liftCNF n N).map Clause.width, x ≤ k := by
    intro x hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hx
    exact (CNF.width_le_iff _ _).1 hw D hD
  have h2 := List.sum_le_length_nsmul _ k h1
  rw [List.length_map, smul_eq_mul] at h2
  rw [CNF.numLits]
  rw [liftCNF, List.length_map, ← hN.card] at h2
  exact h2

/-- **The CNF of a node on lists is the library's CNF of the node up to order**: after putting
every clause of the erased `nodeCNF` into canonical form, the two lists of clauses are
permutations of each other. The library orders clauses and literals by `Finset.toList`. -/
@[blueprint "uni:tw-node-cnf-erase-perm"
  (statement := /-- If $N$ represents $\mathcal G$, then $N$ is a permutation of the list of the
    canonical forms of the clauses of the erased CNF of $\mathcal G$ (the library's CNF of a
    node, whose clauses and literals are in the order of a choice). -/)]
theorem Rep.nodeCNF_erase_perm {N : RawCNF} {G : Finset (Finset (Lex (Lit n)))}
    (hN : Rep n N G) :
    ((nodeCNF (ofLex : Lex (Lit n) ≃ Lit n) G).erase.map (canon n)).Perm N := by
  have e : (nodeCNF (ofLex : Lex (Lit n) ≃ Lit n) G).erase.map (canon n) = G.toList.map listOf := by
    simp only [nodeCNF, CNF.erase, List.map_map]
    refine List.map_congr_left fun C _ => ?_
    refine (isCanon_canon n _).eq (isCanon_listOf C) fun l => ?_
    simp only [Function.comp_apply, clauseOf, List.map_map, mem_canon, List.mem_map,
      Finset.mem_toList, listOf, List.mem_filter, mem_univLits, decide_eq_true_eq,
      Finset.mem_image]
    constructor
    · rintro ⟨hl, x, hx, rfl⟩
      exact ⟨hl, x, hx, rfl⟩
    · rintro ⟨hl, x, hx, rfl⟩
      exact ⟨hl, x, hx, rfl⟩
  rw [e]
  refine (List.perm_ext_iff_of_nodup ?_ hN.1).2 fun c => ?_
  · refine (List.nodup_map_iff_inj_on (Finset.nodup_toList G)).2 fun C _ C' _ h => ?_
    rw [← setOf_listOf C, h, setOf_listOf]
  · simp only [List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hN.2.exists hC
      rwa [listOf_setOf (hN.2.canon hc)]
    · intro hc
      exact ⟨_, hN.2.mem hc, listOf_setOf (hN.2.canon hc)⟩

end NodeCNF

/-! ### The generator of the tree on list nodes -/

section Gen

variable {n : ℕ}

/-- The step of the tree on lists: the datum `(N, j, h)` of the first flower and the heart child
and the petal child. -/
@[blueprint "uni:tw-flower-step-l"
  (statement := /-- The list twin of the step of the branching tree at a node $N$: nothing if
    there is no first flower on lists; otherwise, for the first flower $(j,i,h)$, the datum
    $(N,j,h)$, the twin of the heart child and the twin of the petal child. -/)]
def flowerStepL (n k α : ℕ) (N : RawCNF) :
    Option ((RawCNF × ℕ × List (ℕ × Bool)) × RawCNF × RawCNF) :=
  (firstFlowerL n k α N).map fun t =>
    ((N, t.1, t.2.2), branchL N t.1 t.2.2 false, branchL N t.1 t.2.2 true)

/-- The pairs (petal, clause) of a flower on lists. -/
@[blueprint "uni:tw-petal-pairs-l"
  (statement := /-- The list twin of the pairs (petal, clause) of a flower: for every clause $c$
    of the twin of $\mathcal G^{(j)}_h$, the clause $c$ with the literals of $h$ removed, and
    $c$. -/)]
def petalPairsL (N : RawCNF) (j : ℕ) (h : List (ℕ × Bool)) :
    List (List (ℕ × Bool) × List (ℕ × Bool)) :=
  (famL N j h).map fun c => (c.filter fun l => decide (l ∉ h), c)

/-- The generator of one node on lists: the pilot's generator of one node on the heart, the
pairs (petal, clause) and the clause formulas of the node and of its two children. -/
@[blueprint "uni:tw-node-gen-l"
  (statement := /-- The generator of one node on lists, for the datum $(N,j,h)$: the generator of
    one node of the pilot applied to the heart $h$, the pairs (petal, clause), the clause
    formulas of $N$ and of the twins of its two children, and the lines of the two children. -/)]
def nodeGenL (d : RawCNF × ℕ × List (ℕ × Bool)) (π₀ π₁ : PTK.Derivation ℕ) :
    PTK.Derivation ℕ :=
  PTK.branchNode.gen d.2.2 (petalPairsL d.1 d.2.1 d.2.2) (d.1.map Formula.clause)
    ((branchL d.1 d.2.1 d.2.2 false).map Formula.clause)
    ((branchL d.1 d.2.1 d.2.2 true).map Formula.clause) π₀ π₁

/-- **The generator of the tree on list nodes**, relative to a generator `leaf` of the leaves. -/
@[blueprint "uni:tw-tree-gen-l"
  (statement := /-- The generator of the branching tree on list nodes over the variables
    $\mathbb N$, relative to a list-valued function $\mathrm{leaf}$ of the leaves: the generic
    generator of a branching tree for the step on lists and the generator of one node on
    lists. -/)]
def treeGenL (n k α : ℕ) (leaf : RawCNF → PTK.Derivation ℕ) (fuel : ℕ) (N : RawCNF) :
    PTK.Derivation ℕ :=
  treeGen (flowerStepL n k α) nodeGenL leaf fuel N

@[blueprint "uni:tw-flower-step-l-none"
  (statement := /-- Without first flower on lists the step on lists is nothing. -/)]
theorem flowerStepL_eq_none {k α : ℕ} {N : RawCNF} (h : firstFlowerL n k α N = none) :
    flowerStepL n k α N = none := by
  simp [flowerStepL, h]

@[blueprint "uni:tw-flower-step-l-some"
  (statement := /-- With first flower $(j,i,h)$ on lists the step on lists is the datum $(N,j,h)$
    and the twins of the two children. -/)]
theorem flowerStepL_eq_some {k α : ℕ} {N : RawCNF} {j i : ℕ} {h : List (ℕ × Bool)}
    (hf : firstFlowerL n k α N = some (j, i, h)) :
    flowerStepL n k α N = some ((N, j, h), branchL N j h false, branchL N j h true) := by
  simp [flowerStepL, hf]

@[blueprint "uni:tw-depth-list-map-clause-le"
  (statement := /-- The clause formulas of a list of clauses have depth at most $2$. -/)]
theorem depthList_map_clause_le (N : RawCNF) : depthList (N.map Formula.clause) ≤ 2 := by
  rw [depthList_le_iff]
  intro A hA
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hA
  exact Formula.depth_clause_le c

/-- **The tree induction on list nodes, as a generator** (the realized form of
`Sparsification.derives_node_of_leaves` for the list twin of the tree). If every node at depth
at least `fuel` below `N` is a leaf and `leaf` realizes the antecedent form of the clause
formulas at every leaf below `N`, the generator of the tree realizes the antecedent form of the
clause formulas of `N`. Nothing is assumed of the order of the lists: the node step uses list
inclusion only. -/
@[blueprint "uni:tw-realizes-tree-l"
  (statement := /-- \emph{The tree induction on list nodes.} Let $d\ge2$ and let $N$ be a list
    of raw clauses such that every node on lists below $N$ reached by a word of length at
    least $f$ is a leaf (has no first flower on lists). If for every leaf $N'$ below $N$ the
    list $\mathrm{leaf}(N')$ realizes $\mathsf{PTK}[d,s']\vdash_{\mathcal H}\Gamma_{N'}
    \Rightarrow$ for some $s'$ ($\Gamma_{N'}$ the clause formulas of $N'$), then the generator
    of the tree on list nodes relative to $\mathrm{leaf}$, to depth $f$, realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma_N\Rightarrow$ for some $s$. -/)]
theorem Realizes.treeL {k α d : ℕ} {hyps : Set (Sequent ℕ)} (hd : 2 ≤ d)
    (leaf : RawCNF → PTK.Derivation ℕ) :
    ∀ (fuel : ℕ) (N : RawCNF),
      (∀ w N', runL n k α N w = some N' → fuel ≤ w.length → firstFlowerL n k α N' = none) →
      (∀ w N', runL n k α N w = some N' → firstFlowerL n k α N' = none →
        ∃ s, PTK.Realizes (leaf N') hyps d s (N'.map Formula.clause ⟹ [])) →
      ∃ s, PTK.Realizes (treeGenL n k α leaf fuel N) hyps d s (N.map Formula.clause ⟹ []) := by
  intro fuel
  /- Step 1: recursion on the fuel. -/
  induction fuel with
  | zero =>
    intro N hfuel hleaf
    exact hleaf [] N rfl (hfuel [] N rfl le_rfl)
  | succ fuel ih =>
    intro N hfuel hleaf
    cases hf : firstFlowerL n k α N with
    | none =>
      /- Step 2: a node without a first flower: the leaf generator. -/
      rw [treeGenL, treeGen_succ_none (flowerStepL_eq_none hf)]
      exact hleaf [] N rfl hf
    | some t =>
      obtain ⟨j, i, h⟩ := t
      obtain ⟨hjk, -, hfl⟩ := firstFlowerL_spec hf
      simp only [isFlowerL, Bool.and_eq_true, decide_eq_true_eq] at hfl
      obtain ⟨⟨⟨⟨-, hij⟩, hhlen⟩, -⟩, -⟩ := hfl
      /- Step 3: the two children, by recursion. -/
      have key : ∀ b, ∃ s, PTK.Realizes (treeGenL n k α leaf fuel (branchL N j h b)) hyps d s
          ((branchL N j h b).map Formula.clause ⟹ []) := by
        intro b
        refine ih _ (fun w N' hr hl => ?_) (fun w N' hr hl => ?_)
        · exact hfuel (b :: w) N' (by rw [runL_cons_of_firstFlowerL hf]; exact hr)
            (by simp only [List.length_cons]; omega)
        · exact hleaf (b :: w) N' (by rw [runL_cons_of_firstFlowerL hf]; exact hr) hl
      obtain ⟨s₀, h₀⟩ := key false
      obtain ⟨s₁, h₁⟩ := key true
      /- Step 4: the hypotheses of the node step hold for the lists themselves: the children
      are sublists of the node with the added sets, the petals lie in their clauses. -/
      have hC : ∀ PC ∈ petalPairsL N j h, Formula.clause PC.2 ∈ N.map Formula.clause ∧
          PC.2 ⊆ h ++ PC.1 := by
        intro PC hPC
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hPC
        refine ⟨List.mem_map_of_mem (mem_famL.1 hc).1, fun l hl => ?_⟩
        by_cases hlh : l ∈ h
        · exact List.mem_append_left _ hlh
        · exact List.mem_append_right _ (List.mem_filter.2 ⟨hl, decide_eq_true hlh⟩)
      have hΓ₀ : (branchL N j h false).map Formula.clause ⊆
          Formula.clause h :: N.map Formula.clause := by
        intro A hA
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hA
        rcases List.mem_append.1 (branchL_subset N j h false hc) with hc | hc
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
        · simp only [addedL, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
          rw [hc]
          exact List.mem_cons_self
      have hΓ₁ : (branchL N j h true).map Formula.clause ⊆
          ((petalPairsL N j h).map fun PC => Formula.clause PC.1) ++ N.map Formula.clause := by
        intro A hA
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hA
        rcases List.mem_append.1 (branchL_subset N j h true hc) with hc | hc
        · exact List.mem_append_right _ (List.mem_map_of_mem hc)
        · simp only [addedL, ↓reduceIte, List.mem_map] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          refine List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map_of_mem hc', rfl⟩)
      have hk : h.length ≤ k := by omega
      have hPk : ∀ PC ∈ petalPairsL N j h, PC.1.length ≤ k := by
        intro PC hPC
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hPC
        exact (List.length_filter_le _ _).trans (by rw [(mem_famL.1 hc).2.1]; exact hjk)
      /- Step 5: the generator of one node. -/
      have hstep := PTK.Realizes.branch_node hC h₀ hΓ₀ h₁ hΓ₁ hk hPk hd
        ((depthList_map_clause_le N).trans hd)
      rw [treeGenL, treeGen_succ_some (flowerStepL_eq_some hf)]
      exact ⟨_, hstep⟩

end Gen

/-! ### Depth of the tree and the number of its leaves -/

section Depth

variable {L : Type*} [Fintype L] [LinearOrder L]

/-- Every node of the library's tree lies at a depth smaller than the number of leaves below
the starting node: along the path, each sibling contributes a leaf of its own. -/
@[blueprint "uni:tw-depth-lt-leaves"
  (statement := /-- Let $\alpha\ge1$ and $\mathcal G$ an antichain. For every branch word $w$
    that reaches a node from $\mathcal G$ there is a finite set of at least $|w|+1$ branch
    words from $\mathcal G$ to leaves. -/)]
theorem exists_leafWords_card_of_run {k α : ℕ} (hα : 1 ≤ α) :
    ∀ (w : List Bool) (G G' : Finset (Finset L)), Reduced G → run k α G w = some G' →
      ∃ W : Finset (List Bool), (∀ v ∈ W, ∃ G'', run k α G v = some G'' ∧ IsLeaf k α G'') ∧
        w.length + 1 ≤ W.card
  | [], G, _, hG, _ => by
    obtain ⟨v, G'', hv, hl, -⟩ := exists_leaf (k := k) hα (fun _ => True) _ G rfl hG
    exact ⟨{v}, fun v' hv' => by rw [Finset.mem_singleton.1 hv']; exact ⟨G'', hv, hl⟩, by simp⟩
  | b :: w, G, G', hG, hrun => by
    cases hfl : firstFlower k α G with
    | none => rw [run_cons_of_isLeaf (firstFlower_eq_none_iff.1 hfl)] at hrun; simp at hrun
    | some fl =>
      obtain ⟨j, i, H⟩ := fl
      rw [run_cons_of_firstFlower hfl] at hrun
      obtain ⟨W, hW, hcard⟩ := exists_leafWords_card_of_run hα w _ _ (reduced_minimal _) hrun
      obtain ⟨v, G'', hv, hl, -⟩ := exists_leaf (k := k) hα (fun _ => True) _
        (branch G j H (!b)) rfl (reduced_minimal _)
      refine ⟨insert ((!b) :: v) (W.image (List.cons b)), fun v' hv' => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hv' with rfl | hv'
        · exact ⟨G'', by rw [run_cons_of_firstFlower hfl]; exact hv, hl⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
          obtain ⟨G₂, h₂, h₂l⟩ := hW u hu
          exact ⟨G₂, by rw [run_cons_of_firstFlower hfl]; exact h₂, h₂l⟩
      · have hnot : (!b) :: v ∉ W.image (List.cons b) := by
          intro h'
          obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h'
          cases b <;> simp at hu
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _
          List.cons_injective, List.length_cons]
        omega

/-- **Every node of the tree of `F` lies at a depth smaller than the number of leaves.** -/
@[blueprint "uni:tw-length-lt-ncard"
  (statement := /-- Let $\alpha\ge1$. If the tree $\mathcal T(F,\alpha)$ has finitely many
    leaves, every branch word that reaches a node of the tree is shorter than the number of
    leaves. -/)]
theorem length_lt_ncard_leafWords {k α : ℕ} (hα : 1 ≤ α) {F : Finset (Finset L)}
    (hfin : (leafWords k α F).Finite) {w : List Bool} {G' : Finset (Finset L)}
    (hrun : run k α (minimal F) w = some G') : w.length < (leafWords k α F).ncard := by
  obtain ⟨W, hW, hcard⟩ := exists_leafWords_card_of_run hα w _ _ (reduced_minimal F) hrun
  have hsub : (↑W : Set (List Bool)) ⊆ leafWords k α F := fun v hv => by
    obtain ⟨G'', h1, h2⟩ := hW v hv
    exact ⟨G'', h1, h2⟩
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at this
  omega

end Depth

end RawTree

end Uniform

end TC0SubExp
