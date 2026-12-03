import Mathlib
import Architect

/-!
# Quantitative sparsification: definitions

Definitions (and only definitions) for the combinatorial content of Lemma `lem:quantipz`
(quantitative sparsification): the weak-sunflower branching tree with thresholds
$\theta_i=\alpha\beta_i$. The theorems are in `TC0SubExp.Sparsification.Flower` (one branching
step), `TC0SubExp.Sparsification.Tree` (termination, coverage, leaf sparsity) and
`TC0SubExp.Sparsification.Bounds` (path length, petal steps, number of leaves).

Conventions.

* Literals are the elements of an arbitrary type `L` (finite, linearly ordered where the tree
  is concerned); the number of literals is `u = Fintype.card L` 
  (`u = 2n` for a CNF on `n` variables).
  No negation on literals is needed: everything here is about set systems.
* A clause is a `Finset L`, a formula a `Finset (Finset L)`. An assignment is a predicate
  `σ : L → Prop` on literals, and `σ` satisfies a clause `C` when `∃ l ∈ C, σ l`.
* A node of the tree is a formula; a path is a word `w : List Bool` (`false` = heart child,
  `true` = petal child) followed from the root `minimal F` by `run`.
* The clauses of size $j$ of a formula, $\mathcal G^{(j)}$, are Mathlib's `Finset.slice`
  (`G # j`, written `slice G j` here).
* All definitions are executable (`Finset`-based, decidable), so small instances can be checked
  by `decide`.
* The tie-breaking order on hearts of the first type `(j, i)` is the colexicographic order of
  Mathlib (`Colex (Finset L)`); no theorem depends on this choice.
-/

namespace TC0SubExp.Sparsification

open Finset

/-! ## Parameters -/

@[blueprint "def:spars-beta"
  (statement := /-- For an integer $\alpha$, the sequence $\beta_1:=1$,
    $\beta_{i+1}:=4\alpha\beta_i^2$ ($i\ge1$); so $\beta_i=(4\alpha)^{2^{i-1}-1}$.
    (Convention $\beta_0:=1$; it is never used.) -/)]
def beta (α : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (i + 2) => 4 * α * beta α (i + 1) ^ 2

@[blueprint "def:spars-theta"
  (statement := /-- The thresholds $\theta_0:=2$ and $\theta_i:=\alpha\beta_i$ for $i\ge1$. -/)]
def theta (α i : ℕ) : ℕ := if i = 0 then 2 else α * beta α i

@[blueprint "def:spars-path-bound"
  (statement := /-- The path-length bound $D_0:=\beta_{k-1}u=u(4\alpha)^{p-1}$, where
    $p=2^{k-2}$ and $u$ is the number of literals. -/)]
def pathBound (k α u : ℕ) : ℕ := u * (4 * α) ^ (2 ^ (k - 2) - 1)

@[blueprint "def:spars-petal-bound"
  (statement := /-- The bound $P_0:=\lfloor (k-1)u/\alpha\rfloor$ on the number of petal steps
    of a path. -/)]
def petalBound (k α u : ℕ) : ℕ := (k - 1) * u / α

@[blueprint "def:spars-leaf-bound"
  (statement := /-- The bound $u\bigl(2+(k-1)4^{p-1}\alpha^{p}\bigr)$, $p=2^{k-2}$, on the
    number of clauses of a leaf. -/)]
def leafBound (k α u : ℕ) : ℕ := u * (2 + (k - 1) * (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2)))

/-! ## Formulas as set systems -/

section Basic

variable {L : Type*} [DecidableEq L]

@[blueprint "def:spars-minimal"
  (statement := /-- The reduction $\min(F)$ of a formula: the set of inclusion-minimal clauses
    of $F$ (delete every clause that properly contains another clause). -/)]
def minimal (F : Finset (Finset L)) : Finset (Finset L) :=
  F.filter fun C => ∀ D ∈ F, D ⊆ C → D = C

@[blueprint "def:spars-reduced"
  (statement := /-- A formula is reduced when it is an antichain: no clause contains another
    clause. -/)]
def Reduced (G : Finset (Finset L)) : Prop := ∀ C ∈ G, ∀ D ∈ G, D ⊆ C → D = C

instance (G : Finset (Finset L)) : Decidable (Reduced G) := by
  unfold Reduced; infer_instance

@[blueprint "def:spars-sat"
  (statement := /-- An assignment $\sigma$ (a predicate on literals) satisfies a formula $F$
    when every clause of $F$ contains a literal that is true under $\sigma$. -/)]
def Sat (σ : L → Prop) (F : Finset (Finset L)) : Prop := ∀ C ∈ F, ∃ l ∈ C, σ l

instance (σ : L → Prop) [DecidablePred σ] (F : Finset (Finset L)) : Decidable (Sat σ F) := by
  unfold Sat; infer_instance

@[blueprint "def:spars-fam"
  (statement := /-- $\mathcal G^{(j)}_H:=\{C\in\mathcal G : |C|=j,\ H\subseteq C\}$, the
    clauses of size $j$ that contain $H$. -/)]
def fam (G : Finset (Finset L)) (j : ℕ) (H : Finset L) : Finset (Finset L) :=
  G.filter fun C => C.card = j ∧ H ⊆ C

@[blueprint "def:spars-deg"
  (statement := /-- The $j$-degree of a literal $x$ in $\mathcal G$: the number of clauses of
    size $j$ that contain $x$. -/)]
def deg (G : Finset (Finset L)) (j : ℕ) (x : L) : ℕ := (fam G j {x}).card

@[blueprint "def:spars-petals"
  (statement := /-- The petals of the heart $H$ among the $j$-clauses:
    $\{C\setminus H : C\in\mathcal G^{(j)}_H\}$. -/)]
def petals (G : Finset (Finset L)) (j : ℕ) (H : Finset L) : Finset (Finset L) :=
  (fam G j H).image fun C => C \ H

@[blueprint "def:spars-added"
  (statement := /-- The sets added by a branching step on the heart $H$ of a flower of
    $j$-clauses: the heart itself in the heart child (`b = false`), all the petals in the petal
    child (`b = true`). -/)]
def added (G : Finset (Finset L)) (j : ℕ) (H : Finset L) (b : Bool) : Finset (Finset L) :=
  if b then petals G j H else {H}

@[blueprint "def:spars-branch"
  (statement := /-- The child of $\mathcal G$ in a branching step: add the new sets and
    reduce, $\min(\mathcal G\cup\{H\})$ (heart child) or
    $\min(\mathcal G\cup\{C\setminus H : C\in\mathcal G^{(j)}_H\})$ (petal child). -/)]
def branch (G : Finset (Finset L)) (j : ℕ) (H : Finset L) (b : Bool) : Finset (Finset L) :=
  minimal (G ∪ added G j H b)

@[blueprint "def:spars-step-size"
  (statement := /-- The common size of the sets added by a step on a flower of type $(j,i)$:
    $j-i$ for the heart child, $i$ for the petal child. -/)]
def stepSize (j i : ℕ) (b : Bool) : ℕ := if b then i else j - i

end Basic

/-! ## Flowers -/

section Flower

variable {L : Type*} [DecidableEq L] [Fintype L]

@[blueprint "def:spars-flower"
  (statement := /-- A \emph{flower of type $(j,i)$} of $\mathcal G$ (a weak sunflower of
    $j$-clauses with petals of size $i$ and at least $\theta_i$ petals) is a set $H$ of $j-i$
    literals, $1\le i<j$, such that $|\mathcal G^{(j)}_H|\ge\theta_i$ and
    $\bigcap\mathcal G^{(j)}_H=H$. -/)]
def IsFlower (α : ℕ) (G : Finset (Finset L)) (j i : ℕ) (H : Finset L) : Prop :=
  1 ≤ i ∧ i < j ∧ H.card = j - i ∧ theta α i ≤ (fam G j H).card ∧ (fam G j H).inf id = H

instance (α : ℕ) (G : Finset (Finset L)) (j i : ℕ) (H : Finset L) :
    Decidable (IsFlower α G j i H) := by
  unfold IsFlower; infer_instance

@[blueprint "def:spars-hearts"
  (statement := /-- The set of all flowers (hearts) of type $(j,i)$ of $\mathcal G$. -/)]
def hearts (α : ℕ) (G : Finset (Finset L)) (j i : ℕ) : Finset (Finset L) :=
  (univ.powersetCard (j - i)).filter fun H => IsFlower α G j i H

@[blueprint "def:spars-first-flower-prop"
  (statement := /-- $(j,i,H)$ is a \emph{first flower} of $\mathcal G$ for the width bound
    $k$: $j\le k$, $H$ is a flower of type $(j,i)$, there is no flower of type $(j',i')$ with
    $j'<j$, and no flower of type $(j,i')$ with $i'<i$ (priority order: clause size $j$
    ascending, then petal size $i$ ascending). -/)]
def IsFirstFlower (k α : ℕ) (G : Finset (Finset L)) (j i : ℕ) (H : Finset L) : Prop :=
  j ≤ k ∧ IsFlower α G j i H ∧ (∀ j' < j, ∀ i' H', ¬ IsFlower α G j' i' H') ∧
    ∀ i' < i, ∀ H', ¬ IsFlower α G j i' H'

@[blueprint "def:spars-leaf"
  (statement := /-- A formula is a \emph{leaf} (for the parameters $k$, $\alpha$) when it has
    no flower of type $(j,i)$ with $1\le i<j\le k$. -/)]
def IsLeaf (k α : ℕ) (G : Finset (Finset L)) : Prop :=
  ∀ j ≤ k, ∀ i < j, ∀ H, ¬ IsFlower α G j i H

instance (k α : ℕ) (G : Finset (Finset L)) : Decidable (IsLeaf k α G) := by
  unfold IsLeaf; infer_instance

@[blueprint "def:spars-slack"
  (statement := /-- The termination measure: the number of sets of literals that contain no
    clause of $\mathcal G$ (the complement of the up-closure of $\mathcal G$). It decreases
    strictly along every edge of the branching tree. -/)]
def slack (G : Finset (Finset L)) : ℕ :=
  (univ.filter fun S : Finset L => ∀ C ∈ G, ¬ C ⊆ S).card

end Flower

/-! ## The branching tree -/

section Tree

variable {L : Type*} [Fintype L] [LinearOrder L]

@[blueprint "def:spars-pick-heart"
  (statement := /-- The tie-breaking rule: the least element of a nonempty set of candidate
    hearts in the colexicographic order (`none` for the empty set). -/)]
def pickHeart (s : Finset (Finset L)) : Option (Finset L) :=
  if h : s.Nonempty then some (ofColex ((s.image toColex).min' (h.image _))) else none

@[blueprint "def:spars-least-sat"
  (statement := /-- The least $j<n$ satisfying a decidable predicate $p$ (`none` if there is
    none), by recursion on $n$. -/)]
def leastSat (p : ℕ → Prop) [DecidablePred p] : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match leastSat p n with
    | some j => some j
    | none => if p n then some n else none

@[blueprint "def:spars-first-flower"
  (statement := /-- The first flower $(j,i,H)$ of $\mathcal G$ in the priority order: the
    least clause size $j\le k$ for which a flower exists, then the least petal size $i<j$, then
    the least heart $H$ in the tie-breaking order; `none` if $\mathcal G$ has no flower. -/)]
def firstFlower (k α : ℕ) (G : Finset (Finset L)) : Option (ℕ × ℕ × Finset L) :=
  (leastSat (fun j => ∃ i < j, (hearts α G j i).Nonempty) (k + 1)).bind fun j =>
    (leastSat (fun i => (hearts α G j i).Nonempty) j).bind fun i =>
      (pickHeart (hearts α G j i)).map fun H => (j, i, H)

@[blueprint "def:spars-child"
  (statement := /-- The child of the node $\mathcal G$ in direction $b$ (`false`: heart
    child, `true`: petal child), obtained by branching on the first flower; `none` if
    $\mathcal G$ has no flower. -/)]
def child (k α : ℕ) (G : Finset (Finset L)) (b : Bool) : Option (Finset (Finset L)) :=
  (firstFlower k α G).map fun fl => branch G fl.1 fl.2.2 b

@[blueprint "def:spars-run"
  (statement := /-- The node reached from $\mathcal G$ by following the branch word $w$
    (a list of directions); `none` if the word leaves the tree. -/)]
def run (k α : ℕ) : Finset (Finset L) → List Bool → Option (Finset (Finset L))
  | G, [] => some G
  | G, b :: w => (child k α G b).bind fun G' => run k α G' w

@[blueprint "def:spars-adds"
  (statement := /-- The number of sets of size $m$ added along the path $w$ starting at
    $\mathcal G$. -/)]
def adds (k α m : ℕ) : Finset (Finset L) → List Bool → ℕ
  | _, [] => 0
  | G, b :: w =>
    match firstFlower k α G with
    | none => 0
    | some (j, i, H) =>
      (if stepSize j i b = m then (added G j H b).card else 0) + adds k α m (branch G j H b) w

@[blueprint "def:spars-pets"
  (statement := /-- The number of petal steps with petals of size $m$ along the path $w$
    starting at $\mathcal G$. -/)]
def pets (k α m : ℕ) : Finset (Finset L) → List Bool → ℕ
  | _, [] => 0
  | G, b :: w =>
    match firstFlower k α G with
    | none => 0
    | some (j, i, H) =>
      (if b = true ∧ i = m then 1 else 0) + pets k α m (branch G j H b) w

@[blueprint "def:spars-true-pos"
  (statement := /-- The set of positions of the entries `true` (the petal steps) of a branch
    word. -/)]
def truePos : List Bool → Finset ℕ
  | [] => ∅
  | b :: w => (if b then {0} else ∅) ∪ (truePos w).map ⟨Nat.succ, Nat.succ_injective⟩

@[blueprint "def:spars-leaf-path"
  (statement := /-- $w$ is a root-to-leaf path of the tree $\mathcal T(F,\alpha)$ ending at
    the leaf $\mathcal G$: following $w$ from the root $\min(F)$ leads to $\mathcal G$, and
    $\mathcal G$ has no flower. -/)]
def IsLeafPath (k α : ℕ) (F : Finset (Finset L)) (w : List Bool) (G : Finset (Finset L)) :
    Prop :=
  run k α (minimal F) w = some G ∧ IsLeaf k α G

instance (k α : ℕ) (F : Finset (Finset L)) (w : List Bool) (G : Finset (Finset L)) :
    Decidable (IsLeafPath k α F w G) := by
  unfold IsLeafPath; infer_instance

@[blueprint "def:spars-leaf-words"
  (statement := /-- The set of leaves of the tree $\mathcal T(F,\alpha)$, each identified
    with its branch word (root-to-leaf path). -/)]
def leafWords (k α : ℕ) (F : Finset (Finset L)) : Set (List Bool) :=
  {w | ∃ G, IsLeafPath k α F w G}

@[blueprint "def:spars-leaves"
  (statement := /-- The set of formulas at the leaves of the tree $\mathcal T(F,\alpha)$. -/)]
def leaves (k α : ℕ) (F : Finset (Finset L)) : Set (Finset (Finset L)) :=
  {G | ∃ w, IsLeafPath k α F w G}

end Tree

end TC0SubExp.Sparsification
