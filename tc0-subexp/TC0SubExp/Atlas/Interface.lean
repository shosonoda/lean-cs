import TC0SubExp.Atlas.Design

/-!
# Atlas: the interface used by Part I (Theorem `thm:atlasinput`)

The rest of the project uses the atlas only through

* the structure `Atlas G d L` (`TC0SubExp.Atlas.Defs`): a labelling of the vertices by words of
  `[L]^d`, a number of copies of the orbit of every signature, and an injective placement of
  the edges into cells (`Atlas.place`, `Atlas.place_injective`);
* the completeness of the orbits: `Atlas.orbit_complete`, `Atlas.card_orbit_cells`
  (`TC0SubExp.Atlas.Fibers`; they hold for every atlas);
* the quantitative properties `Atlas.Bounded A c`: at most `⌊M / K²⌋ + c` copies of every
  signature, `N ≤ M + c K²` cells, and at most `(M + c K²) / L` row positions and column
  positions in every physical block;
* the fact that all the endpoint bits of a vertex lie in the blocks of the letters of its word
  (`Atlas.place_src_of_src_eq`, `Atlas.place_tgt_of_tgt_eq`), and that a block contains at most
  as many original endpoint bits as positions (`Atlas.card_src_letter_le_blockRows`,
  `Atlas.card_tgt_letter_le_blockCols`).

`exists_atlas` (`thm:atlasinput`) states that a bounded atlas with `c = 4 Δ` exists for every
bipartite multigraph of maximum degree at most `Δ` and all `d`, `L = 2 ^ ℓ`. Any other
construction of an atlas with `Atlas.Bounded A c` (for instance with a weaker balance and a
larger `c`) can be used instead: nothing else is assumed downstream.

Differences from the sequel's statement of `thm:atlasinput`: the constants are explicit
(`O(1) = 4 Δ`, `N ≤ M + 4 Δ K²`, blocks `(M + 4 Δ K²) / L`); only the upper bound on the pair
loads is recorded (the lower bound is in `constant_discrepancy_atlas`); `K` need not be
polynomial and no running time is claimed; the block bound is the bundled one (it is not
literally the companion's Corollary 6.3, which is about binary fibers).
-/

set_option linter.dupNamespace false

namespace TC0SubExp.Atlas

open Finset

section API

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "aux:atlas-place-injective"
  (statement := /-- Different edges are placed in different cells. -/)]
theorem Atlas.place_injective (A : Atlas G d L) : Function.Injective A.place :=
  fun e e' h => A.slot_inj e e' (congrArg Atlas.Cell.src h) (congrArg Atlas.Cell.tgt h)
    (congrArg Atlas.Cell.copy h)

@[blueprint "aux:atlas-place-src"
  (statement := /-- \textbf{Vertex predicates are confined to one block} ($U$ side). For
    every vertex $u\in U$ and every direction $s$, the row positions of all the edges at $u$
    lie in the block of the direction $s$ and the letter $\ell_U(u)_s$. -/)]
theorem Atlas.place_src_of_src_eq (A : Atlas G d L) (u : U) (e : E) (h : G.src e = u)
    (s : Fin d) : (A.place e).src s = A.labU u s := by
  subst h
  rfl

@[blueprint "aux:atlas-place-tgt"
  (statement := /-- \textbf{Vertex predicates are confined to one block} ($V$ side). For
    every vertex $v\in V$ and every direction $s$, the column positions of all the edges at
    $v$ lie in the block of the direction $s$ and the letter $\ell_V(v)_s$. -/)]
theorem Atlas.place_tgt_of_tgt_eq (A : Atlas G d L) (v : V) (e : E) (h : G.tgt e = v)
    (s : Fin d) : (A.place e).tgt s = A.labV v s := by
  subst h
  rfl

variable [Fintype E]

@[blueprint "aux:atlas-card-le-num-cells"
  (statement := /-- $M\le N$: there are at least as many cells as edges. -/)]
theorem Atlas.card_le_numCells (A : Atlas G d L) : Fintype.card E ≤ A.numCells :=
  Fintype.card_le_of_injective _ A.place_injective

-- HINT: unfold `Atlas.blockRows`; `Finset.card_le_card_of_injOn A.place`: an edge of the left
-- filter is mapped into the right filter because `(A.place e).src = A.labU (G.src e)` holds by
-- `rfl` (`simp [Atlas.place]`, `Finset.mem_filter`), and `A.place_injective.injOn` gives the
-- injectivity.
@[blueprint "aux:atlas-block-bits-rows"
  (statement := /-- A block has at most as many original endpoint bits on the $U$ side as
    row positions: the edges whose $U$-endpoint has $s$-th letter $g$ are placed in different
    cells with source letter $g$ in direction $s$. -/)]
lemma Atlas.card_src_letter_le_blockRows (A : Atlas G d L) (s : Fin d) (g : Fin L) :
    #{e : E | A.labU (G.src e) s = g} ≤ A.blockRows s g := by
  classical
  unfold Atlas.blockRows
  refine Finset.card_le_card_of_injOn A.place ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simp [Atlas.place, he]
  · exact A.place_injective.injOn

-- HINT: unfold `Atlas.blockCols`; `Finset.card_le_card_of_injOn A.place`: an edge of the left
-- filter is mapped into the right filter because `(A.place e).tgt = A.labV (G.tgt e)` holds by
-- `rfl` (`simp [Atlas.place]`, `Finset.mem_filter`), and `A.place_injective.injOn` gives the
-- injectivity.
@[blueprint "aux:atlas-block-bits-cols"
  (statement := /-- A block has at most as many original endpoint bits on the $V$ side as
    column positions. -/)]
lemma Atlas.card_tgt_letter_le_blockCols (A : Atlas G d L) (s : Fin d) (g : Fin L) :
    #{e : E | A.labV (G.tgt e) s = g} ≤ A.blockCols s g := by
  unfold Atlas.blockCols
  refine Finset.card_le_card_of_injOn A.place ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simp [Atlas.place, he]
  · intro e _ e' _ h
    exact A.place_injective h

@[blueprint "aux:atlas-bounded-num-orbits"
  (statement := /-- A bounded atlas has at most
    $\binom{L+1}{2}^d\big(\lfloor M/K^2\rfloor+c\big)$ orbits: there are
    $(L(L+1)/2)^d$ signatures, each with at most $\lfloor M/K^2\rfloor+c$ copies. -/)]
theorem Atlas.Bounded.numOrbits_le {A : Atlas G d L} {c : ℕ} (h : A.Bounded c) :
    A.numOrbits ≤ ((L + 1).choose 2) ^ d * (Fintype.card E / (L ^ d) ^ 2 + c) :=
  A.numOrbits_le _ h.copies_le

end API

section Existence

variable {U V E : Type*} [Finite U] [Finite V] [Fintype E] [DecidableEq U] [DecidableEq V]

@[blueprint "aux:atlas-exists-minimal-bounded"
  (statement := /-- For every bipartite multigraph of maximum degree at most $\Delta$ with $M$
    edges, every $d$ and every $L=2^\ell$ ($K=L^d$), there is a minimal atlas with words in
    $[L]^d$ in which every ordered pair of words has load
    $m_{ab}\le\lfloor M/K^2\rfloor+4\Delta$, and which is bounded with the constant
    $c=4\Delta$. -/)]
theorem exists_minimal_bounded_atlas (G : Bigraph U V E) (Δ d ℓ : ℕ) (hΔ : G.MaxDegLE Δ) :
    ∃ A : Atlas G d (2 ^ ℓ), A.IsMinimal ∧ A.Bounded (4 * Δ) ∧
      ∀ a b, A.load a b ≤ Fintype.card E / ((2 ^ ℓ) ^ d) ^ 2 + 4 * Δ := by
  /- Step 1: the design theorem for the `2 ^ (ℓ d)` words of `[2 ^ ℓ]^d`. -/
  have hW : Fintype.card (Word d (2 ^ ℓ)) = 2 ^ (ℓ * d) := by
    rw [card_word, pow_mul]
  obtain ⟨ℓU, ℓV, hload, -⟩ := exists_labelling_load_le G Δ (ℓ * d) hΔ (Word d (2 ^ ℓ)) hW
  rw [pow_mul 2 ℓ d] at hload
  /- Step 2: the minimal completion of this labelling. -/
  obtain ⟨A, hU, hV, hmin⟩ := exists_minimal_atlas G ℓU ℓV
  subst hU hV
  /- Step 3: the numbers of copies are signature maxima of the loads; the block balance. -/
  have hcopies : ∀ σ, A.copies σ ≤ Fintype.card E / ((2 ^ ℓ) ^ d) ^ 2 + 4 * Δ := fun σ => by
    rw [hmin σ]
    exact sigMax_le sig A.load _ hload σ
  exact ⟨A, hmin, Atlas.Bounded.of_copies_le A _ hcopies, hload⟩

@[blueprint "thm:atlasinput"
  (statement := /-- \textbf{Atlas input} (sequel, Theorem `thm:atlasinput`; companion Theorems
    5.1, 6.2 and Corollary 6.3). Let $G=(U,V,E)$ be a bipartite multigraph of maximum degree
    at most $\Delta$ with $M$ edges, let $d\ge0$ and let $L=2^\ell$ be a power of two;
    $K:=L^d$. There is an atlas of $G$ with words in $[L]^d$ (a labelling of the vertices by
    words and a completion by complete orbits, every orbit being indexed by a signature
    $\sigma$ and a copy index and having $2^{|D_\sigma|}$ cells) such that, with
    $c=4\Delta$,
    \begin{itemize}
    \item every signature has at most $\lfloor M/K^2\rfloor+c$ copies;
    \item the number of cells is $N\le M+cK^2$;
    \item every physical block, obtained by fixing the letter in one direction, has at most
      $(M+cK^2)/L$ row positions and at most $(M+cK^2)/L$ column positions (hence at most as
      many original endpoint bits on each side).
    \end{itemize} -/)]
theorem exists_atlas (G : Bigraph U V E) (Δ d ℓ : ℕ) (hΔ : G.MaxDegLE Δ) :
    ∃ A : Atlas G d (2 ^ ℓ), A.Bounded (4 * Δ) := by
  obtain ⟨A, -, hA, -⟩ := exists_minimal_bounded_atlas G Δ d ℓ hΔ
  exact ⟨A, hA⟩

end Existence

end TC0SubExp.Atlas
