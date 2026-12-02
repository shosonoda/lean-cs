import Mathlib
import Architect

/-!
# Atlas: definitions

Definitions (and only definitions) of milestone M2, the *atlas*: the combinatorial design of the
companion paper (Sections 5 and 6: Theorem 5.1, Lemma 6.1, Theorem 6.2, Corollary 6.3) in the
form in which Part I of the sequel uses it (Theorem `thm:atlasinput`). The theorems are in
`TC0SubExp.Atlas.Rounding`, `TC0SubExp.Atlas.Fibers`, `TC0SubExp.Atlas.Design` and
`TC0SubExp.Atlas.Interface`. Everything is finite combinatorics; no algorithm and no running
time is formalized (the companion's "polynomial time" is not part of any statement).

## Representation

* A bipartite multigraph is a pair of maps `src : E → U`, `tgt : E → V` (`Bigraph U V E`); the
  number of wires is `M = Fintype.card E`; parallel edges are distinct elements of `E`.
  Local predicates and endpoint bits are not part of the atlas.
* Words are `Word d L = Fin d → Fin L` (the sequel's `[L]^d`, `K = L ^ d` words); signatures
  are `Sig d L = Fin d → Sym2 (Fin L)`.
* The rounding lemma is over `ℚ`; colours are `Bool`, and `Fin Q → Bool` for `2 ^ Q` colours.
* Counting statements are in `ℕ`; `M / K ^ 2` is then the *floor* of the quotient.

## Choices made where the companion gives no definition

The companion never defines "completion", "regular swap orbit", "copy", "padded cell",
"physical block" and "bundling". The following reconstructions are used.

1. *Completion.* A completion of a labelling is a number of copies `copies σ` of the orbit of
   every signature `σ`, with an injective placement of every edge `a → b` into one of the
   copies of the orbit of `σ(a,b)`, in the cell of orientation `(a, b)` (`Atlas`: the placement
   is the copy index `slot e`). This is the "formal reading" of Theorem 5.1 in the digest.
2. *Cells.* A cell is a triple (source word, target word, copy index below the number of copies
   of its signature) (`Atlas.Cell`); it is *padded* if no edge is placed in it. The orbit
   `(σ, i)` consists of the cells of copy index `i` whose pair of words has signature `σ`.
   With this representation every orbit is complete by construction: it has exactly one cell
   for each of the `2 ^ |D|` ordered pairs of signature `σ` (theorems `Atlas.orbit_complete`,
   `Atlas.card_orbit_cells`).
3. *Blocks.* The physical block of a direction `s` and a letter `g` has as row positions the
   cells whose source word has `s`-th letter `g` and as column positions the cells whose target
   word has `s`-th letter `g` (the bundled form needed by the sequel; the companion states
   fibers of binary coordinates only). A fiber fixing a set `J` of coordinates is handled by
   `Atlas.cellsFrom` / `Atlas.cellsInto` applied to the set of words with prescribed letters.
4. *Bundling and word permutations.* The design theorem is stated for an arbitrary finite word
   set `W` with `2 ^ Q` elements and an arbitrary signature map `sg : W → W → S`; a bundling of
   the binary coordinates and a permutation of the words are the special case of a bijection of
   `W` with `Fin d → Fin L`.
5. *Padded multiplicity.* The padded multiplicity of an ordered pair is the maximum of the
   loads over its signature class (`sigMax`).
6. The cube structure of an orbit (the identification of its cells with `{0,1}^D` and the swaps
   `τ_s`) is not defined here: only the source and target words of the cells are.
-/

set_option linter.dupNamespace false

namespace TC0SubExp.Atlas

open Finset

/-! ## Bipartite multigraphs, degrees and loads -/

@[blueprint "def:atlas-bigraph"
  (statement := /-- A finite \emph{bipartite multigraph} $G=(U,V,E)$ is given by two maps
    $\mathrm{src}:E\to U$ and $\mathrm{tgt}:E\to V$, the $U$-endpoint and the $V$-endpoint of
    every edge (wire). The number of edges is $M:=|E|$; parallel edges are allowed. -/)]
structure Bigraph (U V E : Type*) where
  /-- The `U`-endpoint of an edge. -/
  src : E → U
  /-- The `V`-endpoint of an edge. -/
  tgt : E → V

section Graph

variable {U V E : Type*} [Fintype E]

@[blueprint "def:atlas-deg-u"
  (statement := /-- The degree of $u\in U$: the number of edges $e$ with
    $\mathrm{src}(e)=u$. -/)]
def Bigraph.degU [DecidableEq U] (G : Bigraph U V E) (u : U) : ℕ := #{e | G.src e = u}

@[blueprint "def:atlas-deg-v"
  (statement := /-- The degree of $v\in V$: the number of edges $e$ with
    $\mathrm{tgt}(e)=v$. -/)]
def Bigraph.degV [DecidableEq V] (G : Bigraph U V E) (v : V) : ℕ := #{e | G.tgt e = v}

@[blueprint "def:atlas-maxdeg"
  (statement := /-- $G$ has \emph{maximum degree at most} $\Delta$ if every vertex of $U$ and
    every vertex of $V$ has degree at most $\Delta$. -/)]
def Bigraph.MaxDegLE [DecidableEq U] [DecidableEq V] (G : Bigraph U V E) (Δ : ℕ) : Prop :=
  (∀ u, G.degU u ≤ Δ) ∧ ∀ v, G.degV v ≤ Δ

variable {W : Type*} [DecidableEq W]

@[blueprint "def:atlas-load"
  (statement := /-- For a labelling $\ell_U:U\to W$, $\ell_V:V\to W$ of the vertices by words,
    the \emph{load} of an ordered pair of words $(a,b)$ is
    $$m_{ab}:=\#\{e\in E:\ \ell_U(\mathrm{src}\,e)=a,\ \ell_V(\mathrm{tgt}\,e)=b\},$$
    the number of edges from word $a$ to word $b$. -/)]
def pairLoad (G : Bigraph U V E) (ℓU : U → W) (ℓV : V → W) (a b : W) : ℕ :=
  #{e | ℓU (G.src e) = a ∧ ℓV (G.tgt e) = b}

@[blueprint "def:atlas-typed-load"
  (statement := /-- For a partition of the edges into strata, given by a map
    $\mathrm{ty}:E\to T$, the \emph{stratum load} is
    $$m^{(t)}_{ab}:=\#\{e\in E:\ \mathrm{ty}(e)=t,\ \ell_U(\mathrm{src}\,e)=a,\
      \ell_V(\mathrm{tgt}\,e)=b\}.$$ -/)]
def typedLoad {Ty : Type*} [DecidableEq Ty] (G : Bigraph U V E) (ty : E → Ty)
    (ℓU : U → W) (ℓV : V → W) (t : Ty) (a b : W) : ℕ :=
  #{e | ty e = t ∧ ℓU (G.src e) = a ∧ ℓV (G.tgt e) = b}

@[blueprint "def:atlas-row-mass"
  (statement := /-- The endpoint mass of a word $a$ on the $U$ side:
    $r_a:=\#\{e:\ \ell_U(\mathrm{src}\,e)=a\}=\sum_b m_{ab}$. -/)]
def rowMass (G : Bigraph U V E) (ℓU : U → W) (a : W) : ℕ := #{e | ℓU (G.src e) = a}

@[blueprint "def:atlas-col-mass"
  (statement := /-- The endpoint mass of a word $b$ on the $V$ side:
    $c_b:=\#\{e:\ \ell_V(\mathrm{tgt}\,e)=b\}=\sum_a m_{ab}$. -/)]
def colMass (G : Bigraph U V E) (ℓV : V → W) (b : W) : ℕ := #{e | ℓV (G.tgt e) = b}

end Graph

/-! ## Auxiliary notions of the rounding lemma -/

@[blueprint "def:atlas-frac-set"
  (statement := /-- For a vector $x\in\mathbb Q^C$, the set of its \emph{fractional}
    coordinates: $\{j\in C:\ 0<x_j<1\}$. -/)]
def fracSet {C : Type*} [Fintype C] (x : C → ℚ) : Finset C := {j | 0 < x j ∧ x j < 1}

@[blueprint "def:atlas-wall-time"
  (statement := /-- For a coordinate with value $x$ moving with velocity $v\neq0$, the time
    at which it reaches the wall of $[0,1]$ it is moving to: $(1-x)/v$ if $v>0$ and $x/(-v)$
    otherwise. -/)]
def wallTime (x v : ℚ) : ℚ := if 0 < v then (1 - x) / v else x / (-v)

@[blueprint "def:atlas-count-matrix"
  (statement := /-- The matrix to which the rounding lemma is applied on one side of the
    graph. For a set $\mathit{Ev}$ of edges with an endpoint map $f:\mathit{Ev}\to C$ and a
    classification $\mathrm{cls}:\mathit{Ev}\to R$, it has one column for every vertex
    $c\in C$, one row for every class $r\in R$ and one more row (the total row):
    $$A_{r,c}:=\#\{e:\ f(e)=c,\ \mathrm{cls}(e)=r\},\qquad
      A_{\mathrm{tot},c}:=\#\{e:\ f(e)=c\}.$$
    In Lean the rows are indexed by `Option R` and `none` is the total row. -/)]
def countMatrix {C Ev R : Type*} [Fintype Ev] [DecidableEq C] [DecidableEq R]
    (f : Ev → C) (cls : Ev → R) : Option R → C → ℚ
  | none, c => ((#{e | f e = c} : ℕ) : ℚ)
  | some r, c => ((#{e | f e = c ∧ cls e = r} : ℕ) : ℚ)

/-! ## Words, signatures, padded multiplicities -/

@[blueprint "def:atlas-word"
  (statement := /-- A \emph{word} is an element of $[L]^d$: one \emph{letter} of $[L]$ for
    each of the $d$ (bundled) \emph{directions}. There are $K:=L^d$ words. -/)]
abbrev Word (d L : ℕ) : Type := Fin d → Fin L

@[blueprint "def:atlas-sig"
  (statement := /-- A \emph{signature} is a family $\sigma=(\sigma_s)_{s\in[d]}$ of unordered
    pairs of letters, one for each direction (a pair may consist of twice the same letter). -/)]
abbrev Sig (d L : ℕ) : Type := Fin d → Sym2 (Fin L)

@[blueprint "def:atlas-sig-of"
  (statement := /-- The signature of an ordered pair of words $(a,b)$ is
    $\sigma(a,b):=(\{a_s,b_s\})_{s\in[d]}$. -/)]
def sig {d L : ℕ} (a b : Word d L) : Sig d L := fun s => s(a s, b s)

@[blueprint "def:atlas-active"
  (statement := /-- The \emph{active set} $D_\sigma$ of a signature $\sigma$ is the set of the
    directions $s$ in which $\sigma_s$ consists of two different letters. -/)]
def Sig.active {d L : ℕ} (σ : Sig d L) : Finset (Fin d) := {s | ¬ (σ s).IsDiag}

@[blueprint "def:atlas-active-pair"
  (statement := /-- The active set of an ordered pair of words:
    $D(a,b):=\{s:\ a_s\neq b_s\}$; it is the active set of $\sigma(a,b)$. -/)]
def activeSet {d L : ℕ} (a b : Word d L) : Finset (Fin d) := {s | a s ≠ b s}

@[blueprint "def:atlas-orbit-size"
  (statement := /-- An orbit of signature $\sigma$ has $r_\sigma:=2^{|D_\sigma|}$ cells, one
    for each orientation of the unordered pairs of the active directions. -/)]
def Sig.orbitSize {d L : ℕ} (σ : Sig d L) : ℕ := 2 ^ σ.active.card

@[blueprint "def:atlas-sig-max"
  (statement := /-- For a signature map $\mathrm{sg}:W\times W\to S$ on a finite word set $W$
    and multiplicities $m:W\times W\to\mathbb N$, the \emph{signature maximum}
    $$\widehat m_\sigma:=\max\{m_{ab}:\ \mathrm{sg}(a,b)=\sigma\}$$
    (and $0$ if no pair has signature $\sigma$). The \emph{padded multiplicity} of an ordered
    pair $(a,b)$ is $\widehat m_{\mathrm{sg}(a,b)}$. -/)]
def sigMax {W S : Type*} [Fintype W] [DecidableEq S] (sg : W → W → S) (m : W → W → ℕ)
    (σ : S) : ℕ :=
  (univ.filter fun p : W × W => sg p.1 p.2 = σ).sup fun p => m p.1 p.2

/-! ## Atlases: completions by complete orbits -/

section Atlas

variable {U V E : Type*}

@[blueprint "def:atlas"
  (statement := /-- An \emph{atlas} of a bipartite multigraph $G=(U,V,E)$ with words in
    $[L]^d$ consists of
    \begin{itemize}
    \item a labelling of the vertices by words, $\ell_U:U\to[L]^d$ and $\ell_V:V\to[L]^d$;
    \item for every signature $\sigma$, a number $c_\sigma$ of \emph{copies} of the orbit of
      $\sigma$;
    \item for every edge $e$, a \emph{copy index}
      $\mathrm{slot}(e)<c_{\sigma(\ell_U(\mathrm{src}\,e),\ell_V(\mathrm{tgt}\,e))}$,
    \end{itemize}
    such that two different edges with the same pair of words have different copy indices.
    This is a \emph{completion by disjoint regular swap orbits}: the edge $e$ is placed in the
    cell with source word $\ell_U(\mathrm{src}\,e)$ and target word $\ell_V(\mathrm{tgt}\,e)$
    of the copy number $\mathrm{slot}(e)$ of the orbit of its signature, at most one edge
    per cell. -/)]
structure Atlas (G : Bigraph U V E) (d L : ℕ) where
  /-- The words of the vertices of `U`. -/
  labU : U → Word d L
  /-- The words of the vertices of `V`. -/
  labV : V → Word d L
  /-- The number of copies of the orbit of each signature. -/
  copies : Sig d L → ℕ
  /-- The copy index of the orbit in which an edge is placed. -/
  slot : E → ℕ
  slot_lt : ∀ e, slot e < copies (sig (labU (G.src e)) (labV (G.tgt e)))
  slot_inj : ∀ e e', labU (G.src e) = labU (G.src e') → labV (G.tgt e) = labV (G.tgt e') →
    slot e = slot e' → e = e'

namespace Atlas

variable {G : Bigraph U V E} {d L : ℕ}

@[blueprint "def:atlas-cell"
  (statement := /-- A \emph{cell} of an atlas is a triple $(a,b,i)$ of a \emph{source word}
    $a$, a \emph{target word} $b$ and a copy index $i<c_{\sigma(a,b)}$. The cells in which
    no edge is placed are the \emph{padded} cells. -/), ext]
structure Cell (A : Atlas G d L) where
  /-- The source word of the cell. -/
  src : Word d L
  /-- The target word of the cell. -/
  tgt : Word d L
  /-- The copy index of the cell. -/
  copy : ℕ
  copy_lt : copy < A.copies (sig src tgt)

@[blueprint "def:atlas-orbit"
  (statement := /-- An \emph{orbit} $\omega$ of an atlas is a pair $(\sigma,i)$ of a signature
    and a copy index $i<c_\sigma$. Its size is $q_\omega:=2^{|D_\sigma|}$. -/), ext]
structure Orbit (A : Atlas G d L) where
  /-- The signature of the orbit. -/
  signature : Sig d L
  /-- The copy index of the orbit. -/
  copy : ℕ
  copy_lt : copy < A.copies signature

@[blueprint "def:atlas-cell-equiv"
  (statement := /-- The cells of an atlas are in bijection with the pairs of an ordered pair
    of words $(a,b)$ and an index $i<c_{\sigma(a,b)}$ (a dependent sum of finite types). -/)]
def cellEquiv (A : Atlas G d L) :
    A.Cell ≃ Σ p : Word d L × Word d L, Fin (A.copies (sig p.1 p.2)) where
  toFun x := ⟨(x.src, x.tgt), ⟨x.copy, x.copy_lt⟩⟩
  invFun y := ⟨y.1.1, y.1.2, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[blueprint "def:atlas-orbit-equiv"
  (statement := /-- The orbits of an atlas are in bijection with the pairs of a signature
    $\sigma$ and an index $i<c_\sigma$. -/)]
def orbitEquiv (A : Atlas G d L) : A.Orbit ≃ Σ σ : Sig d L, Fin (A.copies σ) where
  toFun ω := ⟨ω.signature, ⟨ω.copy, ω.copy_lt⟩⟩
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (A : Atlas G d L) : DecidableEq A.Cell := fun x y =>
  decidable_of_iff (x.src = y.src ∧ x.tgt = y.tgt ∧ x.copy = y.copy) Cell.ext_iff.symm

instance (A : Atlas G d L) : DecidableEq A.Orbit := fun x y =>
  decidable_of_iff (x.signature = y.signature ∧ x.copy = y.copy) Orbit.ext_iff.symm

instance (A : Atlas G d L) : Fintype A.Cell := Fintype.ofEquiv _ A.cellEquiv.symm

instance (A : Atlas G d L) : Fintype A.Orbit := Fintype.ofEquiv _ A.orbitEquiv.symm

@[blueprint "def:atlas-cell-orbit"
  (statement := /-- The orbit of a cell $(a,b,i)$ is $(\sigma(a,b),i)$. -/)]
def Cell.orbit {A : Atlas G d L} (x : A.Cell) : A.Orbit := ⟨sig x.src x.tgt, x.copy, x.copy_lt⟩

@[blueprint "def:atlas-place"
  (statement := /-- The cell of an edge $e$:
    $(\ell_U(\mathrm{src}\,e),\ \ell_V(\mathrm{tgt}\,e),\ \mathrm{slot}(e))$. Its source word is
    the word of the $U$-endpoint of $e$ and its target word is the word of the $V$-endpoint, so
    that all the endpoint bits of a vertex lie in the blocks of the letters of its word. -/)]
def place (A : Atlas G d L) (e : E) : A.Cell :=
  ⟨A.labU (G.src e), A.labV (G.tgt e), A.slot e, A.slot_lt e⟩

@[blueprint "def:atlas-num-cells"
  (statement := /-- $N$ is the number of cells of an atlas (edges and padded cells). -/)]
def numCells (A : Atlas G d L) : ℕ := Fintype.card A.Cell

@[blueprint "def:atlas-num-orbits"
  (statement := /-- The number of orbits of an atlas, $\sum_\sigma c_\sigma$. -/)]
def numOrbits (A : Atlas G d L) : ℕ := Fintype.card A.Orbit

@[blueprint "def:atlas-cells-from"
  (statement := /-- For a set $F$ of words, the number of cells whose source word lies in
    $F$ (the padded number of cells of $F$ on the source side). -/)]
def cellsFrom (A : Atlas G d L) (F : Finset (Word d L)) : ℕ := #{x : A.Cell | x.src ∈ F}

@[blueprint "def:atlas-cells-into"
  (statement := /-- For a set $F$ of words, the number of cells whose target word lies in
    $F$ (the padded number of cells of $F$ on the target side). -/)]
def cellsInto (A : Atlas G d L) (F : Finset (Word d L)) : ℕ := #{x : A.Cell | x.tgt ∈ F}

@[blueprint "def:atlas-block-rows"
  (statement := /-- The number of \emph{row positions} of the physical block of a direction
    $s$ and a letter $g$: the number of cells whose source word has $s$-th letter $g$. -/)]
def blockRows (A : Atlas G d L) (s : Fin d) (g : Fin L) : ℕ := #{x : A.Cell | x.src s = g}

@[blueprint "def:atlas-block-cols"
  (statement := /-- The number of \emph{column positions} of the physical block of a
    direction $s$ and a letter $g$: the number of cells whose target word has $s$-th letter
    $g$. -/)]
def blockCols (A : Atlas G d L) (s : Fin d) (g : Fin L) : ℕ := #{x : A.Cell | x.tgt s = g}

variable [Fintype E]

@[blueprint "def:atlas-atlas-load"
  (statement := /-- The load $m_{ab}$ of an ordered pair of words in the labelling of an
    atlas. -/)]
def load (A : Atlas G d L) (a b : Word d L) : ℕ := pairLoad G A.labU A.labV a b

@[blueprint "def:atlas-minimal"
  (statement := /-- An atlas is \emph{minimal} if the number of copies of every signature is
    the signature maximum of the loads, $c_\sigma=\max\{m_{ab}:\ \sigma(a,b)=\sigma\}$. -/)]
def IsMinimal (A : Atlas G d L) : Prop := ∀ σ, A.copies σ = sigMax sig A.load σ

@[blueprint "def:atlas-bounded"
  (statement := /-- The quantitative properties of an atlas used by Part I, with one constant
    $c$; here $M=|E|$ and $K=L^d$:
    \begin{itemize}
    \item every signature has at most $\lfloor M/K^2\rfloor+c$ copies;
    \item the number of cells is $N\le M+cK^2$;
    \item every physical block (a direction $s$ and a letter $g$) has at most $(M+cK^2)/L$
      row positions and at most $(M+cK^2)/L$ column positions.
    \end{itemize}
    The first property implies the other two (theorem `Atlas.Bounded.of\_copies\_le`); they
    are separate fields so that an atlas with a weaker balance can be used. -/)]
structure Bounded (A : Atlas G d L) (c : ℕ) : Prop where
  copies_le : ∀ σ, A.copies σ ≤ Fintype.card E / (L ^ d) ^ 2 + c
  numCells_le : A.numCells ≤ Fintype.card E + c * (L ^ d) ^ 2
  blockRows_le : ∀ s g, L * A.blockRows s g ≤ Fintype.card E + c * (L ^ d) ^ 2
  blockCols_le : ∀ s g, L * A.blockCols s g ≤ Fintype.card E + c * (L ^ d) ^ 2

end Atlas

end Atlas

end TC0SubExp.Atlas
