import TC0SubExp.Kernel.TaggedDefs

/-!
# Kernel K6: definitions for the row splitting of the tagged determinant

Definitions (and only definitions) for the row splitting of the tagged determinant of one orbit
along one direction `s` (claim SC6 of the digest, the single-orbit, single-copy core of Lemma
`lem:tuple`). The theorems are in `TC0SubExp.Kernel.RowSplit`.

## Setting

One orbit with `D` active directions, a direction `s : Fin D`, row labels `x` and column labels
`y : Pos D → Bool`. The *block* of a position `p` in direction `s` is `side s p = p_s`
(`decide (s ∈ p)`); the row at position `p` and the column at position `p'` lie in the same
physical block of direction `s` iff `side s p = side s p'`. The ring is
`Polynomial (MvPolynomial (Fin D) ℤ)` as in `TC0SubExp.Kernel.TaggedDefs`; the tag `z_s` is
`Polynomial.C (MvPolynomial.X s)`.

* `strippedEntry D s p p'`: the unmasked entry `z^{p △ p'} e_{|p △ p'|}(t)` of the tagged pencil
  with `z_s` stripped.
* `stayMat D s x y`, `crossMat D s x y`: the staying part (entries in the columns of the block
  of the row) and the crossing part (entries in the columns of the other block, `z_s` stripped)
  of the tagged pencil; `taggedPencil = stayMat + z_s • crossMat`.
* `mixedMat D s x y C`: the rows of `C` (the *crossing rows*) are taken from `crossMat`, the
  other rows from `stayMat`. The row `p` of this matrix is supported in the columns of the
  block `destSide s C p` (the *destination* of the row).
* `balancedSets s`: the sets `C` of crossing rows with as many rows in each block.
* `pinSet C`: the pins `c` of the crossing rows, as functions `Pos D → Bool` equal to `false`
  outside `C` (so that there are `2 ^ C.card` of them); `pinLabel x C c`: the row labels in
  which the label of each crossing row is replaced by its pin; `pinOf x C`: the pins read off
  the labels `x`.
* `RowAdapted s C π`: the row permutation `π` sends each block onto the set of rows whose
  destination is this block. Its sign is the sign of the splitting.
* `blockMat D s g x y C c π`, `blockFactor D s g x y C c π`: the square matrix `N_g` (rows: the
  rows with destination `g`, reindexed by the positions of block `g` through `π`; columns: the
  positions of block `g`) and the factor `F_g = ∏_{p ∈ C, p_s = g} [x_p = c_p] · det N_g`.
-/

namespace TC0SubExp.Kernel

@[blueprint "def:kernel-side"
  (statement := /-- For a direction $s$ and a position $p\in\{0,1\}^D$, the \emph{block} of
    $p$ in direction $s$ is the coordinate $p_s\in\{0,1\}$ ($p_s=1$ iff $s\in p$). The row at
    position $p$ and the column at position $p'$ lie in the same physical block of direction
    $s$ iff $p_s=p'_s$; $R_g:=\{p : p_s=g\}$. -/)]
def side {D : ℕ} (s : Fin D) (p : Pos D) : Bool := decide (s ∈ p)

@[blueprint "def:kernel-stripped-entry"
  (statement := /-- The unmasked entry of the tagged pencil with $z_s$ stripped:
    $$E^{(s)}_{p,p'}:=z^{(p\oplus p')\setminus\{s\}}\,e_{|p\oplus p'|}(t)
      \in\mathbb Z[z_1,\dots,z_D][t],$$
    so that $z^{p\oplus p'}e_{|p\oplus p'|}(t)$ is $E^{(s)}_{p,p'}$ if $p_s=p'_s$ and
    $z_s\,E^{(s)}_{p,p'}$ if $p_s\ne p'_s$. -/)]
noncomputable def strippedEntry (D : ℕ) (s : Fin D) (p p' : Pos D) :
    Polynomial (MvPolynomial (Fin D) ℤ) :=
  Polynomial.C (tagMon ((symmDiff p p').erase s))
    * (entryPoly D (symmDiff p p').card).map MvPolynomial.C

@[blueprint "def:kernel-stay-cross"
  (statement := /-- The \emph{staying part} of the tagged pencil in direction $s$: the entries
    in the columns of the block of the row,
    $$\mathrm{Stay}_{p,p'}:=[p_s=p'_s]\,[x_p=y_{p'}]\,E^{(s)}_{p,p'} .$$
    (The \emph{crossing part} is `def:kernel-cross`; the row $p$ of the tagged pencil is the
    row $p$ of $\mathrm{Stay}$ plus $z_s$ times the row $p$ of $\mathrm{Cross}$.) -/)]
noncomputable def stayMat (D : ℕ) (s : Fin D) (x y : Pos D → Bool) :
    Matrix (Pos D) (Pos D) (Polynomial (MvPolynomial (Fin D) ℤ)) :=
  Matrix.of fun p p' =>
    if side s p = side s p' then (if x p = y p' then strippedEntry D s p p' else 0) else 0

@[blueprint "def:kernel-cross"
  (statement := /-- The \emph{crossing part} of the tagged pencil in direction $s$: the
    entries in the columns of the other block, with $z_s$ stripped,
    $$\mathrm{Cross}_{p,p'}:=[p_s\ne p'_s]\,[x_p=y_{p'}]\,E^{(s)}_{p,p'} .$$ -/)]
noncomputable def crossMat (D : ℕ) (s : Fin D) (x y : Pos D → Bool) :
    Matrix (Pos D) (Pos D) (Polynomial (MvPolynomial (Fin D) ℤ)) :=
  Matrix.of fun p p' =>
    if side s p = side s p' then 0 else (if x p = y p' then strippedEntry D s p p' else 0)

@[blueprint "def:kernel-mixed"
  (statement := /-- For a set $C$ of rows (the \emph{crossing rows}), the mixed matrix
    $\mathrm{Mix}_C$ has the row $p$ of $\mathrm{Cross}$ if $p\in C$ and the row $p$ of
    $\mathrm{Stay}$ if $p\notin C$. -/)]
noncomputable def mixedMat (D : ℕ) (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D)) :
    Matrix (Pos D) (Pos D) (Polynomial (MvPolynomial (Fin D) ℤ)) :=
  Matrix.of fun p p' => if p ∈ C then crossMat D s x y p p' else stayMat D s x y p p'

@[blueprint "def:kernel-dest-side"
  (statement := /-- The \emph{destination} of the row $p$ for the set $C$ of crossing rows:
    the other block $1-p_s$ if $p\in C$, its own block $p_s$ if $p\notin C$. The row $p$ of
    $\mathrm{Mix}_C$ is supported in the columns of the destination of $p$. -/)]
def destSide {D : ℕ} (s : Fin D) (C : Finset (Pos D)) (p : Pos D) : Bool :=
  if p ∈ C then !side s p else side s p

@[blueprint "def:kernel-balanced"
  (statement := /-- A set $C$ of crossing rows is \emph{balanced} in direction $s$ if it has
    as many rows in each block: $|C\cap R_0|=|C\cap R_1|$. -/)]
def balancedSets {D : ℕ} (s : Fin D) : Finset (Finset (Pos D)) :=
  Finset.univ.filter fun C =>
    (C.filter fun p => side s p = false).card = (C.filter fun p => side s p = true).card

@[blueprint "def:kernel-pins"
  (statement := /-- The \emph{pins} of a set $C$ of crossing rows are the assignments
    $c\in\{0,1\}^C$ of a Boolean value to each crossing row; they are represented by the
    functions on all positions that vanish outside $C$ (there are $2^{|C|}$ of them). -/)]
def pinSet {D : ℕ} (C : Finset (Pos D)) : Finset (Pos D → Bool) :=
  Fintype.piFinset fun p => if p ∈ C then (Finset.univ : Finset Bool) else {false}

@[blueprint "def:kernel-pin-label"
  (statement := /-- The pinned row labels: the label of each crossing row $p\in C$ is
    replaced by its pin $c_p$, the labels $x_p$ of the other rows are kept. -/)]
def pinLabel {D : ℕ} (x : Pos D → Bool) (C : Finset (Pos D)) (c : Pos D → Bool) :
    Pos D → Bool :=
  fun p => if p ∈ C then c p else x p

@[blueprint "def:kernel-pin-of"
  (statement := /-- The pins read off the row labels: $c_p:=x_p$ for $p\in C$ (and $0$
    outside $C$). It is the only pin of $C$ that passes all the pin tests $[x_p=c_p]$,
    $p\in C$. -/)]
def pinOf {D : ℕ} (x : Pos D → Bool) (C : Finset (Pos D)) : Pos D → Bool :=
  fun p => if p ∈ C then x p else false

@[blueprint "def:kernel-row-adapted"
  (statement := /-- A permutation $\pi$ of the positions is \emph{adapted} to the set $C$ of
    crossing rows (in direction $s$) if the row $\pi(p)$ has destination $p_s$ for every
    position $p$: $\pi$ sends each block $R_g$ onto the set
    $(R_g\setminus C)\cup(C\cap R_{1-g})$ of rows with destination $g$. -/)]
def RowAdapted {D : ℕ} (s : Fin D) (C : Finset (Pos D)) (π : Equiv.Perm (Pos D)) : Prop :=
  ∀ p, destSide s C (π p) = side s p

@[blueprint "def:kernel-block-mat"
  (statement := /-- The matrix $N_g$ of the block $g\in\{0,1\}$ of direction $s$, for a set
    $C$ of crossing rows with pins $c$ and an adapted permutation $\pi$: the square matrix
    indexed by the positions of $R_g$,
    $$(N_g)_{p,p'}:=\bigl(\mathrm{Mix}_C\text{ with the pinned row labels}\bigr)_{\pi(p),p'}
      \qquad(p,p'\in R_g).$$
    Its rows are the rows $(R_g\setminus C)\cup(C\cap R_{1-g})$ with destination $g$, its
    columns are the columns of $R_g$; the entries are those of the tagged pencil with $z_s$
    stripped and with the label of each crossing row replaced by its pin. -/)]
noncomputable def blockMat (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) :
    Matrix {p : Pos D // side s p = g} {p : Pos D // side s p = g}
      (Polynomial (MvPolynomial (Fin D) ℤ)) :=
  ((mixedMat D s (pinLabel x C c) y C).submatrix π id).toSquareBlock (side s) g

@[blueprint "def:kernel-block-factor"
  (statement := /-- The factor of the block $g$:
    $$F_g^{C,c}:=\prod_{p\in C\cap R_g}[x_p=c_p]\cdot\det N_g ,$$
    the pin tests of the crossing rows whose source is the block $g$, times the determinant
    of the block matrix. -/)]
noncomputable def blockFactor (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) :
    Polynomial (MvPolynomial (Fin D) ℤ) :=
  (∏ p ∈ C.filter (fun p => side s p = g), if x p = c p then 1 else 0)
    * (blockMat D s g x y C c π).det

end TC0SubExp.Kernel
