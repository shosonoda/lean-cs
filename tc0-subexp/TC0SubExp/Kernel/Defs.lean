import Mathlib
import Architect

/-!
# Kernel: definitions

Definitions (and only definitions) of the first part of the semantic kernel: the parity
windows of Theorem `thm:integerinput` (K1) and the swap operators on the cube `{0,1}^D` (K2).
The theorems are in `TC0SubExp.Kernel.Windows` and `TC0SubExp.Kernel.Swap`.

Conventions.

* `D` is the number of active directions of one orbit. A *position* is a subset of the set
  `Fin D` of directions (the set of coordinates equal to `1`), `Pos D := Finset (Fin D)`.
  The same type is used for the sets `S` of flipped directions and for the indices `c` of the
  characters; `p ⊕ 1_S` is the symmetric difference `symmDiff p S`, the weight of a character is
  `c.card`.
* Generalized binomial coefficients of integers are Mathlib's `Ring.choose` on `ℤ`
  (computable; `Ring.choose_natCast` and the Chu-Vandermonde identity `Ring.add_choose_eq` are
  available).
* Everything is over `ℤ`: operators are matrices `Matrix (Pos D) (Pos D) ℤ` acting on vectors
  `Pos D → ℤ` by `Matrix.mulVec`.
* Subtraction on `ℕ` is truncated, so every definition makes sense for all `j` (also `j > D`);
  the paper uses `0 ≤ j ≤ D`.
-/

namespace TC0SubExp.Kernel

/-! ## K1: parity windows -/

@[blueprint "def:kernel-window-start"
  (statement := /-- For $0\le j\le D$, the left end of the $j$-th parity window is
    $a_j := \lfloor (D-j)/2\rfloor$. -/)]
def winStart (D j : ℕ) : ℕ := (D - j) / 2

@[blueprint "def:kernel-window"
  (statement := /-- The $j$-th parity window is the integer interval
    $I_j := \{a_j,\dots,a_j+j\}$, where $a_j=\lfloor (D-j)/2\rfloor$. -/)]
def window (D j : ℕ) : Finset ℕ := Finset.Icc (winStart D j) (winStart D j + j)

@[blueprint "def:kernel-window-poly"
  (statement := /-- The window polynomial, evaluated at an integer $k$:
    $$p_j(k) := (-1)^{a_j}\sum_{\ell=0}^{j}(-2)^{\ell}\binom{k-a_j}{\ell},$$
    with the generalized binomial coefficient of the integer $k-a_j$. -/)]
def winPoly (D j : ℕ) (k : ℤ) : ℤ :=
  (-1) ^ winStart D j *
    ∑ ℓ ∈ Finset.range (j + 1), (-2) ^ ℓ * Ring.choose (k - (winStart D j : ℤ)) ℓ

@[blueprint "def:kernel-window-coeff"
  (statement := /-- The coefficients of $p_j$ in the basis $(-2)^r\binom{k}{r}$:
    $$c_{j,r} := (-1)^{a_j}\sum_{\ell=r}^{j}(-2)^{\ell-r}\binom{-a_j}{\ell-r}\in\mathbb Z .$$ -/)]
def winCoeff (D j r : ℕ) : ℤ :=
  (-1) ^ winStart D j *
    ∑ ℓ ∈ Finset.Icc r j, (-2) ^ (ℓ - r) * Ring.choose (-(winStart D j : ℤ)) (ℓ - r)

@[blueprint "def:kernel-least-window"
  (statement := /-- The index of the least window containing the weight $k$:
    $2k-D$ if $2k\ge D$, and $D-2k-1$ if $2k<D$. -/)]
def leastWindow (D k : ℕ) : ℕ := if D ≤ 2 * k then 2 * k - D else D - 2 * k - 1

/-! ## K2: swap operators and characters -/

@[blueprint "def:kernel-pos"
  (statement := /-- The positions of one orbit with $D$ active directions are the points of
    the cube $\{0,1\}^D$, identified with the subsets of the set $[D]$ of directions. Sets $S$
    of flipped directions and indices $c$ of characters are also subsets of $[D]$. -/)]
abbrev Pos (D : ℕ) : Type := Finset (Fin D)

@[blueprint "def:kernel-swap-perm"
  (statement := /-- For $S\subseteq[D]$, the involution $p\mapsto p\oplus\mathbf 1_S$ of the
    set of positions (the symmetric difference with $S$). -/)]
def swapPerm {D : ℕ} (S : Pos D) : Equiv.Perm (Pos D) :=
  Function.Involutive.toPerm (fun p => symmDiff p S) (symmDiff_left_involutive S)

@[blueprint "def:kernel-swap"
  (statement := /-- The swap $\tau_S$ (a swap read of length $|S|$) is the permutation matrix
    of $p\mapsto p\oplus\mathbf 1_S$: $(\tau_S)_{p,p'}=[p\oplus\mathbf 1_S=p']$, an integer
    matrix indexed by positions. $\tau_{[D]}$ is the antipodal map. -/)]
def tau {D : ℕ} (S : Pos D) : Matrix (Pos D) (Pos D) ℤ := (swapPerm S).permMatrix ℤ

@[blueprint "def:kernel-N"
  (statement := /-- For a direction $s$, $N_s := \tau_{\{s\}} - I$. -/)]
def swapN {D : ℕ} (s : Fin D) : Matrix (Pos D) (Pos D) ℤ := tau {s} - 1

@[blueprint "def:kernel-N-prod"
  (statement := /-- For $S\subseteq[D]$, the product $\prod_{s\in S}N_s$, taken in the
    increasing order of the directions (the $N_s$ commute, so the order is immaterial; no
    result below uses the commutativity). -/)]
def swapNProd {D : ℕ} (S : Pos D) : Matrix (Pos D) (Pos D) ℤ :=
  ((List.finRange D).map fun s => if s ∈ S then swapN s else 1).prod

@[blueprint "def:kernel-esymm"
  (statement := /-- The elementary symmetric polynomial of the operators $N_1,\dots,N_D$:
    $$e_r(N_1,\dots,N_D) := \sum_{S\subseteq[D],\ |S|=r}\ \prod_{s\in S}N_s .$$ -/)]
def swapESymm (D r : ℕ) : Matrix (Pos D) (Pos D) ℤ :=
  ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin D)), swapNProd S

@[blueprint "def:kernel-char"
  (statement := /-- The character of index $c\subseteq[D]$ is the vector
    $\chi_c(p) := (-1)^{c\cdot p} = (-1)^{|c\cap p|}$; its weight is $|c|$. -/)]
def chi {D : ℕ} (c : Pos D) : Pos D → ℤ := fun p => (-1) ^ (c ∩ p).card

@[blueprint "def:kernel-A"
  (statement := /-- The window operator
    $$A_j := \sum_{r=0}^{j} c_{j,r}\, e_r(N_1,\dots,N_D),$$
    an integer matrix indexed by positions. -/)]
def opA (D j : ℕ) : Matrix (Pos D) (Pos D) ℤ :=
  ∑ r ∈ Finset.range (j + 1), winCoeff D j r • swapESymm D r

@[blueprint "def:kernel-layer"
  (statement := /-- The layers: $L_0 := A_0$ and $L_j := A_j - A_{j-1}$ for $j\ge 1$. -/)]
def layer (D : ℕ) : ℕ → Matrix (Pos D) (Pos D) ℤ
  | 0 => opA D 0
  | j + 1 => opA D (j + 1) - opA D j

@[blueprint "def:kernel-swap-coeff"
  (statement := /-- The coefficient of a swap $\tau_S$ with $|S|=m$ in $A_j$:
    $$g^A_j(m) := \sum_{r=m}^{j} c_{j,r}\,(-1)^{r-m}\binom{D-m}{r-m}$$
    (it is $0$ for $m>j$). -/)]
def swapCoeff (D j m : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc m j, winCoeff D j r * ((-1) ^ (r - m) * ((D - m).choose (r - m) : ℤ))

@[blueprint "def:kernel-layer-coeff"
  (statement := /-- The coefficient of a swap $\tau_S$ with $|S|=m$ in the layer $L_j$:
    $g_0(m) := g^A_0(m)$ and $g_j(m) := g^A_j(m) - g^A_{j-1}(m)$ for $j\ge1$. -/)]
def layerCoeff (D : ℕ) : ℕ → ℕ → ℤ
  | 0, m => swapCoeff D 0 m
  | j + 1, m => swapCoeff D (j + 1) m - swapCoeff D j m

/-! ## K3: the masked layer pencil

Row labels are `x : Pos D → Bool`, column labels are `y : Pos D → Bool` (one endpoint bit per
position of the orbit). The theorems are in `TC0SubExp.Kernel.Degree`. -/

@[blueprint "def:kernel-mask"
  (statement := /-- The equality mask of a matrix $B$ indexed by positions, for row labels
    $x$ and column labels $y$: $(B^{x,y})_{p,p'} := [x_p=y_{p'}]\,B_{p,p'}$. -/)]
def maskMat {D : ℕ} {R : Type*} [Zero R] (x y : Pos D → Bool)
    (B : Matrix (Pos D) (Pos D) R) : Matrix (Pos D) (Pos D) R :=
  Matrix.of fun p p' => if x p = y p' then B p p' else 0

@[blueprint "def:kernel-pencil"
  (statement := /-- The masked layer pencil $\tilde M(t)\in\mathrm{Mat}(\mathbb Z[t])$ of one
    orbit (at $z=1$), for row labels $x$ and column labels $y$:
    $$\tilde M(t)_{p,p'} := [x_p=y_{p'}]\sum_{j=0}^{D}t^j\,(L_j)_{p,p'} .$$ -/)]
noncomputable def pencil (D : ℕ) (x y : Pos D → Bool) :
    Matrix (Pos D) (Pos D) (Polynomial ℤ) :=
  Matrix.of fun p p' =>
    if x p = y p' then
      ∑ j ∈ Finset.range (D + 1), Polynomial.C (layer D j p p') * Polynomial.X ^ j
    else 0

@[blueprint "def:kernel-antipode"
  (statement := /-- The antipodal position $\bar p := p\oplus\mathbf 1_{[D]}$ (the complement
    of $p$ in $[D]$). -/)]
def antipode {D : ℕ} (p : Pos D) : Pos D := symmDiff p Finset.univ

@[blueprint "def:kernel-deg-budget"
  (statement := /-- The sharp degree budget of an orbit with $D$ active directions
    ($q=2^D$):
    $$\mathrm{bud}(D) := \sum_{j=1}^{D}\min\bigl\{2^D,\ 2\,\#\{c\subseteq[D] :
    |c|\notin I_{j-1}\}\bigr\} = \sum_{j=1}^{D}\min\bigl\{q,\ 2q\Pr[K_0\notin I_{j-1}]\bigr\},
    \qquad K_0\sim\mathrm{Bin}(D,1/2).$$ -/)]
def degBudget (D : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 D,
    min (2 ^ D)
      (2 * ((Finset.univ : Finset (Pos D)).filter fun c => c.card ∉ window D (j - 1)).card)

end TC0SubExp.Kernel
