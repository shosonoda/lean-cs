import TC0SubExp.Kernel.Defs

/-!
# Kernel K4: definitions of the tagged decomposition

Definitions (and only definitions) for the tagged pencil of one orbit, its truncation and the
orbit-labelled index of the paper (Theorem `thm:integerinput`, Lemma 21.2 of the companion and
the definition of `Λ_ω`). The theorems are in `TC0SubExp.Kernel.Tagged`.

## Representation

The tagged pencil has entries in `ℤ[z_1, …, z_D][t]`, represented as
`Polynomial (MvPolynomial (Fin D) ℤ)`: the outer (univariate) variable is the layer variable
`t`, the inner variables `z_s` are the tags of the directions. Reasons for this choice
(rather than `MvPolynomial (Option (Fin D)) ℤ` or `MvPolynomial (Fin D) ℤ[X]`):

* the coefficient of `t^k` is `Polynomial.coeff _ k`, a polynomial in `z` alone, so that the
  truncation of Lemma 21.2 is literally `∑ k ∈ range (W + 1), det.coeff k`, and its read
  degree is `MvPolynomial.totalDegree`;
* the specialization `z = 1` is the ring homomorphism
  `Polynomial.map (MvPolynomial.eval fun _ => 1)` to `ℤ[X]`, the ring of `pencil D x y`, and
  ring homomorphisms commute with determinants (`RingHom.map_det`);
* "tag degree at most layer number" is the predicate `TagBounded`:
  `∀ k, (f.coeff k).totalDegree ≤ k`; "read degree at most `n` in direction `s`" is
  `ReadBounded s n`: `∀ k, (f.coeff k).degreeOf s ≤ n`. Both are stated with Mathlib's degree
  functions and are preserved by sums and products.

The coefficient of `t^k z^α` of `f` is `(f.coeff k).coeff α` (the inner `coeff` is
`Polynomial.coeff`, the outer one is the coefficient function `AddMonoidAlgebra.coeff` of
`MvPolynomial (Fin D) ℤ`, which in this version of Mathlib is a structure and is written
`p.coeff α`).

Exponent vectors `α` of the index set are functions `Fin D → ℕ` (so that the index set is a
computable `Finset`, a filter of `Fintype.piFinset`); they are converted to `Fin D →₀ ℕ` by
`Finsupp.equivFunOnFinite.symm`.
-/

namespace TC0SubExp.Kernel

@[blueprint "def:kernel-tag-monomial"
  (statement := /-- The tag of a set $S\subseteq[D]$ of directions is the square-free monomial
    $z^S:=\prod_{s\in S}z_s\in\mathbb Z[z_1,\dots,z_D]$. -/)]
noncomputable def tagMon {D : ℕ} (S : Pos D) : MvPolynomial (Fin D) ℤ :=
  ∏ s ∈ S, MvPolynomial.X s

@[blueprint "def:kernel-tagged-layer"
  (statement := /-- The tagged layers: every swap $\tau_S$ occurring in the layer
    $L_j=\sum_{|S|\le j}g_j(|S|)\,\tau_S$ is tagged by $z^S$,
    $$L_j(z):=\sum_{S\subseteq[D],\ |S|\le j}g_j(|S|)\,z^S\,\tau_S
    \in\mathrm{Mat}(\mathbb Z[z_1,\dots,z_D]).$$ -/)]
noncomputable def taggedLayer (D j : ℕ) : Matrix (Pos D) (Pos D) (MvPolynomial (Fin D) ℤ) :=
  ∑ S ∈ (Finset.univ : Finset (Pos D)).filter (fun S => S.card ≤ j),
    (MvPolynomial.C (layerCoeff D j S.card) * tagMon S) •
      (tau S).map (MvPolynomial.C : ℤ → MvPolynomial (Fin D) ℤ)

@[blueprint "def:kernel-tagged-pencil"
  (statement := /-- The tagged, masked layer pencil of one orbit, for row labels $x$ and column
    labels $y$: the matrix $M(t,z)\in\mathrm{Mat}(\mathbb Z[z_1,\dots,z_D][t])$ with
    $$M(t,z)_{p,p'}:=[x_p=y_{p'}]\sum_{j=0}^{D}t^j\,L_j(z)_{p,p'} .$$
    At $z=\mathbf 1$ it is the masked layer pencil $\tilde M(t)$. -/)]
noncomputable def taggedPencil (D : ℕ) (x y : Pos D → Bool) :
    Matrix (Pos D) (Pos D) (Polynomial (MvPolynomial (Fin D) ℤ)) :=
  Matrix.of fun p p' =>
    if x p = y p' then
      ∑ j ∈ Finset.range (D + 1), Polynomial.C (taggedLayer D j p p') * Polynomial.X ^ j
    else 0

@[blueprint "def:kernel-entry-poly"
  (statement := /-- The entry polynomial at Hamming distance $m$:
    $e_m(t):=\sum_{j=0}^{D}g_j(m)\,t^j\in\mathbb Z[t]$, where $g_j(m)$ is the coefficient of a
    swap of length $m$ in the layer $L_j$. -/)]
noncomputable def entryPoly (D m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (D + 1), Polynomial.C (layerCoeff D j m) * Polynomial.X ^ j

@[blueprint "def:kernel-tag-bounded"
  (statement := /-- A polynomial $f\in\mathbb Z[z_1,\dots,z_D][t]$ is \emph{tag-bounded} if
    for every $k$ the coefficient of $t^k$ has total degree at most $k$ in $z$; equivalently,
    every monomial $t^kz^\alpha$ of $f$ has $|\alpha|_1\le k$ (tag degree at most layer
    number). -/)]
def TagBounded {D : ℕ} (f : Polynomial (MvPolynomial (Fin D) ℤ)) : Prop :=
  ∀ k : ℕ, (f.coeff k).totalDegree ≤ k

@[blueprint "def:kernel-read-bounded"
  (statement := /-- A polynomial $f\in\mathbb Z[z_1,\dots,z_D][t]$ has \emph{read degree at
    most $n$ in direction $s$} if every coefficient of a power of $t$ has degree at most $n$
    in $z_s$; equivalently, every monomial $t^kz^\alpha$ of $f$ has $\alpha_s\le n$. -/)]
def ReadBounded {D : ℕ} (s : Fin D) (n : ℕ) (f : Polynomial (MvPolynomial (Fin D) ℤ)) : Prop :=
  ∀ k : ℕ, (f.coeff k).degreeOf s ≤ n

@[blueprint "def:kernel-tag-trunc"
  (statement := /-- The truncation of the tagged determinant at the cutoff $W$, evaluated at
    $t=1$:
    $$P_W(z):=\mathrm{Trunc}_{t,\le W}\det M(t,z)\big|_{t=1}
      =\sum_{k=0}^{W}[t^k]\det M(t,z)\in\mathbb Z[z_1,\dots,z_D].$$ -/)]
noncomputable def tagTrunc (D : ℕ) (x y : Pos D → Bool) (W : ℕ) : MvPolynomial (Fin D) ℤ :=
  ∑ k ∈ Finset.range (W + 1), (taggedPencil D x y).det.coeff k

@[blueprint "def:kernel-tag-box"
  (statement := /-- The exponent vectors allowed at layer number $k$:
    $\{\alpha\in\mathbb N^{D} : 0\le\alpha_s\le q\ (s\in[D]),\ |\alpha|_1\le k\}$,
    $q=2^D$. -/)]
def tagBox (D k : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D => Finset.range (2 ^ D + 1)).filter fun a => ∑ s, a s ≤ k

@[blueprint "def:orb-index"
  (statement := /-- The orbit-labelled index of one orbit with $D$ active directions
    ($q=2^D$) and cutoff $W$:
    $$\Lambda(D,W):=\{\beta=(k,\alpha) : 0\le k\le W,\ 0\le\alpha_s\le q\ (s\in[D]),\
      |\alpha|_1\le k\}.$$
    The paper's $\Lambda_\omega$ is $\Lambda(d',w_\omega)$ with
    $w_\omega=\lceil 2q(\sqrt{d'}+1)\rceil$. -/)]
def tagIndex (D W : ℕ) : Finset (ℕ × (Fin D → ℕ)) :=
  (Finset.range (W + 1) ×ˢ Fintype.piFinset fun _ : Fin D => Finset.range (2 ^ D + 1)).filter
    fun β => ∑ s, β.2 s ≤ β.1

@[blueprint "def:orb-coeff"
  (statement := /-- The tagged coefficient of index $\beta=(k,\alpha)$, a function of the
    endpoint labels $x,y$ of the orbit:
    $$A_\beta(x,y):=[t^kz^\alpha]\det M(t,z)\in\mathbb Z .$$
    (The paper absorbs the orbit sign $\operatorname{sgn}(p\mapsto\bar p)$ in the determinant;
    here it is kept as an explicit factor in the statements.) -/)]
noncomputable def tagCoeff (D : ℕ) (x y : Pos D → Bool) (β : ℕ × (Fin D → ℕ)) : ℤ :=
  ((taggedPencil D x y).det.coeff β.1).coeff (Finsupp.equivFunOnFinite.symm β.2)

end TC0SubExp.Kernel
