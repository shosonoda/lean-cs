import TC0SubExp.Tuple.Defs
import TC0SubExp.Defs.Bounds

/-!
# The parameters of `thm:network`: definitions

Definition module for the semantic parameter arithmetic of Theorem `thm:network` of the paper
(the choice of `L`, `d`, `r`, `b` in its proof). The theorems are in
`TC0SubExp.Main.NetworkParamsArith` (pure arithmetic) and `TC0SubExp.Main.NetworkParams` (the
instantiation with the bounds of `TC0SubExp.Tuple.Cost`).

* `netEll`, `netDim`, `netDepth`, `netBlock`: the parameters of the paper as functions of the
  number `M` of wires, in exact integer arithmetic:
  `ℓ = ⌈log₂ log₂ (M + 4)⌉` (`L = 2 ^ ℓ`), `d = ⌊log₂ M / (3 ℓ)⌋`,
  `r = max 1 ⌊(1/8) log₂ d⌋` (`T = 2 ^ r`), `b = ⌈2 M / r⌉`.
* `NetAdmissible M ℓ d r`: the eight conditions on the parameters under which the charge bound
  is proved; the functions above satisfy them for `M ≥ netThreshold = 2 ^ 2 ^ 14`.
* `Atlas.Atlas.liftCharge A c r`: the total semantic charge of the square lifting,
  `∑_{i ≤ r} |Λ| ^ T_i · 3 · SB(c, r - i, J_{r-i})` with `T_i = 2 ^ (r - i)`: every tuple of
  every level with the size bound of its representation and of the representations of its two
  halves in its own good direction (`Network.tuple_direction`, `Network.lift_level_sem`).
* `netConst Δ a = 408 a (4 Δ + 1)`: the constant of the exponent.

## Conventions

* `Nat.log 2 M = ⌊log₂ M⌋` and `Nat.clog 2 x = ⌈log₂ x⌉`, so that
  `netEll M = ⌈log₂ log₂ (M + 4)⌉` (the least `ℓ` with `M + 4 ≤ 2 ^ 2 ^ ℓ`) and
  `netDim M = ⌊⌊log₂ M⌋ / (3 ℓ)⌋ = ⌊log₂ M / (3 ℓ)⌋`: these are the paper's parameters with
  binary logarithms. Divisions are divisions of natural numbers.
* `netDepth M ≥ 1` for every `M`, so `netBlock M = ⌈2 M / r⌉` has no junk value; all the other
  statements are for `M ≥ netThreshold` only (below, `d` can be `0`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

/-! ## The parameters as functions of the number of wires -/

@[blueprint "def:network-params-ell"
  (statement := /-- \textbf{The parameter $\ell$ of the network theorem} (the letters of the
    atlas are $[L]$, $L=2^\ell$): for $M$ wires,
    $$\ell(M):=\lceil\log_2\log_2(M+4)\rceil,$$
    the least $\ell$ with $M+4\le2^{2^\ell}$; this is the paper's
    $L=2^{\lceil\log\log(M+4)\rceil}$, so $\log_2(M+4)\le L<2\log_2(M+4)$. -/)]
def netEll (M : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 (M + 4))

@[blueprint "def:network-params-dim"
  (statement := /-- \textbf{The dimension $d$ of the network theorem} (the words of the atlas
    are $[L]^d$): for $M$ wires,
    $$d(M):=\Bigl\lfloor\frac{\lfloor\log_2M\rfloor}{3\,\ell(M)}\Bigr\rfloor
      =\Bigl\lfloor\frac{\log M}{3\log L}\Bigr\rfloor,$$
    the paper's choice; so $K^3=L^{3d}\le M$ for $K=L^d$. -/)]
def netDim (M : ℕ) : ℕ := Nat.log 2 M / (3 * netEll M)

@[blueprint "def:network-params-depth"
  (statement := /-- \textbf{The depth $r$ of the square lifting in the network theorem}
    (the number of descent blocks; the tuples have length at most $T=2^r$): for $M$ wires,
    $$r(M):=\max\bigl(1,\ \lfloor\tfrac18\lfloor\log_2d(M)\rfloor\rfloor\bigr)
      =\max\bigl(1,\ \lfloor\tfrac18\log_2 d(M)\rfloor\bigr),$$
    the paper's choice; so $T^8\le d$ as soon as $d\ge256$. -/)]
def netDepth (M : ℕ) : ℕ := max 1 (Nat.log 2 (netDim M) / 8)

@[blueprint "def:network-params-block"
  (statement := /-- \textbf{The size $b$ of the descent blocks in the network theorem}:
    $b(M):=\lceil 2M/r(M)\rceil$, so that the $2M$ endpoint bits can be partitioned into
    $r(M)$ blocks of at most $b(M)$ bits. -/)]
def netBlock (M : ℕ) : ℕ := (2 * M + netDepth M - 1) / netDepth M

@[blueprint "def:network-params-threshold"
  (statement := /-- \textbf{The threshold of the network theorem}: $M_0:=2^{2^{14}}$. For
    $M\ge M_0$ the parameters $\ell(M)$, $d(M)$, $r(M)$ are admissible (in particular
    $d\ge256$ and $T^8\le d$); it does not depend on the degree bound. Smaller networks are
    not covered by the charge bound (they are treated by enumerating the $2M\le2M_0$
    endpoint bits). -/)]
def netThreshold : ℕ := 2 ^ 2 ^ 14

@[blueprint "def:network-params-const"
  (statement := /-- \textbf{The constant of the network theorem}: for a degree bound $\Delta$
    and a degree $a$ of the polynomial overhead, $C(\Delta,a):=408\,a\,(4\Delta+1)$. -/)]
def netConst (Δ a : ℕ) : ℕ := 408 * a * (4 * Δ + 1)

@[blueprint "def:network-params"
  (statement := /-- \textbf{Admissible parameters for the network theorem.} For a number $M$
    of wires, the parameters $\ell$ (letters $[L]$, $L=2^\ell$), $d$ (words $[L]^d$,
    $K=L^d$) and $r$ (depth of the square lifting, $T=2^r$) are \emph{admissible} if
    \begin{enumerate}
    \item $\ell\ge1$ and $r\ge1$;
    \item $T^8=2^{8r}\le d<2^{8r+8}$ (so $T=\Theta(d^{1/8})$ and $r=\lfloor\frac18\log_2d
      \rfloor$);
    \item $K^2\le M$ (so the number of cells is $N\le M+cK^2\le(c+1)M$);
    \item $r\le L$ (so the tables of the physical blocks cost at most $2^{O(M/r)}$);
    \item $\ell\le34\,r$ and $M+4\le2^{2^\ell}$ (so $\log_2\log_2(M+4)\le\ell\le34\,r$:
      the depth is of the order of $\log\log M$).
    \end{enumerate}
    These are the properties of the parameters used in the resource analysis of
    Theorem \texttt{thm:network}; the paper's choice satisfies them for
    $M\ge2^{2^{14}}$. -/)]
structure NetAdmissible (M ℓ d r : ℕ) : Prop where
  /-- `L = 2 ^ ℓ ≥ 2`. -/
  ell_pos : 0 < ℓ
  /-- At least one descent block. -/
  depth_pos : 0 < r
  /-- `T ^ 8 ≤ d` for `T = 2 ^ r`. -/
  pow_depth_le : 2 ^ (8 * r) ≤ d
  /-- `d < (2 T) ^ 8`. -/
  dim_lt : d < 2 ^ (8 * r + 8)
  /-- `K ^ 2 ≤ M` for `K = L ^ d`. -/
  words_sq_le : ((2 ^ ℓ) ^ d) ^ 2 ≤ M
  /-- `r ≤ L`. -/
  depth_le : r ≤ 2 ^ ℓ
  /-- `ℓ ≤ 34 r`. -/
  ell_le : ℓ ≤ 34 * r
  /-- `log₂ log₂ (M + 4) ≤ ℓ`. -/
  card_le : M + 4 ≤ 2 ^ 2 ^ ℓ

/-! ## The total charge of the square lifting -/

namespace Atlas

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "def:network-charge"
  (statement := /-- \textbf{The semantic charge of the square lifting of a network.} For an
    atlas with words in $[L]^d$, the sharp index set $\Lambda$, a constant $c$ and a depth
    $r$ (levels $0\le i\le r$, tuples of length $T_i=2^{r-i}$, crossing budgets
    $J_k=\lfloor2\cdot2^kN/\sqrt d\rfloor$):
    $$S:=\sum_{i=0}^{r}|\Lambda|^{T_i}\cdot3\cdot\mathrm{SB}(c,\,r-i,\,J_{r-i}).$$
    It bounds the total size of the block-product representations used by the lifting: at
    level $i$ there are $|\Lambda|^{T_i}$ tuples, and each of them is charged for its
    representation and for the representations of its two halves in its own good direction,
    each of size at most $\mathrm{SB}(c,r-i,J_{r-i})$ (\texttt{lem:tuple-direction}). The
    number of terms of \texttt{eq:specializationcost}, $1+\sum_i|\Lambda|^{T_i}$, and the
    bound $S_{\max}$ on the size of a representation are at most $S$ when $\Lambda$ is not
    empty. -/)]
noncomputable def liftCharge [Fintype E] (A : Atlas G d L) (c r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1),
    (A.globalIndex A.sharpCut).card ^ 2 ^ (r - i)
      * (3 * A.tupleSizeBound c (r - i) (A.goodBudget (r - i)))

end Atlas

end Atlas

end TC0SubExp
