import TC0SubExp.Defs.Network
import TC0SubExp.Kernel.RowSplitDefs

/-!
# Kernel K5 and K7: definitions connecting an atlas with the per-orbit kernel

Definitions (and only definitions) for the global decomposition of the wire-equality function
of an incidence network over an atlas (Lemma `lem:orb` of the sequel, semantic part), its read
vector, and the block-product form of the number of solutions (the case `T = 1` of Lemma
`lem:tuple`; companion Theorem 21.3 without machines). The statements are in
`TC0SubExp.Kernel.Global`. Every definition is mirrored literally by Python test scripts.

## From an atlas to cubes (objects the manuscripts leave undefined)

An atlas `A : Atlas G d L` (`TC0SubExp.Atlas.Defs`) gives every vertex a word of `[L]^d` and
places every wire in a cell `(a, b, i)`; the orbit `ω = (σ, i)` consists of the cells of copy
index `i` whose pair of words has signature `σ`.

* **Active directions and coordinates.** `D_ω = σ.active.card` (`Atlas.orbitDim`). The active
  directions are enumerated increasingly: `σ.dir i` is the `i`-th active direction
  (`i : Fin D_ω`), `σ.dirIndex s : Option (Fin D_ω)` is the inverse (`none` if `s` is not
  active).
* **Which letter is `0`.** In an active direction `s` the signature has two letters
  `(σ s).inf < (σ s).sup`. The coordinate `i` of a position is `1` iff the word has the *larger*
  letter in direction `σ.dir i`: `σ.cubePos a = {i | a (σ.dir i) = (σ (σ.dir i)).sup}`. The
  inverse maps are `σ.srcWord p` and `σ.tgtWord p = σ.srcWord (antipode p)`.
* **Cells, rows, columns.** The cell of an orbit `ω` at position `p` has source word
  `σ.srcWord p` and target word `σ.tgtWord p`. The *row* at position `p` is the row of that
  cell (its `U`-end); the *column* at position `p'` belongs to the cell at position
  `antipode p'` (its `V`-end), so that the wire of the cell at `p` joins row `p` with column
  `antipode p`, as in `TC0SubExp.Kernel.Defs`. Hence the row at `p` and the column at `p'`
  both lie in the physical block of the letter `(σ.srcWord p) s`, resp. `(σ.srcWord p') s`, of
  every direction `s`, and for an active direction `s = σ.dir i` this letter is determined by
  `side i p`.
* **Dummy labels.** A cell in which no wire is placed is *padded*: its row and its column are
  labelled `false` (the paper's "dummy labels fixed to zero"). `Atlas.rowLabel ω x p` is
  `x e` for the wire `e` placed in the cell of `ω` at `p`, and `false` if the cell is padded;
  it is defined without choice as "some wire placed there has `x e = true`". With this choice
  the factor of a padded cell in the wire function of its orbit is `[false = false] = 1`, so
  `W = ∏_ω W_ω` holds exactly, also for orbits that contain no wire at all.
* **Sign.** The orbit sign `sgn (p ↦ antipode p)` is *not* absorbed in the coefficients:
  `Atlas.globalSign A = ∏_ω sgn_ω` (`= (-1) ^ #{ω | D_ω = 1}`) is an explicit factor.
* **Cutoffs.** The index set `Atlas.globalIndex A w = ∏_ω tagIndex D_ω (w ω)` takes the cutoffs
  `w : A.Orbit → ℕ` as a parameter; the statements need `degBudget D_ω ≤ w ω`. `Atlas.sharpCut`
  is `degBudget D_ω`, `Atlas.paperCut` is the paper's `w_ω = ⌈2 q_ω (√d' + 1)⌉`.

## Row splitting records (objects of the proof of `lem:tuple`)

For a direction `s` and an index `λ`, a *record* `ρ` gives, for every orbit in which `s` is
active (with local index `i`), a triple `(C, c, a)`: a balanced set `C` of crossing rows with
`C.card = α_i`, pins `c ∈ pinSet C`, and an *allocation* `a = (k⁰, α⁰)` of the remaining
exponents to the block of the smaller letter (the block of the larger letter receives
`allocRest`). For the other orbits the record is trivial. The physical blocks of the direction
`s` are indexed by the letters `g : Fin L`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

/-! ## Per-orbit part: allocations and records -/

namespace Kernel

@[blueprint "def:global-tag-coeff-of"
  (statement := /-- The coefficient of $t^kz^\alpha$ of a polynomial
    $f\in\mathbb Z[z_1,\dots,z_D][t]$, for $\beta=(k,\alpha)$: $[t^kz^\alpha]f\in\mathbb Z$.
    (The tagged coefficient $A_\beta(x,y)$ is this coefficient of $\det M(t,z)$.) -/)]
noncomputable def tagCoeffOf {D : ℕ} (f : Polynomial (MvPolynomial (Fin D) ℤ))
    (β : ℕ × (Fin D → ℕ)) : ℤ :=
  (f.coeff β.1).coeff (Finsupp.equivFunOnFinite.symm β.2)

@[blueprint "def:global-orbit-rec"
  (statement := /-- A \emph{row-splitting record} of one orbit with $D$ active directions is a
    triple $(C,c,a)$: a set $C$ of positions (the crossing rows), pins $c:\{0,1\}^D\to\{0,1\}$
    and an allocation $a=(k^0,\alpha^0)\in\mathbb N\times\mathbb N^D$. -/)]
abbrev OrbitRec (D : ℕ) : Type := Finset (Pos D) × (Pos D → Bool) × (ℕ × (Fin D → ℕ))

@[blueprint "def:global-alloc-set"
  (statement := /-- The \emph{allocations} of an exponent $\beta=(k,\alpha)$ in direction $i$:
    the exponents $a=(k^0,\alpha^0)$ given to the block of the smaller letter,
    $$\mathrm{Alloc}_i(\beta):=\{(k^0,\alpha^0):\ k^0\le k,\ \alpha^0_i=0,\
      \alpha^0_j\le\alpha_j\ (j\ne i)\}.$$ -/)]
def allocSet {D : ℕ} (i : Fin D) (β : ℕ × (Fin D → ℕ)) : Finset (ℕ × (Fin D → ℕ)) :=
  Finset.range (β.1 + 1) ×ˢ
    Fintype.piFinset fun j => if j = i then ({0} : Finset ℕ) else Finset.range (β.2 j + 1)

@[blueprint "def:global-alloc-rest"
  (statement := /-- The exponent left to the block of the larger letter by an allocation
    $a=(k^0,\alpha^0)$ of $\beta=(k,\alpha)$ in direction $i$:
    $(k-k^0,\ \alpha')$ with $\alpha'_i=0$ and $\alpha'_j=\alpha_j-\alpha^0_j$ for $j\ne i$
    (the exponent $\alpha_i$ of $z_i$ is carried by the crossing rows). -/)]
def allocRest {D : ℕ} (i : Fin D) (β a : ℕ × (Fin D → ℕ)) : ℕ × (Fin D → ℕ) :=
  (β.1 - a.1, fun j => if j = i then 0 else β.2 j - a.2 j)

@[blueprint "def:global-orbit-recs"
  (statement := /-- The row-splitting records of one orbit for an exponent $\beta=(k,\alpha)$.
    If the direction is not active in the orbit there is one trivial record. If it is active,
    with local index $i$, the records are the triples $(C,c,a)$ with $C$ balanced in direction
    $i$, $|C|=\alpha_i$ (the number of crossing rows is the exponent of $z_i$),
    $c\in\{0,1\}^C$ and $a\in\mathrm{Alloc}_i(\beta)$. -/)]
def orbitRecs {D : ℕ} (o : Option (Fin D)) (β : ℕ × (Fin D → ℕ)) : Finset (OrbitRec D) :=
  match o with
  | none => {(∅, fun _ => false, (0, fun _ => 0))}
  | some i =>
    ((((balancedSets i).filter fun C => C.card = β.2 i) ×ˢ
        ((Finset.univ : Finset (Pos D → Bool)) ×ˢ allocSet i β)).filter
      fun r => r.2.1 ∈ pinSet r.1)

@[blueprint "def:global-adapted-family"
  (statement := /-- A \emph{family of adapted permutations} gives, for every $D$, every
    direction $i\in[D]$ and every balanced set $C$ of rows of the cube $\{0,1\}^D$, a
    permutation $\pi_{D,i}(C)$ of the positions adapted to $C$ in direction $i$ (it sends each
    block onto the set of rows whose destination is this block). Its signs are the signs of
    the row splitting. -/)]
def IsAdaptedFamily (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) : Prop :=
  ∀ (D : ℕ) (i : Fin D), ∀ C ∈ balancedSets i, RowAdapted i C (π D i C)

@[blueprint "def:global-orbit-rec-sign"
  (statement := /-- The sign of a record of one orbit: $1$ if the direction is not active,
    and $\operatorname{sgn}\pi_i(C)$ if it is active with local index $i$ and the record is
    $(C,c,a)$. -/)]
def orbitRecSign {D : ℕ} (o : Option (Fin D)) (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (r : OrbitRec D) : ℤ :=
  match o with
  | none => 1
  | some i => ((Equiv.Perm.sign (π i r.1) : ℤˣ) : ℤ)

@[blueprint "def:global-side-coeff"
  (statement := /-- The scalar contributed by one orbit to the block of its smaller letter
    ($g=0$) or of its larger letter ($g=1$) in the chosen direction, for the exponent $\beta$
    and the record $(C,c,a)$. If the direction is active with local index $i$:
    $$[t^{k^0}z^{\alpha^0}]\,F_0^{C,c}\quad(g=0),\qquad
      [t^{k-k^0}z^{\alpha'}]\,F_1^{C,c}\quad(g=1),$$
    the coefficients of the block factors of the row splitting at the allocated exponents. If
    the direction is not active the orbit lies in one block and the scalar is the whole
    tagged coefficient $[t^kz^\alpha]\det M(t,z)$ for $g=0$ and $1$ for $g=1$. -/)]
noncomputable def sideCoeff (D : ℕ) (o : Option (Fin D)) (g : Bool) (x y : Pos D → Bool)
    (β : ℕ × (Fin D → ℕ)) (r : OrbitRec D)
    (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) : ℤ :=
  match o, g with
  | none, false => tagCoeff D x y β
  | none, true => 1
  | some i, g =>
    tagCoeffOf (blockFactor D i g x y r.1 r.2.1 (π i r.1))
      (if g then allocRest i β r.2.2 else r.2.2)

end Kernel

/-! ## Signatures: the cube of an orbit -/

namespace Atlas

open Kernel

section Sig

variable {d L : ℕ}

@[blueprint "def:global-sig-dir"
  (statement := /-- The active directions of a signature $\sigma$ are enumerated in
    increasing order: $\mathrm{dir}_\sigma(i)$ is the $i$-th active direction,
    $i\in[|D_\sigma|]$. -/)]
def Sig.dir (σ : Sig d L) : Fin σ.active.card → Fin d := σ.active.orderEmbOfFin rfl

@[blueprint "def:global-sig-dir-index"
  (statement := /-- The local index of a direction $s\in[d]$ in a signature $\sigma$: the
    $i$ with $\mathrm{dir}_\sigma(i)=s$ if $s$ is active, and nothing otherwise. -/)]
def Sig.dirIndex (σ : Sig d L) (s : Fin d) : Option (Fin σ.active.card) :=
  if h : s ∈ σ.active then some ((σ.active.orderIsoOfFin rfl).symm ⟨s, h⟩) else none

@[blueprint "def:orbit-cube"
  (statement := /-- \textbf{The cube of an orbit.} Let $\sigma$ be a signature with active set
    $D_\sigma$, $D:=|D_\sigma|$. The position of a word $a$ in the cube $\{0,1\}^D$ is
    $$\mathrm{pos}_\sigma(a):=\{i\in[D]:\ a_{s}=\max\sigma_{s},\ s=\mathrm{dir}_\sigma(i)\}:$$
    the coordinate $i$ is $1$ iff $a$ has the larger of the two letters of $\sigma$ in the
    $i$-th active direction. The cell $(a,b,\cdot)$ of an orbit of signature
    $\sigma=\sigma(a,b)$ is at the position $\mathrm{pos}_\sigma(a)$ of its source word; then
    $\mathrm{pos}_\sigma(b)$ is the antipodal position. -/)]
def Sig.cubePos (σ : Sig d L) (a : Word d L) : Pos σ.active.card :=
  univ.filter fun i => a (σ.dir i) = (σ (σ.dir i)).sup

@[blueprint "def:global-src-word"
  (statement := /-- The source word of the position $p$ of the cube of a signature $\sigma$:
    in the $i$-th active direction $s$ it has the larger letter of $\sigma_s$ if $i\in p$ and
    the smaller one otherwise; in a direction that is not active it has the letter of
    $\sigma_s$. -/)]
def Sig.srcWord (σ : Sig d L) (p : Pos σ.active.card) : Word d L := fun s =>
  match σ.dirIndex s with
  | some i => if i ∈ p then (σ s).sup else (σ s).inf
  | none => (σ s).inf

@[blueprint "def:global-tgt-word"
  (statement := /-- The target word of the position $p$: the source word of the antipodal
    position $\bar p$ (the other letter in every active direction). -/)]
def Sig.tgtWord (σ : Sig d L) (p : Pos σ.active.card) : Word d L := σ.srcWord (antipode p)

end Sig

/-! ## Orbits of an atlas: labels, wire functions, index, read vector -/

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "def:global-orbit-dim"
  (statement := /-- The number of active directions of an orbit $\omega=(\sigma,i)$:
    $d_\omega:=|D_\omega|=|D_\sigma|$; the orbit has $q_\omega=2^{d_\omega}$ cells. -/)]
abbrev orbitDim (A : Atlas G d L) (ω : A.Orbit) : ℕ := ω.signature.active.card

@[blueprint "def:global-cell-pos"
  (statement := /-- The position of a cell $(a,b,i)$ in the cube of its orbit:
    $\mathrm{pos}_{\sigma(a,b)}(a)$. -/)]
def Cell.pos {A : Atlas G d L} (x : A.Cell) : Pos (A.orbitDim x.orbit) :=
  x.orbit.signature.cubePos x.src

@[blueprint "def:global-index-type"
  (statement := /-- An \emph{index} $\lambda=(\beta_\omega)_\omega$ gives every orbit
    $\omega$ an exponent $\beta_\omega=(k_\omega,\alpha_\omega)\in\mathbb N\times
    \mathbb N^{d_\omega}$. -/)]
abbrev Index (A : Atlas G d L) : Type := (ω : A.Orbit) → ℕ × (Fin (A.orbitDim ω) → ℕ)

section Labels

variable [Fintype E]

@[blueprint "def:global-row-label"
  (statement := /-- \textbf{Row labels of an orbit.} For an assignment $x$ of the
    $U$-endpoint bits, the label of the row at position $p$ of the orbit $\omega$ is
    $$x^\omega_p:=\begin{cases}x_e&\text{if the wire }e\text{ is placed in the cell of }
      \omega\text{ at position }p,\\ 0&\text{if this cell is padded (dummy label).}\end{cases}$$
    In Lean: ``some wire $e$ placed in $\omega$ whose source word is at position $p$ has
    $x_e=1$'' (at most one wire is placed in a cell). -/)]
def rowLabel (A : Atlas G d L) (ω : A.Orbit) (x : E → Bool) : Pos (A.orbitDim ω) → Bool :=
  fun p => decide (∃ e : E, (A.place e).orbit = ω ∧
    ω.signature.cubePos (A.labU (G.src e)) = p ∧ x e = true)

@[blueprint "def:global-col-label"
  (statement := /-- \textbf{Column labels of an orbit.} For an assignment $y$ of the
    $V$-endpoint bits, the label of the column at position $p'$ of the orbit $\omega$ is
    $y^\omega_{p'}:=y_e$ if the wire $e$ is placed in the cell of $\omega$ whose \emph{target}
    word is at position $p'$ (the cell at the antipodal position $\bar p'$), and $0$ if this
    cell is padded. -/)]
def colLabel (A : Atlas G d L) (ω : A.Orbit) (y : E → Bool) : Pos (A.orbitDim ω) → Bool :=
  fun p => decide (∃ e : E, (A.place e).orbit = ω ∧
    ω.signature.cubePos (A.labV (G.tgt e)) = p ∧ y e = true)

@[blueprint "def:global-orbit-wire"
  (statement := /-- The wire function of an orbit:
    $$W_\omega(X):=\prod_{p\in\{0,1\}^{d_\omega}}[x^\omega_p=y^\omega_{\bar p}],$$
    the product over the cells of $\omega$; a padded cell contributes $[0=0]=1$. -/)]
def orbitWire (A : Atlas G d L) (ω : A.Orbit) (x y : E → Bool) : ℤ :=
  ∏ p : Pos (A.orbitDim ω), if A.rowLabel ω x p = A.colLabel ω y (antipode p) then 1 else 0

@[blueprint "def:global-coeff"
  (statement := /-- The coefficient function of an index $\lambda=(\beta_\omega)_\omega$:
    $$A_\lambda(X):=\prod_\omega[t^{k_\omega}z^{\alpha_\omega}]\det M_\omega(t,z)
      \in\mathbb Z,\qquad\beta_\omega=(k_\omega,\alpha_\omega),$$
    where $M_\omega$ is the tagged pencil of the orbit $\omega$ for the labels
    $x^\omega,y^\omega$. The orbit signs are \emph{not} absorbed: the paper's $A_\lambda$ is
    $\varepsilon\,A_\lambda$ with the global sign $\varepsilon$. -/)]
noncomputable def globalCoeff (A : Atlas G d L) (lam : A.Index) (x y : E → Bool) : ℤ :=
  ∏ ω, tagCoeff (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y) (lam ω)

end Labels

@[blueprint "def:global-orbit-sign"
  (statement := /-- The sign of an orbit: $\operatorname{sgn}(p\mapsto\bar p)$ on the cube
    $\{0,1\}^{d_\omega}$ ($-1$ if $d_\omega=1$, and $+1$ otherwise). -/)]
def orbitSign (A : Atlas G d L) (ω : A.Orbit) : ℤ :=
  ((Equiv.Perm.sign (swapPerm (Finset.univ : Pos (A.orbitDim ω))) : ℤˣ) : ℤ)

@[blueprint "def:global-sign"
  (statement := /-- The global sign of an atlas:
    $\varepsilon:=\prod_\omega\operatorname{sgn}(p\mapsto\bar p)=(-1)^{\#\{\omega:\
    d_\omega=1\}}$. -/)]
def globalSign (A : Atlas G d L) : ℤ := ∏ ω, A.orbitSign ω

@[blueprint "def:global-index"
  (statement := /-- \textbf{The global index set.} For cutoffs $w=(w_\omega)_\omega$,
    $$\Lambda:=\prod_\omega\Lambda_\omega,\qquad\Lambda_\omega:=\Lambda(d_\omega,w_\omega)
      =\{(k,\alpha):\ 0\le k\le w_\omega,\ 0\le\alpha_s\le q_\omega,\ |\alpha|_1\le k\}.$$ -/)]
def globalIndex (A : Atlas G d L) (w : A.Orbit → ℕ) : Finset A.Index :=
  Fintype.piFinset fun ω => tagIndex (A.orbitDim ω) (w ω)

@[blueprint "def:global-sharp-cut"
  (statement := /-- The sharp cutoffs: $w_\omega:=\mathrm{bud}(d_\omega)$, the sharp degree
    budget of the orbit. -/)]
def sharpCut (A : Atlas G d L) : A.Orbit → ℕ := fun ω => degBudget (A.orbitDim ω)

@[blueprint "def:global-paper-cut"
  (statement := /-- The cutoffs of the paper:
    $w_\omega:=\lceil 2q_\omega(\sqrt{d_\omega}+1)\rceil$, $q_\omega=2^{d_\omega}$. -/)]
noncomputable def paperCut (A : Atlas G d L) : A.Orbit → ℕ := fun ω =>
  ⌈2 * (2 : ℝ) ^ A.orbitDim ω * (Real.sqrt (A.orbitDim ω) + 1)⌉₊

@[blueprint "def:read-vector"
  (statement := /-- \textbf{The read vector} of an index $\lambda=(k_\omega,\alpha_\omega)_\omega$:
    for a direction $s\in[d]$,
    $$r_s(\lambda):=\sum_{\omega:\ s\in D_\omega}(\alpha_\omega)_s ,$$
    the total exponent of the tags of the direction $s$ (in Lean the sum over the orbits
    $\omega$ and the local indices $i$ with $\mathrm{dir}_\omega(i)=s$). -/)]
def readVec (A : Atlas G d L) (lam : A.Index) (s : Fin d) : ℕ :=
  ∑ ω : A.Orbit, ∑ i : Fin (A.orbitDim ω), if ω.signature.dir i = s then (lam ω).2 i else 0

/-! ## Physical blocks of a direction -/

section Blocks

variable [Fintype E]

@[blueprint "def:global-block-bits-u"
  (statement := /-- The $U$-endpoint bits of the physical block of the direction $s$ and the
    letter $g$: the wires $e$ whose $U$-endpoint has a word with $s$-th letter $g$. -/)]
def blockBitsU (A : Atlas G d L) (s : Fin d) (g : Fin L) : Finset E :=
  univ.filter fun e => A.labU (G.src e) s = g

@[blueprint "def:global-block-bits-v"
  (statement := /-- The $V$-endpoint bits of the physical block of the direction $s$ and the
    letter $g$: the wires $e$ whose $V$-endpoint has a word with $s$-th letter $g$. -/)]
def blockBitsV (A : Atlas G d L) (s : Fin d) (g : Fin L) : Finset E :=
  univ.filter fun e => A.labV (G.tgt e) s = g

@[blueprint "def:global-block-assign"
  (statement := /-- The assignments of the endpoint bits of the physical block $(s,g)$: the
    pairs $(x,y)$ with $x_e=0$ unless $e$ is a $U$-endpoint bit of the block and $y_e=0$
    unless $e$ is a $V$-endpoint bit of the block (so that there are $2^{b}$ of them, $b$ the
    number of endpoint bits of the block). For a fixed direction $s$ every endpoint bit lies
    in exactly one block. -/)]
def blockAssign [DecidableEq E] (A : Atlas G d L) (s : Fin d) (g : Fin L) :
    Finset ((E → Bool) × (E → Bool)) :=
  (Fintype.piFinset fun e =>
      if A.labU (G.src e) s = g then (Finset.univ : Finset Bool) else {false}) ×ˢ
    (Fintype.piFinset fun e =>
      if A.labV (G.tgt e) s = g then (Finset.univ : Finset Bool) else {false})

end Blocks

/-! ## Records and block-local factors -/

@[blueprint "def:global-record-type"
  (statement := /-- A \emph{record} $\rho$ gives every orbit a row-splitting record
    $(C_\omega,c_\omega,a_\omega)$ (crossing rows, pins, allocation). -/)]
abbrev Record (A : Atlas G d L) : Type := (ω : A.Orbit) → OrbitRec (A.orbitDim ω)

@[blueprint "def:global-records"
  (statement := /-- The records of an index $\lambda$ in a direction $s$: the product over
    the orbits of the sets of the row-splitting records of $\omega$ for the exponent
    $\beta_\omega$ (trivial if $s\notin D_\omega$). -/)]
def records (A : Atlas G d L) (s : Fin d) (lam : A.Index) : Finset A.Record :=
  Fintype.piFinset fun ω => orbitRecs (ω.signature.dirIndex s) (lam ω)

@[blueprint "def:global-record-sign"
  (statement := /-- The sign of a record in direction $s$, for a family $\pi$ of adapted
    permutations: $\prod_{\omega:\ s\in D_\omega}\operatorname{sgn}\pi(C_\omega)$. -/)]
def recordSign (A : Atlas G d L) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (ρ : A.Record) : ℤ :=
  ∏ ω, orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) (ρ ω)

section Weights

variable [Fintype E]

@[blueprint "def:global-block-term"
  (statement := /-- The factor contributed by the orbit $\omega$ to the physical block
    $(s,g)$, for an index $\lambda$ and a record $\rho$: the scalar of the smaller side if
    $g$ is the smaller letter of $\sigma_s$, times the scalar of the larger side if $g$ is the
    larger letter of $\sigma_s$ (and $1$ if the orbit does not meet the block). For an orbit
    in which $s$ is not active both letters coincide and the factor is the whole tagged
    coefficient. -/)]
noncomputable def blockTerm (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) (ω : A.Orbit) : ℤ :=
  (if (ω.signature s).inf = g then
      sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) false (A.rowLabel ω x) (A.colLabel ω y)
        (lam ω) (ρ ω) (π (A.orbitDim ω))
    else 1) *
  (if (ω.signature s).sup = g then
      sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) true (A.rowLabel ω x) (A.colLabel ω y)
        (lam ω) (ρ ω) (π (A.orbitDim ω))
    else 1)

@[blueprint "def:global-block-weight"
  (statement := /-- The determinantal weight of the physical block $(s,g)$ for an index
    $\lambda$ and a record $\rho$: the product over the orbits of their factors in this
    block. It only depends on the endpoint bits of the block. -/)]
noncomputable def blockWeight (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) : ℤ :=
  ∏ ω, A.blockTerm π s g lam ρ x y ω

end Weights

end Atlas

end Atlas

/-! ## Block-local sums of a network -/

namespace Network

open Kernel Atlas

variable {U V E : Type*} {d L : ℕ}

@[blueprint "def:global-block-phi"
  (statement := /-- The local predicates of the physical block $(s,g)$:
    $$\Phi_{s,g}(X):=\prod_{u:\ \ell_U(u)_s=g}f_u(X_u)\cdot\prod_{v:\ \ell_V(v)_s=g}f_v(X_v),$$
    the product over the vertices whose word has $s$-th letter $g$. For every direction $s$,
    $\Phi=\prod_g\Phi_{s,g}$. -/)]
def blockPhi [Fintype U] [Fintype V] (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (s : Fin d) (g : Fin L) (x y : E → Bool) : ℤ :=
  (∏ u with A.labU u s = g, if N.evalU u x then 1 else 0) *
    ∏ v with A.labV v s = g, if N.evalV v y then 1 else 0

@[blueprint "def:global-block-sum"
  (statement := /-- \textbf{The block-local sum} of the physical block $(s,g)$ for an index
    $\lambda$ and a record $\rho$:
    $$S_{s,g}(\lambda,\rho):=\sum_{X_g}\Phi_{s,g}(X_g)\prod_\omega
      (\text{factor of }\omega\text{ in the block }(s,g)),$$
    the sum over the $2^{b}$ assignments $X_g$ of the $b$ endpoint bits of the block. -/)]
noncomputable def blockSum [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]
    (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) : ℤ :=
  ∑ X ∈ A.blockAssign s g, N.blockPhi A s g X.1 X.2 * A.blockWeight π s g lam ρ X.1 X.2

end Network

end TC0SubExp
