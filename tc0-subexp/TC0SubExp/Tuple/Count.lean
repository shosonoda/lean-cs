import TC0SubExp.Tuple.Rep

/-!
# The size of the representation of a tuple contraction

Explicit bounds for the representation `N.tupleRep A π s Bs lam` of
`TC0SubExp.Tuple.Rep` (`k = Bs.length` descent blocks, `T = 2 ^ k` leaves), all in natural
numbers:

* **Number of terms** (`Atlas.card_tupleRecords_le_choose`, `…_le`, `…_sharp_le`):
  `∏_p |Rec(s, λ_p)| ≤ C(T N, R_s) 2^{R_s} Q^T ≤ (∑_{j ≤ J} C(T N, j) 2^j) Q^T` for every
  `J ≥ R_s`, where `Q = ∏_ω (w_ω + 1)(2^{d_ω} + 1)^{d_ω}` is the allocation factor of one copy
  (`Q ≤ 2^{#orbits (d² + 3d)}` for the sharp cutoffs). The crossing rows of all copies are
  chosen among `T N` cells: Vandermonde over the orbits and over the leaves.
* **Bits of a block** (`Atlas.summedBits_le`, `Atlas.block_bits_tuple_le`,
  `Atlas.cells_physLayout_le`): the block `(s, g)` has `b_g` retained bits and at most
  `(T - 1) b_g` summed bits, and `L (b_g + n_g) ≤ 2 T (M + c K²)` in a bounded atlas.
* **Values** (`Network.abs_tupleBlock_le`, `Network.tabBound_tupleRep`,
  `Network.width_tupleRep_le`): if the determinantal weights are bounded by `2 ^ w`, the
  table entries are bounded by `2^{n_g + T w}` and the width by `n + T w + 1`.
* **Size** (`Network.size_tupleRep_le`).

The bound `w` for the weights is proved in `TC0SubExp.Tuple.Weight`; the closed forms in real
numbers are in `TC0SubExp.Tuple.Cost`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Atlas

namespace Atlas

open Kernel Lift

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

/-! ## The number of terms -/

@[blueprint "aux:tuple-card-records-choose"
  (statement := /-- \textbf{Number of records of one index, sharp form.} For
    $\lambda\in\Lambda$ (cutoffs $w_\omega$) and every direction $s$, with $r=r_s(\lambda)$:
    $$|\mathrm{Rec}(s,\lambda)|\le\binom Nr\,2^r\cdot
      \prod_\omega(w_\omega+1)(2^{d_\omega}+1)^{d_\omega}.$$
    The crossing rows form a set of exactly $r$ of the $N$ cells. (Tested: T2.2.) -/)]
theorem card_records_le_choose (A : Atlas G d L) (w : A.Orbit → ℕ) (s : Fin d) (lam : A.Index)
    (hlam : lam ∈ A.globalIndex w) :
    (A.records s lam).card
      ≤ A.numCells.choose (A.readVec lam s) * 2 ^ A.readVec lam s
        * ∏ ω, ((w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω) := by
  classical
  rw [card_records]
  let a : A.Orbit → ℕ := fun ω =>
    ∑ i : Fin (A.orbitDim ω), if ω.signature.dir i = s then (lam ω).2 i else 0
  have hread : ∑ ω, a ω = A.readVec lam s := rfl
  have h1 : ∏ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).card
      ≤ ∏ ω : A.Orbit, ((2 ^ A.orbitDim ω).choose (a ω) * 2 ^ a ω
          * ((w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)) :=
    Finset.prod_le_prod fun ω _ => card_orbitRecs_dirIndex_le A w s lam hlam ω
  refine le_trans h1 ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hread]
  have h2 := prod_choose_le_choose_sum Finset.univ (fun ω : A.Orbit => 2 ^ A.orbitDim ω) a
  rw [sum_two_pow_orbitDim, hread] at h2
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)

@[blueprint "aux:tuple-card-tuple-records"
  (statement := /-- The number of the records of a tuple:
    $|\mathrm{Rec}(s,\boldsymbol\lambda)|=\prod_p|\mathrm{Rec}(s,\lambda_p)|$. -/)]
theorem card_tupleRecords {J : Type*} [Fintype J] [DecidableEq J] (A : Atlas G d L)
    (s : Fin d) (lam : J → A.Index) :
    (A.tupleRecords s lam).card = ∏ p, (A.records s (lam p)).card := by
  unfold tupleRecords
  rw [Fintype.card_piFinset]

@[blueprint "aux:tuple-card-tuple-records-halves"
  (statement := /-- The records of a tuple of the squaring tree are the pairs of a record of
    each half: $|\mathrm{Rec}(s,\boldsymbol\lambda)|=|\mathrm{Rec}(s,\boldsymbol\lambda_L)|
    \cdot|\mathrm{Rec}(s,\boldsymbol\lambda_R)|$. Hence the right-hand side of the parent
    identity, written with the lists of the children, has $2^{|D_1|}$ times the number of
    terms of the parent. -/)]
theorem card_tupleRecords_halves {k : ℕ} (A : Atlas G d L) (s : Fin d)
    (lam : Tuple A.Index (k + 1)) :
    (A.tupleRecords s lam).card
      = (A.tupleRecords s (Tuple.left lam)).card
        * (A.tupleRecords s (Tuple.right lam)).card := by
  rw [card_tupleRecords, card_tupleRecords, card_tupleRecords]
  exact Fintype.prod_sum_type _

@[blueprint "aux:tuple-card-tuple-records-choose"
  (statement := /-- \textbf{Number of terms of a tuple, sharp form.} For a tuple
    $\boldsymbol\lambda\in\Lambda^T$ (cutoffs $w_\omega$) and every direction $s$, with
    $R=R_s(\boldsymbol\lambda)$ its read budget:
    $$\prod_p|\mathrm{Rec}(s,\lambda_p)|\le\binom{TN}{R}\,2^{R}\cdot Q^T,\qquad
      Q=\prod_\omega(w_\omega+1)(2^{d_\omega}+1)^{d_\omega}.$$
    (Vandermonde over the leaves: a choice of $r_s(\lambda_p)$ cells in each of $T$ copies of
    the $N$ cells is a choice of $R$ of $TN$ cells.) (Tested: T2.2.) -/)]
theorem card_tupleRecords_le_choose {J : Type*} [Fintype J] [DecidableEq J] (A : Atlas G d L)
    (w : A.Orbit → ℕ) (s : Fin d) (lam : J → A.Index) (hlam : ∀ p, lam p ∈ A.globalIndex w) :
    (A.tupleRecords s lam).card
      ≤ (Fintype.card J * A.numCells).choose (readBudget A.readVec lam s)
        * 2 ^ readBudget A.readVec lam s
        * (∏ ω, ((w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)) ^ Fintype.card J := by
  rw [card_tupleRecords]
  have h1 : ∏ p, (A.records s (lam p)).card
      ≤ ∏ p, (A.numCells.choose (A.readVec (lam p) s) * 2 ^ A.readVec (lam p) s
          * ∏ ω, ((w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)) :=
    Finset.prod_le_prod fun p _ => card_records_le_choose A w s (lam p) (hlam p)
  refine le_trans h1 ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const, Finset.card_univ]
  have h2 := prod_choose_le_choose_sum Finset.univ (fun _ : J => A.numCells)
    (fun p => A.readVec (lam p) s)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)

@[blueprint "aux:tuple-card-tuple-records-le"
  (statement := /-- \textbf{Number of terms of a tuple.} For a tuple
    $\boldsymbol\lambda\in\Lambda^T$ (cutoffs $w_\omega$), a direction $s$ and every
    $J\ge R_s(\boldsymbol\lambda)$:
    $$\prod_p|\mathrm{Rec}(s,\lambda_p)|\le
      \Bigl(\sum_{j\le J}\binom{TN}j2^j\Bigr)\cdot Q^T,\qquad
      Q=\prod_\omega(w_\omega+1)(2^{d_\omega}+1)^{d_\omega}.$$
    This is the count of the proof of \texttt{lem:tuple}: ``the number of possibilities is at
    most $\sum_{i\le J}\binom{TN}i2^i$'', times the allocations. (Tested: T2.2.) -/)]
theorem card_tupleRecords_le {J : Type*} [Fintype J] [DecidableEq J] (A : Atlas G d L)
    (w : A.Orbit → ℕ) (s : Fin d) (lam : J → A.Index) (hlam : ∀ p, lam p ∈ A.globalIndex w)
    (Jb : ℕ) (hJ : readBudget A.readVec lam s ≤ Jb) :
    (A.tupleRecords s lam).card
      ≤ (∑ j ∈ Finset.range (Jb + 1), (Fintype.card J * A.numCells).choose j * 2 ^ j)
        * (∏ ω, ((w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)) ^ Fintype.card J := by
  refine le_trans (card_tupleRecords_le_choose A w s lam hlam) (Nat.mul_le_mul_right _ ?_)
  exact Finset.single_le_sum
    (f := fun j => (Fintype.card J * A.numCells).choose j * 2 ^ j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hJ))

@[blueprint "aux:tuple-alloc-sharp"
  (statement := /-- For the sharp cutoffs the allocation factor of one copy is at most
    $2^{\#\text{orbits}\,(d^2+3d)}$:
    $\prod_\omega(\mathrm{bud}(d_\omega)+1)(2^{d_\omega}+1)^{d_\omega}
    \le2^{\#\text{orbits}\,(d^2+3d)}$. (Tested: T2.2.) -/)]
theorem prod_alloc_sharp_le (A : Atlas G d L) :
    ∏ ω : A.Orbit, ((A.sharpCut ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)
      ≤ 2 ^ (A.numOrbits * (d ^ 2 + 3 * d)) := by
  calc ∏ ω : A.Orbit, ((A.sharpCut ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)
      ≤ ∏ _ω : A.Orbit, 2 ^ (d ^ 2 + 3 * d) :=
        Finset.prod_le_prod fun ω _ => degBudget_succ_mul_le (orbitDim_le A ω)
    _ = 2 ^ (A.numOrbits * (d ^ 2 + 3 * d)) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
        rfl

@[blueprint "aux:tuple-card-tuple-records-sharp"
  (statement := /-- \textbf{Number of terms of a tuple, sharp cutoffs.} For a tuple
    $\boldsymbol\lambda\in\Lambda^T$ of indices of the sharp index set, a direction $s$ and
    every $J\ge R_s(\boldsymbol\lambda)$:
    $$\prod_p|\mathrm{Rec}(s,\lambda_p)|\le 2^{\,T\,\#\text{orbits}\,(d^2+3d)}\cdot
      \sum_{j\le J}\binom{TN}j2^j .$$ (Tested: T2.2.) -/)]
theorem card_tupleRecords_sharp_le {J : Type*} [Fintype J] [DecidableEq J] (A : Atlas G d L)
    (s : Fin d) (lam : J → A.Index) (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut)
    (Jb : ℕ) (hJ : readBudget A.readVec lam s ≤ Jb) :
    (A.tupleRecords s lam).card
      ≤ 2 ^ (Fintype.card J * A.numOrbits * (d ^ 2 + 3 * d))
        * ∑ j ∈ Finset.range (Jb + 1), (Fintype.card J * A.numCells).choose j * 2 ^ j := by
  refine le_trans (card_tupleRecords_le A A.sharpCut s lam hlam Jb hJ) ?_
  rw [mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  calc (∏ ω : A.Orbit, ((A.sharpCut ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω))
        ^ Fintype.card J
      ≤ (2 ^ (A.numOrbits * (d ^ 2 + 3 * d))) ^ Fintype.card J :=
        Nat.pow_le_pow_left (prod_alloc_sharp_le A) _
    _ = 2 ^ (Fintype.card J * A.numOrbits * (d ^ 2 + 3 * d)) := by
        rw [← pow_mul]
        congr 1
        ring

/-! ## The bits of a physical block -/

section Bits

variable [Fintype E] [DecidableEq E]

omit [Fintype E] in
@[blueprint "aux:tuple-card-summed-assign"
  (statement := /-- The sum of the block $g$ has $|Y_g|=2^{n_g}$ terms, $n_g$ the number of
    summed bits of the block. (Tested: T2.3.) -/)]
theorem card_summedAssign (A : Atlas G d L) (s : Fin d) (Bs : List (Finset (E ⊕ E)))
    (g : Fin L) : (A.summedAssign s Bs g).card = 2 ^ A.summedBits s Bs g :=
  card_blockAssign_colour (fun v : TreeVar Bs => A.physLayout s (treeOrig Bs v)) g

@[blueprint "aux:tuple-summed-bits-le"
  (statement := /-- \textbf{Summed bits of a block.} For $k$ descent blocks ($T=2^k$), the
    physical block $(s,g)$ with $b_g$ endpoint bits carries at most $(T-1)\,b_g$ summed
    bits: every endpoint bit has at most $T-1$ summed copies in the squaring tree, and they
    all lie in its block. (Tested: T2.3.) -/)]
theorem summedBits_le (A : Atlas G d L) (s : Fin d) (Bs : List (Finset (E ⊕ E))) (g : Fin L) :
    A.summedBits s Bs g
      ≤ (2 ^ Bs.length - 1) * ((A.blockBitsU s g).card + (A.blockBitsV s g).card) := by
  rw [← A.card_physLayout_block s g]
  exact card_treeVar_block_le (A.physLayout s) Bs g

@[blueprint "aux:tuple-block-bits"
  (statement := /-- \textbf{Bits of a block of a tuple network.} In an atlas bounded with the
    constant $c$ ($K=L^d$), for $k$ descent blocks and $T=2^k$, every physical block $(s,g)$
    has, retained and summed bits together, at most $T\cdot2M^+/L$ bits, $M^+=M+cK^2$:
    $L\,(b_g+n_g)\le T\cdot2M^+$. This is the ``$O(TN/L)$ free or summed bits'' of the
    proof of \texttt{lem:tuple}. (Tested: T2.3.) -/)]
theorem block_bits_tuple_le (A : Atlas G d L) {c : ℕ} (h : A.Bounded c) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (g : Fin L) :
    L * ((A.blockBitsU s g).card + (A.blockBitsV s g).card + A.summedBits s Bs g)
      ≤ 2 ^ Bs.length * (2 * A.wiresPad c) := by
  have h1 := A.blockBits_le h s g
  have h2 := A.summedBits_le s Bs g
  have hpos : 1 ≤ 2 ^ Bs.length := Nat.one_le_two_pow
  set b := (A.blockBitsU s g).card + (A.blockBitsV s g).card with hb
  calc L * (b + A.summedBits s Bs g)
      ≤ L * (b + (2 ^ Bs.length - 1) * b) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h2 _)
    _ = 2 ^ Bs.length * (L * b) := by
        obtain ⟨t, ht⟩ : ∃ t, 2 ^ Bs.length = t + 1 := ⟨2 ^ Bs.length - 1, by omega⟩
        rw [ht, Nat.add_sub_cancel]
        ring
    _ ≤ 2 ^ Bs.length * (2 * A.wiresPad c) := Nat.mul_le_mul_left _ h1

omit [DecidableEq E] in
@[blueprint "aux:tuple-cells-eq"
  (statement := /-- The number of entries of one family of tables in the layout of the
    direction $s$: $\mathrm{cells}=\sum_{g\in[L]}2^{b_g}$, $b_g$ the number of endpoint bits
    of the physical block $(s,g)$. -/)]
theorem cells_physLayout (A : Atlas G d L) (s : Fin d) :
    Layout.cells (A.physLayout s)
      = ∑ g : Fin L, 2 ^ ((A.blockBitsU s g).card + (A.blockBitsV s g).card) := by
  unfold Layout.cells
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.card_subtype, A.card_physLayout_block s g]

omit [DecidableEq E] in
@[blueprint "aux:tuple-cells-le"
  (statement := /-- \textbf{Table size.} In an atlas bounded with the constant $c$, the
    layout of every direction has
    $\mathrm{cells}\le L\cdot2^{\lfloor 2(M+cK^2)/L\rfloor}$ ($K=L^d$): the tables of a block
    are indexed by its at most $2(M+cK^2)/L$ endpoint bits. (No factor $T$: the summed copies
    are summed, not tabulated.) -/)]
theorem cells_physLayout_le (A : Atlas G d L) {c : ℕ} (h : A.Bounded c) (s : Fin d) :
    Layout.cells (A.physLayout s) ≤ L * 2 ^ (2 * A.wiresPad c / L) := by
  rw [A.cells_physLayout s]
  calc ∑ g : Fin L, 2 ^ ((A.blockBitsU s g).card + (A.blockBitsV s g).card)
      ≤ ∑ _g : Fin L, 2 ^ (2 * A.wiresPad c / L) := by
        refine Finset.sum_le_sum fun g _ => Nat.pow_le_pow_right (by norm_num) ?_
        have hL : 0 < L := Fin.pos g
        rw [Nat.le_div_iff_mul_le hL, mul_comm]
        exact A.blockBits_le h s g
    _ = L * 2 ^ (2 * A.wiresPad c / L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

@[blueprint "aux:tuple-summed-bits-pad"
  (statement := /-- In an atlas bounded with the constant $c$, every physical block has at
    most $(T-1)\lfloor2M^+/L\rfloor$ summed bits ($k$ descent blocks, $T=2^k$). -/)]
theorem summedBits_le_pad (A : Atlas G d L) {c : ℕ} (h : A.Bounded c) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (g : Fin L) :
    A.summedBits s Bs g ≤ (2 ^ Bs.length - 1) * (2 * A.wiresPad c / L) := by
  refine le_trans (A.summedBits_le s Bs g) (Nat.mul_le_mul_left _ ?_)
  have hL : 0 < L := Fin.pos g
  rw [Nat.le_div_iff_mul_le hL, mul_comm]
  exact A.blockBits_le h s g

@[blueprint "aux:tuple-work-le"
  (statement := /-- \textbf{Work of the tabulation.} To tabulate one term of the
    representation of a tuple contraction, the table of the block $g$ needs, for each of
    its $2^{b_g}$ entries, a sum of $2^{n_g}$ products. In an atlas bounded with the constant
    $c$, for $k$ descent blocks and $T=2^k$:
    $$\sum_{g\in[L]}2^{\,b_g+n_g}\le L\cdot2^{\lfloor 2TM^+/L\rfloor}.$$
    This is the term $TN/L$ of \texttt{eq:tuplecost}; the factor $T$ is needed for the
    construction time only, not for the size. (Tested: T2.3.) -/)]
theorem sum_two_pow_block_bits_le (A : Atlas G d L) {c : ℕ} (h : A.Bounded c) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) :
    ∑ g : Fin L,
        2 ^ ((A.blockBitsU s g).card + (A.blockBitsV s g).card + A.summedBits s Bs g)
      ≤ L * 2 ^ (2 ^ Bs.length * (2 * A.wiresPad c) / L) := by
  calc ∑ g : Fin L,
        2 ^ ((A.blockBitsU s g).card + (A.blockBitsV s g).card + A.summedBits s Bs g)
      ≤ ∑ _g : Fin L, 2 ^ (2 ^ Bs.length * (2 * A.wiresPad c) / L) := by
        refine Finset.sum_le_sum fun g _ => Nat.pow_le_pow_right (by norm_num) ?_
        have hL : 0 < L := Fin.pos g
        rw [Nat.le_div_iff_mul_le hL, mul_comm]
        exact A.block_bits_tuple_le h s Bs g
    _ = L * 2 ^ (2 ^ Bs.length * (2 * A.wiresPad c) / L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Bits

end Atlas

end Atlas

/-! ## The values: table entries, width, size -/

namespace Network

open Kernel Atlas Lift

variable {U V E : Type*} {d L : ℕ} [Fintype U] [Fintype V] [Fintype E]

omit [Fintype E] in
@[blueprint "aux:tuple-abs-block-phi"
  (statement := /-- $|\Phi_{s,g}|\le1$ (a product of $0/1$ indicators). -/)]
theorem abs_blockPhi_le_one (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) (s : Fin d)
    (g : Fin L) (x y : E → Bool) : |N.blockPhi A s g x y| ≤ 1 := by
  unfold Network.blockPhi
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  have h1 : ∏ u ∈ Finset.univ.filter (fun u => A.labU u s = g),
      |(if N.evalU u x then (1 : ℤ) else 0)| ≤ 1 :=
    Finset.prod_le_one₀ (fun u _ => abs_nonneg _) (fun u _ => by split_ifs <;> simp)
  have h2 : ∏ v ∈ Finset.univ.filter (fun v => A.labV v s = g),
      |(if N.evalV v y then (1 : ℤ) else 0)| ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ => abs_nonneg _) (fun v _ => by split_ifs <;> simp)
  calc _ ≤ (1 : ℤ) * 1 :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

@[blueprint "aux:tuple-abs-block-leaf"
  (statement := /-- $|f_{\lambda,\rho,g}(\xi)|\le|\mathrm{wt}_{s,g}(\lambda,\rho;\xi)|$: the
    block factor of a leaf is the block weight or $0$. -/)]
theorem abs_blockLeaf_le (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) (g : Fin L) (ξ : E ⊕ E → Bool) :
    |N.blockLeaf A π s lam ρ g ξ| ≤ |A.blockWeight π s g lam ρ (endU ξ) (endV ξ)| := by
  unfold Network.blockLeaf
  rw [abs_mul]
  calc |N.blockPhi A s g (endU ξ) (endV ξ)| * |A.blockWeight π s g lam ρ (endU ξ) (endV ξ)|
      ≤ 1 * |A.blockWeight π s g lam ρ (endU ξ) (endV ξ)| :=
        mul_le_mul_of_nonneg_right (N.abs_blockPhi_le_one A s g _ _) (abs_nonneg _)
    _ = _ := one_mul _

variable [DecidableEq E]

@[blueprint "aux:tuple-abs-tuple-block"
  (statement := /-- \textbf{Table entries.} If the weights of the block $(s,g)$ of the
    leaves are bounded, $|\mathrm{wt}_{s,g}(\lambda_p,\rho_p;\cdot)|\le W$ for every leaf
    $p$, then the block-local sum satisfies
    $$|S_g(\boldsymbol\lambda,\boldsymbol\rho;\xi)|\le 2^{n_g}\,W^{T}$$
    ($n_g$ the number of summed bits of the block, $T=2^k$): a sum of $2^{n_g}$ products of
    $T$ block factors. (Tested: T2.4.) -/)]
theorem abs_tupleBlock_le (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length)
    (ρ : Leaf Bs.length → A.Record) (g : Fin L) (W : ℤ)
    (hW : ∀ p x y, |A.blockWeight π s g (lam p) (ρ p) x y| ≤ W) (ξ : E ⊕ E → Bool) :
    |N.tupleBlock A π s Bs lam ρ g ξ| ≤ 2 ^ A.summedBits s Bs g * W ^ 2 ^ Bs.length := by
  unfold Network.tupleBlock
  have hterm : ∀ y : TreeVar Bs → Bool,
      |∏ p, N.blockLeaf A π s (lam p) (ρ p) g (copyAssign (treeRead Bs p) ξ y)|
        ≤ W ^ 2 ^ Bs.length := by
    intro y
    rw [Finset.abs_prod]
    calc ∏ p, |N.blockLeaf A π s (lam p) (ρ p) g (copyAssign (treeRead Bs p) ξ y)|
        ≤ ∏ _p : Leaf Bs.length, W :=
          Finset.prod_le_prod₀ (fun p _ => abs_nonneg _)
            (fun p _ => le_trans (N.abs_blockLeaf_le A π s (lam p) (ρ p) g _) (hW p _ _))
      _ = W ^ 2 ^ Bs.length := by
          rw [Finset.prod_const, Finset.card_univ, Leaf.card]
  calc |∑ y ∈ A.summedAssign s Bs g,
          ∏ p, N.blockLeaf A π s (lam p) (ρ p) g (copyAssign (treeRead Bs p) ξ y)|
      ≤ ∑ y ∈ A.summedAssign s Bs g,
          |∏ p, N.blockLeaf A π s (lam p) (ρ p) g (copyAssign (treeRead Bs p) ξ y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ A.summedAssign s Bs g, W ^ 2 ^ Bs.length :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = 2 ^ A.summedBits s Bs g * W ^ 2 ^ Bs.length := by
        rw [Finset.sum_const, A.card_summedAssign s Bs g, nsmul_eq_mul]
        push_cast
        rfl

@[blueprint "aux:tuple-tab-bound"
  (statement := /-- \textbf{Bound on the tables of a tuple representation.} If
    $|\mathrm{wt}_{s,g}(\lambda_p,\rho;\cdot)|\le 2^{w}$ for all leaves $p$, records
    $\rho\in\mathrm{Rec}(s,\lambda_p)$ and letters $g$, and every block has at most $n$
    summed bits, then all table entries of the representation of the tuple contraction are
    bounded by $2^{\,n+Tw}$. (Tested: T2.4.) -/)]
theorem tabBound_tupleRep (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length) (w n : ℕ)
    (hW : ∀ p, ∀ ρ ∈ A.records s (lam p), ∀ g x y,
      |A.blockWeight π s g (lam p) ρ x y| ≤ 2 ^ w)
    (hn : ∀ g, A.summedBits s Bs g ≤ n) :
    (N.tupleRep A π s Bs lam).TabBound (2 ^ (n + 2 ^ Bs.length * w)) := by
  intro ρ g a
  have hρ : ∀ p, ρ.1 p ∈ A.records s (lam p) := fun p => Fintype.mem_piFinset.mp ρ.2 p
  have h := N.abs_tupleBlock_le A π s Bs lam ρ.1 g (2 ^ w)
    (fun p x y => hW p (ρ.1 p) (hρ p) g x y) (Layout.extend (A.physLayout s) g a)
  refine le_trans h ?_
  rw [pow_add, ← pow_mul, mul_comm w]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (hn g)) (by positivity)

@[blueprint "aux:tuple-width-le"
  (statement := /-- \textbf{Width of a tuple representation.} Under the hypotheses of the
    bound on the tables (weights bounded by $2^w$, at most $n$ summed bits per block), the
    width of the representation of the tuple contraction is at most $n+Tw+1$: all
    coefficients are $\pm1$ and all table entries satisfy $|c|<2^{\,n+Tw+1}$.
    (Tested: T2.6.) -/)]
theorem width_tupleRep_le (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length) (w n : ℕ)
    (hW : ∀ p, ∀ ρ ∈ A.records s (lam p), ∀ g x y,
      |A.blockWeight π s g (lam p) ρ x y| ≤ 2 ^ w)
    (hn : ∀ g, A.summedBits s Bs g ≤ n) :
    (N.tupleRep A π s Bs lam).width ≤ n + 2 ^ Bs.length * w + 1 := by
  rw [BlockProduct.width_le_iff]
  refine ⟨fun ρ => ?_, fun ρ g a => ?_⟩
  · have h := N.coeffBound_tupleRep A π s Bs lam ρ
    have h1 : ((N.tupleRep A π s Bs lam).coeff ρ).natAbs ≤ 1 := by
      have h2 : (((N.tupleRep A π s Bs lam).coeff ρ).natAbs : ℤ) ≤ 1 := by
        rw [Int.natCast_natAbs]
        exact h
      exact_mod_cast h2
    exact lt_of_le_of_lt h1 (Nat.one_lt_two_pow (by omega))
  · have h := N.tabBound_tupleRep A π s Bs lam w n hW hn ρ g a
    have h2 : (((N.tupleRep A π s Bs lam).tab ρ g a).natAbs : ℤ)
        ≤ 2 ^ (n + 2 ^ Bs.length * w) := by
      rw [Int.natCast_natAbs]
      exact h
    have h3 : ((N.tupleRep A π s Bs lam).tab ρ g a).natAbs ≤ 2 ^ (n + 2 ^ Bs.length * w) := by
      exact_mod_cast h2
    exact lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

@[blueprint "aux:tuple-size-le"
  (statement := /-- \textbf{Size of a tuple representation, combinatorial form.} Let the
    atlas be bounded with the constant $c$ ($K=L^d$, $\beta:=\lfloor2(M+cK^2)/L\rfloor$),
    $\boldsymbol\lambda$ a tuple of $T=2^k$ indices of the sharp index set, $s$ a direction,
    $J\ge R_s(\boldsymbol\lambda)$, and let the block weights of the leaves in direction $s$
    be bounded by $2^w$. Then the explicit size (number of bits of all coefficients and
    table entries) of the representation of the tuple contraction satisfies
    $$\mathrm{size}\le 2^{\,T\,\#\text{orbits}\,(d^2+3d)}\cdot\sum_{j\le J}\binom{TN}j2^j
      \cdot\bigl(1+L\,2^{\beta}\bigr)\cdot\bigl((T-1)\beta+Tw+2\bigr).$$
    (Tested: T2.6.) -/)]
theorem size_tupleRep_le (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) {c : ℕ}
    (hA : A.Bounded c) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length)
    (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) (Jb : ℕ)
    (hJ : readBudget A.readVec lam s ≤ Jb) (w : ℕ)
    (hW : ∀ p, ∀ ρ ∈ A.records s (lam p), ∀ g x y,
      |A.blockWeight π s g (lam p) ρ x y| ≤ 2 ^ w) :
    (N.tupleRep A π s Bs lam).size
      ≤ 2 ^ (2 ^ Bs.length * A.numOrbits * (d ^ 2 + 3 * d))
        * (∑ j ∈ Finset.range (Jb + 1), (2 ^ Bs.length * A.numCells).choose j * 2 ^ j)
        * (1 + L * 2 ^ (2 * A.wiresPad c / L))
        * ((2 ^ Bs.length - 1) * (2 * A.wiresPad c / L)
            + 2 ^ Bs.length * w + 2) := by
  /-- Step 1: every block has at most $(T-1)\beta$ summed bits. -/
  have hn : ∀ g, A.summedBits s Bs g ≤ (2 ^ Bs.length - 1) * (2 * A.wiresPad c / L) :=
    fun g => A.summedBits_le_pad hA s Bs g
  /-- Step 2: the number of terms, the number of table entries and the width. -/
  have hcard : Fintype.card (A.tupleRecords s lam)
      ≤ 2 ^ (2 ^ Bs.length * A.numOrbits * (d ^ 2 + 3 * d))
        * ∑ j ∈ Finset.range (Jb + 1), (2 ^ Bs.length * A.numCells).choose j * 2 ^ j := by
    have h := A.card_tupleRecords_sharp_le s lam hlam Jb hJ
    rw [Leaf.card] at h
    rw [Fintype.card_coe]
    exact h
  have hcells := A.cells_physLayout_le hA s
  have hwidth := N.width_tupleRep_le A π s Bs lam w _ hW hn
  /-- Step 3: multiply. -/
  unfold BlockProduct.size
  refine Nat.mul_le_mul (Nat.mul_le_mul hcard (Nat.add_le_add_left hcells 1)) ?_
  omega

end Network

end TC0SubExp
