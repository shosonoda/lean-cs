import TC0SubExp.ArithImpl.MulLawsUnsigned

/-!
# The multiplication package: commutativity and associativity of the unsigned product

Theorem module, third of five (`MulLawsList` ← `MulLawsUnsigned` ← `MulLawsRing`,
`MulLawsSigned` ← `MulLaws`): the derivability of the three laws of
`TC0SubExp.ArithImpl.MulLawDefs` that exchange the two roles of the operands of the unsigned
product (the first operand selects the partial products). The three statements are proved from
the statements of `MulLawsList` and `MulLawsUnsigned` (as stated there) and from ten small
lemmas of this file that are left for the fill pipeline (`-- HINT:` lines; see below). Also
proved here: `umulLeftCommLaw_valid` (the semantic validity of left commutativity, from
`val_umulB`).

17. `umulLeftCommLaw_derivable`: **left commutativity** `X · (Z · Y) ≡ₙ Z · (X · Y)`, without
    hypotheses: both sides are the double sum `Σ_j Σ_k X_j Z_k 2^(j+k) Y`, in the two orders of
    summation (homogeneity `usumScaleLaw`, the interchange `usumSwapLaw`, congruence);
18. `umulCommLaw_derivable`: commutativity `X · Y ≡ₙ Y · X`, the instance `Y := 1` of 17
    (`X · Y ≡ X · (Y · 1) ≡ Y · (X · 1) ≡ Y · X`, with `umulOneLaw`);
19. `umulAssocLaw_derivable`: associativity,
    `(X · Y) · Z ≡ Z · (X · Y) ≡ X · (Z · Y) ≡ X · (Y · Z)` (18, 17, 18).

So no law about the bits of a product as selectors is proved directly: the only induction that
is specific to multiplication is the interchange of two summations.

## Form of the statements

As in `TC0SubExp.ArithImpl.MulLawsUnsigned`. The nested products read the innermost operand
further up: the bounds are stated up to `n + 2 b + 2 b'` for left commutativity, up to
`B + B' + n + 2 b + 2 b'` for commutativity and up to
`B₁ + B₂ + 2 n + 2 (b₁ + b₂ + b₃ + sumBlock n)` for associativity, whose derivation uses a
product with `n` partial products and the block length `sumBlock n` internally (the bounds
are generous: the operands of the signed layer are bounded at every position).

## Method

The three derivations are equational chains of two transitivities (`DerivesEach.eqSeqs_trans`);
there is no schema and no induction in this file. The laws over lists are used through three
forms "as they are used" (derivable from every set of hypotheses, at every depth above the
depth of the law, with the size of the given derivations as a parameter):
`umulRing_usumCongr_revList_derivesEach` (congruence of the iterated sum for two reversed
lists of families), `umulRing_usumScale_ppList_derivesEach` (homogeneity for the list of the
partial products) and `umulRing_one_derivesEach` (`X · 1 ≡ₙ X` from the hypotheses
`X_i ⟹`, `B ≤ i < n`). All sizes are functions of the horizon `n` and of
`M₁ = M + (n + B + B' + 2^b + 2^b')` (`PolyBdd.elim_le`); the bits of the nested sums are
bounded by `umulRingSize N M₁'` for `N` a multiple of `M₁` that bounds the horizons
`n + 2 b + 2 b'` (`umulRing_horizon_le`, `umulAssoc_horizon_le`).

The depths that the derivations need: 17: `e + 64` (the interchange at entries of depth
`e + 2`); 18: `e + 67` (17 at operands of depth `e + 1`, the constant `1` has depth `1`);
19: `e + 82` (18 at operands of depth `e + 12`).

## Lemmas proved by the fill pipeline

Ten small lemmas were stated with `-- HINT:` lines and proved by the fill pipeline (three
classes: `[A]` a template of the
same shape in this file, `[B]` a template in another file, `[C]` a structural fact):
`umulRing_bounded_scaleSeq_scaleSeq`, `umulRing_bounded_of_mem_revList_append` (`[A]`);
`umulRing_bounded_usumB_revList`, `umulRing_length_umulCongrLaw_hyps`,
`umulRing_length_umulCommLaw_hyps`, `umulRing_length_umulHighLaw_hyps` (`[B]`);
`umulRing_length_usumCongrLaw_hyps`, `umulRing_mem_usumCongrLaw_hyps`, `umulRing_horizon_le`,
`umulAssoc_horizon_le` (`[C]`). Their statements were checked by counting (`[A]`, `[B]`) and by
evaluation at small parameters (`[C]`).

Helpers of general use (bounds of scaled sequences and of products, numbers of hypotheses, the
three forms "as they are used") are marked `-- GENERAL:`; they belong to the upstream modules.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

@[blueprint "lem:arith-mul-umulleftcomm-valid"
  (statement := /-- \emph{Left commutativity of the unsigned product is valid:} for
    $b,b'\ge1$, $B\le2^b$, $B'\le2^{b'}$ and arbitrary bit sequences, every assignment makes
    the sequents of $\mathrm{umul}_{b,B}(X,\mathrm{umul}_{b',B'}(Z,Y))\equiv_n
    \mathrm{umul}_{b',B'}(Z,\mathrm{umul}_{b,B}(X,Y))$ true (both values are
    $\mathrm{val}^B(X)\,\mathrm{val}^{B'}(Z)\,\mathrm{val}^n(Y)\bmod2^n$). -/)]
theorem umulLeftCommLaw_valid {V : Type u} {b b' B B' : ℕ} (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (hB : B ≤ 2 ^ b) (hB' : B' ≤ 2 ^ b') (X Z Y : BitSeq V) (n : ℕ) :
    (umulLeftCommLaw b b' B B' X Z Y n).Valid := by
  intro σ _
  change ∀ S ∈ BitSeq.eqSeqs _ _ n, S.eval σ = true
  rw [BitSeq.forall_eqSeqs_eval_iff, val_umulB σ hb hB, val_umulB σ hb' hB',
    val_umulB σ hb' hB', val_umulB σ hb hB, Nat.mul_mod_mod, Nat.mul_mod_mod,
    Nat.mul_left_comm]

/-! ### The size of the bits of nested sums -/

/-- The size bound `12 (N² (2 N² M + 4) + 2) N² + M` of the bits of an unsigned iterated sum of
at most `N` bit sequences of size `≤ M`, with `2^b ≤ N`, at a horizon `≤ N` (and of the
summands themselves). -/
@[blueprint "aux:arithimpl-mulr-size"
  (statement := /-- $\mathrm{umulRingSize}(N,M):=12\,(N^2(2N^2M+4)+2)\,N^2+M$: a bound for the
    size of the bits $i<n$ of $\mathrm{usum}_b$ of $r$ bit sequences with bits of size $\le M$,
    when $r,2^b,n\le N$ (and for $M$ itself). -/)]
def umulRingSize (N M : ℕ) : ℕ := 12 * (N * N * (2 * (N * N * M) + 4) + 1 + 1) * N ^ 2 + M

@[blueprint "aux:arithimpl-mulr-polybdd-size"
  (statement := /-- $\mathrm{umulRingSize}$ is polynomially bounded. -/)]
theorem polyBdd_umulRingSize : PolyBdd umulRingSize := by
  unfold umulRingSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_umulRingSize)

section RingBounds

variable {V : Type u}

/-! ### Bounds of the scaled sequences and of the nested sums -/

-- GENERAL: the `BitSeq.Bounded` form of `size_scaleSeq_le` and `depth_scaleSeq_le` (it belongs
-- next to them, in `MulSem`).
@[blueprint "aux:arithimpl-mulr-bounded-scaleseq"
  (statement := /-- If $a$ has size $\le M$ and depth $\le e$ and $Y$ is $(n,M,e)$-bounded, the
    scaled sequence $a\cdot2^j\cdot Y$ is $(n,2M+1,e+1)$-bounded. -/)]
theorem umulRing_bounded_scaleSeq {a : Formula V} {Y : BitSeq V} {j n M e : ℕ}
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e) :
    BitSeq.Bounded (scaleSeq a j Y) n (2 * M + 1) (e + 1) :=
  fun _ hi => ⟨size_scaleSeq_le ha.1 fun k hk => (hY k (lt_of_le_of_lt hk hi)).1,
    depth_scaleSeq_le ha.2 fun k hk => (hY k (lt_of_le_of_lt hk hi)).2⟩

-- HINT: [A] same shape as `umulRing_bounded_scaleSeq` above, which is used twice here: the
-- HINT: inner sequence `scaleSeq c k Y` is `(n, 2 * M + 1, e + 1)`-bounded by the template, and
-- HINT: the outer scaling by `a` is one more application of the template, at the bounds
-- HINT: `2 * M + 1` and `e + 1`. What differs from the template: the bound of `a` has to be raised
-- HINT: first, from `(M, e)` to `(2 * M + 1, e + 1)`, with
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) (hM : M ≤ M' := by omega)
-- HINT:   (he : e ≤ e' := by omega) : A.size ≤ M' ∧ A.depth ≤ e'`
-- HINT: (the two side conditions are closed by `omega` automatically).
-- HINT: `umulRing_bounded_scaleSeq (ha : a.size ≤ M ∧ a.depth ≤ e)
-- HINT:   (hY : BitSeq.Bounded Y n M e) : BitSeq.Bounded (scaleSeq a j Y) n (2 * M + 1) (e + 1)`.
-- HINT: Counting: size `2 * (2 * M + 1) + 1`, depth `e + 1 + 1 = e + 2`.
@[blueprint "aux:arithimpl-mulr-bounded-scaleseq-scaleseq"
  (statement := /-- If $a,c$ have size $\le M$ and depth $\le e$ and $Y$ is $(n,M,e)$-bounded,
    the twice scaled sequence $a\cdot2^j\cdot(c\cdot2^k\cdot Y)$ is
    $(n,2(2M+1)+1,e+2)$-bounded. -/)]
theorem umulRing_bounded_scaleSeq_scaleSeq {a c : Formula V} {Y : BitSeq V} {j k n M e : ℕ}
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hc : c.size ≤ M ∧ c.depth ≤ e)
    (hY : BitSeq.Bounded Y n M e) :
    BitSeq.Bounded (scaleSeq a j (scaleSeq c k Y)) n (2 * (2 * M + 1) + 1) (e + 2) := by
  have hc' : c.size ≤ 2 * M + 1 ∧ c.depth ≤ e + 1 :=
    ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  have ha' : a.size ≤ 2 * M + 1 ∧ a.depth ≤ e + 1 :=
    ⟨le_trans ha.1 (by omega), le_trans ha.2 (by omega)⟩
  have hinner : BitSeq.Bounded (scaleSeq c k Y) n (2 * M + 1) (e + 1) :=
    umulRing_bounded_scaleSeq hc hY
  exact umulRing_bounded_scaleSeq ha' hinner

-- GENERAL: the bounds of the partial products (it belongs to `MulSem`).
@[blueprint "aux:arithimpl-mulr-bounded-mem-pplist"
  (statement := /-- If the first $B$ bits of $X$ have size $\le M$ and depth $\le e$ and $Y$ is
    $(n,M,e)$-bounded, the members of the list of the $B$ partial products of $X\cdot Y$ are
    $(n,2M+1,e+1)$-bounded. -/)]
theorem umulRing_bounded_of_mem_ppList {X Y : BitSeq V} {B n M e : ℕ}
    (hX : BitSeq.Bounded X B M e) (hY : BitSeq.Bounded Y n M e) :
    ∀ L ∈ ppList B X Y, BitSeq.Bounded L n (2 * M + 1) (e + 1) := by
  intro L hL
  obtain ⟨j, hj, rfl⟩ := mem_ppList.1 hL
  exact umulRing_bounded_scaleSeq (hX j hj) hY

-- HINT: [A] same shape as `umulRing_bounded_of_mem_ppList` above (introduce the member, write
-- HINT: it as an entry of the family with an index `j < r`, finish with the bound of that
-- HINT: entry). What differs from the template: the list is an append of two lists, so the
-- HINT: membership is split first, with `List.mem_append : a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t`; the
-- HINT: members of a reversed list are given by
-- HINT: `BitSeq.mem_revList : X ∈ BitSeq.revList n F ↔ ∃ j < n, F j = X`
-- HINT: (in place of `mem_ppList`), and the bound of an entry is a hypothesis (`hF` in the first
-- HINT: case, `hG` in the second), not a lemma.
@[blueprint "aux:arithimpl-mulr-bounded-mem-revlist-append"
  (statement := /-- If the bit sequences $F_j$ and $G_j$, $j<r$, are $(n,M,e)$-bounded, so are
    the members of the two reversed lists $(F_{r-1},\dots,F_0)$, $(G_{r-1},\dots,G_0)$. -/)]
theorem umulRing_bounded_of_mem_revList_append {F G : ℕ → BitSeq V} {r n M e : ℕ}
    (hF : ∀ j < r, BitSeq.Bounded (F j) n M e) (hG : ∀ j < r, BitSeq.Bounded (G j) n M e) :
    ∀ Y ∈ BitSeq.revList r F ++ BitSeq.revList r G, BitSeq.Bounded Y n M e := by
  intro Y hY
  rw [List.mem_append] at hY
  rcases hY with hY | hY
  · obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hY
    exact hF j hj
  · obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hY
    exact hG j hj

-- GENERAL (the next lemma): the `BitSeq.Bounded` form of `size_usumB_le` and `depth_usumB_le`
-- for a list given as a family, with a common bound `N` (compare `bounded_usumB`).

-- HINT: [B] template: `sumRep_bounded_usumB` of `TC0SubExp/ArithImpl/SumLaws.lean` (a file that
-- HINT: is not imported here):
-- HINT: `theorem sumRep_bounded_usumB {b : ℕ} {Xs : List (BitSeq V)} {n M e : ℕ}
-- HINT:     (hX : ∀ Y ∈ Xs, BitSeq.Bounded Y (n + b) M e) (hlen : Xs.length ≤ n)
-- HINT:     (hb : 2 ^ b ≤ 2 * n + 2) : BitSeq.Bounded (usumB b Xs) n
-- HINT:     (12 * (n * (2 * n + 1) * (2 * (n * (2 * n + 1) * M) + 4) + 2) * n ^ 2) (e + 11)`.
-- HINT: It takes a position `i < n`, gets the depth from `depth_usumB_le` and the size from
-- HINT: `size_usumB_le`, and enlarges the size bound factor by factor (`Nat.mul_le_mul`).
-- HINT: Here the same is available in one piece (`SumLawsUnsigned.lean`, imported):
-- HINT: `bounded_usumB (hY : ∀ Y ∈ Ys, BitSeq.Bounded Y (n + b) M e)
-- HINT:   (hℓ : Ys.length * (2 ^ b - 1) ≤ ℓ) : BitSeq.Bounded (usumB b Ys) n
-- HINT:   (12 * (ℓ * (2 * (ℓ * M) + 4) + 1 + 1) * n ^ 2) (e + 11)`,
-- HINT: to be used at the list `BitSeq.revList r F` and at `ℓ := N * N`. What differs from the
-- HINT: template: the list is a reversed list, whose members are the `F j`, `j < r`
-- HINT: (`BitSeq.mem_revList : X ∈ BitSeq.revList n F ↔ ∃ j < n, F j = X`) and whose length is `r`
-- HINT: (`BitSeq.length_revList (n : ℕ) (F : ℕ → BitSeq V) : (BitSeq.revList n F).length = n`);
-- HINT: `r * (2 ^ b - 1) ≤ N * N` from `hr`, `hb`
-- HINT: (`Nat.mul_le_mul : a ≤ b → c ≤ d → a * c ≤ b * d`);
-- HINT: the factor `n ^ 2` of the size is enlarged to `N ^ 2`
-- HINT: (`Nat.pow_le_pow_left : n ≤ m → ∀ (i : ℕ), n ^ i ≤ m ^ i`,
-- HINT: `Nat.mul_le_mul_left (k : ℕ) : m ≤ n → k * m ≤ k * n`); and `umulRingSize N M` is, by
-- HINT: definition (`unfold umulRingSize`), the resulting bound plus `M`:
-- HINT: `12 * (N * N * (2 * (N * N * M) + 4) + 1 + 1) * N ^ 2 + M`
-- HINT: (`Nat.le_add_right (n k : ℕ) : n ≤ n + k`). The depth `e + 11` is unchanged.
@[blueprint "aux:arithimpl-mulr-bounded-usumb-revlist"
  (statement := /-- If the bit sequences $F_j$, $j<r$, are $(n+b,M,e)$-bounded and
    $r,2^b,n\le N$, the unsigned iterated sum $\mathrm{usum}_b(F_{r-1},\dots,F_0)$ is
    $(n,\mathrm{umulRingSize}(N,M),e+11)$-bounded. -/)]
theorem umulRing_bounded_usumB_revList {F : ℕ → BitSeq V} {b r n N M e : ℕ}
    (hF : ∀ j < r, BitSeq.Bounded (F j) (n + b) M e) (hr : r ≤ N) (hb : 2 ^ b ≤ N)
    (hn : n ≤ N) :
    BitSeq.Bounded (usumB b (BitSeq.revList r F)) n (umulRingSize N M) (e + 11) := by
  intro i hi
  have hmem : ∀ Y ∈ BitSeq.revList r F, BitSeq.Bounded Y (n + b) M e := by
    intro Y hY
    obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hY
    exact hF j hj
  have hlen : (BitSeq.revList r F).length = r := BitSeq.length_revList r F
  have hℓ : (BitSeq.revList r F).length * (2 ^ b - 1) ≤ N * N := by
    rw [hlen]
    have h1 : 2 ^ b - 1 ≤ N := by omega
    exact Nat.mul_le_mul hr h1
  have hbdd := bounded_usumB hmem hℓ
  have h := hbdd i hi
  refine ⟨?_, h.2⟩
  refine le_trans h.1 ?_
  unfold umulRingSize
  have hpow : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hn 2
  have hmono : 12 * (N * N * (2 * (N * N * M) + 4) + 1 + 1) * n ^ 2 ≤
      12 * (N * N * (2 * (N * N * M) + 4) + 1 + 1) * N ^ 2 :=
    Nat.mul_le_mul_left _ hpow
  exact le_trans hmono (Nat.le_add_right _ M)

-- GENERAL: the `BitSeq.Bounded` form of `size_umulB_le` and `depth_umulB_le`, with a common
-- bound `N` for the number of partial products, `2^b` and the horizon.
@[blueprint "aux:arithimpl-mulr-bounded-umulb"
  (statement := /-- If the first $B$ bits of $X$ have size $\le M$ and depth $\le e$, $Y$ is
    $(n+b,M,e)$-bounded and $B,2^b,n\le N$, the product $\mathrm{umul}_{b,B}(X,Y)$ is
    $(n,\mathrm{umulRingSize}(N,2M+1),e+12)$-bounded. -/)]
theorem umulRing_bounded_umulB {X Y : BitSeq V} {b B n N M e : ℕ} (hX : BitSeq.Bounded X B M e)
    (hY : BitSeq.Bounded Y (n + b) M e) (hB : B ≤ N) (hb : 2 ^ b ≤ N) (hn : n ≤ N) :
    BitSeq.Bounded (umulB b B X Y) n (umulRingSize N (2 * M + 1)) (e + 12) :=
  (umulRing_bounded_usumB_revList (F := fun j => scaleSeq (X j) j Y)
    (fun j hj => umulRing_bounded_scaleSeq (hX j hj) hY) hB hb hn).mono le_rfl le_rfl (by omega)

/-! ### Numbers of hypotheses -/

-- GENERAL (the five lemmas of this section): the numbers of hypotheses of `umulCongrLaw`,
-- `umulCommLaw`, `umulHighLaw` and of `usumCongrLaw` at two reversed lists, and the members of
-- the latter (they belong next to the laws, in `MulLawsUnsigned` and `MulLawsList`).

-- HINT: [B] template: `length_uaddCongrLaw_hyps` of `TC0SubExp/ArithImpl/AddLawsUnsigned.lean`:
-- HINT: `theorem length_uaddCongrLaw_hyps (X X' Y Y' : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
-- HINT:     (uaddCongrLaw X X' Y Y' n).hyps.length ≤ 4 * m`
-- HINT: (the law `uaddCongrLaw X X' Y Y' n` has the hypotheses
-- HINT: `BitSeq.eqSeqs X X' n ++ BitSeq.eqSeqs Y Y' n`). It unfolds the law and rewrites the length
-- HINT: with `simp only`, then calls `omega`. The lemmas for the length:
-- HINT: `List.length_append : (as ++ bs).length = as.length + bs.length`,
-- HINT: `BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) : (BitSeq.eqSeqs X Y n).length = 2 * n`.
-- HINT: What differs: the law is `umulCongrLaw b B X X' Y Y' n`, with the hypotheses
-- HINT: `BitSeq.eqSeqs X X' B ++ BitSeq.eqSeqs Y Y' n` (the first list at `B`, not at `n`).
-- HINT: Counting: `2 * B + 2 * n ≤ 4 * m`.
@[blueprint "aux:arithimpl-mulr-length-umulcongr-hyps"
  (statement := /-- The congruence law of the unsigned product with $B\le m$ partial products
    at a horizon $n\le m$ has at most $4m$ hypothesis sequents. -/)]
theorem umulRing_length_umulCongrLaw_hyps (b B : ℕ) (X X' Y Y' : BitSeq V) {n m : ℕ}
    (hB : B ≤ m) (hn : n ≤ m) : (umulCongrLaw b B X X' Y Y' n).hyps.length ≤ 4 * m := by
  unfold umulCongrLaw
  simp only [List.length_append, BitSeq.length_eqSeqs]
  omega

-- HINT: [B] template: `length_uaddHighLaw_hyps` of `TC0SubExp/ArithImpl/AddLawsUnsigned.lean`:
-- HINT: `theorem length_uaddHighLaw_hyps (X Y : BitSeq V) (W : ℕ) {n m : ℕ} (hn : n ≤ m) :
-- HINT:     (uaddHighLaw X Y W n).hyps.length ≤ 2 * m`
-- HINT: (the law `uaddHighLaw X Y W n` has the hypotheses
-- HINT: `BitSeq.zeroSeqs X W n ++ BitSeq.zeroSeqs Y W n`). It unfolds the law and rewrites the
-- HINT: length with `simp only`, then calls `omega`. The lemmas for the length:
-- HINT: `List.length_append : (as ++ bs).length = as.length + bs.length`,
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
-- HINT: What differs: the law is `umulCommLaw b b' B B' X Y n`, with the hypotheses
-- HINT: `BitSeq.zeroSeqs X B n ++ BitSeq.zeroSeqs Y B' n` (two different lower ends).
-- HINT: Counting: `(n - B) + (n - B') ≤ 2 * m`.
@[blueprint "aux:arithimpl-mulr-length-umulcomm-hyps"
  (statement := /-- The commutativity law of the unsigned product at a horizon $n\le m$ has at
    most $2m$ hypothesis sequents. -/)]
theorem umulRing_length_umulCommLaw_hyps (b b' B B' : ℕ) (X Y : BitSeq V) {n m : ℕ}
    (hn : n ≤ m) : (umulCommLaw b b' B B' X Y n).hyps.length ≤ 2 * m := by
  unfold umulCommLaw
  simp only [List.length_append, BitSeq.length_zeroSeqs]
  omega

-- HINT: [B] template: `length_uaddHighLaw_hyps` of `TC0SubExp/ArithImpl/AddLawsUnsigned.lean`:
-- HINT: `theorem length_uaddHighLaw_hyps (X Y : BitSeq V) (W : ℕ) {n m : ℕ} (hn : n ≤ m) :
-- HINT:     (uaddHighLaw X Y W n).hyps.length ≤ 2 * m`
-- HINT: (the law `uaddHighLaw X Y W n` has the hypotheses
-- HINT: `BitSeq.zeroSeqs X W n ++ BitSeq.zeroSeqs Y W n`). It unfolds the law and rewrites the
-- HINT: length with `simp only`, then calls `omega`. The lemma for the length:
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
-- HINT: What differs: the law is `umulHighLaw b B X Y B' n`, whose hypotheses are the single list
-- HINT: `BitSeq.zeroSeqs Y B' n` (no append). Counting: `n - B' ≤ m`.
@[blueprint "aux:arithimpl-mulr-length-umulhigh-hyps"
  (statement := /-- The law of the exact width of the unsigned product at a horizon $n\le m$
    has at most $m$ hypothesis sequents. -/)]
theorem umulRing_length_umulHighLaw_hyps (b B : ℕ) (X Y : BitSeq V) (B' : ℕ) {n m : ℕ}
    (hn : n ≤ m) : (umulHighLaw b B X Y B' n).hyps.length ≤ m := by
  unfold umulHighLaw
  simp only [BitSeq.length_zeroSeqs]
  omega

-- HINT: [C] induction on `r`. By definition (`usumCongrLaw`), the hypotheses of the law
-- HINT: `usumCongrLaw b Xs Ys n` are the list
-- HINT: `(List.zip Xs Ys).flatMap fun p => BitSeq.eqSeqs p.1 p.2 n`.
-- HINT: Base: `BitSeq.revList_zero (F : ℕ → BitSeq V) : BitSeq.revList 0 F = []`; the list of the
-- HINT: hypotheses is empty. Step: both reversed lists are a head and the lists for `r`,
-- HINT: `BitSeq.revList_succ (n : ℕ) (F : ℕ → BitSeq V) :
-- HINT:   BitSeq.revList (n + 1) F = F n :: BitSeq.revList n F`; then
-- HINT: `List.zip_cons_cons : (a :: as).zip (b :: bs) = (a, b) :: as.zip bs`,
-- HINT: `List.flatMap_cons : List.flatMap f (x :: xs) = f x ++ List.flatMap f xs`,
-- HINT: `List.length_append : (as ++ bs).length = as.length + bs.length`,
-- HINT: `BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) : (BitSeq.eqSeqs X Y n).length = 2 * n`,
-- HINT: `Nat.succ_mul (n m : ℕ) : n.succ * m = n * m + m`; the induction hypothesis and `omega`
-- HINT: close the step. (The length is exactly `r * (2 * n)`: evaluated for `r, n < 5`.)
@[blueprint "aux:arithimpl-mulr-length-usumcongr-hyps"
  (statement := /-- The congruence law of the unsigned iterated sum for the two reversed lists
    $(F_{r-1},\dots,F_0)$, $(G_{r-1},\dots,G_0)$ at the horizon $n$ has at most $r\cdot2n$
    hypothesis sequents. -/)]
theorem umulRing_length_usumCongrLaw_hyps (b : ℕ) (F G : ℕ → BitSeq V) (r n : ℕ) :
    (usumCongrLaw b (BitSeq.revList r F) (BitSeq.revList r G) n).hyps.length ≤ r * (2 * n) := by
  change ((List.zip (BitSeq.revList r F) (BitSeq.revList r G)).flatMap
    fun p => BitSeq.eqSeqs p.1 p.2 n).length ≤ r * (2 * n)
  induction r with
  | zero => simp [BitSeq.revList_zero]
  | succ r ih =>
    rw [BitSeq.revList_succ, BitSeq.revList_succ, List.zip_cons_cons, List.flatMap_cons,
      List.length_append, BitSeq.length_eqSeqs]
    linarith

-- HINT: [C] induction on `r` (with `S` fixed; the hypothesis `hS` depends on `r`, so it is
-- HINT: generalized or reverted first). By definition (`usumCongrLaw`), the hypotheses of the law
-- HINT: `usumCongrLaw b Xs Ys n` are the list
-- HINT: `(List.zip Xs Ys).flatMap fun p => BitSeq.eqSeqs p.1 p.2 n`.
-- HINT: Base: `BitSeq.revList_zero (F : ℕ → BitSeq V) : BitSeq.revList 0 F = []`; the list of the
-- HINT: hypotheses is empty, so `hS` is impossible. Step: both reversed lists are a head and the
-- HINT: lists for `r`,
-- HINT: `BitSeq.revList_succ (n : ℕ) (F : ℕ → BitSeq V) :
-- HINT:   BitSeq.revList (n + 1) F = F n :: BitSeq.revList n F`; then
-- HINT: `List.zip_cons_cons : (a :: as).zip (b :: bs) = (a, b) :: as.zip bs`,
-- HINT: `List.flatMap_cons : List.flatMap f (x :: xs) = f x ++ List.flatMap f xs`,
-- HINT: `List.mem_append : a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t`.
-- HINT: If `S` is a sequent of the head, take `j := r` (`Nat.lt_succ_self (n : ℕ) : n < n.succ`);
-- HINT: otherwise the induction hypothesis gives `j < r`, and `j < r + 1`
-- HINT: (`Nat.lt_succ_of_lt : a < b → a < b.succ`). (Evaluated for `r, n < 5`.)
@[blueprint "aux:arithimpl-mulr-mem-usumcongr-hyps"
  (statement := /-- Every hypothesis sequent of the congruence law of the unsigned iterated
    sum for the two reversed lists $(F_{r-1},\dots,F_0)$, $(G_{r-1},\dots,G_0)$ at the horizon
    $n$ is a sequent of $F_j\equiv_nG_j$ for some $j<r$. -/)]
theorem umulRing_mem_usumCongrLaw_hyps {b : ℕ} {F G : ℕ → BitSeq V} {r n : ℕ} {S : Sequent V}
    (hS : S ∈ (usumCongrLaw b (BitSeq.revList r F) (BitSeq.revList r G) n).hyps) :
    ∃ j < r, S ∈ BitSeq.eqSeqs (F j) (G j) n := by
  induction r with
  | zero =>
      rw [BitSeq.revList_zero, BitSeq.revList_zero] at hS
      simp only [usumCongrLaw, List.zip_nil_left, List.flatMap_nil, List.not_mem_nil] at hS
  | succ r ih =>
      rw [BitSeq.revList_succ, BitSeq.revList_succ] at hS
      simp only [usumCongrLaw, List.zip_cons_cons, List.flatMap_cons, List.mem_append] at hS
      rcases hS with hS | hS
      · exact ⟨r, Nat.lt_succ_self r, hS⟩
      · obtain ⟨j, hj, hSj⟩ := ih hS
        exact ⟨j, Nat.lt_succ_of_lt hj, hSj⟩

end RingBounds

/-! ### Horizons -/

-- HINT: [C] a pure inequality over `ℕ`: `b < 2 ^ b` and `b' < 2 ^ b'` by
-- HINT: `Nat.lt_two_pow_self : n < 2 ^ n` (the argument `n` is implicit), then linear arithmetic
-- HINT: (`omega` treats the powers `2 ^ b`, `2 ^ b'` as atoms). (Evaluated for `n, b, b' < 12`.)
@[blueprint "aux:arithimpl-mulr-horizon"
  (statement := /-- $n+2b+2b'\le2\,(n+2^b+2^{b'})$: the horizon up to which the innermost
    operand of a nested product is read is bounded by the base of the size bound. -/)]
theorem umulRing_horizon_le (n b b' : ℕ) : n + 2 * b + 2 * b' ≤ 2 * (n + 2 ^ b + 2 ^ b') := by
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  have hb' : b' < 2 ^ b' := Nat.lt_two_pow_self
  omega

-- HINT: [C] a pure inequality over `ℕ`: `b₁ < 2 ^ b₁`, `b₂ < 2 ^ b₂`, `b₃ < 2 ^ b₃` and
-- HINT: `sumBlock n < 2 ^ sumBlock n` by `Nat.lt_two_pow_self : n < 2 ^ n` (the argument `n` is
-- HINT: implicit), and `two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2`; then linear
-- HINT: arithmetic (`omega` treats `sumBlock n` and the four powers as atoms).
-- HINT: Counting: `2 * sumBlock n ≤ 4 * n + 2`, so the left side is at most
-- HINT: `B₁ + B₂ + 6 * n + 2 * (2 ^ b₁ + 2 ^ b₂ + 2 ^ b₃) + 2`. (Evaluated for `n < 70` and small
-- HINT: values of the other parameters.)
@[blueprint "aux:arithimpl-mulr-assoc-horizon"
  (statement := /-- $B_1+B_2+2n+2\,(b_1+b_2+b_3+b(n))\le
    6\,(n+B_1+B_2+2^{b_1}+2^{b_2}+2^{b_3})+4$, where $b(n)$ is the block length of $n$ numbers
    ($2^{b(n)}\le2n+2$): the horizon of the operands of associativity is bounded by the base of
    the size bound. -/)]
theorem umulAssoc_horizon_le (n B₁ B₂ b₁ b₂ b₃ : ℕ) :
    B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n) ≤
      6 * (n + B₁ + B₂ + 2 ^ b₁ + 2 ^ b₂ + 2 ^ b₃) + 4 := by
  have h1 : b₁ < 2 ^ b₁ := Nat.lt_two_pow_self
  have h2 : b₂ < 2 ^ b₂ := Nat.lt_two_pow_self
  have h3 : b₃ < 2 ^ b₃ := Nat.lt_two_pow_self
  have h4 : sumBlock n < 2 ^ sumBlock n := Nat.lt_two_pow_self
  have h5 : 2 ^ sumBlock n ≤ 2 * n + 2 := two_pow_sumBlock_le n
  omega

/-! ### The list laws as they are used -/

@[blueprint "aux:arithimpl-mulr-map-scaleseq-pplist"
  (statement := /-- Scaling the partial products of $Z\cdot Y$ by $a\cdot2^j$ gives the
    reversed list of the twice scaled sequences $a\cdot2^j\cdot(Z_k\cdot2^k\cdot Y)$,
    $k<B$. -/)]
theorem umulRing_map_scaleSeq_ppList {V : Type u} (a : Formula V) (j B : ℕ) (Z Y : BitSeq V) :
    (ppList B Z Y).map (scaleSeq a j) =
      BitSeq.revList B fun k => scaleSeq a j (scaleSeq (Z k) k Y) :=
  BitSeq.map_revList _ _ _

-- GENERAL: the congruence of the iterated sum as it is used, for lists given as families (it
-- belongs next to `usumCongrLaw_derivable`).
@[blueprint "aux:arithimpl-mulr-usumcongr-revlist-each"
  (statement := /-- \emph{Congruence of the iterated sum, as it is used.} There is a constant
    $c$ such that for $b\ge1$, $r\le2^b$, $n+r+2^b\le N$, families $F_j,G_j$ ($j<r$) of
    $(n+2b,M,e)$-bounded bit sequences, every depth $D\ge e+40$ and every set $\mathcal H$ of
    hypotheses: if $F_j\equiv_nG_j$ is derivable from $\mathcal H$ with depth $D$ and size $s$
    for every $j<r$, then
    $\mathrm{usum}_b(F_{r-1},\dots,F_0)\equiv_n\mathrm{usum}_b(G_{r-1},\dots,G_0)$ is derivable
    from $\mathcal H$ with depth $D$ and size $N\cdot2n\cdot s+c\,((N+1)(M+1))^c$. -/)]
theorem umulRing_usumCongr_revList_derivesEach : ∃ c : ℕ, ∀ {V : Type u}
    (hyps : Set (Sequent V)) (b : ℕ) (F G : ℕ → BitSeq V) (r n N M e D s : ℕ), 1 ≤ b →
      r ≤ 2 ^ b → n + r + 2 ^ b ≤ N → (∀ j < r, BitSeq.Bounded (F j) (n + 2 * b) M e) →
      (∀ j < r, BitSeq.Bounded (G j) (n + 2 * b) M e) → e + 40 ≤ D →
      (∀ j < r, DerivesEach hyps D s (BitSeq.eqSeqs (F j) (G j) n)) →
      DerivesEach hyps D (N * (2 * n) * s + c * ((N + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (usumB b (BitSeq.revList r F)) (usumB b (BitSeq.revList r G)) n) := by
  obtain ⟨c, hc⟩ := usumCongrLaw_derivable.{u}
  refine ⟨c, fun {V} hyps b F G r n N M e D s hb hr hN hF hG hD h => ?_⟩
  /-- The congruence law for the two reversed lists (of length $r$), with the size relaxed to
  the base $N$. -/
  have h1 : (usumCongrLaw b (BitSeq.revList r F) (BitSeq.revList r G) n).Derivable (e + 40)
      (c * ((N + 1) * (M + 1)) ^ c) :=
    (hc b (BitSeq.revList r F) (BitSeq.revList r G) n M e hb
      (by rw [BitSeq.length_revList, BitSeq.length_revList])
      (by rw [BitSeq.length_revList]; exact hr)
      (umulRing_bounded_of_mem_revList_append hF hG)).of_le le_rfl
      (polyBound_mono (by rw [BitSeq.length_revList]; exact hN) le_rfl)
  /-- Its at most $r\cdot2n$ hypotheses are sequents of $F_j\equiv_nG_j$, $j<r$. -/
  exact h1.apply (r := N * (2 * n)) hD
    ((umulRing_length_usumCongrLaw_hyps b F G r n).trans (Nat.mul_le_mul_right _ (by omega)))
    fun S hS => by
      obtain ⟨j, hj, hS'⟩ := umulRing_mem_usumCongrLaw_hyps hS
      exact h j hj S hS'

-- GENERAL: homogeneity as it is used for a product (it belongs to `MulLawsUnsigned`).
@[blueprint "aux:arithimpl-mulr-usumscale-pplist-each"
  (statement := /-- \emph{Homogeneity for the partial products, as it is used.} There is a
    constant $c$ such that for $b\ge1$, $B\le2^b$, $n+B+2^b\le N$, a formula $a$ and bits
    $Z_k$ ($k<B$) of size $\le M$ and depth $\le e$, an $(n+2b,M,e)$-bounded $Y$ and every set
    $\mathcal H$ of hypotheses:
    \[ a\cdot2^j\cdot\mathrm{umul}_{b,B}(Z,Y)\equiv_n
       \mathrm{usum}_b\bigl(a\cdot2^j\cdot(Z_k\cdot2^k\cdot Y)\bigr)_{k<B} \]
    is derivable from $\mathcal H$ with depth $e+43$ and size $c\,((N+1)(2M+2))^c$. -/)]
theorem umulRing_usumScale_ppList_derivesEach : ∃ c : ℕ, ∀ {V : Type u}
    (hyps : Set (Sequent V)) (b : ℕ) (a : Formula V) (j B : ℕ) (Z Y : BitSeq V) (n N M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → n + B + 2 ^ b ≤ N → a.size ≤ M ∧ a.depth ≤ e →
      BitSeq.Bounded Z B M e → BitSeq.Bounded Y (n + 2 * b) M e →
      DerivesEach hyps (e + 43) (c * ((N + 1) * (2 * M + 1 + 1)) ^ c)
        (BitSeq.eqSeqs (scaleSeq a j (umulB b B Z Y))
          (usumB b (BitSeq.revList B fun k => scaleSeq a j (scaleSeq (Z k) k Y))) n) := by
  obtain ⟨c, hc⟩ := usumScaleLaw_derivable.{u}
  refine ⟨c, fun {V} hyps b a j B Z Y n N M e hb hB hN ha hZ hY => ?_⟩
  /-- Homogeneity for the list of the $B$ partial products, which are
  $(n+2b,2M+1,e+1)$-bounded. -/
  have h1 : DerivesEach hyps (e + 43) (c * ((N + 1) * (2 * M + 1 + 1)) ^ c)
      (usumScaleLaw b a j (ppList B Z Y) n).concl :=
    ((hc b a j (ppList B Z Y) n (2 * M + 1) (e + 1) hb (by rw [length_ppList]; exact hB)
      (by have := ha.1; omega) (by have := ha.2; omega)
      (umulRing_bounded_of_mem_ppList hZ hY)).of_le (by omega)
      (polyBound_mono (by rw [length_ppList]; exact hN) le_rfl)).apply_nil rfl
  /-- The scaled list of the partial products is the reversed list of the twice scaled
  sequences. -/
  exact h1.of_eq (by
    change BitSeq.eqSeqs (scaleSeq a j (usumB b (ppList B Z Y)))
      (usumB b ((ppList B Z Y).map (scaleSeq a j))) n = _
    rw [umulRing_map_scaleSeq_ppList]
    rfl)

-- GENERAL: `umulOneLaw` as it is used, for an operand below `2^B` (it belongs next to
-- `umulOneLaw_derivable`).
@[blueprint "aux:arithimpl-mulr-one-each"
  (statement := /-- \emph{One on the right, as it is used.} There is a constant $c$ such that
    for $b\ge1$, $B\le2^b$, $n+B+2^b\le N$, a $(B+n,M,e)$-bounded $X$, every depth $D\ge e+42$
    and every set $\mathcal H$ of hypotheses: if the sequents $X_i\Rightarrow$, $B\le i<n$, are
    derivable from $\mathcal H$ with depth $D$ and size $s$, then
    $\mathrm{umul}_{b,B}(X,\underline1)\equiv_nX$ is derivable from $\mathcal H$ with depth $D$
    and size $4\,(c\,((N+1)(M+1))^c+s+6M+9)$. -/)]
theorem umulRing_one_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (b B : ℕ)
    (X : BitSeq V) (n N M e D s : ℕ), 1 ≤ b → B ≤ 2 ^ b → n + B + 2 ^ b ≤ N →
      BitSeq.Bounded X (B + n) M e → e + 42 ≤ D →
      DerivesEach hyps D s (BitSeq.zeroSeqs X B n) →
      DerivesEach hyps D (4 * (c * ((N + 1) * (M + 1)) ^ c + (s + 6 * M + 9)))
        (BitSeq.eqSeqs (umulB b B X (BitSeq.ofNat 1)) X n) := by
  obtain ⟨c, hc⟩ := umulOneLaw_derivable.{u}
  refine ⟨c, fun {V} hyps b B X n N M e D s hb hB hN hX hD hz => ?_⟩
  /-- The law: $\mathrm{umul}_{b,B}(X,\underline1)\equiv_n(X_0,\dots,X_{B-1},\bot,\dots)$. -/
  have h1 : DerivesEach hyps D (c * ((N + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs (umulB b B X (BitSeq.ofNat 1)) (BitSeq.take B X) n) :=
    ((hc b B X n M e hb hB (hX.mono (by omega) le_rfl le_rfl)).of_le (by omega)
      (polyBound_mono hN le_rfl)).apply_nil rfl
  /-- The truncation is $X$ up to the horizon: the same formula below $B$, and two false
  formulas ($\bot$ and $X_i$, by the hypothesis) from $B$ on. -/
  have hbot : (Formula.bot : Formula V).size ≤ M + 1 ∧ (Formula.bot : Formula V).depth ≤ D :=
    bdd_mono (bounded_zero (V := V) 1 0 Nat.one_pos)
  have h2 : DerivesEach hyps D
      ((2 * M + 1) + ((2 + (2 * (M + 1) + 1)) + (s + (2 * (M + 1) + 1))))
      (BitSeq.eqSeqs (BitSeq.take B X) X n) :=
    DerivesEach.eqSeqs_split (W := B)
      (fun i hi hiB => ((DerivesEach.iffSeqs_refl_le (hX i (by omega))).mono_depth
        (d' := D)).iffSeqs_congr (by simp [BitSeq.take, hiB]) rfl)
      (fun i hi hiB => (DerivesEach.iffSeqs_of_false (M := M + 1)
        (Derives.bot_nil.mono_depth (d' := D)) (hz.zeroSeqs_bit hiB hi) hbot
        (bdd_mono (hX i (by omega)))).iffSeqs_congr
        (by simp [BitSeq.take, Nat.not_lt.2 hiB]) rfl)
  exact (h1.eqSeqs_trans h2).mono_bounds le_rfl (by omega)

/-! ### Left commutativity -/

-- PROOF (an equational chain of three steps). Notation:
-- `T j k := scaleSeq (X j) j (scaleSeq (Z k) k Y)` and
-- `T' j k := scaleSeq (Z k) k (scaleSeq (X j) j Y)` (`j < B`, `k < B'`), of depth `e + 2`.
--   `umulB b B X (umulB b' B' Z Y)`
--   `  = usumB b (revList B fun j => scaleSeq (X j) j (umulB b' B' Z Y))`            (`rfl`)
--   `  ≡ usumB b (revList B fun j => usumB b' (revList B' fun k => T j k))`
--          congruence for `b` (entries of depth `e + 13`: `e + 53`); its hypotheses are the `B`
--          instances of homogeneity for `b'` (`a := X j`, the partial products of `Z · Y`:
--          `e + 43`)
--   `  ≡ usumB b' (revList B' fun k => usumB b (revList B fun j => T j k))`
--          `usumSwapLaw_derivable b b'` with the matrix `T` (entries of depth `e + 2`: `e + 64`)
--   `  ≡ usumB b' (revList B' fun k => scaleSeq (Z k) k (umulB b B X Y))`
--          congruence for `b'` (entries of depth `e + 13`: `e + 53`); its hypotheses, for
--          `k < B'`, are a transitivity of the congruence for `b` with the hypotheses
--          `scaleCommLaw_derivable` (`T j k ≡ T' j k`, `j < B`: `e + 42`, `e + 6`) and of
--          homogeneity for `b` (`a := Z k`, the partial products of `X · Y`), reversed
--   `  = umulB b' B' Z (umulB b B X Y)`                                              (`rfl`).
-- Horizons: every congruence is at the horizon `n` and reads its entries up to `n + 2 b` (resp.
-- `n + 2 b'`); the entries are sums that read `Y` up to `b'` (resp. `b`) positions further.
-- Depth: `e + 64` (the interchange).
@[blueprint "lem:arith-mul-umulleftcomm-derivable"
  (statement := /-- \emph{Left commutativity of the unsigned product in PTK:} for
    $b,b'\ge1$, $B\le2^b$, $B'\le2^{b'}$ and operands whose bits ($X_j$ for $j<B$, $Z_k$ for
    $k<B'$, $Y_i$ for $i<n+2b+2b'$) have size $\le M$ and depth $\le e$,
    \[ \vdash\mathrm{umul}_{b,B}(X,\mathrm{umul}_{b',B'}(Z,Y))\equiv_n
       \mathrm{umul}_{b',B'}(Z,\mathrm{umul}_{b,B}(X,Y)) \]
    is derivable with depth $e+66$ and size $c\,((n+B+B'+2^b+2^{b'}+1)(M+1))^c$. -/)]
theorem umulLeftCommLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b b' B B' : ℕ) (X Z Y : BitSeq V)
    (n M e : ℕ), 1 ≤ b → 1 ≤ b' → B ≤ 2 ^ b → B' ≤ 2 ^ b' → BitSeq.Bounded X B M e →
      BitSeq.Bounded Z B' M e → BitSeq.Bounded Y (n + 2 * b + 2 * b') M e →
      (umulLeftCommLaw b b' B B' X Z Y n).Derivable (e + 66)
        (c * ((n + B + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hCg⟩ := umulRing_usumCongr_revList_derivesEach.{u}
  obtain ⟨c₂, hSc⟩ := umulRing_usumScale_ppList_derivesEach.{u}
  obtain ⟨c₃, hSw⟩ := usumSwapLaw_derivable.{u}
  obtain ⟨c₄, hCm⟩ := scaleCommLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b b' B B' X Z Y n M e hb hb' hB
    hB' hX hZ hY => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+B'+2^b+2^{b'})$; the
    horizons of the nested sums are at most $n+2b+2b'\le2M_1$. Notation:
    $T_{j,k}=X_j2^j(Z_k2^kY)$ and $T'_{j,k}=Z_k2^k(X_j2^jY)$, of size $\le4M_1+3$ and depth
    $\le e+2$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + B' + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hh : n + 2 * b + 2 * b' ≤ 2 * M₁ := (umulRing_horizon_le n b b').trans (by omega)
    have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
    have hZ₁ : BitSeq.Bounded Z B' M₁ e := hZ.mono_bdd
    have hY₁ : BitSeq.Bounded Y (n + 2 * b + 2 * b') M₁ e := hY.mono_bdd
    let H : Set (Sequent V) := {H | H ∈ (umulLeftCommLaw b b' B B' X Z Y n).hyps}
    let T : ℕ → ℕ → BitSeq V := fun j k => scaleSeq (X j) j (scaleSeq (Z k) k Y)
    let T' : ℕ → ℕ → BitSeq V := fun j k => scaleSeq (Z k) k (scaleSeq (X j) j Y)
    have hT : ∀ j < B, ∀ k < B', BitSeq.Bounded (T j k) (n + 2 * b + 2 * b')
        (2 * (2 * M₁ + 1) + 1) (e + 2) := fun j hj k hk =>
      umulRing_bounded_scaleSeq_scaleSeq (hX₁ j hj) (hZ₁ k hk) hY₁
    have hT' : ∀ j < B, ∀ k < B', BitSeq.Bounded (T' j k) (n + 2 * b + 2 * b')
        (2 * (2 * M₁ + 1) + 1) (e + 2) := fun j hj k hk =>
      umulRing_bounded_scaleSeq_scaleSeq (hZ₁ k hk) (hX₁ j hj) hY₁
    /-- The inner products are bounded by $K_0$ with depth $e+12$, the entries of the outer
    lists by $K=2K_0+1$ with depth $e+13$. -/
    obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = M₁ + umulRingSize (2 * M₁) (2 * M₁ + 1) +
        umulRingSize (2 * M₁) (2 * (2 * M₁ + 1) + 1) := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = 2 * K₀ + 1 := ⟨_, rfl⟩
    have hV : BitSeq.Bounded (umulB b' B' Z Y) (n + 2 * b) K₀ (e + 12) :=
      (umulRing_bounded_umulB (n := n + 2 * b) (N := 2 * M₁) hZ₁
        (hY₁.mono (by omega) le_rfl le_rfl) (by omega) (by omega) (by omega)).mono_bdd
    have hW : BitSeq.Bounded (umulB b B X Y) (n + 2 * b') K₀ (e + 12) :=
      (umulRing_bounded_umulB (n := n + 2 * b') (N := 2 * M₁) hX₁
        (hY₁.mono (by omega) le_rfl le_rfl) (by omega) (by omega) (by omega)).mono_bdd
    have hF₁ : ∀ j < B, BitSeq.Bounded (scaleSeq (X j) j (umulB b' B' Z Y)) (n + 2 * b) K
        (e + 13) := fun j hj =>
      (umulRing_bounded_scaleSeq (bdd_mono (hX₁ j hj)) hV).mono_bdd
    have hG₁ : ∀ j < B, BitSeq.Bounded (usumB b' (BitSeq.revList B' fun k => T j k))
        (n + 2 * b) K (e + 13) := fun j hj =>
      (umulRing_bounded_usumB_revList (F := fun k => T j k) (n := n + 2 * b) (N := 2 * M₁)
        (fun k hk => (hT j hj k hk).mono (by omega) le_rfl le_rfl) (by omega) (by omega)
        (by omega)).mono_bdd
    have hF₃ : ∀ k < B', BitSeq.Bounded (usumB b (BitSeq.revList B fun j => T j k))
        (n + 2 * b') K (e + 13) := fun k hk =>
      (umulRing_bounded_usumB_revList (F := fun j => T j k) (n := n + 2 * b') (N := 2 * M₁)
        (fun j hj => (hT j hj k hk).mono (by omega) le_rfl le_rfl) (by omega) (by omega)
        (by omega)).mono_bdd
    have hG₃ : ∀ k < B', BitSeq.Bounded (scaleSeq (Z k) k (umulB b B X Y)) (n + 2 * b') K
        (e + 13) := fun k hk =>
      (umulRing_bounded_scaleSeq (bdd_mono (hZ₁ k hk)) hW).mono_bdd
    /-- Step 1: congruence for the block length $b$; its hypotheses are homogeneity for $b'$,
    $X_j2^j\,\mathrm{umul}_{b',B'}(Z,Y)\equiv_n\mathrm{usum}_{b'}(T_{j,k})_{k<B'}$, $j<B$. -/
    have s1 : DerivesEach H (e + 66) _
        (BitSeq.eqSeqs (usumB b (BitSeq.revList B fun j => scaleSeq (X j) j (umulB b' B' Z Y)))
          (usumB b (BitSeq.revList B fun j => usumB b' (BitSeq.revList B' fun k => T j k)))
          n) :=
      hCg H b (fun j => scaleSeq (X j) j (umulB b' B' Z Y))
        (fun j => usumB b' (BitSeq.revList B' fun k => T j k)) B n M₁ K (e + 13) (e + 66) _ hb
        hB (by omega) hF₁ hG₁ (by omega) fun j hj =>
          (hSc H b' (X j) j B' Z Y n M₁ M₁ e hb' hB' (by omega) (hX₁ j hj) hZ₁
            (hY₁.mono (by omega) le_rfl le_rfl)).mono_depth (d' := e + 66)
    /-- Step 2: the interchange of the two summations for the matrix $T$. -/
    have s2 : DerivesEach H (e + 66) _
        (BitSeq.eqSeqs
          (usumB b (BitSeq.revList B fun j => usumB b' (BitSeq.revList B' fun k => T j k)))
          (usumB b' (BitSeq.revList B' fun k => usumB b (BitSeq.revList B fun j => T j k)))
          n) :=
      ((hSw b b' T B B' n (2 * (2 * M₁ + 1) + 1) (e + 2) hb hb' hB hB' hT).of_le (d' := e + 66)
        (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply_nil rfl
    /-- Step 3: congruence for the block length $b'$; its hypotheses, for $k<B'$, are
    $\mathrm{usum}_b(T_{j,k})_{j<B}\equiv_n\mathrm{usum}_b(T'_{j,k})_{j<B}$ (congruence for $b$
    from the commutation of two scalings) and
    $\mathrm{usum}_b(T'_{j,k})_{j<B}\equiv_nZ_k2^k\,\mathrm{umul}_{b,B}(X,Y)$ (homogeneity for
    $b$, reversed). -/
    have s3 : DerivesEach H (e + 66) _
        (BitSeq.eqSeqs
          (usumB b' (BitSeq.revList B' fun k => usumB b (BitSeq.revList B fun j => T j k)))
          (usumB b' (BitSeq.revList B' fun k => scaleSeq (Z k) k (umulB b B X Y))) n) :=
      hCg H b' (fun k => usumB b (BitSeq.revList B fun j => T j k))
        (fun k => scaleSeq (Z k) k (umulB b B X Y)) B' n M₁ K (e + 13) (e + 66) _ hb' hB'
        (by omega) hF₃ hG₃ (by omega) fun k hk =>
          (hCg H b (fun j => T j k) (fun j => T' j k) B n M₁ (2 * (2 * M₁ + 1) + 1) (e + 2)
            (e + 66) _ hb hB (by omega)
            (fun j hj => (hT j hj k hk).mono (by omega) le_rfl le_rfl)
            (fun j hj => (hT' j hj k hk).mono (by omega) le_rfl le_rfl) (by omega) fun j hj =>
              ((hCm (X j) (Z k) j k Y n M₁ e (hX₁ j hj).1 (hX₁ j hj).2 (hZ₁ k hk).1
                (hZ₁ k hk).2 (hY₁.mono (by omega) le_rfl le_rfl)).apply_nil rfl).mono_depth
                (d' := e + 66)).eqSeqs_trans
          ((hSc H b (Z k) k B X Y n M₁ M₁ e hb hB (by omega) (hZ₁ k hk) hX₁
            (hY₁.mono (by omega) le_rfl le_rfl)).mono_depth (d' := e + 66)).eqSeqs_symm
    /-- Transitivity: the left side is $\mathrm{umul}_{b,B}(X,\mathrm{umul}_{b',B'}(Z,Y))$ and
    the right side $\mathrm{umul}_{b',B'}(Z,\mathrm{umul}_{b,B}(X,Y))$, by definition. -/
    have fin := (s1.eqSeqs_trans s2).eqSeqs_trans s3
    subst hK
    subst hK₀
    exact fin
  case hf => poly_bdd

/-! ### Commutativity -/

-- PROOF (an equational chain of three steps). `I := BitSeq.ofNat 1`, of depth `1`: the operands
-- `X`, `Y`, `I` have the common depth `e + 1`.
--   `umulB b B X Y ≡ umulB b B X (umulB b' B' Y I)`   `umulCongrLaw_derivable` (operands of depth
--        `e + 13`: `e + 55`), with reflexivity for the first argument and
--        `Y ≡ₙ umulB b' B' Y I` (`umulRing_one_derivesEach` from the hypotheses `Y i ⟹`,
--        `B' ≤ i < n`, reversed) for the second
--   `            ≡ umulB b' B' Y (umulB b B X I)`     `umulLeftCommLaw_derivable` at `(X, Y, I)`
--        (operands of depth `e + 1`: `e + 67`)
--   `            ≡ umulB b' B' Y X`                   `umulCongrLaw_derivable`, with
--        `umulB b B X I ≡ₙ X` (from the hypotheses `X i ⟹`, `B ≤ i < n`).
-- Depth: `e + 67`.
@[blueprint "lem:arith-mul-umulcomm-derivable"
  (statement := /-- \emph{Unsigned commutativity in PTK:} for $b,b'\ge1$, $B\le2^b$,
    $B'\le2^{b'}$ and $(B+B'+n+2b+2b',M,e)$-bounded operands, the law
    $(X_i\Rightarrow)\ (B\le i<n),\ (Y_i\Rightarrow)\ (B'\le i<n)\vdash
    \mathrm{umul}_{b,B}(X,Y)\equiv_n\mathrm{umul}_{b',B'}(Y,X)$ is derivable with depth $e+70$
    and size $c\,((n+B+B'+2^b+2^{b'}+1)(M+1))^c$. -/)]
theorem umulCommLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b b' B B' : ℕ) (X Y : BitSeq V)
    (n M e : ℕ), 1 ≤ b → 1 ≤ b' → B ≤ 2 ^ b → B' ≤ 2 ^ b' →
      BitSeq.Bounded X (B + B' + n + 2 * b + 2 * b') M e →
      BitSeq.Bounded Y (B + B' + n + 2 * b + 2 * b') M e →
      (umulCommLaw b b' B B' X Y n).Derivable (e + 70)
        (c * ((n + B + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hOne⟩ := umulRing_one_derivesEach.{u}
  obtain ⟨c₂, hCg⟩ := umulCongrLaw_derivable.{u}
  obtain ⟨c₃, hLc⟩ := umulLeftCommLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b b' B B' X Y n M e hb hb' hB
    hB' hX hY => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+B'+2^b+2^{b'})$. The
    operands $X$, $Y$ and the constant $\underline1$ are bounded with size $M_1+1$ and depth
    $e+1$; the products with $\underline1$ and the operands with size $K$ and depth $e+13$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + B' + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hh : n + 2 * b + 2 * b' ≤ 2 * M₁ := (umulRing_horizon_le n b b').trans (by omega)
    let H : Set (Sequent V) := {H | H ∈ (umulCommLaw b b' B B' X Y n).hyps}
    let I : BitSeq V := BitSeq.ofNat 1
    have hX₁ : BitSeq.Bounded X (B + B' + n + 2 * b + 2 * b') (M₁ + 1) (e + 1) := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y (B + B' + n + 2 * b + 2 * b') (M₁ + 1) (e + 1) := hY.mono_bdd
    have hI : ∀ m, BitSeq.Bounded I m (M₁ + 1) (e + 1) := fun m =>
      (bounded_ofNat 1 m).mono_bdd
    obtain ⟨K, hK⟩ : ∃ K, K = M₁ + 1 + umulRingSize (2 * M₁) (2 * (M₁ + 1) + 1) := ⟨_, rfl⟩
    have hYI : BitSeq.Bounded (umulB b' B' Y I) (n + 2 * b) K (e + 13) :=
      (umulRing_bounded_umulB (n := n + 2 * b) (N := 2 * M₁)
        (hY₁.mono (by omega) le_rfl le_rfl) (hI _) (by omega) (by omega) (by omega)).mono_bdd
    have hXI : BitSeq.Bounded (umulB b B X I) (n + 2 * b') K (e + 13) :=
      (umulRing_bounded_umulB (n := n + 2 * b') (N := 2 * M₁)
        (hX₁.mono (by omega) le_rfl le_rfl) (hI _) (by omega) (by omega) (by omega)).mono_bdd
    have hXB : BitSeq.Bounded X B K (e + 13) := (hX₁.mono (by omega) le_rfl le_rfl).mono_bdd
    have hYB : BitSeq.Bounded Y B' K (e + 13) := (hY₁.mono (by omega) le_rfl le_rfl).mono_bdd
    have hYn : BitSeq.Bounded Y (n + 2 * b) K (e + 13) :=
      (hY₁.mono (by omega) le_rfl le_rfl).mono_bdd
    have hXn : BitSeq.Bounded X (n + 2 * b') K (e + 13) :=
      (hX₁.mono (by omega) le_rfl le_rfl).mono_bdd
    /-- The hypotheses of the law, and $X\cdot\underline1\equiv_nX$,
    $Y\cdot\underline1\equiv_nY$ from them. -/
    have hzX : DerivesEach H (e + 70) _ (BitSeq.zeroSeqs X B n) :=
      (DerivesEach.zeroSeqs_of_hyps (hyps := H) (fun P hP => List.mem_append_left _ hP)
        (fun i _ hi => hX₁ i (by omega))).mono_depth
    have hzY : DerivesEach H (e + 70) _ (BitSeq.zeroSeqs Y B' n) :=
      (DerivesEach.zeroSeqs_of_hyps (hyps := H) (fun P hP => List.mem_append_right _ hP)
        (fun i _ hi => hY₁ i (by omega))).mono_depth
    have oX : DerivesEach H (e + 70) _ (BitSeq.eqSeqs (umulB b B X I) X n) :=
      hOne H b B X n M₁ (M₁ + 1) (e + 1) (e + 70) _ hb hB (by omega)
        (hX₁.mono (by omega) le_rfl le_rfl) (by omega) hzX
    have oY : DerivesEach H (e + 70) _ (BitSeq.eqSeqs (umulB b' B' Y I) Y n) :=
      hOne H b' B' Y n M₁ (M₁ + 1) (e + 1) (e + 70) _ hb' hB' (by omega)
        (hY₁.mono (by omega) le_rfl le_rfl) (by omega) hzY
    /-- Step 1: congruence in the second argument,
    $X\cdot Y\equiv_nX\cdot(Y\cdot\underline1)$. -/
    have s1 : DerivesEach H (e + 70) _
        (BitSeq.eqSeqs (umulB b B X Y) (umulB b B X (umulB b' B' Y I)) n) :=
      ((hCg b B X X Y (umulB b' B' Y I) n K (e + 13) hb hB hXB hXB hYn hYI).of_le
        (d' := e + 70) (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply
        (r := 4 * M₁) le_rfl
        (umulRing_length_umulCongrLaw_hyps b B X X Y _ (by omega) (by omega))
        (((DerivesEach.eqSeqs_refl hXB).mono_depth (d' := e + 70)).append oY.eqSeqs_symm)
    /-- Step 2: left commutativity at $(X,Y,\underline1)$,
    $X\cdot(Y\cdot\underline1)\equiv_nY\cdot(X\cdot\underline1)$. -/
    have s2 : DerivesEach H (e + 70) _
        (BitSeq.eqSeqs (umulB b B X (umulB b' B' Y I)) (umulB b' B' Y (umulB b B X I)) n) :=
      ((hLc b b' B B' X Y I n (M₁ + 1) (e + 1) hb hb' hB hB'
        (hX₁.mono (by omega) le_rfl le_rfl) (hY₁.mono (by omega) le_rfl le_rfl) (hI _)).of_le
        (d' := e + 70) (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply_nil rfl
    /-- Step 3: congruence in the second argument,
    $Y\cdot(X\cdot\underline1)\equiv_nY\cdot X$. -/
    have s3 : DerivesEach H (e + 70) _
        (BitSeq.eqSeqs (umulB b' B' Y (umulB b B X I)) (umulB b' B' Y X) n) :=
      ((hCg b' B' Y Y (umulB b B X I) X n K (e + 13) hb' hB' hYB hYB hXI hXn).of_le
        (d' := e + 70) (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply
        (r := 4 * M₁) le_rfl
        (umulRing_length_umulCongrLaw_hyps b' B' Y Y _ X (by omega) (by omega))
        (((DerivesEach.eqSeqs_refl hYB).mono_depth (d' := e + 70)).append oX)
    have fin := (s1.eqSeqs_trans s2).eqSeqs_trans s3
    subst hK
    exact fin
  case hf => poly_bdd

/-! ### Associativity -/

-- PROOF (an equational chain of three steps). `U := umulB b₁ B₁ X Y`, `bₙ := sumBlock n`
-- (`1 ≤ bₙ`, `n ≤ 2^bₙ ≤ 2 n + 2`: `one_le_sumBlock`, `le_two_pow_sumBlock`,
-- `two_pow_sumBlock_le`): a product with `n` partial products has no hypothesis on its first
-- operand at the horizon `n` (`BitSeq.zeroSeqs Z n n = []`).
--   `umulB b₃ (B₁ + B₂) U Z ≡ umulB bₙ n Z U`
--        `umulCommLaw_derivable b₃ bₙ (B₁ + B₂) n` at `(U, Z)` (operands of depth `e + 12`:
--        `e + 82`); its hypotheses: `U` vanishes from `B₁ + B₂` on, by `umulHighLaw_derivable`
--        from the hypothesis on `Y`
--   `  ≡ umulB b₁ B₁ X (umulB bₙ n Z Y)`
--        `umulLeftCommLaw_derivable bₙ b₁ n B₁` at `(Z, X, Y)` (`e + 66`)
--   `  ≡ umulB b₁ B₁ X (umulB b₂ B₂ Y Z)`
--        `umulCongrLaw_derivable` (second argument; operands of depth `e + 12`: `e + 54`), with
--        `umulCommLaw_derivable bₙ b₂ n B₂` at `(Z, Y)` (hypothesis: `Y` vanishes from `B₂` on;
--        `e + 70`).
-- The sizes are polynomial in `n + B₁ + B₂ + 2^b₁ + 2^b₂ + 2^b₃` (`2^bₙ ≤ 2 n + 2`).
-- Depth: `e + 82`.
@[blueprint "lem:arith-mul-umulassoc-derivable"
  (statement := /-- \emph{Unsigned associativity in PTK:} for $b_1,b_2,b_3\ge1$,
    $B_1\le2^{b_1}$, $B_2\le2^{b_2}$, $B_1+B_2\le2^{b_3}$ and bounded operands, the law
    \[ (Y_i\Rightarrow)\ (B_2\le i<n)\ \vdash\
       \mathrm{umul}_{b_3,B_1+B_2}(\mathrm{umul}_{b_1,B_1}(X,Y),Z)\equiv_n
       \mathrm{umul}_{b_1,B_1}(X,\mathrm{umul}_{b_2,B_2}(Y,Z)) \]
    is derivable with depth $e+84$ and size
    $c\,((n+B_1+B_2+2^{b_1}+2^{b_2}+2^{b_3}+1)(M+1))^c$. -/)]
theorem umulAssocLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b₁ b₂ b₃ B₁ B₂ : ℕ)
    (X Y Z : BitSeq V) (n M e : ℕ), 1 ≤ b₁ → 1 ≤ b₂ → 1 ≤ b₃ → B₁ ≤ 2 ^ b₁ → B₂ ≤ 2 ^ b₂ →
      B₁ + B₂ ≤ 2 ^ b₃ → BitSeq.Bounded X B₁ M e →
      BitSeq.Bounded Y (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M e →
      BitSeq.Bounded Z (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M e →
      (umulAssocLaw b₁ b₂ b₃ B₁ B₂ X Y Z n).Derivable (e + 84)
        (c * ((n + B₁ + B₂ + 2 ^ b₁ + 2 ^ b₂ + 2 ^ b₃ + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hCm⟩ := umulCommLaw_derivable.{u}
  obtain ⟨c₂, hLc⟩ := umulLeftCommLaw_derivable.{u}
  obtain ⟨c₃, hCg⟩ := umulCongrLaw_derivable.{u}
  obtain ⟨c₄, hHi⟩ := umulHighLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b₁ b₂ b₃ B₁ B₂ X Y Z n M e hb₁
    hb₂ hb₃ hB₁ hB₂ hB₃ hX hY hZ => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in
    $M_1=M+(n+B_1+B_2+2^{b_1}+2^{b_2}+2^{b_3})$. The block length $b(n)$ of the products with
    $n$ partial products satisfies $1\le b(n)$, $n\le2^{b(n)}\le2n+2$; the horizon of the
    operands is at most $6M_1+4$. Notation: $U=\mathrm{umul}_{b_1,B_1}(X,Y)$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B₁ + B₂ + 2 ^ b₁ + 2 ^ b₂ + 2 ^ b₃) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hbn1 := one_le_sumBlock n
    have hbn2 := le_two_pow_sumBlock n
    have hbn3 := two_pow_sumBlock_le n
    have hh : B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n) ≤ 6 * M₁ + 4 :=
      (umulAssoc_horizon_le n B₁ B₂ b₁ b₂ b₃).trans (by omega)
    let H : Set (Sequent V) := {H | H ∈ (umulAssocLaw b₁ b₂ b₃ B₁ B₂ X Y Z n).hyps}
    let U : BitSeq V := umulB b₁ B₁ X Y
    have hX₁ : BitSeq.Bounded X B₁ M₁ e := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M₁ e :=
      hY.mono_bdd
    have hZ₁ : BitSeq.Bounded Z (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M₁ e :=
      hZ.mono_bdd
    obtain ⟨K, hK⟩ : ∃ K, K = M₁ + umulRingSize (6 * M₁ + 4) (2 * M₁ + 1) := ⟨_, rfl⟩
    have hU : BitSeq.Bounded U (B₁ + B₂ + n + n + 2 * b₃ + 2 * sumBlock n) K (e + 12) :=
      (umulRing_bounded_umulB (n := B₁ + B₂ + n + n + 2 * b₃ + 2 * sumBlock n)
        (N := 6 * M₁ + 4) hX₁ (hY₁.mono (by omega) le_rfl le_rfl) (by omega) (by omega)
        (by omega)).mono_bdd
    have hZU : BitSeq.Bounded Z (B₁ + B₂ + n + n + 2 * b₃ + 2 * sumBlock n) K (e + 12) :=
      (hZ₁.mono (by omega) le_rfl le_rfl).mono_bdd
    have hV₁ : BitSeq.Bounded (umulB (sumBlock n) n Z Y) (n + 2 * b₁) K (e + 12) :=
      (umulRing_bounded_umulB (n := n + 2 * b₁) (N := 6 * M₁ + 4)
        (hZ₁.mono (by omega) le_rfl le_rfl) (hY₁.mono (by omega) le_rfl le_rfl) (by omega)
        (by omega) (by omega)).mono_bdd
    have hV₂ : BitSeq.Bounded (umulB b₂ B₂ Y Z) (n + 2 * b₁) K (e + 12) :=
      (umulRing_bounded_umulB (n := n + 2 * b₁) (N := 6 * M₁ + 4)
        (hY₁.mono (by omega) le_rfl le_rfl) (hZ₁.mono (by omega) le_rfl le_rfl) (by omega)
        (by omega) (by omega)).mono_bdd
    have hXK : BitSeq.Bounded X B₁ K (e + 12) := hX₁.mono_bdd
    /-- The hypotheses of the law ($Y$ vanishes from $B_2$ on), the empty list of the
    hypotheses on $Z$ at the width $n$, and the exact width: $U$ vanishes from $B_1+B_2$
    on. -/
    have hzY : DerivesEach H (e + 84) _ (BitSeq.zeroSeqs Y B₂ n) :=
      (DerivesEach.zeroSeqs_of_hyps (hyps := H) (fun _ hP => hP)
        (fun i _ hi => hY₁ i (by omega))).mono_depth
    have hnil : DerivesEach H (e + 84) 0 (BitSeq.zeroSeqs Z n n) :=
      DerivesEach.zeroSeqs fun _ h1 h2 => absurd h2 (Nat.not_lt.2 h1)
    have hzU : DerivesEach H (e + 84) _ (BitSeq.zeroSeqs U (B₁ + B₂) n) :=
      ((hHi b₁ B₁ X Y B₂ n M₁ e hb₁ hB₁ hX₁ (hY₁.mono (by omega) le_rfl le_rfl)).of_le
        (d' := e + 84) (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply
        (r := M₁) le_rfl (umulRing_length_umulHighLaw_hyps b₁ B₁ X Y B₂ (by omega)) hzY
    /-- Step 1: commutativity at $(U,Z)$, with $B_1+B_2$ and $n$ partial products. -/
    have s1 : DerivesEach H (e + 84) _
        (BitSeq.eqSeqs (umulB b₃ (B₁ + B₂) U Z) (umulB (sumBlock n) n Z U) n) :=
      ((hCm b₃ (sumBlock n) (B₁ + B₂) n U Z n K (e + 12) hb₃ hbn1 hB₃ hbn2 hU hZU).of_le
        (d' := e + 84) (by omega)
        (polyBound_mono (n' := 6 * M₁ + 4) (by omega) le_rfl)).apply (r := 2 * M₁) le_rfl
        (umulRing_length_umulCommLaw_hyps b₃ (sumBlock n) (B₁ + B₂) n U Z (by omega))
        (hzU.append hnil)
    /-- Step 2: left commutativity at $(Z,X,Y)$. -/
    have s2 : DerivesEach H (e + 84) _
        (BitSeq.eqSeqs (umulB (sumBlock n) n Z U)
          (umulB b₁ B₁ X (umulB (sumBlock n) n Z Y)) n) :=
      ((hLc (sumBlock n) b₁ n B₁ Z X Y n M₁ e hbn1 hb₁ hbn2 hB₁
        (hZ₁.mono (by omega) le_rfl le_rfl) hX₁ (hY₁.mono (by omega) le_rfl le_rfl)).of_le
        (d' := e + 84) (by omega)
        (polyBound_mono (n' := 6 * M₁ + 4) (by omega) le_rfl)).apply_nil rfl
    /-- Step 3: congruence in the second argument, with commutativity at $(Z,Y)$. -/
    have cZY : DerivesEach H (e + 84) _
        (BitSeq.eqSeqs (umulB (sumBlock n) n Z Y) (umulB b₂ B₂ Y Z) n) :=
      ((hCm (sumBlock n) b₂ n B₂ Z Y n M₁ e hbn1 hb₂ hbn2 hB₂
        (hZ₁.mono (by omega) le_rfl le_rfl) (hY₁.mono (by omega) le_rfl le_rfl)).of_le
        (d' := e + 84) (by omega)
        (polyBound_mono (n' := 6 * M₁ + 4) (by omega) le_rfl)).apply (r := 2 * M₁) le_rfl
        (umulRing_length_umulCommLaw_hyps (sumBlock n) b₂ n B₂ Z Y (by omega))
        (hnil.append hzY)
    have s3 : DerivesEach H (e + 84) _
        (BitSeq.eqSeqs (umulB b₁ B₁ X (umulB (sumBlock n) n Z Y))
          (umulB b₁ B₁ X (umulB b₂ B₂ Y Z)) n) :=
      ((hCg b₁ B₁ X X (umulB (sumBlock n) n Z Y) (umulB b₂ B₂ Y Z) n K (e + 12) hb₁ hB₁ hXK
        hXK hV₁ hV₂).of_le (d' := e + 84) (by omega)
        (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply (r := 4 * M₁) le_rfl
        (umulRing_length_umulCongrLaw_hyps b₁ B₁ X X _ _ (by omega) (by omega))
        (((DerivesEach.eqSeqs_refl hXK).mono_depth (d' := e + 84)).append cZY)
    have fin := (s1.eqSeqs_trans s2).eqSeqs_trans s3
    subst hK
    exact fin
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
