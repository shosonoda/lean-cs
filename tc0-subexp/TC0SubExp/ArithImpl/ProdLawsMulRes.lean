import TC0SubExp.ArithImpl.MulLaws
import TC0SubExp.ArithImpl.LawCalcInd
import TC0SubExp.ArithImpl.ProdMulValid
import TC0SubExp.ArithImpl.ModLaws

/-!
# The iterated product and multiplication: the residue of a product

Theorem module: the derivability of the law `resMulLaw` of
`TC0SubExp.ArithImpl.ProdMulLawDefs` (the residue modulo a small `q` of the unsigned product
`umulB b K X Y` is the product of the residues). **`resMulLaw_derivable` is proved**, relative
to seven small lemmas (bounds of the atoms of a step and of the sequents of the invariant,
lengths of lists, the bit of a partial product at an index, an identity of residues modulo
`q`; listed below) that were stated with `-- HINT:` lines and proved by the fill pipeline, and to
the statements of the laws that it uses. The law is tested on all assignments in
`TC0SubExp.ArithImpl.ProdMulTest`. The ten statements about the iterated product and
multiplication are divided among three files: `ProdLawsMulRes` (this file), `ProdLawsMulAux`
(the empty product, the reading width, signs) and `ProdLawsMul` (the chain of the iterated
product in one basis and in two bases), which imports the other two.

## The proof

An unrolled induction over the number `k ≤ K` of partial products (`DerivesEach.of_invariant`)
with the invariant `Inv k := (resMulLaw q b k X Y a a' n).concl` (`q²` sequents):
`[X]^k_q = a₀, [Y]^n_q = s ⟹ [umulB b k X Y]^n_q = a₀ s mod q`.

* `resMulBase_derives`: no partial product. The residue of the empty prefix of `X` is `0`
  (`resMul_resIsZero_decSeq`), the empty sum is zero (`usumNilLaw_derivable`), so its residue is
  `0` (`resHighLaw_derivable` from the width `0`).
* `resMulFalse_derives`: the step at a false bit `X_k` (a hypothesis `X_k ⟹` of the law if
  `a ≤ k`, or one case of the case distinction on `X_k`). The partial product is zero, so
  `umulB b (k+1) X Y ≡ₙ umulB b k X Y` (`resMul_rec_derivesEach`, `uaddZeroLaw_derivable`),
  congruence of the residues (`DerivesEach.resIs_congr`), the prefix recurrence of the residues
  of `X` (`resMul_resStep_derivesEach`) and the 7-atom law `resMulFalseLaw`.
* `resMulTrue_derives`: the step at a true bit `X_k` (`k < a`, so `k + a' + 2 ≤ n`). The
  partial product is `2^k Y` (`resMulScale_derives`: `resShiftLaw_derivable` on `n - k` bits
  and `resHighLaw_derivable`), additivity of the residues (`resAddLaw_derivable`, first
  sequent) without a carry (`resMulCarry_derives`: `umulHighLaw_derivable` and
  `uaddHighLaw_derivable` with `W = n - 1`), the recurrence of the partial sums and congruence,
  and the 10-atom law `resMulTrueLaw`. The residues fit by `resMul_index_eq`
  (`a₀ s + 2^k s ≡ a₁ s` for `a₀ = a₁ - 2^k`), a fact about natural numbers that is applied
  before the atoms of the abstract law are chosen.
* `resMulLaw_derivable`: the assembly; the two cases of a step are joined by
  `DerivesEach.by_cases_hyp_le` on the formula `X_k`.

The step lemmas are stated for an arbitrary set of hypotheses, with the given derivations of
size `t` entering the size as `M + t`. Depth: the deepest step is `umulHighLaw_derivable`
(`e + 40`), then the recurrence of the partial sums (`e + 39`) and additivity at operands of
depth `e + 12` (`e + 32`); the whole derivation has depth `e + 40` (the statement has
`e + 46`).

Of `TC0SubExp.ArithImpl.ModLaws` only the eight laws are used (`modIsValLaw_derivable`,
`resStepLaw_derivable`, `resHighLaw_derivable`, `resAddLaw_derivable`,
`resShiftLaw_derivable`; congruence through `DerivesEach.resIs_congr` of `LawCalcInd`):
`resMul_resStep_derivesEach` and `resMul_resIsZero_decSeq` restate `resStep_derivesEach` and
`resIsZero_decSeq` of that file, which were not in the compiled module this file was written
against.

## Lemmas that were left to the fill pipeline

Each of them has `-- HINT:` lines whose first word is its class.

* `[A]` (a template of the same shape is proved above the lemma): `resMulTrue_atoms` (template
  `resMulFalse_atoms`); `resMul_length_resShiftLaw_hyps`, `resMul_length_umulHighLaw_hyps`
  (template `resMul_length_resHighLaw_hyps`).
* `[B]` (the template is in another file and is quoted in the hint): `length_resMul_concl_le`
  (template `length_flatMap_oneHotSeqs_le`), `resMulInv_bdd` (template `resShiftInv_bdd`).
* `[C]` (structural facts): `resMul_shift_scaleSeq` (the bit `k + i` of a partial product),
  `resMul_index_eq` (an identity of residues modulo `q`).

Their statements were evaluated on small instances.

## Form of the statements

Factors `Y` whose formulas have size `≤ M` and depth `≤ e` at **every** position (the
magnitude sequences of interfaces are such: the formula `⊥` above the width); a law is
derivable with depth `e + K` and size `c · ((N + 1)(M + 1))^c`, where `N` is the sum of the
parameters named in the statement (`reconParam qs` for a basis: its horizon, the sum of its
primes and the number of multiples of `Q`). The horizon `N` of the hypotheses on the factors
does not enter the size.

## Depth budget (operands of depth `e`; the statement has `e + K`)

| Statement | deepest step | `K` |
| --- | --- | ---: |
| `resMulLaw_derivable` | `umulHighLaw` (`e + 40`), `usumConsLaw` (`e + 39`) | 46 |
| `prodMagNilLaw_derivable` | closed formulas of depth `≤ 32` | 36 (absolute) |
| `prodMagResLaw_derivable` | `resMulLaw` at `F` of depth `e + 32` (`e + 78`) | 80 |
| `prodMagStepLaw_derivable` | `reconUniqueLaw` at `U` of depth `e + 44` (`e + 116`) | 120 |
| `prodMagHighLaw_derivable`, `prodMagSuccLaw_derivable` | the step law (`e + 120`) | 120 |
| `prodMagBasisLaw_derivable` | `prodMagSuccLaw` (`e + 120`) | 120 |
| `prodMagWidthLaw_derivable` | `reconSeq_congr` at families of depth `e + 10` (`e + 32`) | 36 |
| `parityConsLaw_derivable` | `tallyValLaw` (`e + 8`) | 12 |
| `mulNzLeftLaw_derivable` | `umulZeroLeftLaw` at operands of depth `e + 1` (`e + 43`) | 48 |
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### The residue of a product -/

section ResMulSchemas

variable {V : Type u}

/-! #### The propositional steps -/

/-- The step of `resMulLaw` at a false bit of the first operand: the prefix recurrence of the
residues of `X` collapses to the residue of the shorter prefix, and the product does not
change. -/
@[blueprint "aux:arithimpl-pmr-falselaw"
  (statement := /-- The law $(x\Rightarrow),\ a'\Leftrightarrow\mathrm{mux}(x;a_1,a_0),\
    (a_0,y\Rightarrow r),\ (r\Rightarrow r')\vdash(a',y\Rightarrow r')$ over seven formulas
    ($x$: the bit $X_k$; $a_1,a_0$: residue indicators of $X$ at $k$, $a'$: at $k+1$; $y$: a
    residue indicator of $Y$; $r,r'$: residue indicators of the products with $k$ and $k+1$
    partial products). -/)]
def resMulFalseLaw (x a' a₁ a₀ y r r' : Formula V) : Law V where
  hyps := [[x] ⟹ []] ++ Formula.iffSeqs a' (mux x a₁ a₀) ++ [[a₀, y] ⟹ [r], [r] ⟹ [r']]
  concl := [[a', y] ⟹ [r']]

/-- The step of `resMulLaw` at a true bit of the first operand: the prefix recurrence of the
residues of `X`, the line of the invariant, the residue of the partial product, additivity
without a carry, and the recurrence of the partial sums. -/
@[blueprint "aux:arithimpl-pmr-truelaw"
  (statement := /-- The law $(\Rightarrow x),\ a'\Leftrightarrow\mathrm{mux}(x;a_1,a_0),\
    (a_1,y\Rightarrow r),\ (y\Rightarrow t),\ (r,t\Rightarrow c,u),\ (c\Rightarrow),\
    (u\Rightarrow r')\vdash(a',y\Rightarrow r')$ over ten formulas ($x$: the bit $X_k$;
    $a_1,a_0,a'$: residue indicators of $X$; $y$: of $Y$; $r$: of the product with $k$ partial
    products; $t$: of the partial product; $c$: the carry out; $u$: the residue indicator of
    the sum; $r'$: of the product with $k+1$ partial products). -/)]
def resMulTrueLaw (x a' a₁ a₀ y r t c u r' : Formula V) : Law V where
  hyps := [[] ⟹ [x]] ++ Formula.iffSeqs a' (mux x a₁ a₀) ++
    [[a₁, y] ⟹ [r], [y] ⟹ [t], [r, t] ⟹ [c, u], [c] ⟹ [], [u] ⟹ [r']]
  concl := [[a', y] ⟹ [r']]

/-- A conjunction whose first member is true is equivalent to its second member. -/
@[blueprint "aux:arithimpl-pmr-andlaw"
  (statement := /-- The law $(\Rightarrow x)\vdash(x\wedge y)\Leftrightarrow y$ over two
    formulas (a bit of the partial product $x\cdot2^k\cdot Y$ with a true selector $x$). -/)]
def resMulAndLaw (x y : Formula V) : Law V where
  hyps := [[] ⟹ [x]]
  concl := Formula.iffSeqs (Formula.and [x, y]) y

/-! #### (i) Validity of the abstract laws -/

@[blueprint "aux:arithimpl-pmr-falselaw-valid"
  (statement := /-- The step law of the residue of a product at a false bit is valid over seven
    atoms. -/)]
theorem resMulFalseLaw_valid :
    (resMulFalseLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-pmr-truelaw-valid"
  (statement := /-- The step law of the residue of a product at a true bit is valid over ten
    atoms. -/)]
theorem resMulTrueLaw_valid :
    (resMulTrueLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) : Law (Fin 10)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-pmr-andlaw-valid"
  (statement := /-- The law of a conjunction with a true first member is valid over two
    atoms. -/)]
theorem resMulAndLaw_valid : (resMulAndLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) The instances are substitution instances -/

@[blueprint "aux:arithimpl-pmr-falselaw-subst"
  (statement := /-- The step law at a false bit at seven formulas is the instance of the
    abstract law. -/)]
theorem resMulFalseLaw_subst (x a' a₁ a₀ y r r' : Formula V) :
    (resMulFalseLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).subst ![x, a', a₁, a₀, y, r, r'] = resMulFalseLaw x a' a₁ a₀ y r r' := rfl

@[blueprint "aux:arithimpl-pmr-truelaw-subst"
  (statement := /-- The step law at a true bit at ten formulas is the instance of the abstract
    law. -/)]
theorem resMulTrueLaw_subst (x a' a₁ a₀ y r t c u r' : Formula V) :
    (resMulTrueLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) : Law (Fin 10)).subst ![x, a', a₁, a₀, y, r, t, c, u, r'] =
      resMulTrueLaw x a' a₁ a₀ y r t c u r' := rfl

@[blueprint "aux:arithimpl-pmr-andlaw-subst"
  (statement := /-- The law of a conjunction with a true first member at two formulas is the
    instance of the abstract law. -/)]
theorem resMulAndLaw_subst (x y : Formula V) :
    (resMulAndLaw (var 0) (var 1) : Law (Fin 2)).subst ![x, y] = resMulAndLaw x y := rfl

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-pmr-false-atoms"
  (statement := /-- The seven formulas of a step at a false bit (a bit of size $\le M$ and
    depth $\le e$, four residue indicators of the operands of size $\le R$ and depth $\le e+4$,
    two residue indicators of products of size $\le S$ and depth $\le e+16$) have size
    $\le M+R+S$ and depth $\le e+16$. -/)]
theorem resMulFalse_atoms {x a' a₁ a₀ y r r' : Formula V} {M R S e : ℕ}
    (hx : x.size ≤ M ∧ x.depth ≤ e) (ha' : a'.size ≤ R ∧ a'.depth ≤ e + 4)
    (ha₁ : a₁.size ≤ R ∧ a₁.depth ≤ e + 4) (ha₀ : a₀.size ≤ R ∧ a₀.depth ≤ e + 4)
    (hy : y.size ≤ R ∧ y.depth ≤ e + 4) (hr : r.size ≤ S ∧ r.depth ≤ e + 16)
    (hr' : r'.size ≤ S ∧ r'.depth ≤ e + 16) :
    ∀ v, (![x, a', a₁, a₀, y, r, r'] v).size ≤ M + R + S ∧
      (![x, a', a₁, a₀, y, r, r'] v).depth ≤ e + 16 :=
  bdd_vecCons (bdd_mono hx) <| bdd_vecCons (bdd_mono ha') <| bdd_vecCons (bdd_mono ha₁) <|
    bdd_vecCons (bdd_mono ha₀) <| bdd_vecCons (bdd_mono hy) <| bdd_vecCons (bdd_mono hr) <|
    bdd_vecCons (bdd_mono hr') bdd_vecEmpty

-- HINT: [A] same shape as `resMulFalse_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has ten entries, with the
-- HINT: bounds `hx`, `ha'`, `ha₁`, `ha₀`, `hy`, `hr`, `ht`, `hc`, `hu`, `hr'` in the order of the
-- HINT: vector. `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) : A.size ≤ M' ∧ A.depth ≤ e'` proves its
-- HINT: side conditions `M ≤ M'`, `e ≤ e'` by `omega`; every size bound is one of the five
-- HINT: summands of `M + R + S + C + U` and every depth bound is at most `e + 23`.
@[blueprint "aux:arithimpl-pmr-true-atoms"
  (statement := /-- The ten formulas of a step at a true bit (a bit of size $\le M$ and depth
    $\le e$, four residue indicators of the operands of size $\le R$ and depth $\le e+4$, three
    residue indicators of products and of the partial product of size $\le S$ and depth
    $\le e+16$, a carry of size $\le C$ and depth $\le e+15$, the residue indicator of a sum of
    size $\le U$ and depth $\le e+23$) have size $\le M+R+S+C+U$ and depth $\le e+23$. -/)]
theorem resMulTrue_atoms {x a' a₁ a₀ y r t c u r' : Formula V} {M R S C U e : ℕ}
    (hx : x.size ≤ M ∧ x.depth ≤ e) (ha' : a'.size ≤ R ∧ a'.depth ≤ e + 4)
    (ha₁ : a₁.size ≤ R ∧ a₁.depth ≤ e + 4) (ha₀ : a₀.size ≤ R ∧ a₀.depth ≤ e + 4)
    (hy : y.size ≤ R ∧ y.depth ≤ e + 4) (hr : r.size ≤ S ∧ r.depth ≤ e + 16)
    (ht : t.size ≤ S ∧ t.depth ≤ e + 16) (hc : c.size ≤ C ∧ c.depth ≤ e + 15)
    (hu : u.size ≤ U ∧ u.depth ≤ e + 23) (hr' : r'.size ≤ S ∧ r'.depth ≤ e + 16) :
    ∀ v, (![x, a', a₁, a₀, y, r, t, c, u, r'] v).size ≤ M + R + S + C + U ∧
      (![x, a', a₁, a₀, y, r, t, c, u, r'] v).depth ≤ e + 23 := by
  exact bdd_vecCons (bdd_mono hx) <| bdd_vecCons (bdd_mono ha') <| bdd_vecCons (bdd_mono ha₁) <|
    bdd_vecCons (bdd_mono ha₀) <| bdd_vecCons (bdd_mono hy) <| bdd_vecCons (bdd_mono hr) <|
    bdd_vecCons (bdd_mono ht) <| bdd_vecCons (bdd_mono hc) <| bdd_vecCons (bdd_mono hu) <|
    bdd_vecCons (bdd_mono hr') bdd_vecEmpty

/-- The common size bound of the partial sums `umulB b k X Y` (`k + 2^b ≤ m`, first `n ≤ m`
bits) and of the partial products `scaleSeq (X k) k Y`, for operands of size `≤ M`. -/
@[blueprint "aux:arithimpl-pmr-size"
  (statement := /-- $\mathrm{resMulSize}(m,M):=12\,(m^2(2m^2(2M+1)+4)+2)\,m^2+2M+1$: the
    bound for the size of the first $n\le m$ bits of the partial sums
    $\mathrm{umul}_{b,k}(X,Y)$, $k+2^b\le m$, and of the partial products $X_k\cdot2^k\cdot Y$,
    for operands of size $\le M$. -/)]
def resMulSize (m M : ℕ) : ℕ :=
  12 * (m * m * (2 * (m * m * (2 * M + 1)) + 4) + 1 + 1) * m ^ 2 + (2 * M + 1)

@[blueprint "aux:arithimpl-pmr-polybdd-size"
  (statement := /-- $\mathrm{resMulSize}$ is polynomially bounded. -/)]
theorem polyBdd_resMulSize : PolyBdd resMulSize := by
  unfold resMulSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_resMulSize)

@[blueprint "aux:arithimpl-pmr-bounded-umulb"
  (statement := /-- If the first $k$ bits of $X$ and all bits of $Y$ have size $\le M$ and
    depth $\le e$, $n\le m$ and $k+2^b\le m$, then $\mathrm{umul}_{b,k}(X,Y)$ is
    $(n,\mathrm{resMulSize}(m,M),e+12)$-bounded. -/)]
theorem resMul_bounded_umulB {X Y : BitSeq V} {b k n m M e : ℕ} (hX : BitSeq.Bounded X k M e)
    (hY : ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) (hn : n ≤ m) (hk : k + 2 ^ b ≤ m) :
    BitSeq.Bounded (umulB b k X Y) n (resMulSize m M) (e + 12) := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have h := umulHigh_bounded_usumB_ppList (b := b) (n := n) (ℓ := m * m) hX (fun i _ => hY i)
    (Nat.mul_le_mul (by omega) (by omega))
  refine h.mono le_rfl ?_ (by omega)
  unfold resMulSize
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)).trans (Nat.le_add_right _ _)

@[blueprint "aux:arithimpl-pmr-bounded-scaleseq"
  (statement := /-- If $x$ and all bits of $Y$ have size $\le M$ and depth $\le e$, the
    partial product $x\cdot2^k\cdot Y$ is $(N,\mathrm{resMulSize}(m,M),e+12)$-bounded for
    every $N$. -/)]
theorem resMul_bounded_scaleSeq {x : Formula V} {Y : BitSeq V} {M e : ℕ} (m k : ℕ)
    (hx : x.size ≤ M ∧ x.depth ≤ e) (hY : ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) (N : ℕ) :
    BitSeq.Bounded (scaleSeq x k Y) N (resMulSize m M) (e + 12) := by
  refine (umulZero_bounded_scaleSeq k hx (fun i (_ : i < N) => hY i)).mono le_rfl ?_ (by omega)
  unfold resMulSize
  exact Nat.le_add_left _ _

/-! #### The conclusions of the law -/

@[blueprint "aux:arithimpl-pmr-mem-concl"
  (statement := /-- For $a_0,s<q$ the sequent
    $([X]^K_q=a_0),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,K}(X,Y)]^n_q=a_0s\bmod q)$ is a
    conclusion of the law of the residue of a product. -/)]
theorem mem_resMul_concl {q : ℕ} (b K : ℕ) (X Y : BitSeq V) (a a' n : ℕ) {a₀ s : ℕ}
    (ha₀ : a₀ < q) (hs : s < q) :
    ([resIs q X K a₀, resIs q Y n s] ⟹ [resIs q (umulB b K X Y) n (a₀ * s % q)]) ∈
      (resMulLaw q b K X Y a a' n).concl :=
  List.mem_flatMap.2 ⟨a₀, List.mem_range.2 ha₀, List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩

@[blueprint "aux:arithimpl-pmr-concl-intro"
  (statement := /-- If for all $a_0,s<q$ the sequent
    $([X]^K_q=a_0),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,K}(X,Y)]^n_q=a_0s\bmod q)$ is
    derivable with depth $d$ and size $t$, each conclusion of the law of the residue of a
    product is. -/)]
theorem resMul_concl_intro {hyps : Set (Sequent V)} {q b K : ℕ} {X Y : BitSeq V}
    {a a' n d t : ℕ}
    (h : ∀ a₀ < q, ∀ s < q, Derives hyps d t
      ([resIs q X K a₀, resIs q Y n s] ⟹ [resIs q (umulB b K X Y) n (a₀ * s % q)])) :
    DerivesEach hyps d t (resMulLaw q b K X Y a a' n).concl := by
  intro S hS
  obtain ⟨a₀, ha₀, hS⟩ := List.mem_flatMap.1 hS
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hS
  exact h a₀ (List.mem_range.1 ha₀) s (List.mem_range.1 hs)

-- HINT: [B] same shape as `length_flatMap_oneHotSeqs_le` of
-- HINT: `TC0SubExp/ArithImpl/LawCalcInd.lean`:
-- HINT: `theorem length_flatMap_oneHotSeqs_le (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) {m : ℕ}
-- HINT:   (h : ∀ q ∈ qs, q ≤ m) :
-- HINT:   (qs.flatMap fun q => oneHotSeqs (ρ q) q).length ≤ qs.length * (m * m + 1)`, proved with
-- HINT: `length_flatMap_le (l : List ι) (f : ι → List α) {B : ℕ}
-- HINT:   (h : ∀ x ∈ l, (f x).length ≤ B) :
-- HINT:   (l.flatMap f).length ≤ l.length * B`. Here `(resMulLaw q b K X Y a a' n).concl` is by
-- HINT: definition `(List.range q).flatMap fun a₀ => (List.range q).map fun s => _` (unfold
-- HINT: `resMulLaw` or use `show`): apply `length_flatMap_le` once with `B := q` (the inner lists
-- HINT: have length `q` by `List.length_map` and `List.length_range`), rewrite `List.length_range`,
-- HINT: and conclude `q * q ≤ m * m` from `q ≤ m` (`Nat.mul_le_mul`).
@[blueprint "aux:arithimpl-pmr-length-concl"
  (statement := /-- For $q\le m$ the law of the residue of a product has at most $m^2$
    conclusions. -/)]
theorem length_resMul_concl_le (q b K : ℕ) (X Y : BitSeq V) (a a' n : ℕ) {m : ℕ}
    (hqm : q ≤ m) : (resMulLaw q b K X Y a a' n).concl.length ≤ m * m := by
  unfold resMulLaw
  refine (length_flatMap_le _ _ (B := q) fun a₀ _ => ?_).trans ?_
  · rw [List.length_map, List.length_range]
  · rw [List.length_range]
    exact Nat.mul_le_mul hqm hqm

-- HINT: [B] same shape as `resShiftInv_bdd` of `TC0SubExp/ArithImpl/ModLaws.lean`:
-- HINT: `theorem resShiftInv_bdd {q : ℕ} {Y P : BitSeq V} {j i m M e : ℕ} (hq : 0 < q)
-- HINT:   (hY : BitSeq.Bounded Y i M e) (hP : BitSeq.Bounded P (j + i) M e) (hm : j + i ≤ m)
-- HINT:   (hqm : q ≤ m) :
-- HINT:   ∀ S ∈ (List.range q).map
-- HINT:       (fun s => [resIs q Y i s] ⟹ [resIs q P (j + i) (2 ^ j * s % q)]),
-- HINT:     S.depth ≤ e + 4 ∧ S.size ≤ 2 * indResIsSize m M + 1`, proved by: `intro S hS`,
-- HINT: `obtain ⟨s, -, rfl⟩ := List.mem_map.1 hS`, one `have` per formula of the sequent from
-- HINT: `size_depth_resIs_le (hq : 0 < q) (hX : BitSeq.Bounded X W M e) (hW : W ≤ m) (hqm : q ≤ m)
-- HINT:   (r : ℕ) : (resIs q X W r).size ≤ indResIsSize m M ∧ (resIs q X W r).depth ≤ e + 4`
-- HINT: (`LawCalcInd.lean`), then `exact ⟨by seq_arith, by seq_arith⟩`.
-- HINT: What differs: the membership in `(resMulLaw q b k X Y a a' n).concl`, which is by
-- HINT: definition `(List.range q).flatMap fun a₀ => (List.range q).map fun s => _`, is opened with
-- HINT: `List.mem_flatMap.1` and then `List.mem_map.1` (as in the proof of `resMul_concl_intro`
-- HINT: above); the sequent has the three formulas `resIs q X k a₀` (bound from `hX`, with
-- HINT: `k ≤ m` from `hk` and `Nat.le_add_right (n k : ℕ) : n ≤ n + k` by `le_trans`; `omega`
-- HINT: needs `Nat.two_pow_pos b : 0 < 2 ^ b` in the context for this), `resIs q Y n s` (bound
-- HINT: from `fun i _ => hY i`, which is `BitSeq.Bounded Y n M e`, and `hn`) and
-- HINT: `resIs q (umulB b k X Y) n (a₀ * s % q)` (the
-- HINT: operand is bounded by `resMul_bounded_umulB hX hY hn hk :
-- HINT:   BitSeq.Bounded (umulB b k X Y) n (resMulSize m M) (e + 12)` above: size
-- HINT: `≤ indResIsSize m (resMulSize m M)`, depth `≤ e + 12 + 4`).
@[blueprint "aux:arithimpl-pmr-inv-bdd"
  (statement := /-- For $1\le q\le m$, $n\le m$, $k+2^b\le m$, a $(k,M,e)$-bounded $X$ and
    $Y$ with all bits of size $\le M$ and depth $\le e$: every conclusion of the law of the
    residue of a product with $k$ partial products has depth $\le e+16$ and size
    $\le2\,\mathrm{indResIsSize}(m,M)+\mathrm{indResIsSize}(m,\mathrm{resMulSize}(m,M))+1$. -/)]
theorem resMulInv_bdd {q b k : ℕ} {X Y : BitSeq V} {a a' n m M e : ℕ} (hq : 0 < q)
    (hX : BitSeq.Bounded X k M e) (hY : ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) (hn : n ≤ m)
    (hk : k + 2 ^ b ≤ m) (hqm : q ≤ m) :
    ∀ S ∈ (resMulLaw q b k X Y a a' n).concl, S.depth ≤ e + 16 ∧
      S.size ≤ 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1 := by
  intro S hS
  obtain ⟨a₀, ha₀, hS⟩ := List.mem_flatMap.1 hS
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hS
  have ha₀q : a₀ < q := List.mem_range.1 ha₀
  have hsq : s < q := List.mem_range.1 hs
  have hk_le : k ≤ m := by
    have := Nat.two_pow_pos b
    omega
  have hUb : BitSeq.Bounded (umulB b k X Y) n (resMulSize m M) (e + 12) :=
    resMul_bounded_umulB hX hY hn hk
  have h1 := size_depth_resIs_le hq hX hk_le hqm a₀
  have h2 := size_depth_resIs_le hq (fun i _ => hY i) hn hqm s
  have h3 := size_depth_resIs_le hq hUb hn hqm (a₀ * s % q)
  refine ⟨by seq_arith, by seq_arith⟩

@[blueprint "aux:arithimpl-pmr-mem-resadd-concl"
  (statement := /-- For $u,v<q$ the sequent
    $([P]^n_q=u),([T]^n_q=v)\Rightarrow C_n(P,T),([P+T]^n_q=(u+v)\bmod q)$ is a conclusion
    of the law of additivity of the residues. -/)]
theorem resMul_mem_resAdd_concl {q : ℕ} (P T : BitSeq V) (n : ℕ) {u v : ℕ} (hu : u < q)
    (hv : v < q) :
    ([resIs q P n u, resIs q T n v] ⟹
      [carry P T n, resIs q (uadd P T) n ((u + v) % q)]) ∈ (resAddLaw q P T n).concl :=
  List.mem_flatMap.2 ⟨u, List.mem_range.2 hu,
    List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, List.mem_cons_self⟩⟩

/-! #### (ii) Lengths of lists of hypotheses -/

@[blueprint "aux:arithimpl-pmr-length-reshigh-hyps"
  (statement := /-- The law of the false high bits for the positions $W\le i<W'$, $W'\le m$,
    has at most $m$ hypothesis sequents. -/)]
theorem resMul_length_resHighLaw_hyps (q : ℕ) (X : BitSeq V) (W : ℕ) {W' m : ℕ}
    (h : W' ≤ m) : (resHighLaw q X W W').hyps.length ≤ m := by
  simp only [resHighLaw, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `resMul_length_resHighLaw_hyps` above (unfold the law and rewrite the
-- HINT: length with `simp only`, then `omega`). Here the law is `resShiftLaw q Y P j n`, with the
-- HINT: hypotheses `BitSeq.zeroSeqs P 0 j ++ BitSeq.eqSeqs (BitSeq.shift j P) Y n`: besides
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`
-- HINT: the rewriting needs `List.length_append` and
-- HINT: `BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) : (BitSeq.eqSeqs X Y n).length = 2 * n`.
-- HINT: Counting: `(j - 0) + 2 * n ≤ 2 * m` from `j + n ≤ m`.
@[blueprint "aux:arithimpl-pmr-length-resshift-hyps"
  (statement := /-- The law of the residue of a shifted number with shift $j$ and $n$ bits,
    $j+n\le m$, has at most $2m$ hypothesis sequents. -/)]
theorem resMul_length_resShiftLaw_hyps (q : ℕ) (Y P : BitSeq V) {j n m : ℕ} (h : j + n ≤ m) :
    (resShiftLaw q Y P j n).hyps.length ≤ 2 * m := by
  simp only [resShiftLaw, List.length_append, BitSeq.length_zeroSeqs, BitSeq.length_eqSeqs]
  omega

-- HINT: [A] same shape as `resMul_length_resHighLaw_hyps` above (unfold the law and rewrite the
-- HINT: length with `simp only`, then `omega`). Here the law is `umulHighLaw b B X Y B' n`, with
-- HINT: the hypotheses `BitSeq.zeroSeqs Y B' n`; the rewriting uses
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
-- HINT: Counting: `n - B' ≤ m` from `n ≤ m`.
@[blueprint "aux:arithimpl-pmr-length-umulhigh-hyps"
  (statement := /-- The law of the exact width of the unsigned product at a horizon $n\le m$
    has at most $m$ hypothesis sequents. -/)]
theorem resMul_length_umulHighLaw_hyps (b B : ℕ) (X Y : BitSeq V) (B' : ℕ) {n m : ℕ}
    (h : n ≤ m) : (umulHighLaw b B X Y B' n).hyps.length ≤ m := by
  simp only [umulHighLaw, BitSeq.length_zeroSeqs]
  omega

/-! #### Structural facts -/

-- HINT: [C] the unfolding of two definitions at an index. `BitSeq.shift a X` is
-- HINT: `fun j => X (a + j)` by definition (`TallyDefs.lean`), so the left-hand side is
-- HINT: `scaleSeq x k Y (k + i)` (`show scaleSeq x k Y (k + i) = _`, or `unfold BitSeq.shift`).
-- HINT: Then `scaleSeq_of_le (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : j ≤ i) :
-- HINT:   scaleSeq a j Y i = Formula.and [a, Y (i - j)]` (`MulSem.lean`) at
-- HINT: `h := Nat.le_add_right k i`, and `Nat.add_sub_cancel_left : n + m - n = m` turns
-- HINT: `Y (k + i - k)` into `Y i`.
@[blueprint "aux:arithimpl-pmr-shift-scaleseq"
  (statement := /-- The bit $k+i$ of the partial product $x\cdot2^k\cdot Y$ is the formula
    $x\wedge Y_i$. -/)]
theorem resMul_shift_scaleSeq (x : Formula V) (k : ℕ) (Y : BitSeq V) (i : ℕ) :
    BitSeq.shift k (scaleSeq x k Y) i = Formula.and [x, Y i] := by
  change scaleSeq x k Y (k + i) = Formula.and [x, Y i]
  rw [scaleSeq_of_le x Y (Nat.le_add_right k i), Nat.add_sub_cancel_left]

end ResMulSchemas

/-! #### The arithmetic of the residues -/

-- HINT: [C] a fact about residues modulo `q`: with `c = 2 ^ k % q` and
-- HINT: `a₀ = (a₁ + q - c) % q` (the residue `a₁ - 2 ^ k`), `a₀ * s + 2 ^ k * s ≡ a₁ * s`.
-- HINT: Name `c` (`obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ k % q := ⟨_, rfl⟩`) and note `c < q`
-- HINT: (`Nat.mod_lt (x : ℕ) {y : ℕ} : 0 < y → x % y < y`). An equality `x % q = y % q` is
-- HINT: `Nat.ModEq q x y` (written `x ≡ y [MOD q]`) by definition. Lemmas:
-- HINT: `Nat.add_mod (a b n : ℕ) : (a + b) % n = (a % n + b % n) % n` (from right to left it
-- HINT: removes the two inner `% q` of the left-hand side, which becomes
-- HINT: `((a₁ + q - 2 ^ k % q) % q * s + 2 ^ k * s) % q`);
-- HINT: `Nat.mod_modEq (a n : ℕ) : a % n ≡ a [MOD n]`;
-- HINT: `Nat.ModEq.mul_right (c : ℕ) : a ≡ b [MOD n] → a * c ≡ b * c [MOD n]`;
-- HINT: `Nat.ModEq.add : a ≡ b [MOD n] → c ≡ d [MOD n] → a + c ≡ b + d [MOD n]`;
-- HINT: `Nat.ModEq.trans : a ≡ b [MOD n] → b ≡ c [MOD n] → a ≡ c [MOD n]`.
-- HINT: With them the left-hand side is `≡ (a₁ + q - c) * s + c * s` (the first factor loses
-- HINT: its `% q`; `2 ^ k ≡ c` is the symmetric form of `Nat.mod_modEq (2 ^ k) q`), which is
-- HINT: `(a₁ + q - c + c) * s = (a₁ + q) * s` (`Nat.add_mul (n m k : ℕ) :
-- HINT:   (n + m) * k = n * k + m * k` from right to left, and
-- HINT: `Nat.sub_add_cancel {n m : ℕ} : m ≤ n → n - m + m = n` with `c ≤ a₁ + q` by `omega`),
-- HINT: and `(a₁ + q) * s = a₁ * s + q * s ≡ a₁ * s` (`Nat.add_mul`, then
-- HINT: `Nat.add_mul_mod_self_left (x y z : ℕ) : (x + y * z) % y = x % y`).
@[blueprint "aux:arithimpl-pmr-index"
  (statement := /-- For $q\ge1$ and $c=2^k\bmod q$:
    $\bigl(((a_1+q-c)\bmod q)\,s\bmod q+2^ks\bmod q\bigr)\bmod q=a_1s\bmod q$. -/)]
theorem resMul_index_eq {q : ℕ} (hq : 0 < q) (a₁ k s : ℕ) :
    ((a₁ + q - 2 ^ k % q) % q * s % q + 2 ^ k * s % q) % q = a₁ * s % q := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ k % q := ⟨_, rfl⟩
  have hcq : c < q := by rw [hc]; exact Nat.mod_lt _ hq
  have h1 : (a₁ + q - c) % q * s % q ≡ (a₁ + q - c) * s [MOD q] :=
    (Nat.mod_modEq ((a₁ + q - c) % q * s) q).trans
      ((Nat.mod_modEq (a₁ + q - c) q).mul_right s)
  have h2 : 2 ^ k * s % q ≡ c * s [MOD q] :=
    (Nat.mod_modEq (2 ^ k * s) q).trans
      (((Nat.mod_modEq (2 ^ k) q).symm.trans (by rw [hc])).mul_right s)
  have h3 : ((a₁ + q - c) % q * s % q + 2 ^ k * s % q) ≡
      (a₁ + q - c) * s + c * s [MOD q] := h1.add h2
  have h4 : (a₁ + q - c) * s + c * s = (a₁ + q) * s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h5 : (a₁ + q) * s = a₁ * s + q * s := Nat.add_mul a₁ q s
  have h6 : a₁ * s + q * s ≡ a₁ * s [MOD q] := Nat.add_mul_mod_self_left (a₁ * s) q s
  have h7 : (a₁ + q - c) * s + c * s ≡ a₁ * s [MOD q] := by
    rw [h4, h5]
    exact h6
  have h8 := h3.trans h7
  rw [hc] at h8
  exact h8

/-! #### The laws of `ModLaws` in the form in which they are used -/

-- NOTE: `resStep_derivesEach` and `resIsZero_decSeq` of `TC0SubExp.ArithImpl.ModLaws` have the
-- same statements as the next two lemmas; they were not in the compiled `ModLaws` this file was
-- written against (only the eight laws were), so they are derived here from the laws.
@[blueprint "aux:arithimpl-pmr-resstep-each"
  (statement := /-- \emph{The prefix recurrence, as it is used here.} There is a constant $c$
    such that for $q\ge1$, an $(i+1,M,e)$-bounded $X$, $i+q\le m$, $r<q$ and every set
    $\mathcal H$ of hypotheses, the two sequents of
    $([X]^{i+1}_q=r)\Leftrightarrow\mathrm{mux}(X_i;[X]^i_q=(r-c_i)\bmod q,[X]^i_q=r)$ are
    derivable from $\mathcal H$ with depth $e+10$ and size $c\,((m+1)(M+1))^c$. -/)]
theorem resMul_resStep_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q : ℕ)
    (X : BitSeq V) (i m M e r : ℕ), 1 ≤ q → BitSeq.Bounded X (i + 1) M e → i + q ≤ m → r < q →
      DerivesEach hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs (resIs q X (i + 1) r)
          (mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r))) := by
  obtain ⟨c, hc⟩ := resStepLaw_derivable.{u}
  exact ⟨c, fun hyps q X i m M e r hq hX hm hr =>
    (DerivesEach.eqSeqs_bit (X := resIs q X (i + 1))
      (Y := fun r => mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r))
      ((hc q X i M e hq hX).apply_nil rfl) hr).mono_bounds le_rfl (polyBound_mono hm le_rfl)⟩

@[blueprint "aux:arithimpl-pmr-resis-zero"
  (statement := /-- \emph{The residue of the empty prefix, as it is used here.} There is a
    constant $c$ such that for every modulus $q$, every $r$, every bit sequence $X$ and every
    set $\mathcal H$: $\mathrm{dec}_{r=0}([X]^0_q=r)$ is derivable from $\mathcal H$ with depth
    $8$ and size $c$ (the weighted list is empty, its count is $0$: the law of the residue of a
    known count). -/)]
theorem resMul_resIsZero_decSeq : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q r : ℕ)
    (X : BitSeq V), Derives hyps 8 c (decSeq (r = 0) (resIs q X 0 r)) := by
  obtain ⟨c, hc⟩ := modIsValLaw_derivable.{u}
  refine ⟨2 * (2 + 2) + c * ((0 + 1) * (0 + 1)) ^ c, fun {V} hyps q r X => ?_⟩
  have h : Derives hyps 8 (2 * (2 + 2) + c * ((0 + 1) * (0 + 1)) ^ c)
      (decSeq (0 % q = r) (resIs q X 0 r)) :=
    ((hc q r ([] : List (Formula V)) 0 0 0 (by simp)).apply (r := 2) (D := 8)
      (by omega) (by simp [modIsValLaw])
      (DerivesEach.cons
        ((Derives.thr_zero []).mono_bounds (d' := 8) (s' := 2) (by simp) (by simp))
        (DerivesEach.single
          ((Derives.thr_succ_nil 0).mono_bounds (d' := 8) (s' := 2) (by omega) le_rfl)))).head
  exact h.decSeq_congr (by
    rw [Nat.zero_mod]
    exact eq_comm)

/-! #### The recurrence of the partial sums -/

@[blueprint "aux:arithimpl-pmr-rec"
  (statement := /-- \emph{The recurrence of the partial sums.} There is a constant $c$ such
    that for $b\ge1$, $k+1\le2^b$, $n+k+2^b\le m$, an $(k+1,M,e)$-bounded $X$, $Y$ with all
    bits of size $\le M$ and depth $\le e$ and every set $\mathcal H$:
    $\mathrm{umul}_{b,k+1}(X,Y)\equiv_n\mathrm{umul}_{b,k}(X,Y)+X_k\cdot2^k\cdot Y$ is
    derivable from $\mathcal H$ with depth $e+39$ and size $c\,((m+1)(M+1))^c$ (the unsigned
    recurrence of the iterated sum at the list of the partial products). -/)]
theorem resMul_rec_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (b k : ℕ)
    (X Y : BitSeq V) (n m M e : ℕ), 1 ≤ b → k + 1 ≤ 2 ^ b → n + k + 2 ^ b ≤ m →
    BitSeq.Bounded X (k + 1) M e → (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
    DerivesEach hyps (e + 39) (c * ((m + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs (umulB b (k + 1) X Y) (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n) := by
  obtain ⟨c₁, hUc⟩ := usumConsLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps b k X Y n m M e hb hk hm hX
    hY => DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    /-- The $k+1$ partial products are $(n+2b,2M+1,e+1)$-bounded. -/
    have hbd : ∀ Z ∈ scaleSeq (X k) k Y :: ppList k X Y,
        BitSeq.Bounded Z (n + 2 * b) (2 * M + 1) (e + 1) := fun Z hZ => by
      rcases List.mem_cons.1 hZ with rfl | hZ
      · exact umulZero_bounded_scaleSeq k (hX k (Nat.lt_succ_self k)) (fun i _ => hY i)
      · exact umulZero_bounded_ppList (hX.mono (Nat.le_succ k) le_rfl le_rfl)
          (fun i _ => hY i) Z hZ
    /-- The unsigned recurrence at the list of the first $k+1$ partial products
    (`ppList\_succ`). -/
    have fin : DerivesEach hyps (e + 39) _
        (BitSeq.eqSeqs (umulB b (k + 1) X Y)
          (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n) :=
      (((hUc b (scaleSeq (X k) k Y) (ppList k X Y) n (2 * M + 1) (e + 1) hb
        (by rw [length_ppList]; exact hk) hbd).of_le (d' := e + 39) (by omega)
        (polyBound_mono (n' := m) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl).of_eq
        (congrArg (fun L => BitSeq.eqSeqs (usumB b L)
          (uadd (usumB b (ppList k X Y)) (scaleSeq (X k) k Y)) n) (ppList_succ k X Y).symm)
    exact fin
  case hf => poly_bdd

/-! #### The base of the induction -/

@[blueprint "aux:arithimpl-pmr-base"
  (statement := /-- \emph{The base: no partial product.} There is a constant $c$ such that for
    $q\ge1$, $n+2^b+q\le m$, $Y$ with all bits of size $\le M$ and depth $\le e$, all $a_0,s$
    and every set $\mathcal H$: the sequent
    $([X]^0_q=a_0),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,0}(X,Y)]^n_q=a_0s\bmod q)$ is
    derivable from $\mathcal H$ with depth $e+46$ and size $c\,((m+1)(M+1))^c$. (The residue
    of the empty prefix is $0$; the empty sum is zero, so its residue is $0$ by the law of the
    false high bits.) -/)]
theorem resMulBase_derives : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q b : ℕ)
    (X Y : BitSeq V) (n m M e a₀ s : ℕ), 1 ≤ q → n + 2 ^ b + q ≤ m →
    (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
    Derives hyps (e + 46) (c * ((m + 1) * (M + 1)) ^ c)
      ([resIs q X 0 a₀, resIs q Y n s] ⟹ [resIs q (umulB b 0 X Y) n (a₀ * s % q)]) := by
  obtain ⟨cZ, hZ⟩ := resMul_resIsZero_decSeq.{u}
  obtain ⟨cN, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨cH, hH⟩ := resHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps q b X Y n m M e a₀ s hq hm
    hY => Derives.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    /-- Bounds: the empty product is $(n,\mathrm{resMulSize}(m,M),e+12)$-bounded; the three
    residue indicators of the sequent. -/
    have hq0 : 0 < q := hq
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hnm : n ≤ m := by omega
    have hqm : q ≤ m := by omega
    have hX0 : BitSeq.Bounded X 0 M e := fun k hk => absurd hk (Nat.not_lt_zero k)
    have bP : BitSeq.Bounded (umulB b 0 X Y) n (resMulSize m M) (e + 12) :=
      resMul_bounded_umulB hX0 hY hnm (by omega)
    have bRX : (resIs q X 0 a₀).size ≤ indResIsSize m M ∧ (resIs q X 0 a₀).depth ≤ e + 4 :=
      size_depth_resIs_le hq0 hX0 (Nat.zero_le m) hqm a₀
    have bRY : (resIs q Y n s).size ≤ indResIsSize m M ∧ (resIs q Y n s).depth ≤ e + 4 :=
      size_depth_resIs_le hq0 (fun i _ => hY i) hnm hqm s
    have bRP : ∀ r, (resIs q (umulB b 0 X Y) n r).size ≤ indResIsSize m (resMulSize m M) ∧
        (resIs q (umulB b 0 X Y) n r).depth ≤ e + 16 := fun r =>
      size_depth_resIs_le hq0 bP hnm hqm r
    /-- The empty sum is zero. -/
    have hz : DerivesEach hyps (e + 46) _ (BitSeq.zeroSeqs (umulB b 0 X Y) 0 n) :=
      ((hNil V b n).of_le (d' := e + 46) (by omega)
        (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (show n + 1 ≤ m + 1 by omega) _))).apply_nil rfl
    /-- Its residue is the residue of its empty prefix, which is $0$. -/
    have hhigh : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (resIs q (umulB b 0 X Y) n) (resIs q (umulB b 0 X Y) 0) q) :=
      ((hH q (umulB b 0 X Y) 0 n (resMulSize m M) (e + 12) hq (Nat.zero_le n) bP).of_le
        (d' := e + 46) (by omega) (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m)
        le_rfl (resMul_length_resHighLaw_hyps q _ 0 hnm) hz
    have hP0 : Derives hyps (e + 46) _ ([] ⟹ [resIs q (umulB b 0 X Y) n 0]) :=
      (((hZ hyps q 0 (umulB b 0 X Y)).mono_bounds (by omega) le_rfl).of_decSeq_pos
        rfl).cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [resIs q (umulB b 0 X Y) n 0]) (hhigh.eqSeqs_bit hq0).iff_mpr
    /-- Two cases: for $a_0=0$ the succedent is derivable; for $a_0\ne0$ the first formula of
    the antecedent is refuted. Weakenings. -/
    have fin := Derives.count_dichotomy (a₀ = 0)
      (fun h => (hP0.weaken_le (Γ' := [resIs q X 0 a₀, resIs q Y n s])
          (Δ' := [resIs q (umulB b 0 X Y) n 0]) (List.nil_subset _) (List.Subset.refl _)
          (by
            have h3 := bRP 0
            seq_arith)
          (L := 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1)
          (by
            have h3 := bRP 0
            seq_arith)).of_eq
        (by
          subst h
          simp only [Nat.zero_mul, Nat.zero_mod]))
      (fun h => (((hZ hyps q a₀ X).mono_bounds (by omega) le_rfl).of_decSeq_neg h).weaken_le
        (Γ' := [resIs q X 0 a₀, resIs q Y n s])
        (Δ' := [resIs q (umulB b 0 X Y) n (a₀ * s % q)]) (by simp) (List.nil_subset _)
        (by
          have h3 := bRP (a₀ * s % q)
          seq_arith)
        (L := 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1)
        (by
          have h3 := bRP (a₀ * s % q)
          seq_arith))
    exact fin
  case hf => poly_bdd

/-! #### The step at a false bit -/

@[blueprint "aux:arithimpl-pmr-false"
  (statement := /-- \emph{The step at a false bit.} There is a constant $c$ such that for
    $q,b\ge1$, $k+1\le2^b$, $n+k+1+2^b+q\le m$, a $(k+1,M,e)$-bounded $X$, $Y$ with all bits
    of size $\le M$ and depth $\le e$, $a_1<q$ and every set $\mathcal H$ from which
    $X_k\Rightarrow$ and the line
    $([X]^k_q=a_1),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,k}(X,Y)]^n_q=a_1s\bmod q)$ are
    derivable with depth $e+46$ and size $t$: the sequent
    $([X]^{k+1}_q=a_1),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,k+1}(X,Y)]^n_q=a_1s\bmod q)$
    is derivable from $\mathcal H$ with depth $e+46$ and size $c\,((m+1)(M+t+1))^c$. (The
    partial product is zero, so the product does not change: the recurrence of the partial
    sums, the zero law of addition and congruence of the residues; the prefix recurrence of
    $X$ collapses.) -/)]
theorem resMulFalse_derives : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q b k : ℕ)
    (X Y : BitSeq V) (n m M e t a₁ s : ℕ), 1 ≤ q → 1 ≤ b → k + 1 ≤ 2 ^ b →
    n + (k + 1) + 2 ^ b + q ≤ m → BitSeq.Bounded X (k + 1) M e →
    (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → a₁ < q →
    Derives hyps (e + 46) t ([X k] ⟹ []) →
    Derives hyps (e + 46) t ([resIs q X k a₁, resIs q Y n s] ⟹
      [resIs q (umulB b k X Y) n (a₁ * s % q)]) →
    Derives hyps (e + 46) (c * ((m + 1) * (M + t + 1)) ^ c)
      ([resIs q X (k + 1) a₁, resIs q Y n s] ⟹
        [resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)]) := by
  obtain ⟨c₁, hRec⟩ := resMul_rec_derivesEach.{u}
  obtain ⟨c₂, hZe⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₃, hSt⟩ := resMul_resStep_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps q b k X Y n m M e t a₁ s hq hb
    hk hm hX' hY' ha₁ hx' hline' => ?main⟩
  case main =>
    /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation:
    $P_k=\mathrm{umul}_{b,k}(X,Y)$ and $T=X_k\cdot2^k\cdot Y$; both are
    $(n,\mathrm{resMulSize}(m,M_1),e+12)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine Derives.mono_bounds ?core le_rfl (hc m M₁)
    have hq0 : 0 < q := hq
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hnm : n ≤ m := by omega
    have hqm : q ≤ m := by omega
    have hX : BitSeq.Bounded X (k + 1) M₁ e := hX'.mono_bdd
    have hY : ∀ i, (Y i).size ≤ M₁ ∧ (Y i).depth ≤ e := fun i => bdd_mono (hY' i)
    have hx := hx'.mono_bounds le_rfl (show t ≤ M₁ by omega)
    have hline := hline'.mono_bounds le_rfl (show t ≤ M₁ by omega)
    have hXk := hX k (Nat.lt_succ_self k)
    have hX₀ : BitSeq.Bounded X k M₁ e := hX.mono (Nat.le_succ k) le_rfl le_rfl
    have bP : BitSeq.Bounded (umulB b k X Y) n (resMulSize m M₁) (e + 12) :=
      resMul_bounded_umulB hX₀ hY hnm (by omega)
    have bP' : BitSeq.Bounded (umulB b (k + 1) X Y) n (resMulSize m M₁) (e + 12) :=
      resMul_bounded_umulB hX hY hnm (by omega)
    have bT : BitSeq.Bounded (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) :=
      resMul_bounded_scaleSeq m k hXk hY n
    have bRX : ∀ r, (resIs q X k r).size ≤ indResIsSize m M₁ ∧
        (resIs q X k r).depth ≤ e + 4 := fun r =>
      size_depth_resIs_le hq0 hX₀ (by omega) hqm r
    have bRX' : (resIs q X (k + 1) a₁).size ≤ indResIsSize m M₁ ∧
        (resIs q X (k + 1) a₁).depth ≤ e + 4 :=
      size_depth_resIs_le hq0 hX (by omega) hqm a₁
    have bRY : (resIs q Y n s).size ≤ indResIsSize m M₁ ∧ (resIs q Y n s).depth ≤ e + 4 :=
      size_depth_resIs_le hq0 (fun i _ => hY i) hnm hqm s
    have bRP : (resIs q (umulB b k X Y) n (a₁ * s % q)).size ≤
        indResIsSize m (resMulSize m M₁) ∧
        (resIs q (umulB b k X Y) n (a₁ * s % q)).depth ≤ e + 16 :=
      size_depth_resIs_le hq0 bP hnm hqm _
    have bRP' : (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)).size ≤
        indResIsSize m (resMulSize m M₁) ∧
        (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)).depth ≤ e + 16 :=
      size_depth_resIs_le hq0 bP' hnm hqm _
    /-- The partial product $T$ is zero: its selector $X_k$ is false. -/
    have hTz : DerivesEach hyps (e + 46) _ (BitSeq.zeroSeqs (scaleSeq (X k) k Y) 0 n) :=
      DerivesEach.zeroSeqs fun i _ hi => umulZeroLeft_scale_derives (X k) k Y hXk
        (fun j (_ : j < n) => hY j) hi (by omega) hx
    /-- The zero law of addition at operands of depth $e+12$: $P_k+T\equiv_nP_k$. -/
    have hzero : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) (umulB b k X Y) n) :=
      (((hZe (umulB b k X Y) (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) bP bT).of_le
        (d' := e + 46) (by omega) (polyBound_mono (n' := m) hnm le_rfl)).apply (r := m) le_rfl
        (length_uaddZeroLaw_hyps _ _ hnm) hTz).left
    /-- The recurrence: $P_{k+1}\equiv_nP_k+T\equiv_nP_k$; congruence of the residues. -/
    have hrec := (hRec hyps b k X Y n m M₁ e hb hk (by omega) hX hY).mono_depth (d' := e + 46)
    have hcg := DerivesEach.resIs_congr (m := m) hq0 (a₁ * s % q) (hrec.eqSeqs_trans hzero)
      bP' bP hnm hqm (by omega)
    /-- The prefix recurrence of $X$ at $k$, and the step law. -/
    have hst := (hSt hyps q X k m M₁ e a₁ hq hX (by omega) ha₁).mono_depth (d' := e + 46)
    have fin := (Law.step_of_abstract _ resMulFalseLaw_valid (k := 5) (by decide) _
      (resMulFalseLaw_subst (X k) (resIs q X (k + 1) a₁)
        (resIs q X k ((a₁ + q - 2 ^ k % q) % q)) (resIs q X k a₁) (resIs q Y n s)
        (resIs q (umulB b k X Y) n (a₁ * s % q)) (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)))
      (resMulFalse_atoms hXk bRX' (bRX _) (bRX _) bRY bRP bRP') (by omega)
      (((DerivesEach.single hx).append hst).append
        (DerivesEach.cons hline (DerivesEach.single hcg.iff_mpr)))).head
    exact fin
  case hf => poly_bdd

/-! #### The step at a true bit -/

@[blueprint "aux:arithimpl-pmr-scale"
  (statement := /-- \emph{The residue of a partial product with a true selector.} There is a
    constant $c$ such that for $q\ge1$, $k+a'\le n$, $n+q\le m$, a formula $x$ and $Y$ with
    all bits of size $\le M$ and depth $\le e$, $s<q$ and every set $\mathcal H$ from which
    $\Rightarrow x$ and $Y_i\Rightarrow$ ($a'\le i<n$) are derivable with depth $e+46$ and
    size $t$: the sequent $([Y]^n_q=s)\Rightarrow([x\cdot2^k\cdot Y]^n_q=2^ks\bmod q)$ is
    derivable from $\mathcal H$ with depth $e+46$ and size $c\,((m+1)(M+t+1))^c$. (The partial
    product is $2^kY$: the law of the residue of a shifted number on $n-k$ bits, and the law of
    the false high bits of $Y$.) -/)]
theorem resMulScale_derives : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q k : ℕ)
    (x : Formula V) (Y : BitSeq V) (a' n m M e t s : ℕ), 1 ≤ q → k + a' ≤ n → n + q ≤ m →
    x.size ≤ M ∧ x.depth ≤ e → (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → s < q →
    Derives hyps (e + 46) t ([] ⟹ [x]) →
    DerivesEach hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
    Derives hyps (e + 46) (c * ((m + 1) * (M + t + 1)) ^ c)
      ([resIs q Y n s] ⟹ [resIs q (scaleSeq x k Y) n (2 ^ k * s % q)]) := by
  obtain ⟨c₁, hSh⟩ := resShiftLaw_derivable.{u}
  obtain ⟨c₂, hH⟩ := resHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps q k x Y a' n m M e t s hq hka
    hm hx₀ hY' hs hx' hYz' => ?main⟩
  case main =>
    /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation: $T=x\cdot2^k\cdot Y$,
    $(N,2M_1+1,e+1)$-bounded for every $N$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine Derives.mono_bounds ?core le_rfl (hc m M₁)
    have hq0 : 0 < q := hq
    have hnm : n ≤ m := by omega
    have hkn : k + (n - k) = n := by omega
    have hxb : x.size ≤ M₁ ∧ x.depth ≤ e := bdd_mono hx₀
    have hY : ∀ i, (Y i).size ≤ M₁ ∧ (Y i).depth ≤ e := fun i => bdd_mono (hY' i)
    have hx := hx'.mono_bounds le_rfl (show t ≤ M₁ by omega)
    have hYz := hYz'.mono_bounds le_rfl (show t ≤ M₁ by omega)
    have bT : ∀ N, BitSeq.Bounded (scaleSeq x k Y) N (2 * M₁ + 1) (e + 1) := fun N =>
      umulZero_bounded_scaleSeq k hxb (fun i _ => hY i)
    have bY : ∀ N, BitSeq.Bounded Y N (2 * M₁ + 1) (e + 1) := fun N i _ => bdd_mono (hY i)
    /-- Below the shift the bits of $T$ are the formula $\bot$. -/
    have hz : DerivesEach hyps (e + 46) 2 (BitSeq.zeroSeqs (scaleSeq x k Y) 0 k) :=
      DerivesEach.zeroSeqs fun i _ hi =>
        (Derives.bot_nil.mono_depth (d' := e + 46)).zero_congr (scaleSeq_of_lt x Y hi).symm
    /-- From the shift on: $T_{k+i}=x\wedge Y_i\Leftrightarrow Y_i$, because $x$ is true. -/
    have heq : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (BitSeq.shift k (scaleSeq x k Y)) Y (n - k)) :=
      DerivesEach.eqSeqs fun i _ =>
        (Law.step_of_abstract _ resMulAndLaw_valid (k := 3) (by decide) _
          (resMulAndLaw_subst x (Y i)) (umulZero_bit_atoms hxb (hY i)) (by omega)
          (DerivesEach.single hx)).of_eq
          (by
            rw [resMul_shift_scaleSeq]
            rfl)
    /-- The residue of a shifted number, on $n-k$ bits of $Y$ (operands of depth $e+1$). -/
    have hsh := ((hSh q Y (scaleSeq x k Y) k (n - k) (2 * M₁ + 1) (e + 1) hq (bY _)
      (bT _)).of_le (d' := e + 46) (by omega)
      (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := 2 * m) le_rfl
      (resMul_length_resShiftLaw_hyps q Y (scaleSeq x k Y) (by omega)) (hz.append heq)
    have hshs : Derives hyps (e + 46) _
        ([resIs q Y (n - k) s] ⟹ [resIs q (scaleSeq x k Y) n (2 ^ k * s % q)]) :=
      (hsh _ (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)).of_eq (by rw [hkn])
    /-- The bits $n-k\le i<n$ of $Y$ are false: its residues on $n$ and on $n-k$ bits
    agree. -/
    have hhi : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (resIs q Y n) (resIs q Y (n - k)) q) :=
      ((hH q Y (n - k) n M₁ e hq (Nat.sub_le n k) (fun i _ => hY i)).of_le (d' := e + 46)
        (by omega) (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m) le_rfl
        (resMul_length_resHighLaw_hyps q Y (n - k) hnm) (hYz.zeroSeqs_mono (by omega) le_rfl)
    have fin := (hhi.eqSeqs_bit hs).iff_mp.cut_append_le (Γ₁ := [resIs q Y n s]) (Δ₁ := [])
      (Γ₂ := []) (Δ₂ := [resIs q (scaleSeq x k Y) n (2 ^ k * s % q)]) hshs
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-pmr-carry"
  (statement := /-- \emph{No carry out of the sum of the partial sum and the partial
    product.} There is a constant $c$ such that for $b\ge1$, $k+1\le2^b$, $k+a'+1\le n$,
    $n+k+1+2^b\le m$, a $(k+1,M,e)$-bounded $X$, $Y$ with all bits of size $\le M$ and depth
    $\le e$ and every set $\mathcal H$ from which $Y_i\Rightarrow$ ($a'\le i<n$) are derivable
    with depth $e+46$ and size $t$: the sequent
    $C_n(\mathrm{umul}_{b,k}(X,Y),X_k\cdot2^k\cdot Y)\Rightarrow$ is derivable from
    $\mathcal H$ with depth $e+46$ and size $c\,((m+1)(M+t+1))^c$. (Both operands are below
    $2^{k+a'}\le2^{n-1}$: the law of the exact width of the product, and the law of the high
    bits of a sum with $W=n-1$.) -/)]
theorem resMulCarry_derives : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (b k : ℕ)
    (X Y : BitSeq V) (a' n m M e t : ℕ), 1 ≤ b → k + 1 ≤ 2 ^ b → k + a' + 1 ≤ n →
    n + (k + 1) + 2 ^ b ≤ m → BitSeq.Bounded X (k + 1) M e →
    (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
    DerivesEach hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
    Derives hyps (e + 46) (c * ((m + 1) * (M + t + 1)) ^ c)
      ([carry (umulB b k X Y) (scaleSeq (X k) k Y) n] ⟹ []) := by
  obtain ⟨c₁, hUH⟩ := umulHighLaw_derivable.{u}
  obtain ⟨c₂, hHi⟩ := uaddHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps b k X Y a' n m M e t hb hk hka
    hm hX' hY' hYz' => ?main⟩
  case main =>
    /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation:
    $P_k=\mathrm{umul}_{b,k}(X,Y)$ and $T=X_k\cdot2^k\cdot Y$; both are
    $(n,\mathrm{resMulSize}(m,M_1),e+12)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine Derives.mono_bounds ?core le_rfl (hc m M₁)
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hnm : n ≤ m := by omega
    have hX : BitSeq.Bounded X (k + 1) M₁ e := hX'.mono_bdd
    have hY : ∀ i, (Y i).size ≤ M₁ ∧ (Y i).depth ≤ e := fun i => bdd_mono (hY' i)
    have hYz := hYz'.mono_bounds le_rfl (show t ≤ M₁ by omega)
    have hXk := hX k (Nat.lt_succ_self k)
    have hX₀ : BitSeq.Bounded X k M₁ e := hX.mono (Nat.le_succ k) le_rfl le_rfl
    have bP : BitSeq.Bounded (umulB b k X Y) n (resMulSize m M₁) (e + 12) :=
      resMul_bounded_umulB hX₀ hY hnm (by omega)
    have bT : BitSeq.Bounded (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) :=
      resMul_bounded_scaleSeq m k hXk hY n
    /-- The partial sum $P_k$ has no bits from $k+a'$ on (the exact width of the product). -/
    have hPhi : DerivesEach hyps (e + 46) _ (BitSeq.zeroSeqs (umulB b k X Y) (k + a') n) :=
      ((hUH b k X Y a' n M₁ e hb (by omega) hX₀ (fun i _ => hY i)).of_le (d' := e + 46)
        (by omega) (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m) le_rfl
        (resMul_length_umulHighLaw_hyps b k X Y a' hnm) hYz
    /-- Neither has the partial product $T$: its bit at $i\ge k+a'$ is $X_k\wedge Y_{i-k}$
    with $a'\le i-k<n$. -/
    have hThi : DerivesEach hyps (e + 46) _
        (BitSeq.zeroSeqs (scaleSeq (X k) k Y) (k + a') n) :=
      DerivesEach.zeroSeqs fun i hi hin => umulZeroRight_scale_derives (X k) k Y hXk
        (fun j (_ : j < n) => hY j) hin (by omega)
        (fun _ => hYz.zeroSeqs_bit (i := i - k) (by omega) (by omega))
    /-- The high bits of a sum with $W=n-1$ (operands of depth $e+12$): no carry into
    position $n$. -/
    have hhigh := ((hHi (umulB b k X Y) (scaleSeq (X k) k Y) (n - 1) n (resMulSize m M₁)
      (e + 12) bP bT).of_le (d' := e + 46) (by omega)
      (polyBound_mono (n' := m) hnm le_rfl)).apply (r := 2 * m) le_rfl
      (length_uaddHighLaw_hyps _ _ _ hnm)
      ((hPhi.zeroSeqs_mono (by omega) le_rfl).append (hThi.zeroSeqs_mono (by omega) le_rfl))
    have fin := hhigh.right.zeroSeqs_bit (i := n) (by omega) (Nat.lt_succ_self n)
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-pmr-true"
  (statement := /-- \emph{The step at a true bit.} There is a constant $c$ such that for
    $q,b\ge1$, $k+1\le2^b$, $k+a'+2\le n$, $n+k+1+2^b+q\le m$, a $(k+1,M,e)$-bounded $X$, $Y$
    with all bits of size $\le M$ and depth $\le e$, $a_1,s<q$,
    $a_0=(a_1-2^k)\bmod q$ and every set $\mathcal H$ from which $\Rightarrow X_k$, the sequents
    $Y_i\Rightarrow$ ($a'\le i<n$) and the line
    $([X]^k_q=a_0),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,k}(X,Y)]^n_q=a_0s\bmod q)$ are
    derivable with depth $e+46$ and size $t$: the sequent
    $([X]^{k+1}_q=a_1),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,k+1}(X,Y)]^n_q=a_1s\bmod q)$
    is derivable from $\mathcal H$ with depth $e+46$ and size $c\,((m+1)(M+t+1))^c$. (The
    prefix recurrence of $X$; the residue $2^ks$ of the partial product; additivity of the
    residues without a carry; the recurrence of the partial sums and congruence;
    $a_0s+2^ks\equiv a_1s$.) -/)]
theorem resMulTrue_derives : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q b k : ℕ)
    (X Y : BitSeq V) (a' n m M e t a₁ s : ℕ), 1 ≤ q → 1 ≤ b → k + 1 ≤ 2 ^ b →
    k + a' + 2 ≤ n → n + (k + 1) + 2 ^ b + q ≤ m → BitSeq.Bounded X (k + 1) M e →
    (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → a₁ < q → s < q →
    Derives hyps (e + 46) t ([] ⟹ [X k]) →
    DerivesEach hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
    Derives hyps (e + 46) t
      ([resIs q X k ((a₁ + q - 2 ^ k % q) % q), resIs q Y n s] ⟹
        [resIs q (umulB b k X Y) n ((a₁ + q - 2 ^ k % q) % q * s % q)]) →
    Derives hyps (e + 46) (c * ((m + 1) * (M + t + 1)) ^ c)
      ([resIs q X (k + 1) a₁, resIs q Y n s] ⟹
        [resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)]) := by
  obtain ⟨c₁, hRec⟩ := resMul_rec_derivesEach.{u}
  obtain ⟨c₂, hSt⟩ := resMul_resStep_derivesEach.{u}
  obtain ⟨c₃, hSc⟩ := resMulScale_derives.{u}
  obtain ⟨c₄, hCa⟩ := resMulCarry_derives.{u}
  obtain ⟨c₅, hAdd⟩ := resAddLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps q b k X Y a' n m M e t a₁ s hq
    hb hk hka hm hX' hY' ha₁ hs hx' hYz' hline' => ?main⟩
  case main =>
    /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation:
    $P_k=\mathrm{umul}_{b,k}(X,Y)$ and $T=X_k\cdot2^k\cdot Y$, both
    $(n,\mathrm{resMulSize}(m,M_1),e+12)$-bounded; the sum $P_k+T$ and $P_{k+1}$ are
    $(n,\mathrm{uaddSize}(m,\mathrm{resMulSize}(m,M_1)),e+19)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine Derives.mono_bounds ?core le_rfl (hc m M₁)
    have hq0 : 0 < q := hq
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hnm : n ≤ m := by omega
    have hqm : q ≤ m := by omega
    have hX : BitSeq.Bounded X (k + 1) M₁ e := hX'.mono_bdd
    have hY : ∀ i, (Y i).size ≤ M₁ ∧ (Y i).depth ≤ e := fun i => bdd_mono (hY' i)
    have hx := hx'.mono_bounds le_rfl (show t ≤ M₁ by omega)
    have hYz := hYz'.mono_bounds le_rfl (show t ≤ M₁ by omega)
    have hline := hline'.mono_bounds le_rfl (show t ≤ M₁ by omega)
    have hXk := hX k (Nat.lt_succ_self k)
    have hX₀ : BitSeq.Bounded X k M₁ e := hX.mono (Nat.le_succ k) le_rfl le_rfl
    have bP : BitSeq.Bounded (umulB b k X Y) n (resMulSize m M₁) (e + 12) :=
      resMul_bounded_umulB hX₀ hY hnm (by omega)
    have bP' : BitSeq.Bounded (umulB b (k + 1) X Y) n (resMulSize m M₁) (e + 12) :=
      resMul_bounded_umulB hX hY hnm (by omega)
    have bT : BitSeq.Bounded (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) :=
      resMul_bounded_scaleSeq m k hXk hY n
    have bU : BitSeq.Bounded (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n
        (uaddSize m (resMulSize m M₁)) (e + 19) :=
      (bounded_uadd_common bP bT).mono le_rfl (umulAdd_uaddSize_mono hnm le_rfl) (by omega)
    have bP'U : BitSeq.Bounded (umulB b (k + 1) X Y) n (uaddSize m (resMulSize m M₁))
        (e + 19) :=
      bP'.mono le_rfl (Nat.le_add_right _ _) (by omega)
    have bRX : ∀ r, (resIs q X k r).size ≤ indResIsSize m M₁ ∧
        (resIs q X k r).depth ≤ e + 4 := fun r =>
      size_depth_resIs_le hq0 hX₀ (by omega) hqm r
    have bRX' : (resIs q X (k + 1) a₁).size ≤ indResIsSize m M₁ ∧
        (resIs q X (k + 1) a₁).depth ≤ e + 4 :=
      size_depth_resIs_le hq0 hX (by omega) hqm a₁
    have bRY : (resIs q Y n s).size ≤ indResIsSize m M₁ ∧ (resIs q Y n s).depth ≤ e + 4 :=
      size_depth_resIs_le hq0 (fun i _ => hY i) hnm hqm s
    have bRP : ∀ r, (resIs q (umulB b k X Y) n r).size ≤ indResIsSize m (resMulSize m M₁) ∧
        (resIs q (umulB b k X Y) n r).depth ≤ e + 16 := fun r =>
      size_depth_resIs_le hq0 bP hnm hqm r
    have bRP' : (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)).size ≤
        indResIsSize m (resMulSize m M₁) ∧
        (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)).depth ≤ e + 16 :=
      size_depth_resIs_le hq0 bP' hnm hqm _
    have bRT : (resIs q (scaleSeq (X k) k Y) n (2 ^ k * s % q)).size ≤
        indResIsSize m (resMulSize m M₁) ∧
        (resIs q (scaleSeq (X k) k Y) n (2 ^ k * s % q)).depth ≤ e + 16 :=
      size_depth_resIs_le hq0 bT hnm hqm _
    have bRU : (resIs q (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n (a₁ * s % q)).size ≤
        indResIsSize m (uaddSize m (resMulSize m M₁)) ∧
        (resIs q (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n (a₁ * s % q)).depth ≤ e + 23 :=
      size_depth_resIs_le hq0 bU hnm hqm _
    have bC : (carry (umulB b k X Y) (scaleSeq (X k) k Y) n).size ≤
        carrySize m (resMulSize m M₁) ∧
        (carry (umulB b k X Y) (scaleSeq (X k) k Y) n).depth ≤ e + 15 :=
      bdd_mono (size_depth_carry_le bP bT le_rfl) (carrySize_mono_left hnm _)
    /-- The prefix recurrence of $X$ at $k$. -/
    have hst := (hSt hyps q X k m M₁ e a₁ hq hX (by omega) ha₁).mono_depth (d' := e + 46)
    /-- The residue of the partial product: $([Y]^n_q=s)\Rightarrow([T]^n_q=2^ks\bmod q)$. -/
    have hsc := hSc hyps q k (X k) Y a' n m M₁ e M₁ s hq (by omega) (by omega) hXk hY hs hx hYz
    /-- No carry out of $P_k+T$. -/
    have hca := hCa hyps b k X Y a' n m M₁ e M₁ hb hk (by omega) (by omega) hX hY hYz
    /-- Additivity of the residues at $(P_k,T)$ (operands of depth $e+12$), first sequent, at
    the residues $a_0s\bmod q$ and $2^ks\bmod q$. -/
    have hadd := (((hAdd q (umulB b k X Y) (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) hq
      bP bT).of_le (d' := e + 46) (by omega)
      (polyBound_mono (n' := m) (by omega) le_rfl)).apply_nil (hyps := hyps) rfl) _
      (resMul_mem_resAdd_concl (umulB b k X Y) (scaleSeq (X k) k Y) n
        (Nat.mod_lt ((a₁ + q - 2 ^ k % q) % q * s) hq0) (Nat.mod_lt (2 ^ k * s) hq0))
    /-- The recurrence $P_{k+1}\equiv_nP_k+T$ and congruence of the residues. -/
    have hrec := (hRec hyps b k X Y n m M₁ e hb hk (by omega) hX hY).mono_depth (d' := e + 46)
    have hcg := DerivesEach.resIs_congr (m := m) hq0 (a₁ * s % q) hrec bP'U bU hnm hqm
      (by omega)
    /-- The step law; the residues fit: $a_0s+2^ks\equiv a_1s$ modulo $q$. -/
    have fin := (Law.step_of_abstract _ resMulTrueLaw_valid (k := 5) (by decide) _
      (resMulTrueLaw_subst (X k) (resIs q X (k + 1) a₁)
        (resIs q X k ((a₁ + q - 2 ^ k % q) % q)) (resIs q X k a₁) (resIs q Y n s)
        (resIs q (umulB b k X Y) n ((a₁ + q - 2 ^ k % q) % q * s % q))
        (resIs q (scaleSeq (X k) k Y) n (2 ^ k * s % q))
        (carry (umulB b k X Y) (scaleSeq (X k) k Y) n)
        (resIs q (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n (a₁ * s % q))
        (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)))
      (resMulTrue_atoms hXk bRX' (bRX _) (bRX _) bRY (bRP _) bRT bC bRU bRP') (by omega)
      (((DerivesEach.single hx).append hst).append
        (DerivesEach.cons hline
          (DerivesEach.cons hsc
            (DerivesEach.cons (hadd.of_eq (by rw [resMul_index_eq hq0 a₁ k s]))
              (DerivesEach.cons hca (DerivesEach.single hcg.iff_mpr))))))).head
    exact fin
  case hf => poly_bdd

-- PLAN (carried out; the base is derived with `resHighLaw_derivable` from the width `0` in
-- place of `resCongrLaw_derivable` and `resOfNatLaw_derivable`; the two cases of a step are
-- the lemmas `resMulFalse_derives` and `resMulTrue_derives` above; for `a ≤ k` there is no
-- case distinction: the step at a false bit is used with the hypothesis `X k ⟹` of the law;
-- congruence of the residues is `DerivesEach.resIs_congr`; the derivation has depth `e + 40`).
-- `P k := umulB b k X Y` (`k ≤ K`), `pp k := scaleSeq (X k) k Y`, `c k := 2 ^ k % q`.
-- By `ppList_succ`, `P (k + 1) = usumB b (pp k :: ppList k X Y)`, so
-- `usumConsLaw_derivable b (pp k) (ppList k X Y) n` gives `P (k + 1) ≡ₙ uadd (P k) (pp k)`
-- (`k + 1 ≤ K ≤ 2 ^ b`), and `usumNilLaw_derivable`: `P 0 ≡ₙ 0`.
-- Unrolled induction over `k ≤ K` (`DerivesEach.of_invariant`, `q²` sequents) with
--   `Inv k := (resMulLaw q b k X Y a a' n).concl`:
--   `[resIs q X k a₀, resIs q Y n s] ⟹ [resIs q (P k) n (a₀ * s % q)]` (`a₀, s < q`).
-- Base: `resIs q X 0 a₀` is closed (`Derives.count_of_closed`): refuted for `a₀ ≠ 0`; for
-- `a₀ = 0` the residue of `P 0` is `0` (`resCongrLaw_derivable`, `resOfNatLaw_derivable`).
-- Step, by cases on the formula `X k` (`DerivesEach.by_cases_hyp_le`):
--  * `X k ⟹`: `resIs q X (k + 1) a₀ ⟺ resIs q X k a₀` (`resStepLaw_derivable`, the `mux`
--    collapses); every bit of `pp k` is false (`and [X k, _]`), so `P (k + 1) ≡ₙ P k`
--    (`uaddZeroLaw_derivable`), `resCongrLaw_derivable`, the line of `Inv k`.
--  * `⟹ X k`: if `a ≤ k` this contradicts the hypothesis `X k ⟹` (a cut; everything by
--    weakening). Otherwise `k < a`:
--    `resIs q X (k + 1) a₁ ⟺ resIs q X k ((a₁ + q - c k) % q)` (`resStepLaw_derivable`);
--    `pp k` is `2^k Y`: `zeroSeqs (pp k) 0 k` (the formula `⊥`) and
--    `BitSeq.shift k (pp k) ≡ Y` on `n - k` bits (`and [X k, Y i] ⟺ Y i`), so
--    `resShiftLaw_derivable q Y (pp k) k (n - k)`:
--    `resIs q Y (n - k) s ⟹ resIs q (pp k) n (2 ^ k * s % q)`, and
--    `resIs q Y (n - k) s ⟺ resIs q Y n s` (`resHighLaw_derivable` from `a'`:
--    `a' ≤ n - k` because `k < a` and `a + a' < n`);
--    `resAddLaw_derivable q (P k) (pp k) n` at the residues `(a₀ * s % q, 2 ^ k * s % q)`,
--    first sequent; its carry is false: `P k` has no bits from `k + a'` on
--    (`umulHighLaw_derivable b k X Y a' n`) and neither has `pp k` (`Y (i - k)` is false),
--    `k + a' ≤ n - 2`, `uaddHighLaw_derivable` with `W = n - 1`;
--    `resCongrLaw_derivable` back to `P (k + 1)`. The residues fit:
--    `(a₀ * s + 2 ^ k * s) % q = ((a₀ + c k) % q) * s % q` (a Lean fact, `Nat.ModEq`).
-- Depth: `usumConsLaw` at operands of depth `e + 1` (`e + 39`), `umulHighLaw` (`e + 40`),
-- `resAddLaw` at operands of depth `e + 12` (`e + 32`), `resCongrLaw` at depth `e + 19`.
@[blueprint "lem:arith-prod-resmul-derivable"
  (statement := /-- \emph{The residue of a product, in PTK:} for $q\ge1$, $b\ge1$,
    $K\le2^b$, $a+a'<n$ and bit sequences $X,Y$ of size $\le M$ and depth $\le e$, the law
    $(X_i\Rightarrow)\ (a\le i<K),\ (Y_i\Rightarrow)\ (a'\le i<n)\vdash
    ([X]^K_q=a_0),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,K}(X,Y)]^n_q=a_0s\bmod q)$ is
    derivable with depth $e+46$ and size $c\,((n+K+2^b+q+1)(M+1))^c$. -/)]
theorem resMulLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q b K : ℕ) (X Y : BitSeq V)
    (a a' n M e : ℕ), 1 ≤ q → 1 ≤ b → K ≤ 2 ^ b → a + a' < n → BitSeq.Bounded X K M e →
      (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (resMulLaw q b K X Y a a' n).Derivable (e + 46)
        (c * ((n + K + 2 ^ b + q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cB, hB⟩ := resMulBase_derives.{u}
  obtain ⟨cF, hF⟩ := resMulFalse_derives.{u}
  obtain ⟨cT, hT⟩ := resMulTrue_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q b K X Y a a' n M e hq hb hK haa
    hX hY => ?main⟩
  case main =>
    /-- The horizon is $m=n+K+2^b+q$. The invariant at $k\le K$ is the list of the conclusions
    of the law with $k$ partial products: for all $a_0,s<q$,
    $([X]^k_q=a_0),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,k}(X,Y)]^n_q=a_0s\bmod q)$
    ($q^2$ sequents of size $\le T_0$). -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + K + 2 ^ b + q := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hq0 : 0 < q := hq
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hnm : n ≤ m := by omega
    have hqm : q ≤ m := by omega
    let H : Set (Sequent V) := {H | H ∈ (resMulLaw q b K X Y a a' n).hyps}
    let Inv : ℕ → List (Sequent V) := fun k => (resMulLaw q b k X Y a a' n).concl
    obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = M + 1 +
        (2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1) := ⟨_, rfl⟩
    have bInv : ∀ k, k ≤ K → ∀ S ∈ (resMulLaw q b k X Y a a' n).concl, S.depth ≤ e + 16 ∧
        S.size ≤ 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1 := fun k hk =>
      resMulInv_bdd hq0 (hX.mono hk le_rfl le_rfl) hY hnm (by omega) hqm
    /-- The lines of the invariants are hypotheses of the later steps. -/
    have hline : ∀ i k, i ≤ k → k ≤ K →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) T₀ (Inv i) := fun i k hik hk =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 16)
        (s := 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1) hik
        (fun S hS => (bInv i (hik.trans hk) S hS).1)
        (fun S hS => (bInv i (hik.trans hk) S hS).2)).mono_bounds (by omega) (by omega)
    have hln : ∀ k, k ≤ K → ∀ a₀ < q, ∀ s < q,
        Derives (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) T₀
          ([resIs q X k a₀, resIs q Y n s] ⟹ [resIs q (umulB b k X Y) n (a₀ * s % q)]) :=
      fun k hk a₀ ha₀ s hs => hline k k le_rfl hk _ (mem_resMul_concl b k X Y a a' n ha₀ hs)
    /-- The hypotheses of the law: $X_i\Rightarrow$ for $a\le i<K$ and $Y_i\Rightarrow$ for
    $a'\le i<n$. -/
    have hXz : ∀ k : ℕ, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) T₀
        (BitSeq.zeroSeqs X a K) := fun k =>
      (DerivesEach.zeroSeqs_of_hyps (fun S hS => Or.inl (List.mem_append_left _ hS))
        (fun i _ hi => hX i hi)).mono_bounds (by omega) (by omega)
    have hYz : ∀ k : ℕ, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) T₀
        (BitSeq.zeroSeqs Y a' n) := fun k =>
      (DerivesEach.zeroSeqs_of_hyps (fun S hS => Or.inl (List.mem_append_right _ hS))
        (fun i _ _ => hY i)).mono_bounds (by omega) (by omega)
    /-- Base: no partial product. -/
    have h0 : DerivesEach H (e + 46) _ (Inv 0) :=
      resMul_concl_intro fun a₀ _ s _ => hB H q b X Y n m M e a₀ s hq (by omega) hY
    /-- Step ($k<K$). If $a\le k$ the bit $X_k$ is false by a hypothesis of the law: the step
    at a false bit. Otherwise $k<a$, so $k+a'+2\le n$: a case distinction on the formula
    $X_k$, with the step at a true bit and the step at a false bit. -/
    have hstep : ∀ k < K,
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) _ (Inv (k + 1)) := fun k hk =>
      DerivesEach.count_dichotomy (a ≤ k)
        (fun hak => resMul_concl_intro fun a₁ ha₁ s hs =>
          hF _ q b k X Y n m M e T₀ a₁ s hq hb (by omega) (by omega)
            (hX.mono hk le_rfl le_rfl) hY ha₁ ((hXz k).zeroSeqs_bit hak hk)
            (hln k hk.le a₁ ha₁ s hs))
        (fun hak => DerivesEach.by_cases_hyp_le (X k) (M := M)
          (resMul_concl_intro fun a₁ ha₁ s hs =>
            hT _ q b k X Y a' n m M e T₀ a₁ s hq hb (by omega) (by omega) (by omega)
              (hX.mono hk le_rfl le_rfl) hY ha₁ hs
              (Derives.hyp_le (Set.mem_insert _ _)
                (by
                  have h1 := hX k hk
                  seq_arith)
                (by
                  have h1 := hX k hk
                  seq_arith))
              ((hYz k).mono_hyps (Set.subset_insert _ _))
              ((hln k hk.le _ (Nat.mod_lt _ hq0) s hs).mono_hyps (Set.subset_insert _ _)))
          (resMul_concl_intro fun a₁ ha₁ s hs =>
            hF _ q b k X Y n m M e T₀ a₁ s hq hb (by omega) (by omega)
              (hX.mono hk le_rfl le_rfl) hY ha₁
              (Derives.hyp_le (Set.mem_insert _ _)
                (by
                  have h1 := hX k hk
                  seq_arith)
                (by
                  have h1 := hX k hk
                  seq_arith))
              ((hln k hk.le a₁ ha₁ s hs).mono_hyps (Set.subset_insert _ _)))
          (bdd_mono (hX k hk)))
    /-- Assembly: the unrolled induction over $k=0,\dots,K$ ($K\le m$ steps) with $q^2$
    sequents per invariant; the conclusion is the last invariant. -/
    have fin := (DerivesEach.of_invariant Inv K (ℓ := m * m)
      (fun k _ => length_resMul_concl_le q b k X Y a a' n hqm) h0 hstep
      (hline K K le_rfl le_rfl)).mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show K ≤ m by omega)) _) _)
    subst hT₀
    exact fin
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
