import TC0SubExp.Uniform.Side.TupleView
import TC0SubExp.Uniform.Side.RoundingCert

/-!
# Certificates of the terminal tables as first-order views

The first-order functions of `TupleView.lean` are polynomial-time in the classes
`[PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]` (machine instances:
`@X certFOModel Bridge.intDiv Bridge.boundedFold`), on every input and every pad:

* the index lists of permutations: `signL`, `antiL`, `adaptedPermL` (the adapted permutation as
  a stable sort on numbers);
* the tables of a block: `fillAsg`, `blockValsF` (the number of entries is
  `min pad (2 ^ q)`, so no power of two is ever written beyond the pad);
* the network and the atlas as data: `physLView`, `phiUF`, `phiVF`, `rowLabF`, `colLabF`,
  `sideF` (lookups in the certified tables `detTableL`, `blockFactorTable`), `termBF`,
  `leafBlockF`, `coefF`;
* **`termViewF_polyTime`**: the view of a term of the terminal representation is
  polynomial-time in (the pad, the number of blocks, the direction, the view of the network,
  the words, the views of the orbits, the data of the index and of the record).

The equalities of `TupleView.lean` carry the hypotheses (well-formed data, pad at least
`(2 ^ d_ω)!` and `2 ^ |X_g|`); `pad_terminal_of_block` discharges the pad at the level of the
network.
-/

namespace TC0SubExp

open Uniform.Side Uniform.Side.PermList CertFO

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-decide-le"
  (statement := /-- The comparison $m\le n$ of numbers (in unary) is polynomial-time. -/)]
theorem decideLe' {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => decide (m x ≤ n x) := by
  refine (show PolyTime fun x => !decide (n x < m x) by fun_prop).congr fun x => ?_
  by_cases h : m x ≤ n x
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-idx-of-nat"
  (statement := /-- The index of a number in a list of numbers is polynomial-time. -/)]
theorem idxOfNat' {a : α → ℕ} {l : α → List ℕ} (ha : PolyTime a) (hl : PolyTime l) :
    PolyTime fun x => (l x).idxOf (a x) := by
  have hc : PolyTime fun q : α × ℕ => !((l q.1).take (q.2 + 1)).contains (a q.1) := by
    refine (show PolyTime fun q : α × ℕ =>
        !((l q.1).take (q.2 + 1)).any fun y => decide (a q.1 = y) by fun_prop).congr fun q => ?_
    rw [List.contains_eq_any_beq]
    congr 2
  have h : PolyTime fun x => idxL (a x) (l x) := by
    unfold idxL
    have := filter (p := fun x i => !((l x).take (i + 1)).contains (a x))
      (l := fun x => List.range (l x).length) hc (by fun_prop)
    fun_prop
  exact h.congr fun x => idxL_eq _ _

@[fun_prop, blueprint "uni:ct-poly-time-sign-l"
  (statement := /-- The sign of an index list is polynomial-time. -/)]
theorem signL' {l : α → List ℕ} (hl : PolyTime l) : PolyTime fun x => signL (l x) := by
  unfold signL
  have h1 : PolyTime fun q : (α × ℕ) × ℕ =>
      (if (l q.1.1).getD q.1.2 0 ≤ (l q.1.1).getD q.2 0 then (-1 : ℤ) else 1) := by
    fun_prop
  have h2 : PolyTime fun x => (List.range (l x).length).flatMap fun a =>
      (List.range a).map fun b => if (l x).getD a 0 ≤ (l x).getD b 0 then (-1 : ℤ) else 1 := by
    fun_prop
  exact intProd h2

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-anti-l"
  (statement := /-- The index list of a reversal ($N$ in unary) is polynomial-time. -/)]
theorem antiL' {N : α → ℕ} (hN : PolyTime N) : PolyTime fun x => antiL (N x) := by
  unfold antiL
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-sort-key-l"
  (statement := /-- A stable sort of $0,\dots,N-1$ by a polynomial-time key is
    polynomial-time. -/)]
theorem sortKeyL' {N : α → ℕ} {key : α → ℕ → Bool} (hN : PolyTime N)
    (hk : PolyTime fun q : α × ℕ => key q.1 q.2) :
    PolyTime fun x => sortKeyL (N x) (key x) := by
  unfold sortKeyL
  have h1 := filter (p := fun x a => !key x a) (l := fun x => List.range (N x)) (by fun_prop)
    (by fun_prop)
  have h2 := filter (p := key) (l := fun x => List.range (N x)) hk (by fun_prop)
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-dest-key"
  (statement := /-- The destination of a row on numbers is polynomial-time. -/)]
theorem destKey' {s a : α → ℕ} {Cs : α → List Bool} (hs : PolyTime s) (hCs : PolyTime Cs)
    (ha : PolyTime a) : PolyTime fun x => destKey (s x) (Cs x) (a x) := by
  unfold destKey
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-adapted-perm-l"
  (statement := /-- The adapted permutation on numbers ($N$ in unary) is polynomial-time. -/)]
theorem adaptedPermL' {N s : α → ℕ} {Cs : α → List Bool} (hN : PolyTime N) (hs : PolyTime s)
    (hCs : PolyTime Cs) : PolyTime fun x => adaptedPermL (N x) (s x) (Cs x) := by
  unfold adaptedPermL
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-fill-asg"
  (statement := /-- The full assignment of a block assignment is polynomial-time. -/)]
theorem fillAsg' {n : α → ℕ} {bv : α → List ℕ} {b : α → List Bool} (hn : PolyTime n)
    (hbv : PolyTime bv) (hb : PolyTime b) : PolyTime fun x => fillAsg (n x) (bv x) (b x) := by
  unfold fillAsg
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-block-vals-f"
  (statement := /-- The list of the values of a polynomial-time function of full assignments on
    the assignments of a block is polynomial-time (at most $\mathit{pad}$ entries). -/)]
theorem blockValsF' {pad j : α → ℕ} {ℓ : α → LView} {f : α → List Bool → ℤ}
    (hpad : PolyTime pad) (hℓ : PolyTime ℓ) (hj : PolyTime j)
    (hf : PolyTime fun q : α × List Bool => f q.1 q.2) :
    PolyTime fun x => blockValsF (pad x) (ℓ x) (j x) (f x) := by
  unfold blockValsF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-phys-l-view"
  (statement := /-- The layout view of the physical blocks is polynomial-time in the view of
    the network and the words. -/)]
theorem physLView' {L s : α → ℕ} {w : α → NetView} {lu lv : α → List (List ℕ)}
    (hL : PolyTime L) (hs : PolyTime s) (hw : PolyTime w) (hlu : PolyTime lu)
    (hlv : PolyTime lv) : PolyTime fun x => physLView (L x) (s x) (w x) (lu x) (lv x) := by
  unfold physLView
  fun_prop

@[fun_prop, blueprint "uni:ct-poly-time-phi-u-f"
  (statement := /-- The local predicates of the $U$-vertices of a block are polynomial-time. -/)]
theorem phiUF' {w : α → NetView} {lu : α → List (List ℕ)} {s g : α → ℕ} {ξf : α → List Bool}
    (hw : PolyTime w) (hlu : PolyTime lu) (hs : PolyTime s) (hg : PolyTime g)
    (hξ : PolyTime ξf) : PolyTime fun x => phiUF (w x) (lu x) (s x) (g x) (ξf x) := by
  unfold phiUF
  exact intProd (by fun_prop)

@[fun_prop, blueprint "uni:ct-poly-time-phi-v-f"
  (statement := /-- The local predicates of the $V$-vertices of a block are polynomial-time. -/)]
theorem phiVF' {w : α → NetView} {lv : α → List (List ℕ)} {s g : α → ℕ} {ξf : α → List Bool}
    (hw : PolyTime w) (hlv : PolyTime lv) (hs : PolyTime s) (hg : PolyTime g)
    (hξ : PolyTime ξf) : PolyTime fun x => phiVF (w x) (lv x) (s x) (g x) (ξf x) := by
  unfold phiVF
  exact intProd (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-row-lab-f"
  (statement := /-- The row labels of an orbit view are polynomial-time. -/)]
theorem rowLabF' {N : α → ℕ} {rW : α → List (List ℕ)} {ξf : α → List Bool} (hN : PolyTime N)
    (hr : PolyTime rW) (hξ : PolyTime ξf) : PolyTime fun x => rowLabF (N x) (rW x) (ξf x) := by
  unfold rowLabF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-col-lab-f"
  (statement := /-- The column labels of an orbit view are polynomial-time. -/)]
theorem colLabF' {nE N : α → ℕ} {cW : α → List (List ℕ)} {ξf : α → List Bool}
    (hn : PolyTime nE) (hN : PolyTime N) (hc : PolyTime cW) (hξ : PolyTime ξf) :
    PolyTime fun x => colLabF (nE x) (N x) (cW x) (ξf x) := by
  unfold colLabF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-labs-f"
  (statement := /-- The labels of an orbit view on $\min(\mathit{pad},2^D)$ positions are
    polynomial-time. -/)]
theorem labsF' {nE pad : α → ℕ} {ov : α → OView} {ξf : α → List Bool} (hn : PolyTime nE)
    (hp : PolyTime pad) (hov : PolyTime ov) (hξ : PolyTime ξf) :
    PolyTime fun x => labsF (nE x) (pad x) (ov x) (ξf x) := by
  unfold labsF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct-poly-time-kap-f"
  (statement := /-- The exponent at which a block factor is read is polynomial-time. -/)]
theorem kapF' {ov : α → OView} {gb : α → Bool} {β : α → ℕ × List ℕ} {r : α → RecF}
    (hov : PolyTime ov) (hg : PolyTime gb) (hβ : PolyTime β) (hr : PolyTime r) :
    PolyTime fun x => kapF (ov x) (gb x) (β x) (r x) := by
  unfold kapF
  fun_prop

@[fun_prop, blueprint "uni:ct-poly-time-det-table-l"
  (statement := /-- The tagged table, as a function of its arguments and the pad, is
    polynomial-time. -/)]
theorem detTableL' {y : α → ℕ × List Bool × List Bool × ℕ} {pad : α → ℕ} (hy : PolyTime y)
    (hp : PolyTime pad) : PolyTime fun x => detTableL (y x) (pad x) :=
  PolyTime.comp detTableL_polyTime (g := fun x => (y x, pad x)) (by fun_prop)

@[fun_prop, blueprint "uni:ct-poly-time-block-factor-table"
  (statement := /-- The block factor table, as a function of its arguments and the pad, is
    polynomial-time. -/)]
theorem blockFactorTable' {y : α → BlkIn} {pad : α → ℕ} (hy : PolyTime y) (hp : PolyTime pad) :
    PolyTime fun x => blockFactorTable (y x) (pad x) :=
  PolyTime.comp blockFactorTable_polyTime (g := fun x => (y x, pad x)) (by fun_prop)

@[fun_prop, blueprint "uni:ct-poly-time-side-f"
  (statement := /-- The scalar of an orbit by lookups is polynomial-time in the data and the
    pad. -/)]
theorem sideF' {nE pad : α → ℕ} {ov : α → OView} {gb : α → Bool} {ξf : α → List Bool}
    {β : α → ℕ × List ℕ} {r : α → RecF} (hn : PolyTime nE) (hp : PolyTime pad)
    (hov : PolyTime ov) (hg : PolyTime gb) (hξ : PolyTime ξf) (hβ : PolyTime β)
    (hr : PolyTime r) :
    PolyTime fun x => sideF (nE x) (pad x) (ov x) (gb x) (ξf x) (β x) (r x) := by
  unfold sideF
  fun_prop

@[fun_prop, blueprint "uni:ct-poly-time-term-b-f"
  (statement := /-- The factor of an orbit in a block is polynomial-time. -/)]
theorem termBF' {nE pad g : α → ℕ} {ξf : α → List Bool} {t : α → OView × (ℕ × List ℕ) × RecF}
    (hn : PolyTime nE) (hp : PolyTime pad) (hg : PolyTime g) (hξ : PolyTime ξf)
    (ht : PolyTime t) : PolyTime fun x => termBF (nE x) (pad x) (g x) (ξf x) (t x) := by
  unfold termBF
  fun_prop

@[fun_prop, blueprint "uni:ct-poly-time-leaf-block-f"
  (statement := /-- The block factor of a leaf at a full assignment is polynomial-time. -/)]
theorem leafBlockF' {pad s g : α → ℕ} {w : α → NetView} {lu lv : α → List (List ℕ)}
    {ts : α → List (OView × (ℕ × List ℕ) × RecF)} {ξf : α → List Bool} (hp : PolyTime pad)
    (hw : PolyTime w) (hlu : PolyTime lu) (hlv : PolyTime lv) (hs : PolyTime s)
    (hg : PolyTime g) (hts : PolyTime ts) (hξ : PolyTime ξf) :
    PolyTime fun x => leafBlockF (pad x) (w x) (lu x) (lv x) (s x) (g x) (ts x) (ξf x) := by
  unfold leafBlockF
  fun_prop

@[fun_prop, blueprint "uni:ct-poly-time-coef-f"
  (statement := /-- The coefficient of a term from the data of the orbits is
    polynomial-time. -/)]
theorem coefF' {pad : α → ℕ} {ts : α → List (OView × (ℕ × List ℕ) × RecF)} (hp : PolyTime pad)
    (hts : PolyTime ts) : PolyTime fun x => coefF (pad x) (ts x) := by
  unfold coefF
  fun_prop

end PolyTime

@[blueprint "uni:ct-term-view-f-poly-time"
  (statement := /-- \textbf{The views of the terms of the terminal representations are
    polynomial-time} in (the pad, the number $L$ of blocks, the direction, the view of the
    network, the words of the vertices, the views of the orbits, the data of the index and of
    the record), on every input and every pad. -/)]
theorem termViewF_polyTime :
    PolyTime fun y : ℕ × ℕ × ℕ × NetView × List (List ℕ) × List (List ℕ) × List OView ×
        List (ℕ × List ℕ) × List RecF =>
      termViewF y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2.1
        y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2 := by
  unfold termViewF
  fun_prop

end Cert

end TC0SubExp
