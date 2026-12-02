import TC0SubExp.Uniform.Reduce.ThresholdCaps
import TC0SubExp.Uniform.Cert.MainGenCert
import TC0SubExp.ToTuring.PaddedDescent.Pad

/-!
# The gate of the bounded-occurrence generator (stage P2, part I-gate, step 1)

The input of the generator is `x = ((m, R), pad)`; its CNF is `normCNF m R` (`gH x`). The gate
is a conjunction of numeric tests on numbers computed from the raw CNF (no enumeration of
tuples or records):

* `gOcc x`: every variable `i < m` occurs in at most five clauses of `normRaw m R`;
* `2 ^ (W · 5) ≤ |pad|`, `W` the width of `normRaw m R`;
* in the large branch (`netThreshold ≤ M`, `M` the number of literal occurrences): the block pad
  `2 ^ (5 (c + 1) b) ≤ |pad|` with `c = 4 (W · 5)`, `b = netBlock M`, and the atlas pad
  `2 ^ (ℓ d) ≤ |pad|`; in the small branch `2 ^ (2 M) ≤ |pad|`.

`gate x` is `x` if the tests pass and `gateFallback = ((0, []), [()])` otherwise; the fallback
passes the gate, so `gateOk (gate x) = true` for every `x` (`gateOk_gate`). `xBig` is a fixed
input above the threshold that passes the gate (`gateOk_xBig`, `isLarge_xBig`; its pad is
given symbolically by the numbers of the gate at it), and `gateL x` the input of the large
branch: `gate x` if it is large, else `xBig`.

**Gate ⇒ hypotheses** (`gateOk x = true`, for the large branch also `isLarge x = true`): the
degree bound, the bounded atlas, the block pads, the atlas pad, the charge of the computed
atlas `≤ |pad|` (through `Atlas.liftCharge_le`: `S ≤ 2^{9(c+1)M/r} ≤ 2^{5(c+1)b}`), every cap
of the terminal, root and lifting certificates with `S := |pad|`, and the pads `hNC`, `hNV` of
`cnfCertGen_polyTime_of_input`.

**Threshold ⇒ gate** (`gateOk_of_threshold`): with `gateConst w = 2550 w (20 w + 1) + 5 w + 6`.
-/

namespace TC0SubExp

namespace Uniform

namespace Gate

open Kernel Lift Uniform.Side Certified Threshold CertFO

/-! ## The numbers of an input -/

/-- The inputs of the generator: `((m, R), pad)`. -/
abbrev GateIn : Type := (ℕ × RawCNF) × List Unit

/-- The CNF of an input. -/
@[blueprint "uni:gate-h"
  (statement := /-- The CNF of an input $((m,R),\mathit{pad})$: $\mathrm{normCNF}_m(R)$. -/)]
abbrev gH (x : GateIn) : CNF x.1.1 := normCNF x.1.1 x.1.2

/-- The number of literal occurrences of an input. -/
@[blueprint "uni:gate-e"
  (statement := /-- The number $M$ of literal occurrences of $\mathrm{normRaw}_m(R)$. -/)]
def gE (x : GateIn) : ℕ := (occPairs (normRaw x.1.1 x.1.2)).length

/-- The width of an input. -/
@[blueprint "uni:gate-w"
  (statement := /-- The width $W$ of $\mathrm{normRaw}_m(R)$: the largest length of a
    clause. -/)]
def gW (x : GateIn) : ℕ := listMax ((normRaw x.1.1 x.1.2).map List.length)

/-- The number of clauses that mention a variable. -/
@[blueprint "uni:gate-occ-cnt"
  (statement := /-- The number of clauses of a raw CNF that mention the variable $i$. -/)]
def occCnt (R : RawCNF) (i : ℕ) : ℕ := R.countP fun C => C.any fun l => decide (l.1 = i)

/-- The occurrence test. -/
@[blueprint "uni:gate-occ"
  (statement := /-- The occurrence test: every variable $i<m$ is mentioned by at most five
    clauses of $\mathrm{normRaw}_m(R)$. -/)]
def gOcc (x : GateIn) : Bool :=
  (List.range x.1.1).all fun i => decide (occCnt (normRaw x.1.1 x.1.2) i ≤ 5)

/-- The bound of the atlas: `4 Δ` with `Δ = W · 5`. -/
@[blueprint "uni:gate-c"
  (statement := /-- The bound of the atlas $c=4\Delta$ with the degree bound $\Delta=5W$. -/)]
def gC (x : GateIn) : ℕ := 4 * (gW x * 5)

/-- `2 ^ k ≤ p`, by a capped power. -/
@[blueprint "uni:gate-pow-le"
  (statement := /-- The test $2^k\le p$, computed as $\min(p+1,2^k)\le p$. -/)]
def powLe (k p : ℕ) : Bool := decide (minPow2 (p + 1) k ≤ p)

/-- The large branch. -/
@[blueprint "uni:gate-is-large"
  (statement := /-- The input is \emph{large} if $M\ge M_0$. -/)]
def isLarge (x : GateIn) : Bool := decide (netThreshold ≤ gE x)

/-- **The gate.** -/
@[blueprint "uni:gate-ok"
  (statement := /-- \textbf{The gate.} For $x=((m,R),\mathit{pad})$ with $M$, $W$, $c$ as
    above, $\ell=\ell(M)$, $d=d(M)$, $b=b(M)$ and $P=|\mathit{pad}|$: every variable occurs
    in at most five clauses, $2^{5W}\le P$, and if $M\ge M_0$ then $2^{5(c+1)b}\le P$ and
    $2^{\ell d}\le P$, else $2^{2M}\le P$. -/)]
def gateOk (x : GateIn) : Bool :=
  gOcc x && powLe (gW x * 5) x.2.length &&
    bif isLarge x then
      powLe (5 * (gC x + 1) * netBlock (gE x)) x.2.length &&
        powLe (netEll (gE x) * netDim (gE x)) x.2.length
    else powLe (2 * gE x) x.2.length

/-- The input that replaces an input failing the gate: the empty CNF with a pad of length
one. -/
@[blueprint "uni:gate-fallback"
  (statement := /-- The fallback input: the empty CNF on no variable, with a pad of length
    $1$. -/)]
def gateFallback : GateIn := ((0, []), [()])

/-- The gated input. -/
@[blueprint "uni:gate-gate"
  (statement := /-- The gated input: $x$ if it passes the gate, else the fallback. -/)]
def gate (x : GateIn) : GateIn := if gateOk x then x else gateFallback

/-! ## The numbers on the CNF -/

@[blueprint "uni:gate-erase-h"
  (statement := /-- The erasure of the CNF of an input is $\mathrm{normRaw}_m(R)$. -/)]
theorem erase_gH (x : GateIn) : (gH x).erase = normRaw x.1.1 x.1.2 :=
  normCNF_raw x.1.1 x.1.2

@[blueprint "uni:gate-e-eq"
  (statement := /-- $M$ is the number of literal occurrences of the CNF of the input. -/)]
theorem gE_eq (x : GateIn) : gE x = (gH x).numLits := numLits_normCNF _ _

@[blueprint "uni:gate-w-eq"
  (statement := /-- $W$ is the width of the CNF of the input. -/)]
theorem gW_eq (x : GateIn) : gW x = (gH x).width := by
  rw [gW, ← erase_gH]
  simp only [listMax, CNF.width, CNF.erase, List.map_map, Function.comp_def, List.length_map]
  rfl

@[blueprint "uni:gate-occ-cnt-erase"
  (statement := /-- On the erasure of a CNF, the number of clauses that mention $i$ is
    $\mathrm{occ}(i)$. -/)]
theorem occCnt_erase {n : ℕ} (H : CNF n) (i : Fin n) : occCnt H.erase i = H.occ i := by
  unfold occCnt CNF.erase CNF.occ
  rw [List.countP_map]
  refine List.countP_congr fun C _ => ?_
  simp [Function.comp_def, Clause.mentions, Fin.ext_iff]

@[blueprint "uni:gate-occ-iff"
  (statement := /-- The occurrence test passes iff the CNF of the input has occurrence number
    at most five. -/)]
theorem gOcc_iff (x : GateIn) : gOcc x = true ↔ (gH x).maxOcc ≤ 5 := by
  rw [CNF.maxOcc_le_iff, gOcc, List.all_eq_true]
  constructor
  · intro h i
    have := h i.1 (List.mem_range.2 i.2)
    rw [← erase_gH, decide_eq_true_eq, occCnt_erase] at this
    exact this
  · intro h i hi
    have := h ⟨i, List.mem_range.1 hi⟩
    rw [← erase_gH, decide_eq_true_eq]
    rw [← occCnt_erase] at this
    exact this

@[blueprint "uni:gate-pow-le-iff"
  (statement := /-- $\min(p+1,2^k)\le p$ iff $2^k\le p$. -/)]
theorem powLe_iff (k p : ℕ) : powLe k p = true ↔ 2 ^ k ≤ p := by
  rw [powLe, decide_eq_true_eq, minPow2]
  omega

@[blueprint "uni:gate-is-large-iff"
  (statement := /-- The input is large iff $M_0\le M$. -/)]
theorem isLarge_iff (x : GateIn) : isLarge x = true ↔ netThreshold ≤ (gH x).numLits := by
  rw [isLarge, decide_eq_true_eq, gE_eq]

@[blueprint "uni:gate-ok-iff"
  (statement := /-- The gate, as a proposition on the CNF $H$ of the input, $P=|\mathit{pad}|$,
    $c=4\cdot5\,\mathrm{width}(H)$ and the parameters of $M=|H|_{\mathrm{lits}}$. -/)]
theorem gateOk_iff (x : GateIn) : gateOk x = true ↔
    (gH x).maxOcc ≤ 5 ∧ 2 ^ ((gH x).width * 5) ≤ x.2.length ∧
      (netThreshold ≤ (gH x).numLits →
        2 ^ (5 * (4 * ((gH x).width * 5) + 1) * netBlock (gH x).numLits) ≤ x.2.length ∧
        2 ^ (netEll (gH x).numLits * netDim (gH x).numLits) ≤ x.2.length) ∧
      (¬ netThreshold ≤ (gH x).numLits → 2 ^ (2 * (gH x).numLits) ≤ x.2.length) := by
  rw [gateOk, Bool.and_eq_true, Bool.and_eq_true, gOcc_iff, powLe_iff, gW_eq]
  cases hL : isLarge x
  · have hL' : ¬ netThreshold ≤ (gH x).numLits := by
      rw [← isLarge_iff, hL]
      exact Bool.false_ne_true
    simp only [Bool.cond_false, powLe_iff, gE_eq]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun h => absurd h hL', fun _ => c⟩,
      fun ⟨a, b, _, c⟩ => ⟨⟨a, b⟩, c hL'⟩⟩
  · have hL' : netThreshold ≤ (gH x).numLits := (isLarge_iff x).1 hL
    simp only [Bool.cond_true, Bool.and_eq_true, powLe_iff, gE_eq, gC, gW_eq]
    exact ⟨fun ⟨⟨a, b⟩, d, e⟩ => ⟨a, b, fun _ => ⟨d, e⟩, fun h => absurd hL' h⟩,
      fun ⟨a, b, f, _⟩ => ⟨⟨a, b⟩, f hL'⟩⟩

/-! ## The fallback, the large input and the input of the large branch -/

@[blueprint "uni:gate-ok-fallback"
  (statement := /-- The fallback input passes the gate. -/)]
theorem gateOk_fallback : gateOk gateFallback = true := by
  rw [gateOk_iff]
  have h0 : (gH gateFallback).numLits = 0 := rfl
  have hw : (gH gateFallback).width = 0 := rfl
  have hm : (gH gateFallback).maxOcc ≤ 5 := by
    rw [CNF.maxOcc_le_iff]
    intro i
    exact i.elim0
  refine ⟨hm, by rw [hw]; exact le_rfl, fun h => ?_, fun _ => by rw [h0]; exact le_rfl⟩
  rw [h0] at h
  exact absurd (pos_of_threshold_le h) (lt_irrefl 0)

@[blueprint "uni:gate-ok-gate"
  (statement := /-- Every gated input passes the gate. -/)]
theorem gateOk_gate (x : GateIn) : gateOk (gate x) = true := by
  unfold gate
  cases h : gateOk x
  · exact gateOk_fallback
  · exact h

@[blueprint "uni:gate-gate-of-ok"
  (statement := /-- An input that passes the gate is its own gated input. -/)]
theorem gate_of_ok {x : GateIn} (h : gateOk x = true) : gate x = x := by
  rw [gate, h]
  rfl

/-- The raw CNF of `n` unit clauses on distinct variables. -/
@[blueprint "uni:gate-big-raw"
  (statement := /-- The raw CNF $\{x_0\},\dots,\{x_{n-1}\}$ of $n$ unit clauses. -/)]
def bigRaw (n : ℕ) : RawCNF := (List.range n).map fun i => [(i, true)]

@[blueprint "uni:gate-norm-raw-big"
  (statement := /-- The unit clauses on the variables $<n$ are normal on $n$ variables. -/)]
theorem normRaw_bigRaw (n : ℕ) : normRaw n (bigRaw n) = bigRaw n := by
  unfold normRaw bigRaw
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  simp [this]

@[blueprint "uni:gate-e-sum"
  (statement := /-- $M$ is the sum of the lengths of the clauses of $\mathrm{normRaw}_m(R)$. -/)]
theorem gE_eq_sum (x : GateIn) : gE x = ((normRaw x.1.1 x.1.2).map List.length).sum := by
  rw [gE_eq, ← erase_gH]
  simp only [CNF.numLits, CNF.erase, List.map_map, Function.comp_def, List.length_map]
  rfl

@[blueprint "uni:gate-sum-big"
  (statement := /-- The unit clauses have $n$ literal occurrences. -/)]
theorem sum_length_bigRaw (n : ℕ) : ((bigRaw n).map List.length).sum = n := by
  simp [bigRaw, Function.comp_def]

@[blueprint "uni:gate-occ-cnt-big"
  (statement := /-- In the unit clauses every variable is mentioned by at most one clause. -/)]
theorem occCnt_bigRaw_le (n i : ℕ) : occCnt (bigRaw n) i ≤ 1 := by
  unfold occCnt bigRaw
  rw [List.countP_map]
  have h := (List.nodup_iff_count_le_one.1 (List.nodup_range (n := n))) i
  rw [List.count] at h
  refine le_trans (le_of_eq (List.countP_congr fun j _ => ?_)) h
  simp

/-- The large input without its pad. -/
@[blueprint "uni:gate-big-cnf"
  (statement := /-- The CNF of the large input: $M_0$ unit clauses on $M_0$ variables. -/)]
def bigCNF : ℕ × RawCNF := (netThreshold, bigRaw netThreshold)

/-- The exponent of a pad that passes the gate at a large CNF. -/
@[blueprint "uni:gate-exp"
  (statement := /-- The exponent of the pad of an input $y$: the largest of the exponents
    tested by the gate at $y$ in the large branch. -/)]
def gExp (y : ℕ × RawCNF) : ℕ :=
  max (gW (y, []) * 5) (max (5 * (gC (y, []) + 1) * netBlock (gE (y, [])))
    (netEll (gE (y, [])) * netDim (gE (y, []))))

@[blueprint "uni:gate-ok-of-pad"
  (statement := /-- A large raw CNF that passes the occurrence test passes the gate with the
    pad of length $2^{E}$, $E$ the exponent `uni:gate-exp`. -/)]
theorem gateOk_of_pad (y : ℕ × RawCNF) (hocc : gOcc (y, []) = true)
    (hlarge : isLarge (y, []) = true) : gateOk (y, PaddedDescent.pad (gExp y)) = true := by
  have hlen : (PaddedDescent.pad (gExp y)).length = 2 ^ gExp y := PaddedDescent.length_pad _
  have ho : gOcc (y, PaddedDescent.pad (gExp y)) = true := hocc
  have hl : isLarge (y, PaddedDescent.pad (gExp y)) = true := hlarge
  rw [gateOk, ho, hl, hlen]
  simp only [Bool.true_and, Bool.cond_true, Bool.and_eq_true, powLe_iff]
  refine ⟨Nat.pow_le_pow_right (by norm_num) (le_max_left _ _),
    Nat.pow_le_pow_right (by norm_num) ((le_max_left _ _).trans (le_max_right _ _)),
    Nat.pow_le_pow_right (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- **The large input.** -/
@[blueprint "uni:gate-x-big"
  (statement := /-- \textbf{The large input}: $M_0$ unit clauses on $M_0$ variables with the
    pad of length $2^{E}$, $E$ the exponent `uni:gate-exp` (symbolic, never evaluated). -/)]
def xBig : GateIn := (bigCNF, PaddedDescent.pad (gExp bigCNF))

@[blueprint "uni:gate-e-big"
  (statement := /-- The unit clauses on $n$ variables have $n$ literal occurrences. -/)]
theorem gE_big (n : ℕ) (p : List Unit) : gE ((n, bigRaw n), p) = n := by
  rw [gE_eq_sum]
  exact (congrArg _ (congrArg _ (normRaw_bigRaw n))).trans (sum_length_bigRaw n)

@[blueprint "uni:gate-occ-big"
  (statement := /-- The unit clauses pass the occurrence test. -/)]
theorem gOcc_big (n : ℕ) (p : List Unit) : gOcc ((n, bigRaw n), p) = true := by
  rw [gOcc, List.all_eq_true]
  intro i _
  rw [normRaw_bigRaw]
  exact decide_eq_true ((occCnt_bigRaw_le _ i).trans (by norm_num))

@[blueprint "uni:gate-is-large-big"
  (statement := /-- The unit clauses on $M_0$ variables are large, with every pad. -/)]
theorem isLarge_big (p : List Unit) : isLarge (bigCNF, p) = true := by
  unfold bigCNF
  rw [isLarge, gE_big]
  exact decide_eq_true le_rfl

@[blueprint "uni:gate-is-large-x-big"
  (statement := /-- The large input is large. -/)]
theorem isLarge_xBig : isLarge xBig = true := isLarge_big _

@[blueprint "uni:gate-ok-big"
  (statement := /-- The large input passes the gate. -/)]
theorem gateOk_xBig : gateOk xBig = true :=
  gateOk_of_pad bigCNF (by unfold bigCNF; exact gOcc_big _ _) (isLarge_big _)

/-- **The input of the large branch.** -/
@[blueprint "uni:gate-l"
  (statement := /-- \textbf{The input of the large branch}: the gated input if it is large,
    else the large input. It always passes the gate and is always large. -/)]
def gateL (x : GateIn) : GateIn := if isLarge (gate x) then gate x else xBig

@[blueprint "uni:gate-ok-l"
  (statement := /-- The input of the large branch passes the gate. -/)]
theorem gateOk_gateL (x : GateIn) : gateOk (gateL x) = true := by
  unfold gateL
  cases isLarge (gate x)
  · exact gateOk_xBig
  · exact gateOk_gate x

@[blueprint "uni:gate-is-large-l"
  (statement := /-- The input of the large branch is large. -/)]
theorem isLarge_gateL (x : GateIn) : isLarge (gateL x) = true := by
  unfold gateL
  cases h : isLarge (gate x)
  · exact isLarge_xBig
  · exact h

@[blueprint "uni:gate-l-of-large"
  (statement := /-- If the gated input is large, it is the input of the large branch (the
    hypothesis `hxL` of `uni:icnf-cnf-cert-gen-poly-time-of-input` at the gated input). -/)]
theorem gateL_of_large (x : GateIn)
    (h : netThreshold ≤ (occPairs (normRaw (gate x).1.1 (gate x).1.2)).length) :
    gateL x = gate x := by
  have : isLarge (gate x) = true := decide_eq_true h
  rw [gateL, this]
  rfl

@[blueprint "uni:gate-num-lits-l"
  (statement := /-- The input of the large branch has at least $M_0$ literal occurrences. -/)]
theorem numLits_gateL (x : GateIn) : netThreshold ≤ (gH (gateL x)).numLits :=
  (isLarge_iff _).1 (isLarge_gateL x)

/-! ## Gate ⇒ hypotheses -/

section Facts

variable {x : GateIn}

@[blueprint "uni:gate-max-occ"
  (statement := /-- At an input that passes the gate, every variable occurs in at most five
    clauses. -/)]
theorem gate_maxOcc (hg : gateOk x = true) : (gH x).maxOcc ≤ 5 := ((gateOk_iff x).1 hg).1

@[blueprint "uni:gate-pad-w"
  (statement := /-- At an input that passes the gate: $2^{5W}\le|\mathit{pad}|$. -/)]
theorem gate_padW (hg : gateOk x = true) : 2 ^ ((gH x).width * 5) ≤ x.2.length :=
  ((gateOk_iff x).1 hg).2.1

@[blueprint "uni:gate-pad-block5"
  (statement := /-- At a large input that passes the gate: $2^{5(c+1)b}\le|\mathit{pad}|$. -/)]
theorem gate_padBlock5 (hg : gateOk x = true) (hL : netThreshold ≤ (gH x).numLits) :
    2 ^ (5 * (4 * ((gH x).width * 5) + 1) * netBlock (gH x).numLits) ≤ x.2.length :=
  (((gateOk_iff x).1 hg).2.2.1 hL).1

@[blueprint "uni:gate-pad-block"
  (statement := /-- At a large input that passes the gate: the block pad
    $2^{2(c+1)b}\le|\mathit{pad}|$ of the certificates. -/)]
theorem gate_padBlock (hg : gateOk x = true) (hL : netThreshold ≤ (gH x).numLits) :
    2 ^ (2 * (4 * ((gH x).width * 5) + 1) * netBlock (gH x).numLits) ≤ x.2.length :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by norm_num)))).trans (gate_padBlock5 hg hL)

@[blueprint "uni:gate-pad-atlas"
  (statement := /-- At a large input that passes the gate: $2^{\ell d}\le|\mathit{pad}|$. -/)]
theorem gate_padAtlas (hg : gateOk x = true) (hL : netThreshold ≤ (gH x).numLits) :
    2 ^ (netEll (gH x).numLits * netDim (gH x).numLits) ≤ x.2.length :=
  (((gateOk_iff x).1 hg).2.2.1 hL).2

@[blueprint "uni:gate-pad-small"
  (statement := /-- At a small input that passes the gate: $2^{2M}\le|\mathit{pad}|$. -/)]
theorem gate_padSmall (hg : gateOk x = true) (hL : ¬ netThreshold ≤ (gH x).numLits) :
    2 ^ (2 * (gH x).numLits) ≤ x.2.length :=
  ((gateOk_iff x).1 hg).2.2.2 hL

@[blueprint "uni:gate-max-deg"
  (statement := /-- At an input that passes the gate the numbered network has maximum degree
    at most $\Delta=5W$. -/)]
theorem gate_maxDeg (hg : gateOk x = true) :
    (netFin (gH x)).MaxDegLE ((gH x).width * 5) :=
  (netFin_maxDegLE _ _).2 ((gH x).toNetwork_maxDegLE _ 5 le_rfl (gate_maxOcc hg))

@[blueprint "uni:gate-bounded"
  (statement := /-- At an input that passes the gate the computed atlas is bounded with
    $c=4\Delta$. -/)]
theorem gate_bounded (hg : gateOk x = true) :
    (netAtlas (netFin (gH x))).Bounded (4 * ((gH x).width * 5)) :=
  netAtlas_bounded _ (gate_maxDeg hg)

@[blueprint "uni:gate-hnc"
  (statement := /-- At an input that passes the gate: $2^{|C|}\le|\mathit{pad}|$ for every
    clause of $\mathrm{normRaw}_m(R)$ (hypothesis `hNC` of
    `uni:icnf-cnf-cert-gen-poly-time-of-input` with $N=|\mathit{pad}|$). -/)]
theorem gate_hNC (hg : gateOk x = true) :
    ∀ C ∈ normRaw x.1.1 x.1.2, 2 ^ C.length ≤ x.2.length := by
  intro C hC
  rw [← erase_gH] at hC
  obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
  have hl : C'.length ≤ (gH x).width := (CNF.width_le_iff _ _).1 le_rfl C' hC'
  rw [List.length_map]
  exact (Nat.pow_le_pow_right (by norm_num) (hl.trans (Nat.le_mul_of_pos_right _ (by norm_num))))
    |>.trans (gate_padW hg)

@[blueprint "uni:gate-hnv"
  (statement := /-- At an input that passes the gate: $2^{\mathrm{occ}(i)}\le|\mathit{pad}|$ for
    every variable $i<m$ (hypothesis `hNV` of `uni:icnf-cnf-cert-gen-poly-time-of-input`). -/)]
theorem gate_hNV (hg : gateOk x = true) :
    ∀ i < x.1.1, 2 ^ occCount (normRaw x.1.1 x.1.2) i ≤ x.2.length := by
  intro i hi
  have h := occCount_erase_le (gH x) le_rfl (gate_maxOcc hg) i hi
  rw [erase_gH] at h
  exact (Nat.pow_le_pow_right (by norm_num) h).trans (gate_padW hg)

end Facts

/-! ## The charge -/

@[blueprint "uni:gate-charge-le-block-pad"
  (statement := /-- For admissible parameters $(M;\ell,d,r)$, $2M\le rb$ and an atlas bounded
    with $c$: $S\le2^{9(c+1)M/r}\le2^{5(c+1)b}$ (`aux:netparams-charge-le`). -/)]
theorem liftCharge_le_blockPad {U V E : Type*} [Fintype E] {G : Atlas.Bigraph U V E}
    {M ℓ d r b c : ℕ} (A : Atlas.Atlas G d (2 ^ ℓ)) (hA : A.Bounded c)
    (hE : Fintype.card E = M) (h : NetAdmissible M ℓ d r) (hb : 2 * M ≤ r * b) :
    A.liftCharge c r ≤ 2 ^ (5 * (c + 1) * b) := by
  have h' : NetAdmissible (Fintype.card E) ℓ d r := by rw [hE]; exact h
  have h1 := A.liftCharge_le hA h'
  have hr : (0 : ℝ) < r := by exact_mod_cast h.depth_pos
  have hb' : (2 * (M : ℝ)) ≤ (r : ℝ) * b := by exact_mod_cast hb
  have hx : 9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r
      ≤ ((5 * (c + 1) * b : ℕ) : ℝ) := by
    rw [div_le_iff₀ hr, hE]
    push_cast
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  have h2 : (2 : ℝ) ^ (9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r)
      ≤ (2 : ℝ) ^ (((5 * (c + 1) * b : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hx
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h1.trans h2

@[blueprint "uni:gate-charge"
  (statement := /-- \textbf{The charge under the gate.} At a large input that passes the gate,
    the charge of the computed atlas of the numbered network with $c=4\Delta$ and $r(M)$
    levels is at most $|\mathit{pad}|$. -/)]
theorem gate_charge {x : GateIn} (hg : gateOk x = true) (hL : netThreshold ≤ (gH x).numLits) :
    (netAtlas (netFin (gH x))).liftCharge (4 * ((gH x).width * 5)) (netDepth (gH x).numLits)
      ≤ x.2.length :=
  (liftCharge_le_blockPad _ (gate_bounded hg) (Fintype.card_fin _) (netAdmissible_pred_succ hL)
    (netBlock_spec _).1).trans (gate_padBlock5 hg hL)

@[blueprint "uni:gate-pad-one-block"
  (statement := /-- At a large input that passes the gate: $2^b\le|\mathit{pad}|$. -/)]
theorem two_pow_block_le_gate {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) : 2 ^ netBlock (gH x).numLits ≤ x.2.length :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity)))
    (gate_padBlock hg hL)

/-! ## The caps of the certificates under the gate (`S := |pad|`) -/

/-- The computed atlas of the numbered network of an input. -/
@[blueprint "uni:gate-atlas"
  (statement := /-- The computed atlas of the numbered network of the CNF of an input. -/)]
abbrev gA (x : GateIn) := netAtlas (netFin (gH x))

/-- The sharp index set of the computed atlas of an input. -/
@[blueprint "uni:gate-lam"
  (statement := /-- The sharp index set of the computed atlas of an input. -/)]
abbrev gLam (x : GateIn) := (gA x).globalIndex (gA x).sharpCut

/-- The endpoint bits of the numbered network of an input. -/
@[blueprint "uni:gate-bit"
  (statement := /-- The endpoint bits of the numbered network of an input. -/)]
abbrev gBit (x : GateIn) := Fin (gH x).numLits ⊕ Fin (gH x).numLits

section GateCaps

/-- **Records of one orbit** (`hSo` of `L.term.genR_polyTime_block`). -/
@[blueprint "uni:gate-cap-orbit"
  (statement := /-- \textbf{The records of one orbit under the gate.} Let $H$, $N$, $A$
    be as in `uni:gate-charge` (a large input that passes the gate). For every
    choice of directions $\mathit{dir}$ of the tuples of length $2^0$, every index $\lambda$
    of the sharp index set and every orbit $\omega$: the orbit has at most
    $|\mathit{pad}|$ records of
    $\lambda$ in the direction $\mathit{dir}(\lambda)$. This is the hypothesis `hSo` of
    `uni:gterm-data-gen-r-poly-time-block` with $S:=|\mathit{pad}|$. -/)]
theorem gate_cap_orbit {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits)
    (dir : Tuple ↥(gLam x) 0 →
      Fin (netDim (gH x).numLits - 1 + 1)) :
    ∀ (lam : ↥(gLam x))
      (ω : (gA x).Orbit),
      (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)).card ≤ x.2.length :=
  fun lam ω => card_orbitRecs_le_pad_of_block (c := 4 * ((gH x).width * 5))
    (netAdmissible_pred_succ hL) (netBlock_spec (gH x).numLits).1 (gA x)
    (gate_padBlock hg hL) lam.1 lam.2 ω _

/-- **Records of a tuple at its own direction** (any length `k ≤ r`). -/
@[blueprint "uni:gate-cap-own"
  (statement := /-- \textbf{The records of a tuple at its own direction under the
    gate.} With $H$, $N$, $A$ as in `uni:gate-charge`: for every $k\le r(M)$
    and every tuple $\boldsymbol\lambda$ of $2^k$ indices of the sharp index set,
    $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\lambda),\boldsymbol\lambda)|\le|\mathit{pad}|$. -/)]
theorem gate_cap_own {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) {k : ℕ} (hk : k ≤ netDepth (gH x).numLits)
    (lam : Tuple ↥(gLam x) k) :
    ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
      fun p => (lam p).1).card ≤ x.2.length :=
  (card_tupleRecords_le_liftCharge _ (4 * ((gH x).width * 5)) _ le_rfl hk _ _ (fun p => (lam p).2)
    (dirOf_spec _ _ fun p => (lam p).2)).trans (gate_charge hg hL)

/-- **Records of the left half at the parent's direction.** -/
@[blueprint "uni:gate-cap-left"
  (statement := /-- \textbf{The left half at the parent's direction.} With $H$, $N$, $A$ as in
    `uni:gate-charge`: for $k+1\le r(M)$ and a tuple $\boldsymbol\lambda$ of
    $2^{k+1}$ indices of the sharp index set,
    $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\lambda),\boldsymbol\lambda_L)|\le|\mathit{pad}|$ (as
    $R_s(\boldsymbol\lambda_L)\le R_s(\boldsymbol\lambda)\le J_{k+1}$). -/)]
theorem gate_cap_left {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) {k : ℕ} (hk : k + 1 ≤ netDepth (gH x).numLits)
    (lam : Tuple ↥(gLam x) (k + 1)) :
    ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
      fun p => (Tuple.left lam p).1).card ≤ x.2.length :=
  (card_left_le_liftCharge (gA x) (4 * ((gH x).width * 5)) _ hk (fun p => (lam p).1)
    fun p => (lam p).2).trans (gate_charge hg hL)

/-- **Records of the right half at the parent's direction.** -/
@[blueprint "uni:gate-cap-right"
  (statement := /-- \textbf{The right half at the parent's direction.} As
    `uni:gate-cap-left` for $\boldsymbol\lambda_R$. -/)]
theorem gate_cap_right {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) {k : ℕ} (hk : k + 1 ≤ netDepth (gH x).numLits)
    (lam : Tuple ↥(gLam x) (k + 1)) :
    ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
      fun p => (Tuple.right lam p).1).card ≤ x.2.length :=
  (card_right_le_liftCharge (gA x) (4 * ((gH x).width * 5)) _ hk (fun p => (lam p).1)
    fun p => (lam p).2).trans (gate_charge hg hL)

end GateCaps

/-! ## The caps in the literal form of their consumers -/

section GateLiteral

/-- `hSt` of `L.term.genR_polyTime_block` with `dir := dirOf`, `S := |pad|`. -/
@[blueprint "uni:gate-cap-term-tuple"
  (statement := /-- \textbf{The terminal tuples.}
    Under the hypotheses of `uni:gate-cap-own`: for
    every tuple $\boldsymbol\lambda$ of length $2^0$,
    $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\lambda),\boldsymbol\lambda)|\le|\mathit{pad}|$: the
    hypothesis `hSt` of `uni:gterm-data-gen-r-poly-time-block` with $S:=|\mathit{pad}|$. -/)]
theorem gate_cap_term_tuple {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) :
    ∀ lam : Tuple ↥(gLam x)
      ([] : List (Finset (gBit x))).length,
      ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
        fun p => (lam p).1).card ≤ x.2.length :=
  fun lam => gate_cap_own hg hL (Nat.zero_le _) lam

/-- `hS` of `Certified.L.rootCert.gen_polyTime_of_block` with `dir := dirOf`, `Smax := |pad|`. -/
@[blueprint "uni:gate-cap-root"
  (statement := /-- \textbf{The root.}
    Under the hypotheses of `uni:gate-cap-own` and for blocks
    $\mathbf{Bs}$ with $|\mathbf{Bs}|\le r(M)$: for every tuple $\boldsymbol\lambda$ of
    $2^{|\mathbf{Bs}|}$ indices of the sharp index set, the tuple representation in the
    direction $\mathrm{dirOf}(\boldsymbol\lambda)$ with the adapted permutations has size at
    most $P$: the hypothesis `hS` of `uni:groot-root-gen-poly-time-of-block` with
    $S_{\max}:=|\mathit{pad}|$. -/)]
theorem gate_cap_root {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) (Bs : List (Finset (gBit x)))
    (hr : Bs.length ≤ netDepth (gH x).numLits) :
    ∀ lam : Tuple ↥(gLam x)
      Bs.length,
      (Network.tupleRep (netFin (gH x)) (gA x) adaptedPerm
        (dirOf (gA x) fun p => (lam p).1) Bs fun p => (lam p).1).size ≤ x.2.length :=
  fun lam => (size_tupleRep_dirOf_le_liftCharge (netFin (gH x)) (gA x)
    (gate_bounded hg)
    adaptedPerm _ Bs hr (fun p => (lam p).1) fun p => (lam p).2).trans
    (gate_charge hg hL)

/-- `hSc` of the lifting step: the pad of the first block of the level. -/
@[blueprint "uni:gate-cap-first-block"
  (statement := /-- \textbf{The first block.} At a large input that passes the gate: for a
    set $S_1$ of endpoint bits with $|S_1|\le b(M)$ (a descent block, `uni:icnf-net-blk`),
    $2^{|S_1|}\le|\mathit{pad}|$: the hypothesis `hSc` of
    `uni:ldata-parents-gen-poly-time-block`. -/)]
theorem gate_cap_first_block {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits)
    (S₁ : Finset (gBit x)) (hS : S₁.card ≤ netBlock (gH x).numLits) :
    2 ^ S₁.card ≤ x.2.length :=
  (Nat.pow_le_pow_right (by norm_num) hS).trans (two_pow_block_le_gate hg hL)

/-- `hSP` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gate-cap-lift-parent"
  (statement := /-- \textbf{Lifting step: the parent at its own direction.}
    Under the hypotheses of `uni:gate-cap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSP` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=|\mathit{pad}|$. -/)]
theorem gate_cap_lift_parent {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) (S₁ : Finset (gBit x))
    (Bs : List (Finset (gBit x)))
    (hlen : Bs.length + 1 ≤ netDepth (gH x).numLits) :
    ∀ lam : Tuple ↥(gLam x)
      (S₁ :: Bs).length,
      ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
        fun p => (lam p).1).card ≤ x.2.length :=
  fun lam => gate_cap_own hg hL hlen lam

/-- `hSL` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gate-cap-lift-left"
  (statement := /-- \textbf{Lifting step: the left half at the parent's direction.}
    Under the hypotheses of `uni:gate-cap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSL` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=|\mathit{pad}|$. -/)]
theorem gate_cap_lift_left {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) (S₁ : Finset (gBit x))
    (Bs : List (Finset (gBit x)))
    (hlen : Bs.length + 1 ≤ netDepth (gH x).numLits) :
    ∀ lam : Tuple ↥(gLam x)
      (S₁ :: Bs).length,
      ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ x.2.length :=
  fun lam => gate_cap_left hg hL hlen lam

/-- `hSR` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gate-cap-lift-right"
  (statement := /-- \textbf{Lifting step: the right half at the parent's direction.}
    Under the hypotheses of `uni:gate-cap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSR` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=|\mathit{pad}|$. -/)]
theorem gate_cap_lift_right {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) (S₁ : Finset (gBit x))
    (Bs : List (Finset (gBit x)))
    (hlen : Bs.length + 1 ≤ netDepth (gH x).numLits) :
    ∀ lam : Tuple ↥(gLam x)
      (S₁ :: Bs).length,
      ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ x.2.length :=
  fun lam => gate_cap_right hg hL hlen lam

/-- `hSL'` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gate-cap-lift-left-own"
  (statement := /-- \textbf{Lifting step: the left half at its own direction.}
    Under the hypotheses of `uni:gate-cap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSL'` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=|\mathit{pad}|$. -/)]
theorem gate_cap_lift_left_own {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) (S₁ : Finset (gBit x))
    (Bs : List (Finset (gBit x)))
    (hlen : Bs.length + 1 ≤ netDepth (gH x).numLits) :
    ∀ lam : Tuple ↥(gLam x)
      (S₁ :: Bs).length,
      ((gA x).tupleRecords
        (dirOf (gA x) fun p => (Tuple.left lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ x.2.length :=
  fun lam => gate_cap_own hg hL (Nat.le_of_succ_le hlen) (Tuple.left lam)

/-- `hSR'` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gate-cap-lift-right-own"
  (statement := /-- \textbf{Lifting step: the right half at its own direction.}
    Under the hypotheses of `uni:gate-cap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSR'` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=|\mathit{pad}|$. -/)]
theorem gate_cap_lift_right_own {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) (S₁ : Finset (gBit x))
    (Bs : List (Finset (gBit x)))
    (hlen : Bs.length + 1 ≤ netDepth (gH x).numLits) :
    ∀ lam : Tuple ↥(gLam x)
      (S₁ :: Bs).length,
      ((gA x).tupleRecords
        (dirOf (gA x) fun p => (Tuple.right lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ x.2.length :=
  fun lam => gate_cap_own hg hL (Nat.le_of_succ_le hlen) (Tuple.right lam)

/-- `hcapC` of `LiftU.P.lift.gen_polyTime_block`: every child at its own direction. -/
@[blueprint "uni:gate-cap-lift-child"
  (statement := /-- \textbf{Lifting step: the children.} Under the hypotheses of
    `uni:gate-cap-own` and for blocks $\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: for every
    tuple $\boldsymbol\mu$ of $2^{|\mathbf{Bs}|}$ indices of the sharp index set,
    $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\mu),\boldsymbol\mu)|\le|\mathit{pad}|$: the hypothesis
    `hcapC` of `uni:ldata-lift-gen-poly-time-block` with $S_c:=|\mathit{pad}|$. -/)]
theorem gate_cap_lift_child {x : GateIn} (hg : gateOk x = true)
    (hL : netThreshold ≤ (gH x).numLits) (Bs : List (Finset (gBit x)))
    (hlen : Bs.length + 1 ≤ netDepth (gH x).numLits) :
    ∀ mu : Tuple ↥(gLam x)
      Bs.length,
      ((gA x).tupleRecords (dirOf (gA x) fun p => (mu p).1)
        fun p => (mu p).1).card ≤ x.2.length :=
  fun mu => gate_cap_own hg hL (Nat.le_of_succ_le hlen) mu

end GateLiteral

/-! ## The three caps of the network certificate (`Certified.L.networkLift.gen_polyTime_block`) -/

/-- `hSo` of `Certified.L.networkLift.gen_polyTime_block` with `S := |pad|`. -/
@[blueprint "uni:gate-net-hso"
  (statement := /-- \textbf{The orbit cap of the network certificate.} At a large input that
    passes the gate: every orbit has at most $|\mathit{pad}|$ records of an index $\lambda$ of
    the sharp index set in the direction $\mathrm{dirOf}(\lambda)$: the hypothesis `hSo` of
    the network certificate (`LevelsCert.lean`) with $S:=|\mathit{pad}|$. -/)]
theorem gate_net_hSo {x : GateIn} (hg : gateOk x = true) (hL : netThreshold ≤ (gH x).numLits) :
    ∀ (lam : ↥(gLam x)) (ω : (gA x).Orbit),
      (orbitRecs (ω.signature.dirIndex (dirOf (gA x) fun p => (Tuple.single lam p).1))
        (lam.1 ω)).card ≤ x.2.length :=
  gate_cap_orbit hg hL fun lam => dirOf (gA x) fun p => (lam p).1

/-- `hS` of `Certified.L.networkLift.gen_polyTime_block` with `S := |pad|`. -/
@[blueprint "uni:gate-net-hs"
  (statement := /-- \textbf{The tuple cap of the network certificate.} At a large input that
    passes the gate: for every $k\le r(M)$ and every tuple $\boldsymbol\lambda$ of length
    $2^k$, $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\lambda),\boldsymbol\lambda)|\le
    |\mathit{pad}|$: the hypothesis `hS` of the network certificate. -/)]
theorem gate_net_hS {x : GateIn} (hg : gateOk x = true) (hL : netThreshold ≤ (gH x).numLits) :
    ∀ (k : ℕ) (lam : Tuple ↥(gLam x) k), k ≤ netDepth (gH x).numLits →
      ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1) fun p => (lam p).1).card
        ≤ x.2.length :=
  fun _ lam hk => gate_cap_own hg hL hk lam

/-- `hH` of `Certified.L.networkLift.gen_polyTime_block` with `S := |pad|`. -/
@[blueprint "uni:gate-net-hh"
  (statement := /-- \textbf{The cap of the halves of the network certificate.} At a large
    input that passes the gate: for every $k+1\le r(M)$ and every tuple
    $\boldsymbol\lambda$ of length $2^{k+1}$, both halves have at most $|\mathit{pad}|$
    records in the direction $\mathrm{dirOf}(\boldsymbol\lambda)$: the hypothesis `hH` of
    the network certificate. -/)]
theorem gate_net_hH {x : GateIn} (hg : gateOk x = true) (hL : netThreshold ≤ (gH x).numLits) :
    ∀ (k : ℕ) (lam : Tuple ↥(gLam x) (k + 1)), k + 1 ≤ netDepth (gH x).numLits →
      ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
          fun p => (Tuple.left lam p).1).card ≤ x.2.length ∧
        ((gA x).tupleRecords (dirOf (gA x) fun p => (lam p).1)
          fun p => (Tuple.right lam p).1).card ≤ x.2.length :=
  fun _ lam hk => ⟨gate_cap_left hg hL hk lam, gate_cap_right hg hL hk lam⟩

/-! ## Threshold ⇒ gate -/

/-- The constant of the threshold that implies the gate. -/
@[blueprint "uni:gate-const"
  (statement := /-- The constant of the gate for CNFs of width at most $w$:
    $c_1(w):=2550\,w\,(20w+1)+5w+6$ (the block pad $2^{5(c+1)b}$ of the gate has the exponent
    $5(20w+1)\cdot102\cdot5w\,\mathrm{spe}(m)$). -/)]
def gateConst (w : ℕ) : ℕ := 2550 * w * (20 * w + 1) + 5 * w + 6

@[blueprint "uni:gate-const-ge"
  (statement := /-- $c_0(w)\le c_1(w)$, $2550\,w(20w+1)\le c_1(w)$ and $5w+6\le c_1(w)$. -/)]
theorem le_gateConst (w : ℕ) : thrConst w ≤ gateConst w ∧
    2550 * w * (20 * w + 1) ≤ gateConst w ∧ 5 * w + 6 ≤ gateConst w := by
  unfold thrConst gateConst
  refine ⟨?_, by omega, by omega⟩
  have : 2040 * w * (20 * w + 1) ≤ 2550 * w * (20 * w + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  omega

/-- **Threshold ⇒ gate**, explicit constant. -/
@[blueprint "uni:gate-ok-of-threshold-explicit"
  (statement := /-- \textbf{The threshold implies the gate.} Let $H$ be a CNF on $m$ variables
    of width at most $w$ with at most five occurrences per variable. If $c\ge c_1(w)$ and
    $2^{c\,\mathrm{spe}(m)}(|H|+2)^c\le2^e$, then the input $((m,H),\mathit{pad}_e)$ passes the
    gate. -/)]
theorem gateOk_of_threshold_le {w c m : ℕ} (hc : gateConst w ≤ c) (H : CNF m)
    (hw : H.width ≤ w) (ho : H.maxOcc ≤ 5) (e : ℕ)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c
      ≤ ((2 ^ e : ℕ) : ℝ)) :
    gateOk ((m, H.erase), PaddedDescent.pad e) = true := by
  obtain ⟨h0, h1, h2⟩ := le_gateConst w
  have hc0 : thrConst w ≤ c := h0.trans hc
  have hH : gH ((m, H.erase), PaddedDescent.pad e) = H := normCNF_erase H
  rw [gateOk_iff, hH, PaddedDescent.length_pad]
  have hL2 : 2 ≤ H.encLength + 2 := by omega
  refine ⟨ho, ?_, fun hM => ⟨?_, two_pow_atlas_le_of_threshold hc0 H hP⟩, fun hM => ?_⟩
  · /- Step 1: the width pad, degree `5 w`. -/
    refine le_of_threshold (a := 0) (n := 0) (k := w * 5) ?_ (by simp) (Nat.zero_le _)
      (le_trans (by omega) (h2.trans hc)) hP
    rw [pow_zero, one_mul]
    exact (Nat.pow_le_pow_left hL2 _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hw))
  · /- Step 2: the block pad of the gate, exponent `2550 w (20 w + 1)`. -/
    refine le_of_threshold (a := 2550 * w * (20 * w + 1)) (k := 0)
      (n := 5 * (4 * (H.width * 5) + 1) * netBlock H.numLits) (by simp) ?_
      (h1.trans hc) (Nat.zero_le _) hP
    have hb := netBlock_le_sparseExponent H.numLits
    have hs := sparseExponent_numLits_le H hw ho
    have he := sparseExponent_nonneg H.numLits
    have hw' : (H.width : ℝ) ≤ w := by exact_mod_cast hw
    push_cast at hs ⊢
    calc (5 * (4 * ((H.width : ℝ) * 5) + 1) * (netBlock H.numLits : ℝ))
        ≤ 5 * (4 * ((w : ℝ) * 5) + 1) * (102 * sparseExponent H.numLits) := by
          gcongr
      _ ≤ 5 * (4 * ((w : ℝ) * 5) + 1) * (102 * (5 * (w : ℝ) * sparseExponent m)) := by
          gcongr
      _ = 2550 * (w : ℝ) * (20 * (w : ℝ) + 1) * sparseExponent m := by ring
  · /- Step 3: the small branch, `2 M ≤ 30 spe(M) ≤ 150 w spe(m)`. -/
    have h30 := natCast_le_sparseExponent_of_lt_threshold (not_le.1 hM)
    clear hM
    have h150 : 150 * w ≤ 2550 * w * (20 * w + 1) :=
      calc 150 * w ≤ 2550 * w := by omega
        _ ≤ 2550 * w * (20 * w + 1) := Nat.le_mul_of_pos_right _ (by omega)
    refine le_of_threshold (a := 150 * w) (k := 0) (n := 2 * H.numLits) (by simp) ?_
      (le_trans h150 (h1.trans hc)) (Nat.zero_le _) hP
    have hs := sparseExponent_numLits_le H hw ho
    push_cast at hs ⊢
    nlinarith [sparseExponent_nonneg H.numLits]

/-- **Threshold ⇒ gate**, in the form of the specification chain. -/
@[blueprint "uni:gate-ok-of-threshold"
  (statement := /-- For every $w$ there is $c_0$ such that for every $c\ge c_0$, every CNF $H$
    on $m$ variables of width at most $w$ with at most five occurrences per variable and every
    $e$ with $2^{c\,\mathrm{spe}(m)}(|H|+2)^c\le2^e$, the input $((m,H),\mathit{pad}_e)$
    passes the gate ($c_0=c_1(w)$). -/)]
theorem gateOk_of_threshold (w : ℕ) : ∃ c₀ : ℕ, ∀ c, c₀ ≤ c → ∀ (m : ℕ) (H : CNF m),
    H.width ≤ w → H.maxOcc ≤ 5 → ∀ e : ℕ,
    (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ ((2 ^ e : ℕ) : ℝ) →
      gateOk ((m, H.erase), PaddedDescent.pad e) = true :=
  ⟨gateConst w, fun _ hc _ H hw ho e hP => gateOk_of_threshold_le hc H hw ho e hP⟩

end Gate

end Uniform

end TC0SubExp
