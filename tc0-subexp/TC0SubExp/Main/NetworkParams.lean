import TC0SubExp.Main.NetworkParamsArith
import TC0SubExp.Tuple.Cost

/-!
# The semantic parameter arithmetic of `thm:network`

The resource analysis of the proof of Theorem `thm:network` of the paper, for the semantic
objects of the library (no certificates): with the paper's parameters
`L = 2^⌈log₂ log₂ (M+4)⌉`, `d = ⌊log₂ M / (3 log₂ L)⌋`, `r = max 1 ⌊(1/8) log₂ d⌋`,
`b = ⌈2M/r⌉`, the total charge `S` of all the block-product representations of the square
lifting satisfies `S ^ a · 2 ^ (a b) ≤ 2 ^ (C · M / log₂ log₂ (M + 4))` for `M ≥ 2 ^ 2 ^ 14`.

* `Atlas.Atlas.liftCharge_term_le`: one tuple length, in natural numbers:
  `|Λ|^T · 3 · SB(c, k, J_k) ≤ 2^P · ∑_{j ≤ J_k} C(T N, j) 2^j`;
* `Atlas.Atlas.liftCharge_le`: `S ≤ 2^{9 (c+1) M / r}` for admissible parameters;
* `Atlas.Atlas.liftCharge_pow_mul_le`: `S^a · 2^{a ⌈2M/r⌉} ≤ 2^{408 a (c+1) M / log₂ log₂ (M+4)}`;
* `exists_balanced_blocks`: a partition of a finite type into `r` blocks of at most
  `⌈|X| / r⌉` elements;
* `Network.lift_levels_charge`: the levels of the square lifting are flat sums of
  representations whose total size is at most the charge;
* `network_sem` (`thm:network-sem`): the statement for a network of maximum degree `≤ Δ`;
* `network_sem_levels`: the same with the flat sums of all levels and their total size.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Atlas

namespace Atlas

open Kernel Lift

variable {U V E : Type*} {G : Bigraph U V E} {d ℓ : ℕ} [Fintype E]

@[blueprint "aux:netparams-charge-term"
  (statement := /-- \textbf{The charge of one tuple length.} Let the parameters
    $(M;\ell,d,r)$ be admissible, the atlas (words in $[L]^d$, $L=2^\ell$, $N$ cells,
    $\#\mathrm{orb}$ orbits) bounded with the constant $c$, $M^+=M+cK^2$,
    $\beta=\lfloor2M^+/L\rfloor$ and $n=\lfloor\log_2M\rfloor$. For every depth $k\le r$
    ($T=2^k$, $J_k=\lfloor2TN/\sqrt d\rfloor$):
    $$|\Lambda|^{T}\cdot3\cdot\mathrm{SB}(c,k,J_k)\le
      2^{\,2E_{\mathrm{orb}}+\ell+\beta+c+2n+5}\cdot\sum_{j\le J_k}\binom{TN}j2^j,
      \qquad E_{\mathrm{orb}}=2^r\,\#\mathrm{orb}\,(d^2+3d).$$
    (The factors: $|\Lambda|^T\le2^{E_{\mathrm{orb}}}$, the allocations
    $\le2^{E_{\mathrm{orb}}}$, the tables $1+L2^\beta\le2^{\ell+\beta+1}$, the width
    $\le(c+1)M^2\le2^{c+2n+2}$, and $3\le2^2$.) -/)]
theorem liftCharge_term_le (A : Atlas G d (2 ^ ℓ)) {c r : ℕ} (hA : A.Bounded c)
    (h : NetAdmissible (Fintype.card E) ℓ d r) (k : ℕ) (hk : k ≤ r) :
    (A.globalIndex A.sharpCut).card ^ 2 ^ k * (3 * A.tupleSizeBound c k (A.goodBudget k))
      ≤ 2 ^ (2 * (2 ^ r * A.numOrbits * (d ^ 2 + 3 * d)) + ℓ + 2 * A.wiresPad c / 2 ^ ℓ + c
            + 2 * Nat.log 2 (Fintype.card E) + 5)
        * ∑ j ∈ Finset.range (A.goodBudget k + 1), (2 ^ k * A.numCells).choose j * 2 ^ j := by
  have hk2 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hk
  /- Step 1: the number of tuples, $|\Lambda|^{2^k}\le2^{E_{\mathrm{orb}}}$. -/
  have hΛ : (A.globalIndex A.sharpCut).card ^ 2 ^ k
      ≤ 2 ^ (2 ^ r * A.numOrbits * (d ^ 2 + 3 * d)) := by
    calc (A.globalIndex A.sharpCut).card ^ 2 ^ k
        ≤ (2 ^ (A.numOrbits * (d ^ 2 + 3 * d))) ^ 2 ^ k :=
          Nat.pow_le_pow_left A.card_globalIndex_sharp_le _
      _ = 2 ^ (A.numOrbits * (d ^ 2 + 3 * d) * 2 ^ k) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 ^ r * A.numOrbits * (d ^ 2 + 3 * d)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          calc A.numOrbits * (d ^ 2 + 3 * d) * 2 ^ k
              ≤ A.numOrbits * (d ^ 2 + 3 * d) * 2 ^ r := Nat.mul_le_mul_left _ hk2
            _ = 2 ^ r * A.numOrbits * (d ^ 2 + 3 * d) := by ring
  /- Step 2: the four factors of the size bound. -/
  have hF1 : 2 ^ (2 ^ k * A.numOrbits * (d ^ 2 + 3 * d))
      ≤ 2 ^ (2 ^ r * A.numOrbits * (d ^ 2 + 3 * d)) :=
    Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk2))
  have hF3 := netparams_table_le ℓ (2 * A.wiresPad c / 2 ^ ℓ)
  have hβ : 2 * A.wiresPad c / 2 ^ ℓ ≤ 2 * (Fintype.card E + c * ((2 ^ ℓ) ^ d) ^ 2) :=
    Nat.div_le_self _ _
  have hF4 := h.width_le c k (2 * A.wiresPad c / 2 ^ ℓ) A.numCells hk hβ hA.numCells_le
  have hF4' := hF4.1.trans hF4.2
  /- Step 3: multiply, with $3\le2^2$. -/
  unfold tupleSizeBound
  refine le_trans (Nat.mul_le_mul hΛ (Nat.mul_le_mul (by norm_num : 3 ≤ 2 ^ 2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hF1) hF3) hF4'))) (le_of_eq ?_)
  ring

@[blueprint "aux:netparams-charge-le"
  (statement := /-- \textbf{The charge is $2^{O(M/r)}$.} Let the parameters $(M;\ell,d,r)$
    be admissible and the atlas (words in $[L]^d$, $L=2^\ell$) bounded with the constant
    $c$. Then the total charge of the square lifting of depth $r$ satisfies
    $$S=\sum_{i=0}^{r}|\Lambda|^{T_i}\cdot3\cdot\mathrm{SB}(c,r-i,J_{r-i})
      \ \le\ 2^{\,9(c+1)M/r}.$$
    The exponent is the sum of $2E_{\mathrm{orb}}\le2M^+/r$ (tuples and allocations),
    $4N/r$ (crossing rows and pins), $\beta\le2M^+/r$ (tables) and the lower-order terms
    $r+\ell+c+2n+5\le(c+1)M/r$, with $N\le M^+\le(c+1)M$. -/)]
theorem liftCharge_le (A : Atlas G d (2 ^ ℓ)) {c r : ℕ} (hA : A.Bounded c)
    (h : NetAdmissible (Fintype.card E) ℓ d r) :
    (A.liftCharge c r : ℝ)
      ≤ (2 : ℝ) ^ (9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast h.depth_pos
  have hd := h.dim_pos
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 * (2 ^ r * A.numOrbits * (d ^ 2 + 3 * d)) + ℓ
      + 2 * A.wiresPad c / 2 ^ ℓ + c + 2 * Nat.log 2 (Fintype.card E) + 5 := ⟨_, rfl⟩
  have key : ∀ (X F : ℕ) (y : ℝ), X ≤ 2 ^ P * F → (F : ℝ) ≤ y → (X : ℝ) ≤ (2 : ℝ) ^ P * y := by
    intro X F y h1 h2
    calc (X : ℝ) ≤ ((2 ^ P * F : ℕ) : ℝ) := Nat.cast_le.2 h1
      _ = (2 : ℝ) ^ P * (F : ℝ) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ P * y := mul_le_mul_of_nonneg_left h2 (by positivity)
  /- Step 1: every term is at most $2^P\cdot2^{4N/r}$, by the closed form of the binomial
  sum in a good direction and the crossing inequality. -/
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (((A.globalIndex A.sharpCut).card ^ 2 ^ (r - i)
          * (3 * A.tupleSizeBound c (r - i) (A.goodBudget (r - i))) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ P * (2 : ℝ) ^ (4 * (A.numCells : ℝ) / r) := by
    intro i _
    have h1 := A.liftCharge_term_le hA h (r - i) (Nat.sub_le r i)
    rw [← hP] at h1
    have h2 : ((∑ j ∈ Finset.range (A.goodBudget (r - i) + 1),
          (2 ^ (r - i) * A.numCells).choose j * 2 ^ j : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (4 * (A.numCells : ℝ) / r) := by
      have h3 := sum_choose_mul_two_pow_le (2 ^ (r - i) * A.numCells) d hd
      unfold goodBudget
      exact h3.trans (h.crossing_le (r - i) A.numCells (Nat.sub_le r i))
    exact key _ _ _ h1 h2
  /- Step 2: the sum over the $r+1\le2^r$ levels. -/
  have hsum : (A.liftCharge c r : ℝ)
      ≤ ((r : ℝ) + 1) * ((2 : ℝ) ^ P * (2 : ℝ) ^ (4 * (A.numCells : ℝ) / r)) := by
    unfold liftCharge
    rw [Nat.cast_sum]
    have h1 := Finset.sum_le_card_nsmul _ _ _ hterm
    simpa only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h1
  have hlev : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by
    have h1 : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
    exact_mod_cast h1
  /- Step 3: the exponent, $r\,(r+P)+4N\le9(c+1)M$. -/
  have hnat := h.exponent_le c (2 ^ r * A.numOrbits * (d ^ 2 + 3 * d))
    (2 * A.wiresPad c / 2 ^ ℓ) A.numCells
    (h.orbit_exponent_le c A.numOrbits hA.numOrbits_le)
    (Nat.mul_div_le (2 * A.wiresPad c) (2 ^ ℓ)) hA.numCells_le
  rw [← hP] at hnat
  have hnat' : ((r * (r + P) + 4 * A.numCells : ℕ) : ℝ)
      ≤ ((9 * (c + 1) * Fintype.card E : ℕ) : ℝ) := Nat.cast_le.2 hnat
  have hexp : ((r + P : ℕ) : ℝ) + 4 * (A.numCells : ℝ) / r
      ≤ 9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r := by
    rw [le_div_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
    push_cast at hnat' ⊢
    linarith
  calc (A.liftCharge c r : ℝ)
      ≤ ((r : ℝ) + 1) * ((2 : ℝ) ^ P * (2 : ℝ) ^ (4 * (A.numCells : ℝ) / r)) := hsum
    _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ P * (2 : ℝ) ^ (4 * (A.numCells : ℝ) / r)) :=
        mul_le_mul_of_nonneg_right hlev (by positivity)
    _ = (2 : ℝ) ^ (((r + P : ℕ) : ℝ) + 4 * (A.numCells : ℝ) / r) := by
        rw [Real.rpow_add two_pos, Real.rpow_natCast, pow_add, mul_assoc]
    _ ≤ (2 : ℝ) ^ (9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp

@[blueprint "aux:netparams-charge-pow"
  (statement := /-- \textbf{The charge bound for admissible parameters.} Let the
    parameters $(M;\ell,d,r)$ be admissible, the atlas (words in $[L]^d$, $L=2^\ell$)
    bounded with the constant $c$, and $b=\lceil2M/r\rceil$ the size of the descent blocks.
    For every degree $a$ of a polynomial overhead:
    $$S^a\cdot2^{a\,b}\le2^{\,408\,a\,(c+1)\,M/\log_2\log_2(M+4)} .$$
    Indeed $S\le2^{9(c+1)M/r}$, $b\le3M/r$ and
    $M/r\le34\,M/\log_2\log_2(M+4)$. -/)]
theorem liftCharge_pow_mul_le (A : Atlas G d (2 ^ ℓ)) {c r : ℕ} (hA : A.Bounded c)
    (h : NetAdmissible (Fintype.card E) ℓ d r) (a : ℕ) :
    (A.liftCharge c r : ℝ) ^ a * 2 ^ (a * ((2 * Fintype.card E + r - 1) / r))
      ≤ (2 : ℝ) ^ (((408 * a * (c + 1) : ℕ) : ℝ) * sparseExponent (Fintype.card E)) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast h.depth_pos
  have h1 := A.liftCharge_le hA h
  have hS0 : (0 : ℝ) ≤ (A.liftCharge c r : ℝ) := Nat.cast_nonneg _
  /- Step 1: $b\le3M/r$. -/
  have hb : (((2 * Fintype.card E + r - 1) / r : ℕ) : ℝ) ≤ 3 * (Fintype.card E : ℝ) / r := by
    rw [le_div_iff₀ hr]
    have h2 : (2 * Fintype.card E + r - 1) / r * r ≤ 3 * Fintype.card E := by
      have h3 := Nat.div_mul_le_self (2 * Fintype.card E + r - 1) r
      have h4 := h.depth_le_card
      omega
    exact_mod_cast h2
  /- Step 2: $M/r\le34\,M/\log_2\log_2(M+4)$. -/
  have hQ := h.div_depth_le
  have hQ0 : (0 : ℝ) ≤ (Fintype.card E : ℝ) / r := by positivity
  have hexp : (9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r) * a
        + ((a * ((2 * Fintype.card E + r - 1) / r) : ℕ) : ℝ)
      ≤ ((408 * a * (c + 1) : ℕ) : ℝ) * sparseExponent (Fintype.card E) := by
    have e1 : (9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r) * a
          + ((a * ((2 * Fintype.card E + r - 1) / r) : ℕ) : ℝ)
        ≤ 12 * (a : ℝ) * ((c : ℝ) + 1) * ((Fintype.card E : ℝ) / r) := by
      have e2 : ((a * ((2 * Fintype.card E + r - 1) / r) : ℕ) : ℝ)
          ≤ (a : ℝ) * (3 * ((Fintype.card E : ℝ) / r)) := by
        rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (hb.trans (le_of_eq ?_)) (Nat.cast_nonneg a)
        ring
      have e3 : (0 : ℝ) ≤ (a : ℝ) * (c : ℝ) * ((Fintype.card E : ℝ) / r) := by positivity
      have e4 : (9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r) * a
          = 9 * (a : ℝ) * ((c : ℝ) + 1) * ((Fintype.card E : ℝ) / r) := by ring
      rw [e4]
      nlinarith
    have e5 : 12 * (a : ℝ) * ((c : ℝ) + 1) * ((Fintype.card E : ℝ) / r)
        ≤ 12 * (a : ℝ) * ((c : ℝ) + 1) * (34 * sparseExponent (Fintype.card E)) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    refine (e1.trans e5).trans (le_of_eq ?_)
    push_cast
    ring
  /- Step 3: $S^a2^{ab}\le2^{a\cdot9(c+1)M/r+ab}$. -/
  calc (A.liftCharge c r : ℝ) ^ a * 2 ^ (a * ((2 * Fintype.card E + r - 1) / r))
      ≤ ((2 : ℝ) ^ (9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r)) ^ a
          * 2 ^ (a * ((2 * Fintype.card E + r - 1) / r)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 h1 a) (by positivity)
    _ = (2 : ℝ) ^ ((9 * ((c : ℝ) + 1) * (Fintype.card E : ℝ) / r) * a
          + ((a * ((2 * Fintype.card E + r - 1) / r) : ℕ) : ℝ)) := by
        rw [Real.rpow_add two_pos, Real.rpow_mul two_pos.le, Real.rpow_natCast,
          Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (((408 * a * (c + 1) : ℕ) : ℝ) * sparseExponent (Fintype.card E)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp

end Atlas

end Atlas

/-! ## The descent partition -/

@[blueprint "aux:netparams-balanced-blocks"
  (statement := /-- \textbf{Equal-size descent blocks.} For every finite set $X$ of
    variables and every $r\ge1$ there is an ordered partition
    $\mathrm{blk}:X\to\{0,\dots,r-1\}$ all of whose blocks have at most
    $\lceil|X|/r\rceil=\lfloor(|X|+r-1)/r\rfloor$ elements (enumerate $X$ and take the
    residues modulo $r$). -/)]
theorem exists_balanced_blocks (X : Type*) [Fintype X] {r : ℕ} (hr : 0 < r) :
    ∃ blk : X → Fin r,
      ∀ S ∈ Lift.descentBlocks blk, S.card ≤ (Fintype.card X + r - 1) / r := by
  have hB : Fintype.card X ≤ (Fintype.card X + r - 1) / r * r := by
    have h1 := Nat.lt_mul_div_succ (Fintype.card X + r - 1) hr
    rw [Nat.mul_succ] at h1
    rw [mul_comm]
    omega
  refine ⟨fun x => ⟨(Fintype.equivFin X x : ℕ) % r, Nat.mod_lt _ hr⟩, fun S hS => ?_⟩
  unfold Lift.descentBlocks at hS
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hS
  /- The block of the residue $j$ is mapped injectively into $\{0,\dots,B-1\}$ by the
  quotient by $r$. -/
  refine le_trans (Finset.card_le_card_of_injOn (fun x => (Fintype.equivFin X x : ℕ) / r)
    ?_ ?_) (le_of_eq (Finset.card_range _))
  · intro x _
    rw [Finset.coe_range, Set.mem_Iio, Nat.div_lt_iff_lt_mul hr]
    exact lt_of_lt_of_le (Fintype.equivFin X x).isLt hB
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hx' : (Fintype.equivFin X x : ℕ) % r = j := congrArg Fin.val hx.2
    have hy' : (Fintype.equivFin X y : ℕ) % r = j := congrArg Fin.val hy.2
    have hxy' : (Fintype.equivFin X x : ℕ) / r = (Fintype.equivFin X y : ℕ) / r := hxy
    have h3 : (Fintype.equivFin X x : ℕ) = Fintype.equivFin X y := by
      rw [← Nat.div_add_mod (Fintype.equivFin X x : ℕ) r,
        ← Nat.div_add_mod (Fintype.equivFin X y : ℕ) r, hx', hy', hxy']
    exact (Fintype.equivFin X).injective (Fin.ext h3)

/-! ## The network -/

namespace Network

open Kernel Atlas Lift

variable {U V E : Type*} {d L : ℕ} [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype U] [Fintype V] [DecidableEq E] in
@[blueprint "aux:netparams-charge-levels"
  (statement := /-- \textbf{The charge, level by level.} For descent blocks
    $B_1,\dots,B_r$ (level $i$ has the blocks $B_{i+1},\dots,B_r$ and the tuples
    $\Lambda^{T_i}$, $T_i=2^{r-i}$):
    $$S=\sum_{i=0}^{r}\bigl|\Lambda^{T_i}\bigr|\cdot3\cdot\mathrm{SB}(c,r-i,J_{r-i}),$$
    in the indexing of \texttt{aux:tuple-lift-level} (lengths of the suffixes of the list
    of blocks). -/)]
theorem liftCharge_eq_sum_levels {G : Atlas.Bigraph U V E} (A : Atlas.Atlas G d L) (c : ℕ)
    (Bs : List (Finset (E ⊕ E))) :
    A.liftCharge c Bs.length
      = ∑ i ∈ Finset.range (Bs.length + 1),
          Fintype.card (Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length)
            * (3 * A.tupleSizeBound c (Bs.drop i).length
                (A.goodBudget (Bs.drop i).length)) := by
  unfold Atlas.Atlas.liftCharge
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Tuple.card, List.length_drop, Fintype.card_coe]

@[blueprint "aux:netparams-levels-charge"
  (statement := /-- \textbf{The representations of all levels are charged.} Let the atlas
    (words in $[L]^d$, $d\ge1$) be bounded with the constant $c$, $\Lambda$ the sharp index
    set, $\pi$ a family of adapted permutations and $B_1,\dots,B_r$ descent blocks. There
    is a choice $\boldsymbol\lambda\mapsto s_i(\boldsymbol\lambda)$ of a direction for every
    tuple of every level $0\le i\le r$ such that
    \begin{enumerate}
    \item $H_i(\xi)=\sum_{\boldsymbol\lambda\in\Lambda^{T_i}}
      \mathrm{eval}\,R_{s_i(\boldsymbol\lambda)}(\boldsymbol\lambda)(\xi)$ for every $\xi$;
    \item the direction is good: the read budget of $\boldsymbol\lambda$ in the direction
      $s_i(\boldsymbol\lambda)$ is at most $J_{r-i}=\lfloor2T_iN/\sqrt d\rfloor$, so the
      two halves of the tuple have the same budget in that direction
      (\texttt{lem:tuple-direction});
    \item every representation has size at most $\mathrm{SB}(c,r-i,J_{r-i})$;
    \item three times the total size of all these representations is at most the charge
      $S$ (the factor $3$ is the room for the representations of the two halves of every
      tuple in the direction of the tuple, each of size at most
      $\mathrm{SB}(c,r-i,J_{r-i})$).
    \end{enumerate} -/)]
theorem lift_levels_charge (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) {c : ℕ}
    (hA : A.Bounded c) (hd : 0 < d)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (Bs : List (Finset (E ⊕ E))) :
    ∃ dir : (i : ℕ) → Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length → Fin d,
      (∀ i ξ, liftLevel N.target Bs i ξ
        = ∑ lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length,
            (N.tupleRep A π (dir i lam) (Bs.drop i) (fun p => (lam p).1)).eval ξ) ∧
      (∀ i (lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length),
        readBudget A.readVec (fun p => (lam p).1) (dir i lam)
          ≤ A.goodBudget (Bs.drop i).length) ∧
      (∀ i (lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length),
        (N.tupleRep A π (dir i lam) (Bs.drop i) (fun p => (lam p).1)).size
          ≤ A.tupleSizeBound c (Bs.drop i).length (A.goodBudget (Bs.drop i).length)) ∧
      3 * ∑ i ∈ Finset.range (Bs.length + 1),
          ∑ lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length,
            (N.tupleRep A π (dir i lam) (Bs.drop i) (fun p => (lam p).1)).size
        ≤ A.liftCharge c Bs.length := by
  /-- Step 1: a good direction for every tuple of every level. -/
  have hex : ∀ (i : ℕ) (lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length),
      ∃ s : Fin d, readBudget A.readVec (fun p => (lam p).1) s
        ≤ A.goodBudget (Bs.drop i).length :=
    fun i lam => exists_dir_readBudget_le_goodBudget A hd (fun p => (lam p).1)
      (fun p => (lam p).2)
  choose dir hdir using hex
  /-- Step 2: the size of every representation in its good direction. -/
  have hsize : ∀ (i : ℕ) (lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length),
      (N.tupleRep A π (dir i lam) (Bs.drop i) (fun p => (lam p).1)).size
        ≤ A.tupleSizeBound c (Bs.drop i).length (A.goodBudget (Bs.drop i).length) :=
    fun i lam => N.size_tupleRep_le_bound A hA π _ (Bs.drop i) (fun p => (lam p).1)
      (fun p => (lam p).2) _ (hdir i lam)
  refine ⟨dir, fun i ξ => ?_, hdir, hsize, ?_⟩
  · /-- Step 3: the flat sums (they hold for any choice of the directions). -/
    exact N.lift_tuple_sem A π hπ A.sharpCut (fun ω => le_refl _) Bs i (dir i) ξ
  · /-- Step 4: the total size, level by level: at most (number of tuples) times the size
    bound. -/
    rw [liftCharge_eq_sum_levels, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := Finset.sum_le_card_nsmul Finset.univ
      (fun lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length =>
        (N.tupleRep A π (dir i lam) (Bs.drop i) (fun p => (lam p).1)).size) _
      (fun lam _ => hsize i lam)
    rw [Finset.card_univ, smul_eq_mul] at h1
    calc 3 * ∑ lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length,
          (N.tupleRep A π (dir i lam) (Bs.drop i) (fun p => (lam p).1)).size
        ≤ 3 * (Fintype.card (Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length)
            * A.tupleSizeBound c (Bs.drop i).length (A.goodBudget (Bs.drop i).length)) :=
          Nat.mul_le_mul_left 3 h1
      _ = Fintype.card (Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length)
            * (3 * A.tupleSizeBound c (Bs.drop i).length
                (A.goodBudget (Bs.drop i).length)) := by ring

@[blueprint "aux:netparams-width-poly"
  (statement := /-- \textbf{The widths are polynomial in $M$.} For admissible parameters
    $(M;\ell,d,r)$ and an atlas bounded with the constant $c$: in every direction, for
    every list of at most $r$ descent blocks and every tuple, the width of the
    representation of the tuple contraction is at most $(c+1)M^2$. (All the integers of
    the representations of the lifting have polynomially many bits.) -/)]
theorem width_tupleRep_le_sq (N : Network U V E) {ℓ r : ℕ}
    (A : Atlas.Atlas N.toBigraph d (2 ^ ℓ)) {c : ℕ} (hA : A.Bounded c)
    (h : NetAdmissible (Fintype.card E) ℓ d r)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (hBs : Bs.length ≤ r) (lam : Tuple A.Index Bs.length) :
    (N.tupleRep A π s Bs lam).width ≤ (c + 1) * Fintype.card E ^ 2 := by
  have h1 := N.width_tupleRep_le_bound A hA π s Bs lam
  have h2 := (h.width_le c Bs.length (2 * A.wiresPad c / 2 ^ ℓ) A.numCells hBs
    (Nat.div_le_self _ _) hA.numCells_le).1
  exact le_trans h1 (le_trans (Nat.le_succ _) h2)

@[blueprint "aux:netparams-lift-values"
  (statement := /-- \textbf{The lifted functions of a network with the parameters of the
    paper.} Let $M\ge M_0$ and let $B_1,\dots,B_r$ be the descent blocks of an ordered
    partition of the $2M$ endpoint bits into $r=r(M)$ blocks of at most $b=b(M)$ bits. For
    the square-lifted functions $H_i$ of $P=\Phi W$, every level $i$ and every $\xi$:
    \begin{enumerate}
    \item $0\le H_i(\xi)\le2^{\,b(2^{r-i}-1)}\le2^{M^2}$: the lifted values have at most
      $M^2+1$ bits;
    \item $H_0(\xi)=0$ if and only if $P\equiv0$ (the network is unsatisfiable): $H_0$ is
      a constant.
    \end{enumerate} -/)]
theorem liftLevel_values_of_threshold (N : Network U V E)
    (hM : netThreshold ≤ Fintype.card E) (blk : E ⊕ E → Fin (netDepth (Fintype.card E)))
    (hblk : ∀ S ∈ descentBlocks blk, S.card ≤ netBlock (Fintype.card E)) (i : ℕ)
    (ξ : E ⊕ E → Bool) :
    0 ≤ liftLevel N.target (descentBlocks blk) i ξ ∧
    liftLevel N.target (descentBlocks blk) i ξ ≤ 2 ^ (Fintype.card E ^ 2) ∧
    (liftLevel N.target (descentBlocks blk) 0 ξ = 0 ↔ ∀ y, N.target y = 0) := by
  have hP : ∀ y, N.target y = 0 ∨ N.target y = 1 := fun y => by
    rw [N.target_eq_ite]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨h0, -, h1, h2⟩ := liftLevel_values hP (descentBlocks blk) hblk i ξ
  rw [length_descentBlocks] at h1 h2
  refine ⟨h0, h1.trans ?_, liftLevel_zero_descentBlocks N.target blk ξ⟩
  have h3 : 2 ^ (netDepth (Fintype.card E) - i) - 1 ≤ 2 ^ netDepth (Fintype.card E) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) 1
  have h4 := netBlock_mul_two_pow_le hM
  exact pow_le_pow_right₀ (by norm_num)
    (h2.trans ((Nat.mul_le_mul_left _ h3).trans h4))

end Network

/-! ## The semantic network theorem -/

open Kernel Atlas Lift in
@[blueprint "thm:network-sem"
  (statement := /-- \textbf{Bounded-degree Boolean incidence CSP, semantic parameter
    arithmetic} (the resource analysis of Theorem \texttt{thm:network}). Let $\Delta$ be a
    degree bound. For every Boolean incidence network of maximum degree at most $\Delta$
    with $M\ge M_0=2^{2^{14}}$ wires, take the parameters of the paper,
    $$\ell=\lceil\log_2\log_2(M+4)\rceil,\quad L=2^\ell,\quad
      d=\Bigl\lfloor\frac{\log_2M}{3\,\ell}\Bigr\rfloor,\quad
      r=\max\bigl(1,\lfloor\tfrac18\log_2d\rfloor\bigr),\quad
      b=\Bigl\lceil\frac{2M}{r}\Bigr\rceil .$$
    Then $d\ge1$, $r\ge1$, and there are an atlas with words in $[L]^d$, bounded with the
    constant $c=4\Delta$, and an ordered partition of the $2M$ endpoint bits into $r$
    descent blocks of at most $b$ bits, such that the total charge of the square lifting
    $$S=\sum_{i=0}^{r}|\Lambda|^{T_i}\cdot3\cdot\mathrm{SB}(c,r-i,J_{r-i}),\qquad
      T_i=2^{r-i},\quad J_k=\lfloor2\cdot2^kN/\sqrt d\rfloor,$$
    (every tuple of every level with its representation and the representations of its two
    halves in its good direction) satisfies, for every degree $a$ of a polynomial overhead,
    $$S^a\cdot2^{a\,b}\ \le\ 2^{\,C\,M/\log_2\log_2(M+4)},\qquad C=408\,a\,(4\Delta+1).$$
    The threshold $M_0$ does not depend on $\Delta$ and $a$. The contributions to the
    exponent of $S$ are $2TM^+\eta^d(d^2+3d)\le2M^+/r$ (number of tuples and allocations),
    $(2TN/\sqrt d)\log_2(e\sqrt d)\le4N/r$ (crossing rows and pins), $2M^+/L\le2M^+/r$
    (tables) and $O(\log M)$ (widths, levels); the descent blocks contribute
    $b\le3M/r$, and $r\ge\log_2\log_2(M+4)/34$. -/)]
theorem network_sem (Δ : ℕ) {U V E : Type*} [Finite U] [Finite V] [Fintype E]
    [DecidableEq U] [DecidableEq V] (N : Network U V E) (hΔ : N.MaxDegLE Δ)
    (hM : netThreshold ≤ Fintype.card E) :
    ∃ (A : Atlas.Atlas N.toBigraph (netDim (Fintype.card E)) (2 ^ netEll (Fintype.card E)))
      (blk : E ⊕ E → Fin (netDepth (Fintype.card E))),
      0 < netDim (Fintype.card E) ∧ 0 < netDepth (Fintype.card E) ∧
      A.Bounded (4 * Δ) ∧
      (∀ S ∈ descentBlocks blk, S.card ≤ netBlock (Fintype.card E)) ∧
      ∀ a : ℕ, (A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℝ) ^ a
          * 2 ^ (a * netBlock (Fintype.card E))
        ≤ (2 : ℝ) ^ ((netConst Δ a : ℝ) * sparseExponent (Fintype.card E)) := by
  /-- Step 1: the parameters of the paper are admissible for $M\ge2^{2^{14}}$:
  $d\ge256$, $T^8\le d$, $K^2\le M$, $r\le L$ and $\log_2\log_2(M+4)\le\ell\le34r$. -/
  have hadm := netAdmissible_of_threshold_le hM
  /-- Step 2: the atlas of Theorem \texttt{thm:atlasinput}, bounded with $c=4\Delta$. -/
  obtain ⟨A, hA⟩ := Atlas.exists_atlas N.toBigraph Δ (netDim (Fintype.card E))
    (netEll (Fintype.card E)) hΔ
  /-- Step 3: the $2M$ endpoint bits in $r$ blocks of at most $\lceil2M/r\rceil$ bits. -/
  obtain ⟨blk, hblk⟩ := exists_balanced_blocks (E ⊕ E) (netDepth_pos (Fintype.card E))
  refine ⟨A, blk, hadm.dim_pos, hadm.depth_pos, hA, fun S hS => ?_, fun a => ?_⟩
  · have h1 := hblk S hS
    rw [Fintype.card_sum, ← two_mul] at h1
    exact h1
  · /-- Step 4: the charge bound for admissible parameters: $S\le2^{9(c+1)M/r}$,
    $b\le3M/r$ and $M/r\le34M/\log_2\log_2(M+4)$. -/
    exact A.liftCharge_pow_mul_le hA hadm a

open Kernel Atlas Lift in
@[blueprint "thm:network-sem-levels"
  (statement := /-- \textbf{The semantic content of the network theorem, with the charge.}
    Let $\Delta$ be a degree bound and $\pi$ a family of adapted permutations. For every
    Boolean incidence network of maximum degree at most $\Delta$ with $M\ge M_0=2^{2^{14}}$
    wires, with the parameters $\ell,d,r,b$ of the paper, there are an atlas with words in
    $[L]^d$ bounded with $c=4\Delta$, an ordered partition of the $2M$ endpoint bits into
    descent blocks $B_1,\dots,B_r$ of at most $b$ bits, and a direction
    $s_i(\boldsymbol\lambda)$ for every tuple $\boldsymbol\lambda\in\Lambda^{T_i}$ of every
    level $i$, such that for the square-lifted functions $H_i$ of $P=\Phi W$:
    \begin{enumerate}
    \item $H_0$ is a constant, and $H_0=0$ if and only if $P\equiv0$ (the network is
      unsatisfiable);
    \item $H_i(\xi)=\sum_{\boldsymbol\lambda\in\Lambda^{T_i}}
      \mathrm{eval}\,R_{s_i(\boldsymbol\lambda)}(\boldsymbol\lambda)(\xi)$ for every level
      $i$ and every $\xi$: a flat sum of explicit block-product representations;
    \item three times the total size of the representations of all the levels
      $0\le i\le r$ is at most the charge $S$;
    \item $S^a\cdot2^{a\,b}\le2^{\,408\,a\,(4\Delta+1)\,M/\log_2\log_2(M+4)}$ for every
      $a$.
    \end{enumerate}
    This is the semantic skeleton of the proof of Theorem \texttt{thm:network}: what
    remains is to certify these identities, at a cost polynomial in $S$ times
    $2^{O(b)}$. -/)]
theorem network_sem_levels (Δ : ℕ) {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] (N : Network U V E) (hΔ : N.MaxDegLE Δ)
    (hM : netThreshold ≤ Fintype.card E)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π) :
    ∃ (A : Atlas.Atlas N.toBigraph (netDim (Fintype.card E)) (2 ^ netEll (Fintype.card E)))
      (blk : E ⊕ E → Fin (netDepth (Fintype.card E)))
      (dir : (i : ℕ) → Tuple (A.globalIndex A.sharpCut) ((descentBlocks blk).drop i).length
        → Fin (netDim (Fintype.card E))),
      A.Bounded (4 * Δ) ∧
      (∀ S ∈ descentBlocks blk, S.card ≤ netBlock (Fintype.card E)) ∧
      (∀ ξ, liftLevel N.target (descentBlocks blk) 0 ξ = 0 ↔ ∀ y, N.target y = 0) ∧
      (∀ i ξ, liftLevel N.target (descentBlocks blk) i ξ
        = ∑ lam : Tuple (A.globalIndex A.sharpCut) ((descentBlocks blk).drop i).length,
            (N.tupleRep A π (dir i lam) ((descentBlocks blk).drop i)
              (fun p => (lam p).1)).eval ξ) ∧
      3 * ∑ i ∈ Finset.range (netDepth (Fintype.card E) + 1),
          ∑ lam : Tuple (A.globalIndex A.sharpCut) ((descentBlocks blk).drop i).length,
            (N.tupleRep A π (dir i lam) ((descentBlocks blk).drop i)
              (fun p => (lam p).1)).size
        ≤ A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) ∧
      ∀ a : ℕ, (A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℝ) ^ a
          * 2 ^ (a * netBlock (Fintype.card E))
        ≤ (2 : ℝ) ^ ((netConst Δ a : ℝ) * sparseExponent (Fintype.card E)) := by
  /-- Step 1: the atlas, the descent blocks and the charge bound. -/
  obtain ⟨A, blk, hd, -, hA, hblk, hS⟩ := network_sem Δ N hΔ hM
  /-- Step 2: a good direction for every tuple of every level; the flat sums and the total
  size. -/
  obtain ⟨dir, h1, -, -, h4⟩ := N.lift_levels_charge A hA hd π hπ (descentBlocks blk)
  rw [length_descentBlocks] at h4
  /-- Step 3: the blocks partition the endpoint bits, so $H_0$ is constant and vanishes
  exactly when $P\equiv0$. -/
  exact ⟨A, blk, dir, hA, hblk, fun ξ => liftLevel_zero_descentBlocks N.target blk ξ, h1, h4,
    hS⟩

end TC0SubExp
