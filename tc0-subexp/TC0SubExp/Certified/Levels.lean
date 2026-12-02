import TC0SubExp.Certified.Terminal
import TC0SubExp.Certified.Lift
import TC0SubExp.Certified.Descent
import TC0SubExp.Certified.Basic
import TC0SubExp.Cert.Derived
import TC0SubExp.Main.NetworkParams

/-!
# The certified layer: `prop:abstractlift` for a network (assembly of the levels)

Theorem module, proved from the statements `terminal_cert`, `lift_cert`, `root_cert` and
`descent_cert` (proved in their modules); it contains no new certificate.

* `network_lift_cert` (**`prop:abstractlift`**): for a network with `P ≡ 0`, an atlas with
  `d ≥ 1` bounded with a constant `c`, and `r` descent blocks of at most `b` bits covering
  the endpoint bits, `⟹ [[P]] = 0` has a certified derivation of operation depth `certDepth`
  and cost `K (2^b 2^(2^(d+1)) (S+1) (|[[P]]|+2))^K`, `S = A.liftCharge c r` the charge of the
  square lifting.

## Proof

1. Objects: a family of adapted permutations, the sharp cutoffs, a direction `dir k λ` for
   every tuple of every length with read budget `≤ goodBudget k`
   (`Network.exists_dir_readBudget_le_goodBudget`).
2. Sizes: a tuple in its direction has size `≤ SB(c,k,J_k)`, its halves in its direction have
   size `≤ SB(c,k+1,J_{k+1})` (`size_tupleRep_le_bound`, `readBudget_left_add_right`,
   `tupleSizeBound_mono_depth`); `|Λ|^(2^k) · 3 · SB(c,k,J_k) ≤ S` for `k ≤ r`
   (`level_le_liftCharge`); since `Λ ≠ ∅` and `SB ≥ 1`, all of `SB`, `|Λ|^(2^k)`, `N_cells`,
   `r + 1` are `≤ S`. So `S_max := S` in all certificates.
3. With `X = 2^b 2^(2^(d+1)) (S+1) (|[[P]]|+2)`: every certificate (`root_cert`,
   `terminal_cert`, `lift_cert` for every level) costs at most `T = K_m X^(8 K_m)`, and so
   does the descent (`∑ |Flat_i| ≤ (r+1)(S(4S+1)+1)` by `size_toExpr_le`).
4. `Derives.chain_list`: the `r + 2` certificates are derived once and used as hypotheses of
   `descent_cert`; total cost `(r+3) T ≤ X T ≤ K X^K` with `K = 8 K_m + 1`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u₁ u₂ u₃

/-! ## Sizes against the charge -/

section Atlases

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E] [FinEnum E]

omit [FinEnum E] in
@[blueprint "aux:certified-size-bound-pos"
  (statement := /-- The size bound $\mathrm{SB}(c,k,J)$ of a tuple representation is at least
    $1$. -/)]
theorem one_le_tupleSizeBound (A : Atlas.Atlas G d L) (c k J : ℕ) :
    1 ≤ A.tupleSizeBound c k J := by
  unfold Atlas.Atlas.tupleSizeBound
  have h1 : 1 ≤ 2 ^ (2 ^ k * A.numOrbits * (d ^ 2 + 3 * d)) := Nat.one_le_two_pow
  have h2 : 1 ≤ ∑ j ∈ Finset.range (J + 1), (2 ^ k * A.numCells).choose j * 2 ^ j := by
    have h := Finset.single_le_sum (f := fun j => (2 ^ k * A.numCells).choose j * 2 ^ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos J))
    simpa using h
  have h3 : 1 ≤ 1 + L * 2 ^ (2 * A.wiresPad c / L) := Nat.le_add_right _ _
  have h4 : 1 ≤ (2 ^ k - 1) * (2 * A.wiresPad c / L) + 2 ^ k * ((8 * d + 1) * A.numCells) + 2 := by
    omega
  calc 1 = 1 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

omit [FinEnum E] in
@[blueprint "aux:certified-cells-le-size-bound"
  (statement := /-- $N_{\mathrm{cells}}\le\mathrm{SB}(c,k,J)$: the number of cells of the atlas
    is at most
    the size bound of a tuple representation (its last factor bounds the width, which is at
    least $N_{\mathrm{cells}}$). -/)]
theorem numCells_le_tupleSizeBound (A : Atlas.Atlas G d L) (c k J : ℕ) :
    A.numCells ≤ A.tupleSizeBound c k J := by
  unfold Atlas.Atlas.tupleSizeBound
  have h1 : 1 ≤ 2 ^ (2 ^ k * A.numOrbits * (d ^ 2 + 3 * d)) := Nat.one_le_two_pow
  have h2 : 1 ≤ ∑ j ∈ Finset.range (J + 1), (2 ^ k * A.numCells).choose j * 2 ^ j := by
    have h := Finset.single_le_sum (f := fun j => (2 ^ k * A.numCells).choose j * 2 ^ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos J))
    simpa using h
  have h3 : 1 ≤ 1 + L * 2 ^ (2 * A.wiresPad c / L) := Nat.le_add_right _ _
  have h4 : A.numCells
      ≤ (2 ^ k - 1) * (2 * A.wiresPad c / L) + 2 ^ k * ((8 * d + 1) * A.numCells) + 2 := by
    have h5 : A.numCells ≤ (8 * d + 1) * A.numCells := Nat.le_mul_of_pos_left _ (by omega)
    have h6 : (8 * d + 1) * A.numCells ≤ 2 ^ k * ((8 * d + 1) * A.numCells) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  calc A.numCells = 1 * 1 * 1 * A.numCells := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

omit [Fintype E] [FinEnum E] in
@[blueprint "aux:certified-index-nonempty"
  (statement := /-- The index set $\Lambda=\prod_\omega\Lambda(d_\omega,w_\omega)$ is not empty:
    every
    $\Lambda(D,W)$ contains $(0,0)$. -/)]
theorem globalIndex_nonempty (A : Atlas.Atlas G d L) (w : A.Orbit → ℕ) :
    (A.globalIndex w).Nonempty := by
  unfold Atlas.Atlas.globalIndex
  rw [Fintype.piFinset_nonempty]
  intro ω
  exact ⟨(0, fun _ => 0), by simp [tagIndex]⟩

omit [FinEnum E] in
@[blueprint "aux:certified-level-le-charge"
  (statement := /-- For $k\le r$: $|\Lambda^{2^k}|\cdot3\cdot\mathrm{SB}(c,k,J_k)\le S$, the
    term of the
    level $r-k$ of the charge. -/)]
theorem level_le_liftCharge (A : Atlas.Atlas G d L) (c r k : ℕ) (hk : k ≤ r) :
    Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
      * (3 * A.tupleSizeBound c k (A.goodBudget k)) ≤ A.liftCharge c r := by
  unfold Atlas.Atlas.liftCharge
  have h := Finset.single_le_sum
    (f := fun i => (A.globalIndex A.sharpCut).card ^ 2 ^ (r - i)
      * (3 * A.tupleSizeBound c (r - i) (A.goodBudget (r - i))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : r - k < r + 1))
  rw [Tuple.card, Fintype.card_coe]
  simpa [Nat.sub_sub_self hk] using h

omit [Fintype E] [FinEnum E] in
@[blueprint "aux:certified-card-tuple-pos"
  (statement := /-- There is at least one tuple of every length: $|\Lambda^{2^k}|\ge1$. -/)]
theorem card_tuple_pos (A : Atlas.Atlas G d L) (k : ℕ) :
    1 ≤ Fintype.card (Tuple (A.globalIndex A.sharpCut) k) := by
  rw [Tuple.card, Fintype.card_coe]
  exact Nat.one_le_pow _ _ (Finset.card_pos.2 (globalIndex_nonempty A _))

omit [FinEnum E] in
@[blueprint "aux:certified-depth-le-charge"
  (statement := /-- $r+1\le S$: every one of the $r+1$ levels contributes at least $1$ to the
    charge. -/)]
theorem succ_le_liftCharge (A : Atlas.Atlas G d L) (c r : ℕ) : r + 1 ≤ A.liftCharge c r := by
  have h : ∀ k ∈ Finset.range (r + 1), 1 ≤ A.liftCharge c r → True := fun _ _ _ => trivial
  have hterm : ∀ i ∈ Finset.range (r + 1), 1 ≤ (A.globalIndex A.sharpCut).card ^ 2 ^ (r - i)
      * (3 * A.tupleSizeBound c (r - i) (A.goodBudget (r - i))) := fun i _ => by
    have h1 : 1 ≤ (A.globalIndex A.sharpCut).card ^ 2 ^ (r - i) :=
      Nat.one_le_pow _ _ (Finset.card_pos.2 (globalIndex_nonempty A _))
    have h2 := one_le_tupleSizeBound A c (r - i) (A.goodBudget (r - i))
    nlinarith
  unfold Atlas.Atlas.liftCharge
  have := Finset.card_nsmul_le_sum (Finset.range (r + 1)) _ 1 hterm
  simpa using this

end Atlases


/-! ## Arithmetic of the assembly -/

@[blueprint "aux:certified-levels-cost"
  (statement := /-- If $K_i\le K_m$, $Y\le X^8$ and $X\ge1$ then $K_iY^{K_i}\le K_mX^{8K_m}$. -/)]
theorem cost_le_pow {Ki Km Y X : ℕ} (hK : Ki ≤ Km) (hY : Y ≤ X ^ 8) (hX : 1 ≤ X) :
    Ki * Y ^ Ki ≤ Km * X ^ (8 * Km) := by
  refine Nat.mul_le_mul hK ((Nat.pow_le_pow_left hY Ki).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hX (Nat.mul_le_mul_left 8 hK)

@[blueprint "aux:certified-levels-mul2"
  (statement := /-- A product of two numbers $\le X$ is at most $X^8$ ($X\ge1$). -/)]
theorem mul2_le_pow {a b X : ℕ} (hX : 1 ≤ X) (ha : a ≤ X) (hb : b ≤ X) : a * b ≤ X ^ 8 :=
  calc a * b ≤ X * X := Nat.mul_le_mul ha hb
    _ = X ^ 2 := by ring
    _ ≤ X ^ 8 := Nat.pow_le_pow_right hX (by norm_num)

@[blueprint "aux:certified-levels-mul3"
  (statement := /-- A product of three numbers $\le X$ is at most $X^8$ ($X\ge1$). -/)]
theorem mul3_le_pow {a b c X : ℕ} (hX : 1 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) :
    a * b * c ≤ X ^ 8 :=
  calc a * b * c ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = X ^ 3 := by ring
    _ ≤ X ^ 8 := Nat.pow_le_pow_right hX (by norm_num)

@[blueprint "aux:certified-levels-mul5"
  (statement := /-- A product of five numbers $\le X$ is at most $X^8$ ($X\ge1$). -/)]
theorem mul5_le_pow {a b c e f X : ℕ} (hX : 1 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (he : e ≤ X) (hf : f ≤ X) : a * b * c * e * f ≤ X ^ 8 :=
  calc a * b * c * e * f ≤ X * X * X * X * X :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) he) hf
    _ = X ^ 5 := by ring
    _ ≤ X ^ 8 := Nat.pow_le_pow_right hX (by norm_num)

/-! ## The list of the flat expressions of the levels -/

@[blueprint "aux:certified-length-descent-hyps"
  (statement := /-- There are at most $r$ adjacent-level judgements for $r$ descent blocks. -/)]
theorem length_descentHyps_le {X : Type*} [DecidableEq X] [FinEnum X] :
    ∀ (Ss : List (Finset X)) (hs : List (Expr X)), (descentHyps Ss hs).length ≤ Ss.length
  | [], _ => by simp [descentHyps]
  | _ :: _, [] => by simp [descentHyps]
  | _ :: _, [_] => by simp [descentHyps]
  | _ :: Ss, _ :: h' :: hs => by
    simp only [descentHyps, List.length_cons]
    exact Nat.succ_le_succ (length_descentHyps_le Ss (h' :: hs))

section Levels

variable {U V E : Type*} {d L : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
    [FinEnum E] [DecidableEq E]
  (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
  (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
  [∀ k, FinEnum (Tuple (A.globalIndex w) k)] (dir : (k : ℕ) → Tuple (A.globalIndex w) k → Fin d)
  [∀ k lam, FinEnum (A.tupleRecords (dir k lam) fun p => (lam p).1)]

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-flat-levels-cons"
  (statement := /-- The first entry of the list of the flat expressions of the levels of the blocks
    $B_1,\dots,B_r$ is the flat expression of $B_1,\dots,B_r$ (level $0$). -/)]
theorem flatLevels_eq_cons (Bs : List (Finset (E ⊕ E))) :
    ∃ tl, N.flatLevels A π w dir Bs = N.flatExpr A π w Bs (dir Bs.length) :: tl := by
  cases Bs with
  | nil => exact ⟨[], rfl⟩
  | cons S Bs => exact ⟨N.flatLevels A π w dir Bs, rfl⟩

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-flat-levels-length"
  (statement := /-- The list of the flat expressions of the levels of $r$ descent blocks has $r+1$
    entries. -/)]
theorem length_flatLevels (Bs : List (Finset (E ⊕ E))) :
    (N.flatLevels A π w dir Bs).length = Bs.length + 1 := by
  induction Bs with
  | nil => rfl
  | cons S Bs ih => simp [Network.flatLevels, ih]

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-flat-levels-head"
  (statement := /-- The head of the list of the flat expressions of the levels is the flat
    expression of
    level $0$. -/)]
theorem headD_flatLevels (Bs : List (Finset (E ⊕ E))) :
    (N.flatLevels A π w dir Bs).headD (.const 0) = N.flatExpr A π w Bs (dir Bs.length) := by
  obtain ⟨tl, h⟩ := flatLevels_eq_cons N A π w dir Bs
  rw [h]
  rfl

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-flat-levels-last"
  (statement := /-- The last entry of the list of the flat expressions of the levels is the flat
    expression of the terminal level (no descent block). -/)]
theorem getLastD_flatLevels (Bs : List (Finset (E ⊕ E))) :
    (N.flatLevels A π w dir Bs).getLastD (.const 0) = N.flatExpr A π w [] (dir 0) := by
  induction Bs with
  | nil => rfl
  | cons S Bs ih =>
    obtain ⟨tl, h⟩ := flatLevels_eq_cons N A π w dir Bs
    have hcons : N.flatLevels A π w dir (S :: Bs)
        = N.flatExpr A π w (S :: Bs) (dir (Bs.length + 1)) :: N.flatLevels A π w dir Bs := rfl
    rw [hcons]
    rw [h] at ih ⊢
    simpa [List.getLastD] using ih

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-flat-levels-mem"
  (statement := /-- Every entry of the list of the flat expressions of the levels of
    $B_1,\dots,B_r$ is the
    flat expression of a list of at most $r$ blocks, with the directions of its length. -/)]
theorem mem_flatLevels {h : Expr (E ⊕ E)} {Bs : List (Finset (E ⊕ E))}
    (hh : h ∈ N.flatLevels A π w dir Bs) :
    ∃ Bs' : List (Finset (E ⊕ E)), Bs'.length ≤ Bs.length ∧
      h = N.flatExpr A π w Bs' (dir Bs'.length) := by
  induction Bs with
  | nil =>
    simp only [Network.flatLevels, List.mem_singleton] at hh
    exact ⟨[], le_rfl, hh⟩
  | cons S Bs ih =>
    simp only [Network.flatLevels, List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact ⟨S :: Bs, le_rfl, rfl⟩
    · obtain ⟨Bs', h1, h2⟩ := ih hh
      exact ⟨Bs', by simp only [List.length_cons]; omega, h2⟩

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-descent-hyps-mem"
  (statement := /-- Every adjacent-level judgement of the list of the flat expressions of the
    levels of
    $B_1,\dots,B_r$ is the judgement
    $\Rightarrow\mathrm{Flat}_{S::Bs'}=\mathrm{SqSum}_S(\mathrm{Flat}_{Bs'})$ of
    \texttt{lem:lift} for a block $S\in\{B_1,\dots,B_r\}$ and a list $Bs'$ of fewer than $r$
    blocks. -/)]
theorem mem_descentHyps_flatLevels {J : Judgement (E ⊕ E)} {Bs : List (Finset (E ⊕ E))}
    (hJ : J ∈ descentHyps Bs (N.flatLevels A π w dir Bs)) :
    ∃ (S : Finset (E ⊕ E)) (Bs' : List (Finset (E ⊕ E))), S ∈ Bs ∧ Bs'.length + 1 ≤ Bs.length ∧
      J = ([] ⟹ᶜ [.eq (N.flatExpr A π w (S :: Bs') (dir (Bs'.length + 1)))
        (sqSumExpr S (N.flatExpr A π w Bs' (dir Bs'.length)))]) := by
  induction Bs with
  | nil => simp [descentHyps] at hJ
  | cons S Bs ih =>
    obtain ⟨tl, h⟩ := flatLevels_eq_cons N A π w dir Bs
    have hcons : N.flatLevels A π w dir (S :: Bs)
        = N.flatExpr A π w (S :: Bs) (dir (Bs.length + 1)) :: N.flatLevels A π w dir Bs := rfl
    rw [hcons, h] at hJ
    simp only [descentHyps, List.mem_cons] at hJ
    rcases hJ with rfl | hJ
    · exact ⟨S, Bs, by simp, by simp, rfl⟩
    · rw [← h] at hJ
      obtain ⟨S', Bs', h1, h2, h3⟩ := ih hJ
      exact ⟨S', Bs', by simp [h1], by simp only [List.length_cons]; omega, h3⟩

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-size-flat"
  (statement := /-- If all representations of a level have size at most $B$, the flat expression
    of the
    level has size at most $|\Lambda^{2^k}|\,(4B+1)+1$. -/)]
theorem size_flatExpr_le (Bs : List (Finset (E ⊕ E)))
    (dirk : Tuple (A.globalIndex w) Bs.length → Fin d)
      [∀ lam, FinEnum (A.tupleRecords (dirk lam) fun p => (lam p).1)] (B : ℕ)
    (hB : ∀ lam, (N.tupleRep A π (dirk lam) Bs (fun p => (lam p).1)).size ≤ B) :
    (N.flatExpr A π w Bs dirk).size
      ≤ Fintype.card (Tuple (A.globalIndex w) Bs.length) * (4 * B + 1) + 1 := by
  have h := sizeList_map_le (enum (Tuple (A.globalIndex w) Bs.length))
    (fun lam => (N.tupleRep A π (dirk lam) Bs (fun p => (lam p).1)).toExpr) (4 * B + 1)
    (fun lam _ => (BlockProduct.size_toExpr_le _).trans (by have := hB lam; omega))
  rw [length_enum] at h
  simp only [Network.flatExpr, Expr.size]
  omega

end Levels


open scoped ClassicalEnum in
/-- **`prop:abstractlift` for the network**: with the representations of all tuples of all
levels charged, `P = 0` is certifiable at a cost polynomial in the charge and `2^b`. Proved
from `terminal_cert`, `lift_cert`, `root_cert` and `descent_cert`. -/
@[blueprint "prop:abstractlift"
  (statement := /-- \textbf{Certified hereditary square-lifting principle, for a network}
    (Proposition \texttt{prop:abstractlift} with the constructor of Lemmas \texttt{lem:tuple},
    \texttt{lem:terminal}, \texttt{lem:lift}). There is an absolute constant $K$ such that
    for every Boolean incidence network with $P\equiv0$, every atlas with words in $[L]^d$,
    $d\ge1$, bounded with a constant $c$, and every ordered partition of the endpoint bits
    into $r$ descent blocks of at most $b$ bits:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,\bigl(2^b\,2^{2^{d+1}}\,(S+1)\,(|[\![P]\!]|+2)\bigr)^K
      \bigr]\vdash\ \Rightarrow[\![P]\!]=\underline0,$$
    where $S$ is the charge of the square lifting (all tuples of all levels with the size
    bounds of their representations in a good direction). The operation depth $c_\ast$ does
    not depend on $r$, on the partition or on the layouts; $K=8(K_7+K_5+K_r+K_6)+1$ for the
    constants of \texttt{lem:terminal}, \texttt{lem:lift}, the root and the descent. (Paper:
    ``on the promise $P=0$ identically, a fixed-depth threshold proof of $P=0$ is
    constructible in $2^{O(b)}\mathrm{poly}(S,m,r)$ time and symbol size. The depth depends
    only on the fixed arithmetic templates \dots\ and not on the partitions, $r$ or the
    number of different layouts.'') -/)]
theorem network_lift_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃) [Fintype U]
    [FinEnum U]
    [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (N : Network U V E) (d L c r b : ℕ) (A : Atlas.Atlas N.toBigraph d L)
    (blk : E ⊕ E → Fin r), A.Bounded c → 0 < d →
    (∀ S ∈ descentBlocks blk, S.card ≤ b) → (∀ ξ, N.target ξ = 0) →
    Derives (∅ : Set (Judgement (E ⊕ E))) certDepth
      (K * (2 ^ b * 2 ^ 2 ^ (d + 1) * (A.liftCharge c r + 1) * (N.targetExpr.size + 2)) ^ K)
      ([] ⟹ᶜ [.eq N.targetExpr (.const 0)]) := by
  obtain ⟨K₇, hK₇⟩ := terminal_cert.{u₁, u₂, u₃}
  obtain ⟨K₅, hK₅⟩ := lift_cert.{u₁, u₂, u₃}
  obtain ⟨Kr, hKr⟩ := root_cert.{u₁, u₂, u₃}
  obtain ⟨K₆, hK₆⟩ := descent_cert.{u₃}
  refine ⟨8 * (K₇ + K₅ + Kr + K₆) + 1,
    fun U V E _ _ _ _ _ _ _ _ _ N d L c r b A blk hA hd hblk h0 => ?_⟩
  obtain ⟨π, hπ⟩ := exists_isAdaptedFamily
  have hw : ∀ ω, degBudget (A.orbitDim ω) ≤ A.sharpCut ω := fun _ => le_rfl
  /-- Step 1: a good direction for every tuple of every length. -/
  have hex : ∀ (k : ℕ) (lam : Tuple (A.globalIndex A.sharpCut) k), ∃ s : Fin d,
      readBudget A.readVec (fun p => (lam p).1) s ≤ A.goodBudget k := fun k lam =>
    Network.exists_dir_readBudget_le_goodBudget A hd (fun p => (lam p).1) (fun p => (lam p).2)
  choose dir hdir using hex
  /-- Step 2: all sizes are bounded by the charge $S$. -/
  have hSB : ∀ k, k ≤ r → A.tupleSizeBound c k (A.goodBudget k) ≤ A.liftCharge c r :=
    fun k hk => by
      have h1 := level_le_liftCharge A c r k hk
      have h2 := card_tuple_pos A k
      have h3 : A.tupleSizeBound c k (A.goodBudget k)
          ≤ Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
            * (3 * A.tupleSizeBound c k (A.goodBudget k)) := by nlinarith
      exact h3.trans h1
  have hcard : ∀ k, k ≤ r → Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
      ≤ A.liftCharge c r := fun k hk => by
    have h1 := level_le_liftCharge A c r k hk
    have h2 := one_le_tupleSizeBound A c k (A.goodBudget k)
    have h3 : Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
        ≤ Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
          * (3 * A.tupleSizeBound c k (A.goodBudget k)) := Nat.le_mul_of_pos_right _ (by omega)
    exact h3.trans h1
  have hown : ∀ (Bs' : List (Finset (E ⊕ E)))
      (lam : Tuple (A.globalIndex A.sharpCut) Bs'.length), Bs'.length ≤ r →
      (N.tupleRep A π (dir Bs'.length lam) Bs' (fun p => (lam p).1)).size
        ≤ A.liftCharge c r := fun Bs' lam hk =>
    (N.size_tupleRep_le_bound A hA π _ Bs' _ (fun p => (lam p).2) _ (hdir _ lam)).trans
      (hSB _ hk)
  have hleft : ∀ (S₁ : Finset (E ⊕ E)) (Bs' : List (Finset (E ⊕ E)))
      (lam : Tuple (A.globalIndex A.sharpCut) (S₁ :: Bs').length), Bs'.length + 1 ≤ r →
      (N.tupleRep A π (dir (Bs'.length + 1) lam) Bs' (fun p => (Tuple.left lam p).1)).size
        ≤ A.liftCharge c r := fun S₁ Bs' lam hk => by
    have hadd := readBudget_left_add_right A.readVec (fun p => (lam p).1)
      (dir (Bs'.length + 1) lam)
    have hle : readBudget A.readVec (fun p => (Tuple.left lam p).1) (dir (Bs'.length + 1) lam)
        ≤ A.goodBudget (Bs'.length + 1) :=
      le_trans (le_trans (Nat.le_add_right _ _) (le_of_eq hadd.symm)) (hdir _ lam)
    exact ((N.size_tupleRep_le_bound A hA π _ Bs' _ (fun p => (lam (Sum.inl p)).2) _ hle).trans
      (A.tupleSizeBound_mono_depth c Bs'.length _)).trans (hSB _ hk)
  have hright : ∀ (S₁ : Finset (E ⊕ E)) (Bs' : List (Finset (E ⊕ E)))
      (lam : Tuple (A.globalIndex A.sharpCut) (S₁ :: Bs').length), Bs'.length + 1 ≤ r →
      (N.tupleRep A π (dir (Bs'.length + 1) lam) Bs' (fun p => (Tuple.right lam p).1)).size
        ≤ A.liftCharge c r := fun S₁ Bs' lam hk => by
    have hadd := readBudget_left_add_right A.readVec (fun p => (lam p).1)
      (dir (Bs'.length + 1) lam)
    have hle : readBudget A.readVec (fun p => (Tuple.right lam p).1) (dir (Bs'.length + 1) lam)
        ≤ A.goodBudget (Bs'.length + 1) :=
      le_trans (le_trans (Nat.le_add_left _ _) (le_of_eq hadd.symm)) (hdir _ lam)
    exact ((N.size_tupleRep_le_bound A hA π _ Bs' _ (fun p => (lam (Sum.inr p)).2) _ hle).trans
      (A.tupleSizeBound_mono_depth c Bs'.length _)).trans (hSB _ hk)
  have hcells : A.numCells ≤ A.liftCharge c r :=
    (numCells_le_tupleSizeBound A c 0 (A.goodBudget 0)).trans (hSB 0 (Nat.zero_le r))
  have hr1 : r + 1 ≤ A.liftCharge c r := succ_le_liftCharge A c r
  /-- Step 3: abbreviations; every factor is at most $X$. -/
  have hBlen : (descentBlocks blk).length = r := length_descentBlocks blk
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = descentBlocks blk := ⟨_, rfl⟩
  rw [← hBs] at hblk hBlen
  have hcov : ∀ v, ∃ S ∈ Bs, v ∈ S := hBs ▸ descentBlocks_cover blk
  obtain ⟨S, hS⟩ : ∃ S, S = A.liftCharge c r := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = N.targetExpr.size := ⟨_, rfl⟩
  rw [← hS] at hSB hcard hown hleft hright hcells hr1 ⊢
  rw [← hD]
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ b * 2 ^ 2 ^ (d + 1) * (S + 1) * (D + 2) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = K₇ + K₅ + Kr + K₆ := ⟨_, rfl⟩
  rw [← hKm]
  have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hq1 : 1 ≤ 2 ^ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hXb : 2 ^ b ≤ X := by
    rw [hX]
    calc 2 ^ b = 2 ^ b * 1 * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hq1) (by omega)) (by omega)
  have hXq : 2 ^ 2 ^ (d + 1) ≤ X := by
    rw [hX]
    calc 2 ^ 2 ^ (d + 1) = 1 * 2 ^ 2 ^ (d + 1) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 le_rfl) (by omega)) (by omega)
  have hXS2 : S + 2 ≤ X := by
    rw [hX]
    have h1 : S + 2 ≤ (S + 1) * (D + 2) := by nlinarith
    calc S + 2 ≤ 1 * 1 * (S + 1) * (D + 2) := by simpa using h1
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hq1) le_rfl) le_rfl
  have hXS : S + 1 ≤ X := by omega
  have hXD : D + 2 ≤ X := by
    rw [hX]
    calc D + 2 = 1 * 1 * 1 * (D + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hq1) (by omega)) le_rfl
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  obtain ⟨T, hT⟩ : ∃ T, T = Km * X ^ (8 * Km) := ⟨_, rfl⟩
  have hcost : ∀ Ki Y : ℕ, Ki ≤ Km → Y ≤ X ^ 8 → Ki * Y ^ Ki ≤ T := fun Ki Y hK hY =>
    hT ▸ cost_le_pow hK hY hX1
  obtain ⟨hs, hhs⟩ : ∃ hs, hs = N.flatLevels A π A.sharpCut dir Bs := ⟨_, rfl⟩
  /-- Step 4: the root, the terminal identity and the adjacent-level identities. -/
  have hroot : Derives (∅ : Set (Judgement (E ⊕ E))) certDepth T
      ([] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)]) := by
    rw [hhs, headD_flatLevels]
    refine (hKr U V E N d L A π A.sharpCut Bs (dir Bs.length) S hπ hw hcov h0
      (fun lam => hown Bs lam (by omega))).mono_cost (hcost _ _ (by omega) ?_)
    exact mul2_le_pow hX1 (by have := hcard Bs.length (by omega); omega) hXS2
  have hterm : Derives (∅ : Set (Judgement (E ⊕ E))) certDepth T
      ([] ⟹ᶜ [.eq N.targetExpr (hs.getLastD (.const 0))]) := by
    rw [hhs, getLastD_flatLevels]
    refine (hK₇ U V E N d L A π A.sharpCut (dir 0) S hπ hw
      (fun lam => hown [] lam (Nat.zero_le r))).mono_cost (hcost _ _ (by omega) ?_)
    rw [← hD]
    exact mul5_le_pow hX1 hXq (by have := hcard 0 (Nat.zero_le r); omega) hXS2 (by omega) hXD
  have hlev : ∀ J ∈ descentHyps Bs hs,
      Derives (∅ : Set (Judgement (E ⊕ E))) certDepth T J := by
    intro J hJ
    rw [hhs] at hJ
    obtain ⟨S₁, Bs', hS₁, hlen', rfl⟩ := mem_descentHyps_flatLevels N A π A.sharpCut dir hJ
    refine (hK₅ U V E N d L A π A.sharpCut S₁ Bs' (dir (Bs'.length + 1)) (dir Bs'.length) S hπ
      (fun lam => hown (S₁ :: Bs') lam (by simp only [List.length_cons]; omega))
      (fun lam => hleft S₁ Bs' lam (by omega)) (fun lam => hright S₁ Bs' lam (by omega))
      (fun mu => hown Bs' mu (by omega))).mono_cost (hcost _ _ (by omega) ?_)
    refine mul3_le_pow hX1 ((Nat.pow_le_pow_right (by norm_num) (hblk S₁ hS₁)).trans hXb)
      ?_ hXS2
    have := hcard (Bs'.length + 1) (by omega)
    simp only [List.length_cons]
    omega
  /-- Step 5: the descent. -/
  have hdepth : ∀ h ∈ hs, h.opDepth + 3 ≤ certDepth := by
    intro h hh
    rw [hhs] at hh
    obtain ⟨Bs', -, rfl⟩ := mem_flatLevels N A π A.sharpCut dir hh
    have := N.opDepth_flatExpr_le A π A.sharpCut Bs' (dir Bs'.length)
    simp only [certDepth]
    omega
  have hPdepth : N.targetExpr.opDepth ≤ certDepth := by
    have := N.opDepth_targetExpr_le
    simp only [certDepth]
    omega
  have hlen : hs.length = Bs.length + 1 := by rw [hhs, length_flatLevels]
  have hdes := hK₆ (E ⊕ E) Bs hs N.targetExpr b certDepth hlen hblk hdepth hPdepth
  have hsizes : ∀ h ∈ hs, h.size ≤ S * (4 * S + 1) + 1 := by
    intro h hh
    rw [hhs] at hh
    obtain ⟨Bs', hlen', rfl⟩ := mem_flatLevels N A π A.sharpCut dir hh
    have h1 := size_flatExpr_le N A π A.sharpCut Bs' (dir Bs'.length) S
      (fun lam => hown Bs' lam (by omega))
    have h2 := hcard Bs'.length (by omega)
    have h3 : Fintype.card (Tuple (A.globalIndex A.sharpCut) Bs'.length) * (4 * S + 1)
        ≤ S * (4 * S + 1) := Nat.mul_le_mul_right _ h2
    omega
  have hsl : Expr.sizeList hs ≤ (r + 1) * (S * (4 * S + 1) + 1) := by
    have h := sizeList_map_le hs id _ hsizes
    rw [List.map_id, hlen, hBlen] at h
    exact h
  have hdescost : K₆ * (2 ^ b * (Expr.sizeList hs + N.targetExpr.size + 2)) ^ K₆ ≤ T := by
    refine hcost _ _ (by omega) ?_
    rw [← hD]
    have h1 : S * (4 * S + 1) + 1 ≤ 4 * (X * X) := by nlinarith
    have h2 : (r + 1) * (S * (4 * S + 1) + 1) ≤ X * (4 * (X * X)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : Expr.sizeList hs + D + 2 ≤ X ^ 6 := by
      have h4 : (8 : ℕ) ≤ X ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ X ^ 3 := Nat.pow_le_pow_left hX2 3
      have h5 : Expr.sizeList hs + D + 2 ≤ 5 * X ^ 3 := by
        have h6 : X ≤ X ^ 3 := by
          calc X = X ^ 1 := (pow_one X).symm
            _ ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
        have h7 : X * (4 * (X * X)) = 4 * X ^ 3 := by ring
        omega
      calc Expr.sizeList hs + D + 2 ≤ 5 * X ^ 3 := h5
        _ ≤ X ^ 3 * X ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = X ^ 6 := by ring
    calc 2 ^ b * (Expr.sizeList hs + D + 2) ≤ X * X ^ 6 := Nat.mul_le_mul hXb h3
      _ = X ^ 7 := by ring
      _ ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  /-- Step 6: share the certificates of the levels (chain rule) and add the costs. -/
  obtain ⟨Jr, hJr⟩ : ∃ Jr : Judgement (E ⊕ E),
      Jr = ([] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)]) := ⟨_, rfl⟩
  obtain ⟨Jt, hJt⟩ : ∃ Jt : Judgement (E ⊕ E),
      Jt = ([] ⟹ᶜ [.eq N.targetExpr (hs.getLastD (.const 0))]) := ⟨_, rfl⟩
  rw [← hJr, ← hJt] at hdes
  rw [← hJr] at hroot
  rw [← hJt] at hterm
  have hall : ∀ J' ∈ Jr :: Jt :: descentHyps Bs hs,
      Derives (∅ : Set (Judgement (E ⊕ E))) certDepth ((fun _ => T) J') J' := by
    intro J' hJ'
    rcases List.mem_cons.1 hJ' with rfl | hJ'
    · exact hroot
    · rcases List.mem_cons.1 hJ' with rfl | hJ'
      · exact hterm
      · exact hlev J' hJ'
  have hsub : ({J | J ∈ descentHyps Bs hs} ∪ {Jr, Jt} : Set (Judgement (E ⊕ E)))
      ⊆ ∅ ∪ {J' | J' ∈ Jr :: Jt :: descentHyps Bs hs} := by
    intro J hJ
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, false_or, List.mem_cons] at hJ ⊢
    tauto
  have hfin := Derives.chain_list (Jr :: Jt :: descentHyps Bs hs) (fun _ => T) hall
    (hdes.mono_hyps hsub)
  refine hfin.mono_cost ?_
  have hlenJ : (Jr :: Jt :: descentHyps Bs hs).length ≤ r + 2 := by
    have := length_descentHyps_le Bs hs
    simp only [List.length_cons]
    omega
  have hsum : ((Jr :: Jt :: descentHyps Bs hs).map fun _ => T).sum ≤ (r + 2) * T := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hlenJ
  calc ((Jr :: Jt :: descentHyps Bs hs).map fun _ => T).sum
        + K₆ * (2 ^ b * (Expr.sizeList hs + N.targetExpr.size + 2)) ^ K₆
      ≤ (r + 2) * T + T := Nat.add_le_add hsum hdescost
    _ = (r + 3) * T := by ring
    _ ≤ X * T := Nat.mul_le_mul_right _ (by omega)
    _ = Km * X ^ (8 * Km + 1) := by rw [hT]; ring
    _ ≤ (8 * Km + 1) * X ^ (8 * Km + 1) := Nat.mul_le_mul_right _ (by omega)

end Certified

end TC0SubExp
