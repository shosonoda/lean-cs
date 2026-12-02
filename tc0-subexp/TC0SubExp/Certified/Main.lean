import TC0SubExp.Certified.Statements
import TC0SubExp.Certified.Valid
import TC0SubExp.Cert.Compile
import TC0SubExp.Cert.Derived
import TC0SubExp.Main.NetworkParams
import TC0SubExp.Main.Transfer

/-!
# The certified layer: assembly, from the certificates to `SparseCase`

Theorem module. From the statements of `TC0SubExp.Certified.Statements` (all proved)
the bounded-occurrence case of the main theorem is proved here:

* `Certified.network_target_cert` (**`thm:network`**, the certificate of `P = 0`): there is an
  absolute degree `K_q`, and for every degree bound `Δ` a constant `K_e`, such that every
  Boolean incidence network of maximum degree `≤ Δ` without solutions has a certified
  derivation of `⟹ [[P]] = 0` of operation depth `certDepth` and cost
  `≤ 2^(K_e M / log₂ log₂ (M+4)) · (|[[P]]| + 2)^(K_q)`, with
  `K_e = max 30 ((204 + 408 (4Δ+1)) K₁)`, `K_q = max 2 (3 K₁)`, `K₁` the absolute constant of
  `network_lift_cert`. Proof: for
  `M < 2^(2^14)` one truth table on the `2M` endpoint bits (`Cert.Derives.tt_eq`,
  `2M ≤ 30 M / log₂ log₂ (M+4)`); for larger `M` the atlas and the descent blocks of
  `network_sem`, the certificate `network_lift_cert` (`prop:abstractlift`) of cost
  `K (2^b 2^(2^(d+1)) (S+1) (|[[P]]|+2))^K`, and the arithmetic
  `S · 2^b ≤ 2^(408 (4Δ+1) M / log₂ log₂ (M+4))`, `b ≤ 102 M / log₂ log₂ (M+4)`,
  `2^(d+1) ≤ b`.
* `Certified.cnf_cert`: for every width `k` there are `K_e`, `K_q` such that every
  unsatisfiable CNF `H` of width `≤ k` and occurrence number `≤ 5` has a certified derivation
  of the empty judgement from the judgements of its clauses, of operation depth `certDepth` and
  cost `≤ 2^(K_e M / log₂ log₂ (M+4)) · (|H| + 2)^(K_q)`, `M` the number of literal
  occurrences; `K_e = K_e(5k) · K₃` is linear in `k`. Proof:
  the incidence network (`CNF.toNetwork`, degree `≤ 5k`), `network_target_cert`,
  `network_refute_cert`, `cnf_of_network_cert`.
* `sparseCase_of_arithPackage` : `ArithPackage → SparseCase`. Proof: the compile theorem
  `Cert.compile` turns the certified derivation into a PTK derivation of the empty sequent
  from the clause sequents (the sequent of a clause judgement is the clause sequent), of depth
  `compileDepth A.d₀ certDepth = 18 (d₀ + 2) + 8`; `sparseCase_of_incidence`.

So `MainTheorem` follows from the certificates of `Statements` and from the per-rule compile
lemmas of `TC0SubExp.Cert.Compile` (`mainTheorem_of_sparseCase`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u u₁ u₂ u₃

/-! ## Arithmetic of the bounds -/

@[blueprint "aux:certified-arith-two-pow"
  (statement := /-- $2^n\le2^x$ for a natural number $n\le x$, $x$ real. -/)]
theorem two_pow_le_rpow {n : ℕ} {x : ℝ} (h : (n : ℝ) ≤ x) : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ x := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

@[blueprint "aux:certified-arith-const"
  (statement := /-- A natural number $C$ is at most $Q^C$ for every real $Q\ge2$: constants
    are absorbed by the polynomial factor. -/)]
theorem natCast_le_pow {Q : ℝ} (hQ : 2 ≤ Q) (C : ℕ) : (C : ℝ) ≤ Q ^ C := by
  have h1 : (C : ℝ) ≤ (2 : ℝ) ^ C := by exact_mod_cast (Nat.lt_two_pow_self (n := C)).le
  exact h1.trans (pow_le_pow_left₀ (by norm_num) hQ C)

@[blueprint "aux:certified-arith-sq"
  (statement := /-- $x+4\le(x+2)^2$ for every real $x\ge0$. -/)]
theorem add_four_le_sq {x : ℝ} (hx : 0 ≤ x) : x + 2 + 2 ≤ (x + 2) ^ 2 := by nlinarith

@[blueprint "aux:certified-arith-rpow-pow"
  (statement := /-- $(2^{x})^{n}=2^{n\,x}$ for real $x$ and natural $n$. -/)]
theorem two_rpow_pow (x : ℝ) (n : ℕ) : ((2 : ℝ) ^ x) ^ n = (2 : ℝ) ^ ((n : ℝ) * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

/-- The polynomial overhead of the compile theorem keeps the form of the bound. -/
@[blueprint "lem:certified-arith-compile"
  (statement := /-- \emph{Polynomial overhead keeps the form of the bound.} Let $e\ge0$,
    $Q\ge2$ and $0\le s\le2^{K_ee}Q^{K_q}$. Then for every $K_1$:
    $K_1\,s^{K_1}\le2^{K_eK_1e}\,Q^{K_qK_1+K_1}$. (With $e=M/\log_2\log_2(M+4)$ and
    $Q=|F|+2$: a certified derivation of cost $2^{O(e)}\mathrm{poly}$ compiles to a PTK
    derivation of size $2^{O(e)}\mathrm{poly}$; the constant of the exponent is multiplied by
    the degree $K_1$ of the overhead.) -/)]
theorem compile_arith {Ke Kq K₁ : ℕ} {e Q s : ℝ} (hQ : 2 ≤ Q) (hs0 : 0 ≤ s)
    (hs : s ≤ (2 : ℝ) ^ ((Ke : ℝ) * e) * Q ^ Kq) :
    (K₁ : ℝ) * s ^ K₁ ≤ (2 : ℝ) ^ (((Ke * K₁ : ℕ) : ℝ) * e) * Q ^ (Kq * K₁ + K₁) := by
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have h1 : s ^ K₁ ≤ (2 : ℝ) ^ (((Ke * K₁ : ℕ) : ℝ) * e) * Q ^ (Kq * K₁) := by
    calc s ^ K₁ ≤ ((2 : ℝ) ^ ((Ke : ℝ) * e) * Q ^ Kq) ^ K₁ := pow_le_pow_left₀ hs0 hs K₁
      _ = (2 : ℝ) ^ (((Ke * K₁ : ℕ) : ℝ) * e) * Q ^ (Kq * K₁) := by
        rw [mul_pow, two_rpow_pow, ← pow_mul]
        congr 2
        push_cast
        ring
  calc (K₁ : ℝ) * s ^ K₁
      ≤ Q ^ K₁ * ((2 : ℝ) ^ (((Ke * K₁ : ℕ) : ℝ) * e) * Q ^ (Kq * K₁)) :=
        mul_le_mul (natCast_le_pow hQ K₁) h1 (pow_nonneg hs0 _) (pow_nonneg hQ0 _)
    _ = (2 : ℝ) ^ (((Ke * K₁ : ℕ) : ℝ) * e) * Q ^ (Kq * K₁ + K₁) := by
        rw [pow_add]
        ring

/-- The cost of the lifting certificate is `2^{O(e)}` times a polynomial. -/
@[blueprint "lem:certified-arith-lift"
  (statement := /-- \emph{The top-level arithmetic.} Let $e\ge0$, $D\ge2$, and let $Y\ge0$
    satisfy $Y\le2\cdot2^{a\,e}$. Then for every $K_1$:
    $K_1\,(Y\,D)^{K_1}\le2^{aK_1e}\,D^{3K_1}$. (With $Y=2^{2b}(S+1)$, $S$ the charge of
    \texttt{thm:network-sem}, $e=M/\log_2\log_2(M+4)$ and $D=|[\![P]\!]|+2$: the cost
    $K_1(\mathrm{poly}(S)2^{O(b)}D)^{K_1}$ of the certified layer is
    $2^{O(e)}\mathrm{poly}(D)$.) -/)]
theorem lift_arith {a K₁ : ℕ} {e Y D : ℝ} (hY0 : 0 ≤ Y)
    (hY : Y ≤ 2 * (2 : ℝ) ^ ((a : ℝ) * e)) (hD : 2 ≤ D) :
    (K₁ : ℝ) * (Y * D) ^ K₁ ≤ (2 : ℝ) ^ (((a * K₁ : ℕ) : ℝ) * e) * D ^ (3 * K₁) := by
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hR : (0 : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) * e) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h1 : (Y * D) ^ K₁ ≤ (2 * (2 : ℝ) ^ ((a : ℝ) * e) * D) ^ K₁ :=
    pow_le_pow_left₀ (mul_nonneg hY0 hD0) (mul_le_mul_of_nonneg_right hY hD0) K₁
  have h2 : (2 * (2 : ℝ) ^ ((a : ℝ) * e) * D) ^ K₁
      = (2 : ℝ) ^ K₁ * (2 : ℝ) ^ (((a * K₁ : ℕ) : ℝ) * e) * D ^ K₁ := by
    rw [mul_pow, mul_pow, two_rpow_pow]
    congr 3
    push_cast
    ring
  have h3 : (2 : ℝ) ^ K₁ ≤ D ^ K₁ := pow_le_pow_left₀ (by norm_num) hD K₁
  have hR' : (0 : ℝ) ≤ (2 : ℝ) ^ (((a * K₁ : ℕ) : ℝ) * e) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  calc (K₁ : ℝ) * (Y * D) ^ K₁
      ≤ D ^ K₁ * ((2 : ℝ) ^ K₁ * (2 : ℝ) ^ (((a * K₁ : ℕ) : ℝ) * e) * D ^ K₁) :=
        mul_le_mul (natCast_le_pow hD K₁) (h1.trans_eq h2)
          (pow_nonneg (mul_nonneg hY0 hD0) _) (pow_nonneg hD0 _)
    _ ≤ D ^ K₁ * (D ^ K₁ * (2 : ℝ) ^ (((a * K₁ : ℕ) : ℝ) * e) * D ^ K₁) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hR')
          (pow_nonneg hD0 _)
    _ = (2 : ℝ) ^ (((a * K₁ : ℕ) : ℝ) * e) * D ^ (3 * K₁) := by
        rw [show 3 * K₁ = K₁ + K₁ + K₁ by ring, pow_add, pow_add]
        ring

@[blueprint "aux:certified-arith-mono"
  (statement := /-- For $e\ge0$, $Q\ge1$ and natural numbers $x\le K_e$, $y\le K_q$:
    $2^{xe}Q^y\le2^{K_ee}Q^{K_q}$. -/)]
theorem bound_mono {x y Ke Kq : ℕ} {e Q : ℝ} (he : 0 ≤ e) (hQ : 1 ≤ Q) (hx : x ≤ Ke)
    (hy : y ≤ Kq) :
    (2 : ℝ) ^ ((x : ℝ) * e) * Q ^ y ≤ (2 : ℝ) ^ ((Ke : ℝ) * e) * Q ^ Kq :=
  mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hx) he))
    (pow_le_pow_right₀ hQ hy) (pow_nonneg (by linarith) _)
    (Real.rpow_pos_of_pos (by norm_num) _).le

/-- The cost of the passage from the network to the CNF keeps the form of the bound. -/
@[blueprint "lem:certified-arith-cnf"
  (statement := /-- Let $e\ge0$, $Q\ge2$, $0\le D\le c_0Q$ and
    $s_1\le2^{K_ee}D^{K_0}$. Then for every $K_2$, with
    $G=(c_0^{K_0}+K_2c_0^{K_2}+1)+(K_0+K_2+1)$:
    $s_1+K_2D^{K_2}+Q\le2^{K_ee}Q^{G}$. (The description size $D$ of the incidence network of
    a $k$-CNF is at most $12\cdot2^{5k}$ times its encoding length $Q$; all constants are
    absorbed by the polynomial factor, the constant of the exponent is unchanged.) -/)]
theorem cnf_arith {Ke K₀ K₂ c₀ : ℕ} {e Q D s₁ : ℝ} (he : 0 ≤ e) (hQ : 2 ≤ Q) (hD0 : 0 ≤ D)
    (hDQ : D ≤ (c₀ : ℝ) * Q) (hs₁ : s₁ ≤ (2 : ℝ) ^ ((Ke : ℝ) * e) * D ^ K₀) :
    s₁ + (K₂ : ℝ) * D ^ K₂ + Q
      ≤ (2 : ℝ) ^ ((Ke : ℝ) * e)
        * Q ^ ((c₀ ^ K₀ + K₂ * c₀ ^ K₂ + 1) + (K₀ + K₂ + 1)) := by
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hR1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * e) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) he)
  have hR0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * e) := by linarith
  have hDpow : ∀ n : ℕ, D ^ n ≤ (c₀ : ℝ) ^ n * Q ^ n := fun n => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hD0 hDQ n
  have hQg : ∀ n : ℕ, n ≤ K₀ + K₂ + 1 → Q ^ n ≤ Q ^ (K₀ + K₂ + 1) := fun n hn =>
    pow_le_pow_right₀ hQ1 hn
  have hg0 : (0 : ℝ) ≤ Q ^ (K₀ + K₂ + 1) := pow_nonneg hQ0 _
  have hc0 : ∀ n : ℕ, (0 : ℝ) ≤ (c₀ : ℝ) ^ n := fun n => pow_nonneg (Nat.cast_nonneg _) _
  have t1 : s₁ ≤ (2 : ℝ) ^ ((Ke : ℝ) * e) * ((c₀ : ℝ) ^ K₀ * Q ^ (K₀ + K₂ + 1)) := by
    refine hs₁.trans (mul_le_mul_of_nonneg_left ?_ hR0)
    exact (hDpow K₀).trans (mul_le_mul_of_nonneg_left (hQg K₀ (by omega)) (hc0 K₀))
  have t2 : (K₂ : ℝ) * D ^ K₂
      ≤ (2 : ℝ) ^ ((Ke : ℝ) * e) * ((K₂ : ℝ) * (c₀ : ℝ) ^ K₂ * Q ^ (K₀ + K₂ + 1)) := by
    have h1 : (K₂ : ℝ) * D ^ K₂ ≤ (K₂ : ℝ) * (c₀ : ℝ) ^ K₂ * Q ^ (K₀ + K₂ + 1) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (hDpow K₂).trans (mul_le_mul_of_nonneg_left (hQg K₂ (by omega)) (hc0 K₂))
    refine h1.trans (le_mul_of_one_le_left ?_ hR1)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc0 K₂)) hg0
  have t3 : Q ≤ (2 : ℝ) ^ ((Ke : ℝ) * e) * (1 * Q ^ (K₀ + K₂ + 1)) := by
    rw [one_mul]
    have h1 : Q ≤ Q ^ (K₀ + K₂ + 1) := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ (K₀ + K₂ + 1) := hQg 1 (by omega)
    exact h1.trans (le_mul_of_one_le_left hg0 hR1)
  have hC : (((c₀ ^ K₀ + K₂ * c₀ ^ K₂ + 1 : ℕ) : ℝ)) ≤ Q ^ (c₀ ^ K₀ + K₂ * c₀ ^ K₂ + 1) :=
    natCast_le_pow hQ _
  calc s₁ + (K₂ : ℝ) * D ^ K₂ + Q
      ≤ (2 : ℝ) ^ ((Ke : ℝ) * e)
          * ((((c₀ ^ K₀ + K₂ * c₀ ^ K₂ + 1 : ℕ) : ℝ)) * Q ^ (K₀ + K₂ + 1)) := by
        push_cast
        linarith
    _ ≤ (2 : ℝ) ^ ((Ke : ℝ) * e)
          * (Q ^ (c₀ ^ K₀ + K₂ * c₀ ^ K₂ + 1) * Q ^ (K₀ + K₂ + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hg0) hR0
    _ = (2 : ℝ) ^ ((Ke : ℝ) * e) * Q ^ ((c₀ ^ K₀ + K₂ * c₀ ^ K₂ + 1) + (K₀ + K₂ + 1)) := by
        rw [← pow_add]

/-! ## The description size of a network -/

/-- The expression of the target function of a network of bounded degree has size linear in
the numbers of vertices and wires. -/
@[blueprint "lem:certified-size-target"
  (statement := /-- \emph{The description size of a network of bounded degree.} For a
    Boolean incidence network of maximum degree at most $\Delta$:
    $|[\![P]\!]|+2\le12\cdot2^\Delta\,(|U|+|V|+|E|+2)$. For the incidence network of a
    CNF $F$, $|U|+|V|+|E|$ is the encoding length of $F$. -/)]
theorem size_targetExpr_le {U V E : Type*} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V]
    [Fintype E] [FinEnum E] [DecidableEq U]
    [DecidableEq V] [DecidableEq E] (N : Network U V E) {Δ : ℕ} (hΔ : N.MaxDegLE Δ) :
    N.targetExpr.size + 2
      ≤ 12 * 2 ^ Δ * (Fintype.card U + Fintype.card V + Fintype.card E + 2) := by
  have hU : ∀ u ∈ enum U, (N.predUExpr u).size ≤ 3 * 2 ^ Δ := fun u _ => by
    refine (size_tabOf_le _ _ fun x => by split_ifs <;> simp).trans ?_
    refine Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [Network.varsU, List.length_map, length_filter_enum]
    exact hΔ.1 u
  have hV : ∀ v ∈ enum V, (N.predVExpr v).size ≤ 3 * 2 ^ Δ := fun v _ => by
    refine (size_tabOf_le _ _ fun x => by split_ifs <;> simp).trans ?_
    refine Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [Network.varsV, List.length_map, length_filter_enum]
    exact hΔ.2 v
  have hE : ∀ e ∈ enum E, (Network.wireTab e).size ≤ 12 := fun e _ =>
    size_tabOf_le _ _ fun x => by split_ifs <;> simp
  have h1 := sizeList_map_le (enum U) N.predUExpr _ hU
  have h2 := sizeList_map_le (enum V) N.predVExpr _ hV
  have h3 := sizeList_map_le (enum E) Network.wireTab _ hE
  rw [length_enum] at h1 h2 h3
  simp only [Network.targetExpr, Network.phiExpr, Network.wireExpr, Expr.size,
    Expr.sizeList_append]
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ Δ := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_two_pow
  rw [← hP] at h1 h2 ⊢
  have h4 : Fintype.card E * 12 ≤ 12 * P * Fintype.card E := by nlinarith
  nlinarith

/-! ## `thm:network`: the certificate of `P = 0` -/

/-- **`thm:network`, certified**: a Boolean incidence network of bounded degree without
solutions has a certified derivation of `P = 0` of constant operation depth and cost
`2^{O(M / log log M)} · poly(description size)`. -/
@[blueprint "thm:network"
  (statement := /-- \textbf{Bounded-degree Boolean incidence CSP, certified} (Theorem
    \texttt{thm:network}). There is an absolute constant $K_q$, and for every degree bound
    $\Delta$ a constant $K_e=K_e(\Delta)$, such that for every Boolean incidence network of
    maximum degree at most $\Delta$ with $M$ wires whose constraints are unsatisfiable
    ($P\equiv0$) there is a certified derivation
    $$\mathsf{Cert}[c_\ast,s]\vdash\ \Rightarrow[\![P]\!]=\underline0,\qquad
      s\le2^{K_e\,M/\log_2\log_2(M+4)}\,(|[\![P]\!]|+2)^{K_q},$$
    on the independent endpoint bits, where $|[\![P]\!]|$ is the description size of the
    network (all local truth tables). The operation depth $c_\ast$ and the degree $K_q$ are
    absolute; $K_e=\max(30,(204+408(4\Delta+1))K_1)$ is linear in $\Delta$ ($K_1$ the
    constant of \texttt{prop:abstractlift}). For $M<2^{2^{14}}$ the derivation is one truth
    table on the $2M$ endpoint bits; otherwise it is the certificate of
    \texttt{prop:abstractlift} for the atlas and the descent blocks of
    \texttt{thm:network-sem}. (Paper: ``a deterministic uniform constructor
    produces a bounded-depth threshold-Frege proof of $P(X)=0$ on the independent endpoint
    bits \dots\ its time and symbol size are
    $2^{O(M/\log\log(M+4))}\mathrm{poly}(\text{network description size})$''; the
    threshold-Frege proof is obtained by the compile theorem \texttt{lem:arith}.) -/)]
theorem network_target_cert : ∃ Kq : ℕ, ∀ Δ : ℕ, ∃ Ke : ℕ, ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
      [DecidableEq U] [DecidableEq V]
    [DecidableEq E] (N : Network U V E), N.MaxDegLE Δ → (∀ ξ, N.target ξ = 0) →
    ∃ s : ℕ, Derives (∅ : Set (Judgement (E ⊕ E))) certDepth s
        ([] ⟹ᶜ [.eq N.targetExpr (.const 0)]) ∧
      (s : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * sparseExponent (Fintype.card E))
        * ((N.targetExpr.size : ℝ) + 2) ^ Kq := by
  obtain ⟨K₁, hK₁⟩ := network_lift_cert.{u₁, u₂, u₃}
  refine ⟨max 2 (3 * K₁), fun Δ => ⟨max 30 ((204 + netConst Δ 1) * K₁),
    fun U V E _ _ _ _ _ _ _ _ _ N hΔ h0 => ?_⟩⟩
  have he0 : 0 ≤ sparseExponent (Fintype.card E) := sparseExponent_nonneg _
  have hD2 : (2 : ℝ) ≤ (N.targetExpr.size : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (N.targetExpr.size : ℝ) := Nat.cast_nonneg _
    linarith
  have hD1 : (1 : ℝ) ≤ (N.targetExpr.size : ℝ) + 2 := by linarith
  by_cases hsmall : Fintype.card E < netThreshold
  · /-- Step 1 (small networks): one truth table on all the $2M$ endpoint bits; for
    $M<2^{2^{14}}$, $2M\le30\,M/\log_2\log_2(M+4)$. -/
    refine ⟨_, Derives.tt_eq (enum (E ⊕ E)) N.targetExpr (.const 0)
      (fun v _ => mem_enum v) (fun v _ => mem_enum v)
      (fun σ => by rw [N.eval_targetExpr, h0 σ]; rfl)
      (by
        have h := N.opDepth_targetExpr_le
        simp only [Expr.opDepth, certDepth]
        omega), ?_⟩
    have hlen : (enum (E ⊕ E)).length = Fintype.card E + Fintype.card E := by
      rw [length_enum, Fintype.card_sum]
    have hc0 : (Expr.const 0 : Expr (E ⊕ E)).size = 2 := by simp [Expr.size]
    rw [hlen, hc0]
    have hM := natCast_le_sparseExponent_of_lt_threshold hsmall
    have h1 : ((2 : ℝ) ^ (Fintype.card E + Fintype.card E))
        ≤ (2 : ℝ) ^ (((30 : ℕ) : ℝ) * sparseExponent (Fintype.card E)) := by
      refine two_pow_le_rpow ?_
      push_cast
      linarith
    have h2 : ((N.targetExpr.size : ℝ) + 2 + 2) ≤ ((N.targetExpr.size : ℝ) + 2) ^ 2 :=
      add_four_le_sq (Nat.cast_nonneg _)
    calc ((2 ^ (Fintype.card E + Fintype.card E) * (N.targetExpr.size + 2 + 2) : ℕ) : ℝ)
        = (2 : ℝ) ^ (Fintype.card E + Fintype.card E) * ((N.targetExpr.size : ℝ) + 2 + 2) := by
          push_cast
          ring
      _ ≤ (2 : ℝ) ^ (((30 : ℕ) : ℝ) * sparseExponent (Fintype.card E))
            * ((N.targetExpr.size : ℝ) + 2) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).le
      _ ≤ _ := bound_mono he0 hD1 (le_max_left _ _) (le_max_left _ _)
  · /-- Step 2 (large networks): the atlas and the descent blocks of
    \texttt{thm:network-sem} and the certificate of \texttt{prop:abstractlift}. -/
    have hM : netThreshold ≤ Fintype.card E := not_lt.1 hsmall
    obtain ⟨A, blk, hd, -, hA, hblk, hS⟩ := network_sem Δ N hΔ hM
    have hadm := netAdmissible_of_threshold_le hM
    refine ⟨_, hK₁ U V E N _ _ (4 * Δ) _ _ A blk hA hd hblk h0, ?_⟩
    /-- Step 3: $2^{d+1}\le b$, because $r\,2^d\le4^d\le M$ and $2M\le r\,b$. -/
    have hdb : 2 ^ (netDim (Fintype.card E) + 1) ≤ netBlock (Fintype.card E) := by
      have h4 := hadm.four_pow_dim_le
      have hrd := hadm.depth_le_dim
      have hr := netDepth_pos (Fintype.card E)
      have hb := (netBlock_spec (Fintype.card E)).1
      have hd2 : netDim (Fintype.card E) ≤ 2 ^ netDim (Fintype.card E) :=
        (Nat.lt_two_pow_self).le
      have h44 : (4 : ℕ) ^ netDim (Fintype.card E)
          = 2 ^ netDim (Fintype.card E) * 2 ^ netDim (Fintype.card E) := by
        rw [← mul_pow]
        norm_num
      have h5 : netDepth (Fintype.card E) * 2 ^ (netDim (Fintype.card E) + 1)
          ≤ netDepth (Fintype.card E) * netBlock (Fintype.card E) := by
        calc netDepth (Fintype.card E) * 2 ^ (netDim (Fintype.card E) + 1)
            = 2 * (netDepth (Fintype.card E) * 2 ^ netDim (Fintype.card E)) := by
              rw [pow_succ]
              ring
          _ ≤ 2 * (2 ^ netDim (Fintype.card E) * 2 ^ netDim (Fintype.card E)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (hrd.trans hd2))
          _ ≤ 2 * Fintype.card E := Nat.mul_le_mul_left 2 (h44 ▸ h4)
          _ ≤ _ := hb
      exact Nat.le_of_mul_le_mul_left h5 hr
    /-- Step 4: in natural numbers, the cost is at most
    $K_1\,(2^{2b}(S+1)(|[\![P]\!]|+2))^{K_1}$. -/
    have hnat : 2 ^ netBlock (Fintype.card E) * 2 ^ 2 ^ (netDim (Fintype.card E) + 1)
          * (A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) + 1) * (N.targetExpr.size + 2)
        ≤ 2 ^ (2 * netBlock (Fintype.card E))
          * (A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) + 1) * (N.targetExpr.size + 2) := by
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
      calc 2 ^ netBlock (Fintype.card E) * 2 ^ 2 ^ (netDim (Fintype.card E) + 1)
          ≤ 2 ^ netBlock (Fintype.card E) * 2 ^ netBlock (Fintype.card E) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 0 < 2) hdb)
        _ = 2 ^ (2 * netBlock (Fintype.card E)) := by rw [two_mul, pow_add]
    /-- Step 5: $b\le102\,M/\log_2\log_2(M+4)$ and
    $S\le2^{408(4\Delta+1)M/\log_2\log_2(M+4)}$. -/
    have hb : ((netBlock (Fintype.card E) : ℕ) : ℝ)
        ≤ 102 * sparseExponent (Fintype.card E) := by
      have h1 : ((netDepth (Fintype.card E) * netBlock (Fintype.card E) : ℕ) : ℝ)
          ≤ ((3 * Fintype.card E : ℕ) : ℝ) := by
        exact_mod_cast netDepth_mul_netBlock_le hM
      have hr : (0 : ℝ) < (netDepth (Fintype.card E) : ℝ) := by
        exact_mod_cast netDepth_pos (Fintype.card E)
      have h2 := hadm.div_depth_le
      have h3 : ((netBlock (Fintype.card E) : ℕ) : ℝ)
          ≤ 3 * ((Fintype.card E : ℝ) / (netDepth (Fintype.card E) : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hr]
        push_cast at h1
        linarith
      linarith
    have hSle : ((A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent (Fintype.card E)) := by
      have h1 := hS 1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * netBlock (Fintype.card E)) :=
        one_le_pow₀ (by norm_num)
      have h3 : (0 : ℝ) ≤ ((A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      rw [pow_one] at h1
      exact (le_mul_of_one_le_right h3 h2).trans h1
    have hY : (2 : ℝ) ^ (2 * netBlock (Fintype.card E))
          * (((A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℕ) : ℝ) + 1)
        ≤ 2 * (2 : ℝ) ^ (((204 + netConst Δ 1 : ℕ) : ℝ) * sparseExponent (Fintype.card E)) := by
      have h1 : (2 : ℝ) ^ (2 * netBlock (Fintype.card E))
          ≤ (2 : ℝ) ^ ((204 : ℝ) * sparseExponent (Fintype.card E)) := by
        refine two_pow_le_rpow ?_
        push_cast
        linarith
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent (Fintype.card E)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) he0)
      have h3 : (((A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℕ) : ℝ) + 1)
          ≤ 2 * (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent (Fintype.card E)) := by
        linarith
      have h4 : (2 : ℝ) ^ (((204 + netConst Δ 1 : ℕ) : ℝ) * sparseExponent (Fintype.card E))
          = (2 : ℝ) ^ ((204 : ℝ) * sparseExponent (Fintype.card E))
            * (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent (Fintype.card E)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring
      rw [h4]
      calc (2 : ℝ) ^ (2 * netBlock (Fintype.card E))
            * (((A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℕ) : ℝ) + 1)
          ≤ (2 : ℝ) ^ ((204 : ℝ) * sparseExponent (Fintype.card E))
            * (2 * (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent (Fintype.card E))) :=
            mul_le_mul h1 h3 (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = _ := by ring
    /-- Step 6: the top-level arithmetic. -/
    have hY0 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * netBlock (Fintype.card E))
        * (((A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℕ) : ℝ) + 1) := by positivity
    have hfinal := lift_arith (K₁ := K₁) hY0 hY hD2
    have hcast : ((K₁ * (2 ^ netBlock (Fintype.card E)
          * 2 ^ 2 ^ (netDim (Fintype.card E) + 1)
          * (A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) + 1)
          * (N.targetExpr.size + 2)) ^ K₁ : ℕ) : ℝ)
        ≤ (K₁ : ℝ) * ((2 : ℝ) ^ (2 * netBlock (Fintype.card E))
          * (((A.liftCharge (4 * Δ) (netDepth (Fintype.card E)) : ℕ) : ℝ) + 1)
          * ((N.targetExpr.size : ℝ) + 2)) ^ K₁ := by
      have h := Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left hnat K₁)
      have h' := (Nat.cast_le (α := ℝ)).2 h
      push_cast at h' ⊢
      exact h'
    exact hcast.trans (hfinal.trans
      (bound_mono he0 hD1 (le_max_right _ _) (le_max_right _ _)))

/-! ## The certified refutation of a CNF of bounded occurrence -/

@[blueprint "aux:certified-card-cnf-network"
  (statement := /-- The incidence network of a CNF $F$ on $m$ variables has
    $|U|+|V|+|E|=|F|$ (variables, clauses and literal occurrences: the encoding length). -/)]
theorem card_toNetwork {m : ℕ} (H : CNF m) :
    Fintype.card (Fin m) + Fintype.card (Fin H.length) + Fintype.card H.Occ = H.encLength := by
  rw [Fintype.card_fin, Fintype.card_fin, H.card_occ]
  rfl

/-- **The certified refutation of a CNF of bounded occurrence.** -/
@[blueprint "aux:certified-cnf"
  (statement := /-- \textbf{Certified refutations of bounded-occurrence CNFs.} For every
    width bound $k$ there are $K_e,K_q$ such that every unsatisfiable CNF $H$ of width at
    most $k$ in which every variable occurs in at most five clauses, with $M$ literal
    occurrences, has a certified derivation of the empty judgement from the judgements of its
    clauses,
    $$\mathsf{Cert}[c_\ast,s]\vdash_{\{\Rightarrow\ell_1,\dots,\ell_j\ :\
      (\ell_1,\dots,\ell_j)\in H\}}\ \Rightarrow,\qquad
      s\le2^{K_e\,M/\log_2\log_2(M+4)}\,(|H|+2)^{K_q} .$$
    The constant $K_e$ of the exponent is linear in $k$; the degree $K_q$ absorbs the factor
    $12\cdot2^{5k}$ between the description size of the network and $|H|$.
    Proof: the incidence network of $H$ has maximum degree at most $5k$ and no solution;
    \texttt{thm:network} certifies $P=0$ on the endpoint bits, then the constraints are
    refuted and the endpoint bits are replaced by the variables of $H$. -/)]
theorem cnf_cert (k : ℕ) : ∃ Ke Kq : ℕ, ∀ (m : ℕ) (H : CNF m), H.width ≤ k → H.maxOcc ≤ 5 →
    ¬ H.Satisfiable →
    ∃ s : ℕ, Derives (cnfHyps H) certDepth s ([] ⟹ᶜ []) ∧
      (s : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * sparseExponent H.numLits)
        * ((H.encLength : ℝ) + 2) ^ Kq := by
  obtain ⟨K₀, hK₀'⟩ := network_target_cert.{0, 0, 0}
  obtain ⟨Ke₀, hK₀⟩ := hK₀' (k * 5)
  obtain ⟨K₂, hK₂⟩ := network_refute_cert.{0, 0, 0}
  obtain ⟨K₃, hK₃⟩ := cnf_of_network_cert
  refine ⟨Ke₀ * K₃, (((12 * 2 ^ (k * 5)) ^ K₀ + K₂ * (12 * 2 ^ (k * 5)) ^ K₂ + 1)
    + (K₀ + K₂ + 1)) * K₃ + K₃, fun m H hw hocc hunsat => ?_⟩
  /-- Step 1: the incidence network has maximum degree $\le5k$ and $P\equiv0$;
  \texttt{thm:network}. -/
  obtain ⟨s₁, hd₁, hs₁⟩ := hK₀ (Fin m) (Fin H.length) H.Occ H.toNetwork
    (H.toNetwork_maxDegLE k 5 hw hocc) (target_toNetwork_eq_zero H hunsat)
  /-- Step 2: the constraints are refuted, and the endpoint bits are replaced by the
  variables. -/
  have hd₂ := hK₂ (Fin m) (Fin H.length) H.Occ H.toNetwork s₁ hd₁
  have hd₃ := hK₃ m H _ hd₂
  refine ⟨_, hd₃, ?_⟩
  /-- Step 3: the bound. -/
  rw [H.card_occ] at hs₁
  have he0 : 0 ≤ sparseExponent H.numLits := sparseExponent_nonneg _
  have hQ : (2 : ℝ) ≤ (H.encLength : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (H.encLength : ℝ) := Nat.cast_nonneg _
    linarith
  have hD0 : (0 : ℝ) ≤ (H.toNetwork.targetExpr.size : ℝ) + 2 := by positivity
  have hDQ : (H.toNetwork.targetExpr.size : ℝ) + 2
      ≤ ((12 * 2 ^ (k * 5) : ℕ) : ℝ) * ((H.encLength : ℝ) + 2) := by
    have h := size_targetExpr_le H.toNetwork (H.toNetwork_maxDegLE k 5 hw hocc)
    rw [card_toNetwork] at h
    exact_mod_cast h
  have h1 := cnf_arith (K₂ := K₂) he0 hQ hD0 hDQ hs₁
  have hs0 : (0 : ℝ) ≤ (s₁ : ℝ) + (K₂ : ℝ) * ((H.toNetwork.targetExpr.size : ℝ) + 2) ^ K₂
      + ((H.encLength : ℝ) + 2) := by positivity
  have h2 := compile_arith (K₁ := K₃) hQ hs0 h1
  refine le_trans (le_of_eq ?_) h2
  push_cast
  ring

/-! ## The bounded-occurrence case of the main theorem -/

@[blueprint "aux:certified-enc-clause"
  (statement := /-- The PTK sequent of the judgement of a clause is the clause sequent
    $\Rightarrow\ell_1,\dots,\ell_k$. -/)]
theorem encJ_clauseJ (T : ArithTemplates) {n : ℕ} (C : Clause n) :
    encJ T (clauseJ C) = C.toSequent := by
  simp only [encJ, clauseJ, Clause.toSequent, Formula.ofClause, List.map_nil, List.map_map]
  congr 1

@[blueprint "aux:certified-enc-cnf-hyps"
  (statement := /-- The PTK sequents of the judgements of the clauses of a CNF are clause
    sequents of the CNF: the hypotheses of a PTK refutation. -/)]
theorem image_encJ_cnfHyps_subset (T : ArithTemplates) {n : ℕ} (F : CNF n) :
    encJ T '' cnfHyps F ⊆ F.hyps := by
  rintro _ ⟨J, ⟨C, hC, rfl⟩, rfl⟩
  rw [encJ_clauseJ]
  exact CNF.mem_hyps_iff.2 ⟨C, hC, rfl⟩

end Certified

open Certified Cert in
/-- **The bounded-occurrence case of the main theorem from the arithmetic package**, modulo
the certificates of `TC0SubExp.Certified.Statements` and the compile theorem. -/
@[blueprint "thm:certified-sparsecase"
  (statement := /-- \textbf{The bounded-occurrence case from the arithmetic package.} For
    every arithmetic package $\mathcal A$ (with template depth $d_0$) and every width
    $k\ge2$ there is $c$ such that every unsatisfiable CNF $H$ of width at most $k$ in which
    every variable occurs in at most five clauses has a PTK refutation of depth at most
    $$D=(c_\ast+2)(d_0+2)+8=18\,(d_0+2)+8$$
    and size at most $2^{c\,M/\log_2\log_2(M+4)}(|H|+2)^c$, $M$ the number of literal
    occurrences; hence $\mathrm{SparseCase}$, and with Lemma \texttt{lem:uniformtransfer}
    the main theorem. Proof: the certified refutation of \texttt{aux:certified-cnf} is
    compiled by \texttt{lem:arith}; the sequents of the clause judgements are the clause
    sequents and the sequent of the empty judgement is the empty sequent. The depth does not
    depend on $k$. -/)]
theorem sparseCase_of_arithPackage (A : ArithPackage) : SparseCase := by
  refine sparseCase_of_incidence fun k _ => ?_
  obtain ⟨Ke, Kq, hK⟩ := cnf_cert k
  obtain ⟨K₁, hK₁⟩ := Cert.compile.{0} A certDepth
  refine ⟨compileDepth A.d₀ certDepth, max (Ke * K₁) (Kq * K₁ + K₁),
    fun m H hw hocc hunsat => ?_⟩
  /-- Step 1: the certified refutation, compiled. -/
  obtain ⟨s, hs, hsb⟩ := hK m H hw hocc hunsat
  have h := (hK₁ (Fin m) (cnfHyps H) s _ hs).mono_hyps
    (image_encJ_cnfHyps_subset A.toArithTemplates H)
  obtain ⟨π, hπ, hlast, hdepth, hsize⟩ := h
  /-- Step 2: it is a PTK refutation of $H$. -/
  refine ⟨⟨π, hπ, hlast⟩, hdepth, ?_⟩
  /-- Step 3: the size. -/
  have he0 : 0 ≤ sparseExponent H.numLits := sparseExponent_nonneg _
  have hQ : (2 : ℝ) ≤ (H.encLength : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (H.encLength : ℝ) := Nat.cast_nonneg _
    linarith
  have h1 := compile_arith (K₁ := K₁) hQ (Nat.cast_nonneg s) hsb
  have h2 : ((PTK.Derivation.size π : ℕ) : ℝ) ≤ ((K₁ * s ^ K₁ : ℕ) : ℝ) := Nat.cast_le.2 hsize
  push_cast at h2
  exact h2.trans (h1.trans
    (bound_mono he0 (by linarith) (le_max_left _ _) (le_max_right _ _)))

end TC0SubExp
