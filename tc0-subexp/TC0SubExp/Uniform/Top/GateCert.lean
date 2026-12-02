import TC0SubExp.Uniform.Top.Gate
import TC0SubExp.Uniform.Top.Params

/-!
# The gate is polynomial-time (stage P2, part I-gate, step 1)

In a model for first-order certificates (`PolyTimeCertFOModel`; numbers in unary), the numbers
of an input (`gE`, `gW`, `gC`, `netEll`, `netDim`, `netDepth`, `netBlock` of `gE`), the tests
(`gOcc`, `powLe`, `isLarge`), the gate `gateOk`, the gated input `gate` and the input of the large
branch `gateL` are polynomial-time.

* `Nat.clog 2` from `clog_two_eq_countP` (`Top/Params.lean`) with the capped power `minPow2`;
  `Nat.log 2 n = #{i < n | 2^(i+1) ≤ n}` (`log_two_eq_countP`), also with `minPow2`;
* quotients and products of unary numbers: `PTK.SumLawsCountCert.div_polyTime`,
  `mul_polyTime`; the constant `netThreshold` is a constant function.
-/

namespace TC0SubExp

namespace Uniform

namespace Gate

open Certified CertFO

/-! ## The binary logarithm as a count -/

@[blueprint "uni:gate-log-count"
  (statement := /-- For every $n$: $\lfloor\log_2n\rfloor=\#\{i<n\mid\min(n+1,2^{i+1})\le n\}$
    (both sides are $0$ at $n=0$). -/)]
theorem log_two_eq_countP (n : ℕ) :
    Nat.log 2 n = (List.range n).countP fun i => decide (minPow2 (n + 1) (i + 1) ≤ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hle : Nat.log 2 n ≤ n := (Nat.log_lt_self 2 hn.ne').le
  have : ∀ i, decide (minPow2 (n + 1) (i + 1) ≤ n) = decide (i < Nat.log 2 n) := by
    intro i
    rw [decide_eq_decide, minPow2, Nat.lt_iff_add_one_le, Nat.le_log_iff_pow_le (by norm_num)
      hn.ne']
    omega
  simp only [this]
  rw [PTK.SumLawsCountCert.countP_range_lt, min_eq_right hle]

section Cert

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

namespace PolyTime

@[fun_prop, blueprint "uni:gate-and-poly-time"
  (statement := /-- The conjunction of two polynomial-time Booleans is polynomial-time. -/)]
theorem band {b c : α → Bool} (hb : PolyTime b) (hc : PolyTime c) :
    PolyTime fun x => b x && c x :=
  (show PolyTime fun x => bif b x then c x else false by fun_prop).congr fun x => by
    cases b x <;> rfl

@[fun_prop, blueprint "uni:gate-log-poly-time"
  (statement := /-- $x\mapsto\lfloor\log_2n(x)\rfloor$ is polynomial-time (unary). -/)]
theorem log2 {n : α → ℕ} (hn : PolyTime n) : PolyTime fun x => Nat.log 2 (n x) :=
  (show PolyTime fun x => (List.range (n x)).countP fun i =>
      decide (minPow2 (n x + 1) (i + 1) ≤ n x) by fun_prop).congr fun x =>
    (log_two_eq_countP _).symm

@[fun_prop, blueprint "uni:gate-clog-poly-time"
  (statement := /-- $x\mapsto\lceil\log_2n(x)\rceil$ is polynomial-time (unary). -/)]
theorem clog2 {n : α → ℕ} (hn : PolyTime n) : PolyTime fun x => Nat.clog 2 (n x) :=
  (show PolyTime fun x => (List.range (n x)).countP fun i =>
      decide (minPow2 (n x) i < n x) by fun_prop).congr fun x =>
    (clog_two_eq_countP _).symm

@[fun_prop, blueprint "uni:gate-net-ell-poly-time"
  (statement := /-- $M\mapsto\ell(M)$ is polynomial-time. -/)]
theorem netEll' {M : α → ℕ} (hM : PolyTime M) : PolyTime fun x => netEll (M x) := by
  unfold netEll
  fun_prop

@[fun_prop, blueprint "uni:gate-net-dim-poly-time"
  (statement := /-- $M\mapsto d(M)$ is polynomial-time. -/)]
theorem netDim' {M : α → ℕ} (hM : PolyTime M) : PolyTime fun x => netDim (M x) := by
  unfold netDim
  fun_prop

@[fun_prop, blueprint "uni:gate-net-depth-poly-time"
  (statement := /-- $M\mapsto r(M)$ is polynomial-time. -/)]
theorem netDepth' {M : α → ℕ} (hM : PolyTime M) : PolyTime fun x => netDepth (M x) := by
  unfold netDepth
  fun_prop

@[fun_prop, blueprint "uni:gate-net-block-poly-time"
  (statement := /-- $M\mapsto b(M)$ is polynomial-time. -/)]
theorem netBlock' {M : α → ℕ} (hM : PolyTime M) : PolyTime fun x => netBlock (M x) := by
  unfold netBlock
  fun_prop

@[fun_prop, blueprint "uni:gate-pow-le-poly-time"
  (statement := /-- The test $2^k\le p$ is polynomial-time (unary). -/)]
theorem powLe' {k p : α → ℕ} (hk : PolyTime k) (hp : PolyTime p) :
    PolyTime fun x => powLe (k x) (p x) := by
  unfold powLe
  fun_prop

end PolyTime

@[fun_prop, blueprint "uni:gate-e-poly-time"
  (statement := /-- $x\mapsto M$ is polynomial-time. -/)]
theorem gE_polyTime : PolyTime gE := by
  unfold gE
  fun_prop

@[fun_prop, blueprint "uni:gate-w-poly-time"
  (statement := /-- $x\mapsto W$ is polynomial-time. -/)]
theorem gW_polyTime : PolyTime gW := by
  unfold gW
  fun_prop

@[fun_prop, blueprint "uni:gate-c-poly-time"
  (statement := /-- $x\mapsto c$ is polynomial-time. -/)]
theorem gC_polyTime : PolyTime gC := by
  unfold gC
  fun_prop

@[fun_prop, blueprint "uni:gate-occ-poly-time"
  (statement := /-- The occurrence test is polynomial-time. -/)]
theorem gOcc_polyTime : PolyTime gOcc := by
  unfold gOcc occCnt
  fun_prop

@[fun_prop, blueprint "uni:gate-is-large-poly-time"
  (statement := /-- The test $M_0\le M$ is polynomial-time. -/)]
theorem isLarge_polyTime : PolyTime isLarge :=
  PTK.SumLawsCountCert.decide_le_polyTime (m := fun _ : GateIn => netThreshold) (n := gE)
    (PolyTime.const _) gE_polyTime

@[fun_prop, blueprint "uni:gate-ok-poly-time"
  (statement := /-- \textbf{The gate is polynomial-time.} -/)]
theorem gateOk_polyTime : PolyTime gateOk := by
  unfold gateOk
  fun_prop

@[fun_prop, blueprint "uni:gate-gate-poly-time"
  (statement := /-- The gated input is polynomial-time. -/)]
theorem gate_polyTime : PolyTime gate := by
  have h : PolyTime fun x : GateIn => bif gateOk x then x else gateFallback := by fun_prop
  exact h.congr fun x => by unfold gate; cases gateOk x <;> rfl

@[fun_prop, blueprint "uni:gate-l-poly-time"
  (statement := /-- The input of the large branch is polynomial-time. -/)]
theorem gateL_polyTime : PolyTime gateL := by
  have h : PolyTime fun x : GateIn => bif isLarge (gate x) then gate x else xBig := by
    fun_prop
  exact h.congr fun x => by unfold gateL; cases isLarge (gate x) <;> rfl

end Cert

end Gate

end Uniform

end TC0SubExp
