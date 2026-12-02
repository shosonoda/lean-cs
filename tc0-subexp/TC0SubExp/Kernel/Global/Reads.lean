import TC0SubExp.Kernel.Global.Orb
import TC0SubExp.Kernel.Degree

/-!
# K5, part 3: reads, a good direction, index entropy

`Atlas.sum_readVec_le` (`lem:orb-reads`), `Atlas.exists_dir_readVec_le`
(`lem:orb-direction`), `Atlas.card_globalIndex_sharp_le` (`lem:orb-entropy`), with closed
forms.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

/-! ## Sizes of the index set of one orbit -/

namespace Kernel

@[blueprint "aux:global-card-tag-index"
  (statement := /-- $|\Lambda(D,W)|\le(W+1)(2^D+1)^D$. (Tested: T2.4.) -/)]
theorem card_tagIndex_le (D W : ℕ) : (tagIndex D W).card ≤ (W + 1) * (2 ^ D + 1) ^ D := by
  classical
  unfold tagIndex
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
  simp [Finset.prod_const, Finset.card_range]

@[blueprint "aux:global-deg-budget-trivial"
  (statement := /-- The sharp budget is at most the trivial degree bound:
    $\mathrm{bud}(D)\le D\,2^D$. (Tested: T2.4.) -/)]
theorem degBudget_le_mul_two_pow (D : ℕ) : degBudget D ≤ D * 2 ^ D := by
  unfold degBudget
  /- Step 1: every one of the $D$ terms is a minimum with $2^D$. -/
  calc _ ≤ ∑ _j ∈ Finset.Icc 1 D, 2 ^ D := Finset.sum_le_sum fun j _ => min_le_left _ _
    _ = D * 2 ^ D := by simp

@[blueprint "aux:global-card-tag-index-budget"
  (statement := /-- For $D\le d$: $|\Lambda(D,\mathrm{bud}(D))|\le 2^{d^2+3d}$.
    (Tested: T2.4.) -/)]
theorem card_tagIndex_degBudget_le {D d : ℕ} (h : D ≤ d) :
    (tagIndex D (degBudget D)).card ≤ 2 ^ (d ^ 2 + 3 * d) := by
  /- Step 1: $|\Lambda(D,W)|\le(W+1)(2^D+1)^D$ with $W=\mathrm{bud}(D)$. -/
  have h1 : (tagIndex D (degBudget D)).card ≤ (degBudget D + 1) * (2 ^ D + 1) ^ D :=
    card_tagIndex_le D _
  /- Step 2: $\mathrm{bud}(D)+1\le D2^D+1\le(D+1)2^D\le 2^{2D}$, because $D<2^D$. -/
  have h2 : degBudget D + 1 ≤ 2 ^ (2 * D) := by
    have hb := degBudget_le_mul_two_pow D
    have hD : D + 1 ≤ 2 ^ D := Nat.lt_two_pow_self
    have h1D : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    calc degBudget D + 1 ≤ D * 2 ^ D + 2 ^ D := Nat.add_le_add hb h1D
      _ = (D + 1) * 2 ^ D := by ring
      _ ≤ 2 ^ D * 2 ^ D := Nat.mul_le_mul_right _ hD
      _ = 2 ^ (2 * D) := by rw [← pow_add, two_mul]
  /- Step 3: $(2^D+1)^D\le(2^{D+1})^D$. -/
  have h3 : (2 ^ D + 1) ^ D ≤ 2 ^ ((D + 1) * D) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ D
    have h1D : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  /- Step 4: multiply, and use $D^2+3D\le d^2+3d$. -/
  calc (tagIndex D (degBudget D)).card ≤ (degBudget D + 1) * (2 ^ D + 1) ^ D := h1
    _ ≤ 2 ^ (2 * D) * 2 ^ ((D + 1) * D) := Nat.mul_le_mul h2 h3
    _ = 2 ^ (D ^ 2 + 3 * D) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (d ^ 2 + 3 * d) :=
        Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 3 h))

end Kernel

namespace Atlas

open Kernel

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

/-! ## 5. K5: reads, a good direction, index entropy -/

@[blueprint "aux:global-sum-read-vec"
  (statement := /-- The total read of an index is the total tag degree:
    $\sum_sr_s(\lambda)=\sum_\omega|\alpha_\omega|_1$. (Tested: T2.2.) -/)]
theorem sum_readVec (A : Atlas G d L) (lam : A.Index) :
    ∑ s, A.readVec lam s = ∑ ω : A.Orbit, ∑ i : Fin (A.orbitDim ω), (lam ω).2 i := by
  classical
  unfold readVec
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

@[blueprint "lem:orb-reads"
  (statement := /-- \textbf{Read bound} (Lemma \texttt{lem:orb}, reads). For every
    $\lambda\in\Lambda$ (cutoffs $w_\omega$),
    $$\sum_{s\in[d]}r_s(\lambda)\le\sum_\omega w_\omega ,$$
    because $|\alpha_\omega|_1\le k_\omega\le w_\omega$. Closed forms of the right-hand side:
    the next two statements. (Tested: T2.2.) -/)]
theorem sum_readVec_le (A : Atlas G d L) (w : A.Orbit → ℕ) (lam : A.Index)
    (hlam : lam ∈ A.globalIndex w) : ∑ s, A.readVec lam s ≤ ∑ ω, w ω := by
  classical
  rw [sum_readVec]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hmem : lam ω ∈ tagIndex (A.orbitDim ω) (w ω) := Fintype.mem_piFinset.mp hlam ω
  rw [tagIndex, Finset.mem_filter] at hmem
  obtain ⟨h1, h2⟩ := hmem
  have h1' : (lam ω).1 ≤ w ω := by
    have hlt := (Finset.mem_product.mp h1).1
    simp only [Finset.mem_range] at hlt
    omega
  omega

@[blueprint "aux:global-sum-sharp-cut"
  (statement := /-- The total sharp budget: $\sum_\omega\mathrm{bud}(d_\omega)\le 2N\sqrt d$,
    where $N$ is the number of cells (from $\mathrm{bud}(D)\le 2\cdot 2^D\sqrt D$,
    $d_\omega\le d$ and $\sum_\omega 2^{d_\omega}=N$). (Tested: T2.2.) -/)]
theorem sum_sharpCut_le (A : Atlas G d L) :
    ((∑ ω, A.sharpCut ω : ℕ) : ℝ) ≤ 2 * A.numCells * Real.sqrt d := by
  classical
  /- Step 1: $\mathrm{bud}(d_\omega)\le 2\cdot 2^{d_\omega}\sqrt{d_\omega}
    \le 2\cdot 2^{d_\omega}\sqrt d$. -/
  have hterm : ∀ ω : A.Orbit,
      ((A.sharpCut ω : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ A.orbitDim ω * Real.sqrt d := by
    intro ω
    have h1 : ((A.sharpCut ω : ℕ) : ℝ)
        ≤ 2 * (2 : ℝ) ^ A.orbitDim ω * Real.sqrt (A.orbitDim ω) :=
      degBudget_le_sqrt (A.orbitDim ω)
    have hdim : Real.sqrt (A.orbitDim ω) ≤ Real.sqrt d :=
      Real.sqrt_le_sqrt (by exact_mod_cast orbitDim_le A ω)
    have hpow : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ A.orbitDim ω := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hdim hpow)
  /- Step 2: $\sum_\omega 2^{d_\omega}=N$. -/
  have h : (∑ ω : A.Orbit, (2 : ℝ) ^ A.orbitDim ω) = (A.numCells : ℝ) := by
    rw [← sum_two_pow_orbitDim A]; push_cast; rfl
  calc ((∑ ω, A.sharpCut ω : ℕ) : ℝ)
      = ∑ ω, ((A.sharpCut ω : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ ω, (2 * (2 : ℝ) ^ A.orbitDim ω * Real.sqrt d) :=
        Finset.sum_le_sum fun ω _ => hterm ω
    _ = 2 * (∑ ω, (2 : ℝ) ^ A.orbitDim ω) * Real.sqrt d := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = 2 * (A.numCells : ℝ) * Real.sqrt d := by rw [h]

@[blueprint "aux:global-sum-paper-cut"
  (statement := /-- The total budget of the paper:
    $\sum_\omega\lceil 2q_\omega(\sqrt{d_\omega}+1)\rceil\le 2N(\sqrt d+1)+\#\text{orbits}$.
    (Tested: T2.2.) -/)]
theorem sum_paperCut_le (A : Atlas G d L) :
    ((∑ ω, A.paperCut ω : ℕ) : ℝ) ≤ 2 * A.numCells * (Real.sqrt d + 1) + A.numOrbits := by
  classical
  have hterm : ∀ ω : A.Orbit,
      ((A.paperCut ω : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ A.orbitDim ω * (Real.sqrt d + 1) + 1 := by
    intro ω
    have hceil : ((A.paperCut ω : ℕ) : ℝ)
        < 2 * (2 : ℝ) ^ A.orbitDim ω * (Real.sqrt (A.orbitDim ω) + 1) + 1 := by
      rw [paperCut]
      exact Nat.ceil_lt_add_one (by positivity)
    have hdim : Real.sqrt (A.orbitDim ω) ≤ Real.sqrt d :=
      Real.sqrt_le_sqrt (by exact_mod_cast orbitDim_le A ω)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ A.orbitDim ω := by positivity
    have h2 : (2 : ℝ) ^ A.orbitDim ω * (Real.sqrt (A.orbitDim ω) + 1)
        ≤ (2 : ℝ) ^ A.orbitDim ω * (Real.sqrt d + 1) := by
      have : Real.sqrt (A.orbitDim ω) + 1 ≤ Real.sqrt d + 1 := by linarith
      exact mul_le_mul_of_nonneg_left this (le_of_lt hpow)
    linarith
  have hnumOrbits : A.numOrbits = Fintype.card A.Orbit := rfl
  calc ((∑ ω, A.paperCut ω : ℕ) : ℝ)
      = ∑ ω, ((A.paperCut ω : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ ω, (2 * (2 : ℝ) ^ A.orbitDim ω * (Real.sqrt d + 1) + 1) :=
        Finset.sum_le_sum fun ω _ => hterm ω
    _ = 2 * (∑ ω, (2 : ℝ) ^ A.orbitDim ω) * (Real.sqrt d + 1) + A.numOrbits := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hnumOrbits]
        have : ∑ ω : A.Orbit, 2 * (2 : ℝ) ^ A.orbitDim ω * (Real.sqrt d + 1)
            = 2 * (Real.sqrt d + 1) * ∑ ω : A.Orbit, (2 : ℝ) ^ A.orbitDim ω := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
        rw [this]; ring
    _ = 2 * (A.numCells : ℝ) * (Real.sqrt d + 1) + A.numOrbits := by
        have h : (∑ ω : A.Orbit, (2 : ℝ) ^ A.orbitDim ω) = (A.numCells : ℝ) := by
          rw [← sum_two_pow_orbitDim A]; push_cast; rfl
        rw [h]

@[blueprint "aux:global-reads-sqrt"
  (statement := /-- Read bound, closed form: for the sharp cutoffs and every
    $\lambda\in\Lambda$, $\sum_sr_s(\lambda)\le 2N\sqrt d$ (the paper: $O(N\sqrt{d+1})$).
    (Tested: T2.2.) -/)]
theorem sum_readVec_le_sqrt (A : Atlas G d L) (lam : A.Index)
    (hlam : lam ∈ A.globalIndex A.sharpCut) :
    ((∑ s, A.readVec lam s : ℕ) : ℝ) ≤ 2 * A.numCells * Real.sqrt d := by
  have h1 : (∑ s, A.readVec lam s) ≤ ∑ ω, A.sharpCut ω :=
    sum_readVec_le A A.sharpCut lam hlam
  have h2 : ((∑ ω, A.sharpCut ω : ℕ) : ℝ) ≤ 2 * A.numCells * Real.sqrt d :=
    sum_sharpCut_le A
  have h3 : ((∑ s, A.readVec lam s : ℕ) : ℝ) ≤ ((∑ ω, A.sharpCut ω : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

@[blueprint "lem:orb-direction"
  (statement := /-- \textbf{A good direction} (averaging). If $d\ge1$, every
    $\lambda\in\Lambda$ has a direction $s$ with
    $$r_s(\lambda)\le\frac1d\sum_\omega w_\omega .$$ (Tested: T2.3.) -/)]
theorem exists_dir_readVec_le (A : Atlas G d L) (hd : 0 < d) (w : A.Orbit → ℕ) (lam : A.Index)
    (hlam : lam ∈ A.globalIndex w) : ∃ s : Fin d, d * A.readVec lam s ≤ ∑ ω, w ω := by
  by_contra h
  push Not at h
  have hread := sum_readVec_le A w lam hlam
  have hsum : ∑ s : Fin d, (∑ ω, w ω) < ∑ s : Fin d, d * A.readVec lam s := by
    apply Finset.sum_lt_sum
    · intro s _
      exact le_of_lt (h s)
    · exact ⟨⟨0, hd⟩, Finset.mem_univ _, h ⟨0, hd⟩⟩
  have hcard : (∑ _s : Fin d, (∑ ω, w ω)) = d * ∑ ω, w ω := by
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hmul : (∑ s : Fin d, d * A.readVec lam s) = d * ∑ s : Fin d, A.readVec lam s := by
    rw [Finset.mul_sum]
  rw [hcard, hmul] at hsum
  have hlt : ∑ ω, w ω < ∑ s : Fin d, A.readVec lam s := (Nat.mul_lt_mul_left hd).mp hsum
  omega

@[blueprint "aux:global-direction-sqrt"
  (statement := /-- A good direction, closed form: if $d\ge1$, for the sharp cutoffs every
    $\lambda\in\Lambda$ has a direction $s$ with $r_s(\lambda)\le 2N/\sqrt d$ (the paper's
    ``good direction'', $R_s\le C\,TN/\sqrt d$ with $T=1$ and $C=2$). (Tested: T2.3.) -/)]
theorem exists_dir_readVec_le_sqrt (A : Atlas G d L) (hd : 0 < d) (lam : A.Index)
    (hlam : lam ∈ A.globalIndex A.sharpCut) :
    ∃ s : Fin d, (A.readVec lam s : ℝ) ≤ 2 * A.numCells / Real.sqrt d := by
  classical
  obtain ⟨s, hs⟩ := exists_dir_readVec_le A hd A.sharpCut lam hlam
  refine ⟨s, ?_⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hsum : ((∑ ω, A.sharpCut ω : ℕ) : ℝ) ≤ 2 * A.numCells * Real.sqrt d :=
    sum_sharpCut_le A
  have hcast : (d : ℝ) * (A.readVec lam s : ℝ) ≤ ((∑ ω, A.sharpCut ω : ℕ) : ℝ) := by
    exact_mod_cast hs
  have hbound : (d : ℝ) * (A.readVec lam s : ℝ) ≤ 2 * A.numCells * Real.sqrt d :=
    le_trans hcast hsum
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := by
    rw [← sq]; exact Real.sq_sqrt (le_of_lt hdR)
  have key : (A.readVec lam s : ℝ) * Real.sqrt d ≤ 2 * A.numCells := by
    have h3 : (A.readVec lam s : ℝ) * (d : ℝ) ≤ 2 * A.numCells * Real.sqrt d := by
      linarith [hbound]
    have h4 : (A.readVec lam s : ℝ) * (Real.sqrt d * Real.sqrt d)
        ≤ 2 * A.numCells * Real.sqrt d := by
      rw [hsq]; exact h3
    have h5 : (A.readVec lam s : ℝ) * Real.sqrt d * Real.sqrt d
        ≤ 2 * A.numCells * Real.sqrt d := by
      linarith [h4]
    exact le_of_mul_le_mul_right h5 hsqrt_pos
  linarith [key]

@[blueprint "aux:global-exists-dir"
  (statement := /-- A choice of a good direction for every index: if $d\ge1$ there is a map
    $\lambda\mapsto s(\lambda)$ with $d\,r_{s(\lambda)}(\lambda)\le\sum_\omega w_\omega$ for
    all $\lambda\in\Lambda$. (Tested: T4.2.) -/)]
theorem exists_dir (A : Atlas G d L) (hd : 0 < d) (w : A.Orbit → ℕ) :
    ∃ dir : A.Index → Fin d, ∀ lam ∈ A.globalIndex w,
      d * A.readVec lam (dir lam) ≤ ∑ ω, w ω := by
  classical
  have h : ∀ lam : A.Index, ∃ s : Fin d, lam ∈ A.globalIndex w →
      d * A.readVec lam s ≤ ∑ ω, w ω := by
    intro lam
    by_cases hmem : lam ∈ A.globalIndex w
    · exact ⟨(exists_dir_readVec_le A hd w lam hmem).choose,
        fun _ => (exists_dir_readVec_le A hd w lam hmem).choose_spec⟩
    · exact ⟨⟨0, hd⟩, fun hc => absurd hc hmem⟩
  choose dir hdir using h
  exact ⟨dir, fun lam hlam => hdir lam hlam⟩

@[blueprint "aux:global-card-index"
  (statement := /-- $|\Lambda|=\prod_\omega|\Lambda_\omega|$. (Tested: T2.4.) -/)]
theorem card_globalIndex (A : Atlas G d L) (w : A.Orbit → ℕ) :
    (A.globalIndex w).card = ∏ ω, (tagIndex (A.orbitDim ω) (w ω)).card := by
  classical
  unfold globalIndex
  rw [Fintype.card_piFinset]

@[blueprint "lem:orb-entropy"
  (statement := /-- \textbf{Index entropy} (Lemma \texttt{lem:orb}, entropy). For the sharp
    cutoffs,
    $$\log_2|\Lambda|\le\#\text{orbits}\cdot(d^2+3d),$$
    because $|\Lambda(D,\mathrm{bud}(D))|\le(D2^D+1)(2^D+1)^D\le 2^{d^2+3d}$ for $D\le d$.
    With the atlas bound $\#\text{orbits}\le\binom{L+1}{2}^d(\lfloor M/K^2\rfloor+c)$ this is
    the paper's $O((M+K^2)\,d^2\,((1+1/L)/2)^d)$ (next statement). (Tested: T2.4.) -/)]
theorem card_globalIndex_sharp_le (A : Atlas G d L) :
    (A.globalIndex A.sharpCut).card ≤ 2 ^ (A.numOrbits * (d ^ 2 + 3 * d)) := by
  classical
  rw [card_globalIndex]
  /- Step 1: every factor is at most $2^{d^2+3d}$, because $d_\omega\le d$. -/
  calc ∏ ω, (tagIndex (A.orbitDim ω) (A.sharpCut ω)).card
      ≤ ∏ _ω : A.Orbit, 2 ^ (d ^ 2 + 3 * d) :=
        Finset.prod_le_prod fun ω _ => card_tagIndex_degBudget_le (orbitDim_le A ω)
    _ = 2 ^ (A.numOrbits * (d ^ 2 + 3 * d)) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]; rfl

@[blueprint "aux:global-reads-logb-card-le"
  (statement := /-- For the sharp cutoffs,
    $\log_2|\Lambda|\le\#\text{orbits}\cdot(d^2+3d)$ (the real form of
    \texttt{lem:orb-entropy}; it also holds when $\Lambda$ is empty, since $\log_2 0=0$ in
    Lean). -/)]
theorem logb_card_globalIndex_sharp_le (A : Atlas G d L) :
    Real.logb 2 (A.globalIndex A.sharpCut).card
      ≤ (A.numOrbits : ℝ) * ((d : ℝ) ^ 2 + 3 * d) := by
  have hcard := card_globalIndex_sharp_le A
  rcases Nat.eq_zero_or_pos (A.globalIndex A.sharpCut).card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    positivity
  · have hposR : (0 : ℝ) < ((A.globalIndex A.sharpCut).card : ℝ) := by exact_mod_cast hpos
    rw [Real.logb_le_iff_le_rpow one_lt_two hposR]
    have hexp : (A.numOrbits : ℝ) * ((d : ℝ) ^ 2 + 3 * d)
        = ((A.numOrbits * (d ^ 2 + 3 * d) : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast hcard

@[blueprint "aux:global-reads-choose-two-pow"
  (statement := /-- For $L\ge1$ and $K=L^d$:
    $\binom{L+1}{2}^d=\eta^d\,K^2$ with $\eta=(1+1/L)/2$. -/)]
theorem cast_choose_two_pow_eq {L : ℕ} (d : ℕ) (hL : 0 < L) :
    (((L + 1).choose 2 : ℕ) : ℝ) ^ d
      = ((1 + 1 / (L : ℝ)) / 2) ^ d * ((L : ℝ) ^ d) ^ 2 := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : (((L + 1).choose 2 : ℕ) : ℝ) = (1 + 1 / (L : ℝ)) / 2 * (L : ℝ) ^ 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    field_simp
    ring
  rw [h1, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 d]

@[blueprint "aux:global-reads-num-orbits-real"
  (statement := /-- A bounded atlas (constant $c$, $L\ge1$, $K=L^d$, $\eta=(1+1/L)/2$) has
    at most $(M+cK^2)\,\eta^d$ orbits: $\binom{L+1}2^d(\lfloor M/K^2\rfloor+c)
    \le\eta^dK^2(M/K^2+c)$. -/)]
theorem Bounded.numOrbits_le_real [Fintype E] {A : Atlas G d L} {c : ℕ} (h : A.Bounded c)
    (hL : 0 < L) :
    (A.numOrbits : ℝ)
      ≤ ((Fintype.card E : ℝ) + c * ((L : ℝ) ^ d) ^ 2) * ((1 + 1 / (L : ℝ)) / 2) ^ d := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hK : (0 : ℝ) < ((L : ℝ) ^ d) ^ 2 := by positivity
  have hη : (0 : ℝ) ≤ ((1 + 1 / (L : ℝ)) / 2) ^ d := by positivity
  /- Step 1: the bound on the number of orbits, in the reals. -/
  have h1 : (A.numOrbits : ℝ)
      ≤ (((L + 1).choose 2 : ℕ) : ℝ) ^ d
        * (((Fintype.card E / (L ^ d) ^ 2 : ℕ) : ℝ) + c) := by
    exact_mod_cast h.numOrbits_le
  /- Step 2: $\lfloor M/K^2\rfloor\le M/K^2$. -/
  have h2 : ((Fintype.card E / (L ^ d) ^ 2 : ℕ) : ℝ)
      ≤ (Fintype.card E : ℝ) / ((L : ℝ) ^ d) ^ 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := Fintype.card E) (n := (L ^ d) ^ 2)
    simpa using this
  /- Step 3: $\binom{L+1}2^d=\eta^dK^2$, and $K^2(M/K^2+c)=M+cK^2$. -/
  rw [cast_choose_two_pow_eq d hL] at h1
  calc (A.numOrbits : ℝ)
      ≤ ((1 + 1 / (L : ℝ)) / 2) ^ d * ((L : ℝ) ^ d) ^ 2
        * (((Fintype.card E / (L ^ d) ^ 2 : ℕ) : ℝ) + c) := h1
    _ ≤ ((1 + 1 / (L : ℝ)) / 2) ^ d * ((L : ℝ) ^ d) ^ 2
        * ((Fintype.card E : ℝ) / ((L : ℝ) ^ d) ^ 2 + c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((Fintype.card E : ℝ) + c * ((L : ℝ) ^ d) ^ 2) * ((1 + 1 / (L : ℝ)) / 2) ^ d := by
        field_simp

@[blueprint "aux:global-entropy-bounded"
  (statement := /-- Index entropy of a bounded atlas, closed form. If the atlas is bounded
    with the constant $c$ and $L\ge1$, then for the sharp cutoffs, with $K=L^d$ and
    $\eta=(1+1/L)/2$,
    $$\log_2|\Lambda|\le(M+cK^2)\,\eta^d\,(d^2+3d).$$ (Tested: T5.2.) -/)]
theorem logb_card_globalIndex_le [Fintype E] (A : Atlas G d L) {c : ℕ} (h : A.Bounded c)
    (hL : 0 < L) :
    Real.logb 2 (A.globalIndex A.sharpCut).card
      ≤ ((Fintype.card E : ℝ) + c * ((L : ℝ) ^ d) ^ 2) * ((1 + 1 / (L : ℝ)) / 2) ^ d
        * ((d : ℝ) ^ 2 + 3 * d) := by
  /- Step 1: $\log_2|\Lambda|\le\#\text{orbits}\cdot(d^2+3d)$. -/
  have h1 := logb_card_globalIndex_sharp_le A
  /- Step 2: $\#\text{orbits}\le(M+cK^2)\eta^d$. -/
  have h2 := h.numOrbits_le_real hL
  have h3 : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)

end Atlas

end Atlas

namespace Kernel

@[blueprint "aux:global-reads-choose-term"
  (statement := /-- For $s\ge1$ and $j\le J$:
    $\binom Nj2^j\le\frac{(2N)^j}{j!}=s^j\,\frac{(2N/s)^j}{j!}
    \le s^J\,\frac{(2N/s)^j}{j!}$. -/)]
lemma choose_mul_two_pow_le_term (N j J : ℕ) (s : ℝ) (hs : 1 ≤ s) (hj : j ≤ J) :
    (N.choose j : ℝ) * 2 ^ j ≤ s ^ J * ((2 * (N : ℝ) / s) ^ j / (j.factorial : ℝ)) := by
  have hs0 : 0 < s := by linarith
  have h1 : (N.choose j : ℝ) ≤ (N : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j N
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have h2 : s ^ j ≤ s ^ J := pow_le_pow_right₀ hs hj
  have h3 : (N : ℝ) ^ j / (j.factorial : ℝ) * 2 ^ j
      = s ^ j * ((2 * (N : ℝ) / s) ^ j / (j.factorial : ℝ)) := by
    rw [div_pow, mul_pow]
    field_simp
  calc (N.choose j : ℝ) * 2 ^ j ≤ (N : ℝ) ^ j / (j.factorial : ℝ) * 2 ^ j :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = s ^ j * ((2 * (N : ℝ) / s) ^ j / (j.factorial : ℝ)) := h3
    _ ≤ s ^ J * ((2 * (N : ℝ) / s) ^ j / (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)

@[blueprint "aux:global-reads-choose-exp"
  (statement := /-- For $s\ge1$ and all $N,J$:
    $\sum_{j\le J}\binom Nj2^j\le s^J\sum_{j\le J}\frac{(2N/s)^j}{j!}
    \le s^J\,e^{2N/s}$. -/)]
lemma sum_choose_mul_two_pow_le_exp (N J : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    ((∑ j ∈ Finset.range (J + 1), N.choose j * 2 ^ j : ℕ) : ℝ)
      ≤ s ^ J * Real.exp (2 * (N : ℝ) / s) := by
  have hs0 : 0 < s := by linarith
  have hx : 0 ≤ 2 * (N : ℝ) / s := by positivity
  calc ((∑ j ∈ Finset.range (J + 1), N.choose j * 2 ^ j : ℕ) : ℝ)
      = ∑ j ∈ Finset.range (J + 1), (N.choose j : ℝ) * 2 ^ j := by push_cast; rfl
    _ ≤ ∑ j ∈ Finset.range (J + 1), s ^ J * ((2 * (N : ℝ) / s) ^ j / (j.factorial : ℝ)) :=
        Finset.sum_le_sum fun j hj => choose_mul_two_pow_le_term N j J s hs
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = s ^ J * ∑ j ∈ Finset.range (J + 1), (2 * (N : ℝ) / s) ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ s ^ J * Real.exp (2 * (N : ℝ) / s) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _) (by positivity)

@[blueprint "aux:global-reads-floor-rpow"
  (statement := /-- For $s\ge1$ and $x\ge0$:
    $s^{\lfloor x\rfloor}e^x\le s^xe^x=(e\,s)^x$. -/)]
lemma pow_floor_mul_exp_le_rpow (s x : ℝ) (hs : 1 ≤ s) (hx : 0 ≤ x) :
    s ^ ⌊x⌋₊ * Real.exp x ≤ (Real.exp 1 * s) ^ x := by
  have hs0 : 0 ≤ s := by linarith
  rw [Real.mul_rpow (Real.exp_pos 1).le hs0, Real.exp_one_rpow, mul_comm]
  have h : s ^ ⌊x⌋₊ ≤ s ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs (Nat.floor_le hx)
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos x).le

@[blueprint "aux:global-binom-entropy"
  (statement := /-- The entropy bound for the crossing rows and their pins: for $d\ge1$ and
    $J=\lfloor 2N/\sqrt d\rfloor$,
    $$\sum_{j\le J}\binom Nj2^j\le(e\sqrt d)^{2N/\sqrt d}
      =2^{(2N/\sqrt d)\log_2(e\sqrt d)} .$$
    (With $s=\sqrt d\ge1$ and $x=2N/s$: $\binom Nj2^j\le(2N)^j/j!=s^jx^j/j!\le s^Jx^j/j!$ for
    $j\le J$, so the sum is at most $s^Je^x\le s^xe^x$, since $J\le x$. It holds for every
    $N$, with equality only for $N=0$.) (Tested: T5.3.) -/)]
theorem sum_choose_mul_two_pow_le (N d : ℕ) (hd : 0 < d) :
    ((∑ j ∈ Finset.range (⌊2 * (N : ℝ) / Real.sqrt d⌋₊ + 1), N.choose j * 2 ^ j : ℕ) : ℝ)
      ≤ (Real.exp 1 * Real.sqrt d) ^ (2 * (N : ℝ) / Real.sqrt d) := by
  /- Step 1: $s:=\sqrt d\ge1$ and $x:=2N/\sqrt d\ge0$. -/
  have hs : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd
  have hx : 0 ≤ 2 * (N : ℝ) / Real.sqrt d := by positivity
  /- Step 2: $\sum_{j\le J}\binom Nj2^j\le s^Je^x$ with $J=\lfloor x\rfloor$
    (from $\binom Nj\le N^j/j!$ and $2N=xs$), and $s^Je^x\le(es)^x$. -/
  exact (sum_choose_mul_two_pow_le_exp N _ _ hs).trans
    (pow_floor_mul_exp_le_rpow _ _ hs hx)

end Kernel

end TC0SubExp
