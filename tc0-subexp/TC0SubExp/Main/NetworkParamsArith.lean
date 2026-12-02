import TC0SubExp.Main.NetworkParamsDefs

/-!
# The parameters of `thm:network`: arithmetic

Pure inequalities about natural and real numbers (no atlas, no network) for the resource
analysis of Theorem `thm:network`.

1. Exponentials against polynomials (`netparams_*`), each by induction from an explicit base.
2. Consequences of `NetAdmissible M ℓ d r` (`NetAdmissible.*`): `d ≥ 256`, `2 d ≤ ⌊log₂ M⌋`,
   the orbit inequality `r 2^r (d² + 3d) 3^d ≤ 4^d`, and the bounds on the lower-order terms.
3. The four contributions to the exponent of the charge:
   * `netparams_numOrbits_le`, `NetAdmissible.orbit_exponent_le`: `r · T #orb (d² + 3d) ≤ M⁺`;
   * `NetAdmissible.crossing_le`: `(e √d)^{2 T N / √d} ≤ 2^{4 N / r}`;
   * `netparams_table_le`: `1 + L 2^β ≤ 2^{ℓ + β + 1}`;
   * `NetAdmissible.width_le`: the width is at most `(c + 1) M² ≤ 2^{c + 2 ⌊log₂ M⌋ + 2}`;
   and their sum `NetAdmissible.exponent_le`.
4. `NetAdmissible.div_depth_le_sparseExponent`: `M / r ≤ 34 · M / log₂ log₂ (M + 4)`.
5. `netEll_eq_ceil`, `netDim_eq_floor`, `netDepth_eq_floor`: the integer definitions of the
   parameters are the formulas of the paper with real binary logarithms.
6. `netAdmissible_of_threshold_le`: the parameters of the paper are admissible for
   `M ≥ 2 ^ 2 ^ 14`, and the facts about them that the certified assembly uses.
7. `natCast_le_sparseExponent_of_lt_threshold`: below the threshold, `M ≤ 15 · M / log₂ log₂ (M+4)`.
-/

namespace TC0SubExp

/-! ## Exponentials against polynomials -/

@[blueprint "aux:netparams-pow-linear"
  (statement := /-- $768(j+1)+1\le2^j$ for $j\ge14$. (With $j=\ell-1$: $n+1\ge2^{\ell-1}$
    implies $n\ge768\,\ell$, hence $d=\lfloor n/(3\ell)\rfloor\ge256$.) -/)]
theorem netparams_linear_le_two_pow (j : ℕ) (hj : 14 ≤ j) : 768 * (j + 1) + 1 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    omega

@[blueprint "aux:netparams-pow-half"
  (statement := /-- $6j+3<2^{j+1}$ for $j\ge4$. (With $j=\lfloor\ell/2\rfloor$:
    $3\ell<2^{\lfloor\ell/2\rfloor+1}$ for $\ell\ge8$.) -/)]
theorem netparams_six_mul_lt_two_pow (j : ℕ) (hj : 4 ≤ j) : 6 * j + 3 < 2 ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    omega

@[blueprint "aux:netparams-pow-sq"
  (statement := /-- $11\,n^2\le2^n$ for $n\ge11$. -/)]
theorem netparams_sq_le_two_pow (n : ℕ) (hn : 11 ≤ n) : 11 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul hn hn]

@[blueprint "aux:netparams-pow-cube"
  (statement := /-- $4\,d^3\,3^d\le4^d$ for $d\ge45$ (that is $(3/4)^d\le1/(4d^3)$: the
    index entropy of the orbits decays exponentially in $d$). -/)]
theorem netparams_cube_mul_three_pow_le (d : ℕ) (hd : 45 ≤ d) : 4 * d ^ 3 * 3 ^ d ≤ 4 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h1 : 3 * (d + 1) ^ 3 ≤ 4 * d ^ 3 := by
      nlinarith [Nat.mul_le_mul hd hd, Nat.mul_le_mul (Nat.mul_le_mul hd hd) hd,
        Nat.mul_le_mul_left (d * d) hd, Nat.mul_le_mul_left d hd]
    calc 4 * (d + 1) ^ 3 * 3 ^ (d + 1) = 3 * (d + 1) ^ 3 * (4 * 3 ^ d) := by ring
      _ ≤ 4 * d ^ 3 * (4 * 3 ^ d) := Nat.mul_le_mul_right _ h1
      _ = 4 * (4 * d ^ 3 * 3 ^ d) := by ring
      _ ≤ 4 * 4 ^ d := Nat.mul_le_mul_left _ ih
      _ = 4 ^ (d + 1) := by ring

@[blueprint "aux:netparams-pow-crossing"
  (statement := /-- $(4r+6)\,r\le2\cdot8^r$ for $r\ge1$. (With $T=2^r$, $\sqrt d\ge T^4$ and
    $\log_2(e\sqrt d)\le4r+6$: $\frac{2T}{\sqrt d}\log_2(e\sqrt d)\le\frac{2(4r+6)}{8^r}
    \le\frac4r$.) -/)]
theorem netparams_crossing_const (r : ℕ) (hr : 1 ≤ r) : (4 * r + 6) * r ≤ 2 * 8 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ]
    nlinarith

/-! ## Consequences of admissibility -/

namespace NetAdmissible

variable {M ℓ d r : ℕ}

@[blueprint "aux:netparams-adm-dim-ge"
  (statement := /-- Admissible parameters have $d\ge256$. -/)]
theorem dim_ge (h : NetAdmissible M ℓ d r) : 256 ≤ d := by
  have h0 := h.depth_pos
  have h1 : 2 ^ 8 ≤ 2 ^ (8 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := h.pow_depth_le
  omega

@[blueprint "aux:netparams-adm-dim-pos"
  (statement := /-- Admissible parameters have $d\ge1$. -/)]
theorem dim_pos (h : NetAdmissible M ℓ d r) : 0 < d := by
  have := h.dim_ge
  omega

@[blueprint "aux:netparams-adm-two-pow-depth"
  (statement := /-- Admissible parameters have $T=2^r\le d$. -/)]
theorem two_pow_depth_le (h : NetAdmissible M ℓ d r) : 2 ^ r ≤ d :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h.pow_depth_le

@[blueprint "aux:netparams-adm-depth-mul"
  (statement := /-- Admissible parameters have $r\,2^r\le d$. -/)]
theorem depth_mul_two_pow_le (h : NetAdmissible M ℓ d r) : r * 2 ^ r ≤ d := by
  have h1 : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
  calc r * 2 ^ r ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
    _ ≤ 2 ^ (8 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ d := h.pow_depth_le

@[blueprint "aux:netparams-adm-depth-le-dim"
  (statement := /-- Admissible parameters have $r\le d$. -/)]
theorem depth_le_dim (h : NetAdmissible M ℓ d r) : r ≤ d :=
  le_trans (Nat.lt_two_pow_self.le) h.two_pow_depth_le

@[blueprint "aux:netparams-adm-card-pos"
  (statement := /-- Admissible parameters have $M\ge1$. -/)]
theorem card_pos (h : NetAdmissible M ℓ d r) : 0 < M :=
  lt_of_lt_of_le (by positivity) h.words_sq_le

@[blueprint "aux:netparams-adm-four-pow"
  (statement := /-- Admissible parameters have $4^d\le K^2\le M$. -/)]
theorem four_pow_dim_le (h : NetAdmissible M ℓ d r) : 4 ^ d ≤ M := by
  have h1 : 2 ≤ 2 ^ ℓ := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) h.ell_pos
  calc 4 ^ d = (2 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ ((2 ^ ℓ) ^ d) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 d) 2
    _ ≤ M := h.words_sq_le

@[blueprint "aux:netparams-adm-two-dim-le-log"
  (statement := /-- Admissible parameters have $2d\le\lfloor\log_2M\rfloor$ (in particular
    $2^d\le M$ and $d\le\log_2M$). -/)]
theorem two_mul_dim_le_log (h : NetAdmissible M ℓ d r) : 2 * d ≤ Nat.log 2 M := by
  rw [Nat.le_log_iff_pow_le (by norm_num) h.card_pos.ne', pow_mul]
  exact h.four_pow_dim_le

@[blueprint "aux:netparams-adm-two-pow-log"
  (statement := /-- $2^{\lfloor\log_2M\rfloor}\le M<2^{\lfloor\log_2M\rfloor+1}$ for
    admissible parameters ($M\ge1$). -/)]
theorem two_pow_log_le (h : NetAdmissible M ℓ d r) :
    2 ^ Nat.log 2 M ≤ M ∧ M < 2 ^ (Nat.log 2 M + 1) :=
  ⟨Nat.pow_log_le_self 2 h.card_pos.ne', Nat.lt_pow_succ_log_self (by norm_num) M⟩

@[blueprint "aux:netparams-adm-log-ge"
  (statement := /-- Admissible parameters have $\lfloor\log_2M\rfloor\ge512$. -/)]
theorem log_ge (h : NetAdmissible M ℓ d r) : 512 ≤ Nat.log 2 M := by
  have h1 := h.dim_ge
  have h2 := h.two_mul_dim_le_log
  omega

@[blueprint "aux:netparams-adm-orbit"
  (statement := /-- \textbf{The orbit inequality.} Admissible parameters satisfy
    $$r\,2^r\,(d^2+3d)\,3^d\le4^d ,$$
    that is $r\,T\,(d^2+3d)\,(3/4)^d\le1$: because $r\,2^r\le d$, $d^2+3d\le4d^2$ and
    $4d^3\,3^d\le4^d$ for $d\ge45$. -/)]
theorem orbit (h : NetAdmissible M ℓ d r) : r * 2 ^ r * (d ^ 2 + 3 * d) * 3 ^ d ≤ 4 ^ d := by
  have hd := h.dim_ge
  have h1 := h.depth_mul_two_pow_le
  have h2 : d ^ 2 + 3 * d ≤ 4 * d ^ 2 := by nlinarith
  calc r * 2 ^ r * (d ^ 2 + 3 * d) * 3 ^ d ≤ d * (4 * d ^ 2) * 3 ^ d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = 4 * d ^ 3 * 3 ^ d := by ring
    _ ≤ 4 ^ d := netparams_cube_mul_three_pow_le d (by omega)

@[blueprint "aux:netparams-adm-width"
  (statement := /-- Admissible parameters satisfy $2^r(8d+4)\le M$ (the width of a tuple
    representation is polynomial in $M$). -/)]
theorem width_factor_le (h : NetAdmissible M ℓ d r) : 2 ^ r * (8 * d + 4) ≤ M := by
  have hd := h.dim_ge
  have h1 := h.two_pow_depth_le
  have h2 := h.two_mul_dim_le_log
  have h3 := netparams_sq_le_two_pow (Nat.log 2 M) (by omega)
  have h4 := h.two_pow_log_le.1
  have h5 : 2 ^ r * (8 * d + 4) ≤ d * (8 * d + 4) := Nat.mul_le_mul_right _ h1
  nlinarith

@[blueprint "aux:netparams-adm-small"
  (statement := /-- \textbf{The lower-order terms.} Admissible parameters satisfy, with
    $n=\lfloor\log_2M\rfloor$,
    $$r\,(\ell+2n+r+5)\le M :$$
    the logarithms of the polynomial factors of the charge ($\ell$ for the number of tables,
    $2n$ for the width, $r$ for the number of levels) are at most $M/r$. -/)]
theorem small_terms_le (h : NetAdmissible M ℓ d r) :
    r * (ℓ + 2 * Nat.log 2 M + r + 5) ≤ M := by
  have hd := h.dim_ge
  have h1 := h.depth_le_dim
  have h2 := h.two_mul_dim_le_log
  have h3 := netparams_sq_le_two_pow (Nat.log 2 M) (by omega)
  have h4 := h.two_pow_log_le.1
  have h5 := h.ell_le
  have h6 : ℓ + 2 * Nat.log 2 M + r + 5 ≤ 21 * Nat.log 2 M := by omega
  have h7 : r * (ℓ + 2 * Nat.log 2 M + r + 5) ≤ r * (21 * Nat.log 2 M) :=
    Nat.mul_le_mul_left _ h6
  have h8 : 2 * r ≤ Nat.log 2 M := by omega
  nlinarith

@[blueprint "aux:netparams-adm-depth-le-card"
  (statement := /-- Admissible parameters have $r\le M$. -/)]
theorem depth_le_card (h : NetAdmissible M ℓ d r) : r ≤ M := by
  have h1 := h.small_terms_le
  have h2 : r * 1 ≤ r * (ℓ + 2 * Nat.log 2 M + r + 5) := Nat.mul_le_mul_left _ (by omega)
  omega

@[blueprint "aux:netparams-adm-pad"
  (statement := /-- For admissible parameters and every constant $c$:
    $M^+=M+cK^2\le(c+1)M$ (because $K^2\le M$). -/)]
theorem pad_le (h : NetAdmissible M ℓ d r) (c : ℕ) :
    M + c * ((2 ^ ℓ) ^ d) ^ 2 ≤ (c + 1) * M := by
  have h1 : c * ((2 ^ ℓ) ^ d) ^ 2 ≤ c * M := Nat.mul_le_mul_left _ h.words_sq_le
  calc M + c * ((2 ^ ℓ) ^ d) ^ 2 ≤ M + c * M := Nat.add_le_add_left h1 _
    _ = (c + 1) * M := by ring

end NetAdmissible

/-! ## The four contributions to the exponent -/

@[blueprint "aux:netparams-num-orbits"
  (statement := /-- \textbf{Number of orbits, integer form.} Let $L\ge2$ and $K=L^d$. If
    $O\le\binom{L+1}2^d\bigl(\lfloor M/K^2\rfloor+c\bigr)$ (the bound on the number of
    orbits of an atlas bounded with the constant $c$), then
    $$4^d\,O\le3^d\,(M+cK^2),$$
    because $4\binom{L+1}2=2L(L+1)\le3L^2$. -/)]
theorem netparams_numOrbits_le (L d M c O : ℕ) (hL : 2 ≤ L)
    (hO : O ≤ ((L + 1).choose 2) ^ d * (M / (L ^ d) ^ 2 + c)) :
    4 ^ d * O ≤ 3 ^ d * (M + c * (L ^ d) ^ 2) := by
  have h1 : 4 * (L + 1).choose 2 ≤ 3 * L ^ 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h2 : 2 * ((L + 1) * L / 2) ≤ (L + 1) * L := Nat.mul_div_le _ 2
    nlinarith
  have h3 : 4 ^ d * ((L + 1).choose 2) ^ d ≤ 3 ^ d * (L ^ d) ^ 2 := by
    calc 4 ^ d * ((L + 1).choose 2) ^ d = (4 * (L + 1).choose 2) ^ d := (mul_pow _ _ _).symm
      _ ≤ (3 * L ^ 2) ^ d := Nat.pow_le_pow_left h1 d
      _ = 3 ^ d * (L ^ d) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 d]
  calc 4 ^ d * O ≤ 4 ^ d * (((L + 1).choose 2) ^ d * (M / (L ^ d) ^ 2 + c)) :=
        Nat.mul_le_mul_left _ hO
    _ = 4 ^ d * ((L + 1).choose 2) ^ d * (M / (L ^ d) ^ 2 + c) := by ring
    _ ≤ 3 ^ d * (L ^ d) ^ 2 * (M / (L ^ d) ^ 2 + c) := Nat.mul_le_mul_right _ h3
    _ = 3 ^ d * ((L ^ d) ^ 2 * (M / (L ^ d) ^ 2) + c * (L ^ d) ^ 2) := by ring
    _ ≤ 3 ^ d * (M + c * (L ^ d) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_div_le M _) _)

namespace NetAdmissible

variable {M ℓ d r : ℕ}

@[blueprint "aux:netparams-orbit-exponent"
  (statement := /-- \textbf{The orbit exponent.} For admissible parameters, a constant $c$
    and $O\le\binom{L+1}2^d(\lfloor M/K^2\rfloor+c)$ (the number of orbits of an atlas
    bounded with $c$), the exponent $E_{\mathrm{orb}}:=T\,O\,(d^2+3d)$, $T=2^r$, of the
    number $|\Lambda|^T$ of tuples and of the number of allocations satisfies
    $$r\cdot E_{\mathrm{orb}}\le M^+=M+cK^2 .$$
    (The paper: $T\log|\Lambda|=O(TNd^2\eta^d)=o(N/\log d)$.) -/)]
theorem orbit_exponent_le (h : NetAdmissible M ℓ d r) (c O : ℕ)
    (hO : O ≤ ((2 ^ ℓ + 1).choose 2) ^ d * (M / ((2 ^ ℓ) ^ d) ^ 2 + c)) :
    r * (2 ^ r * O * (d ^ 2 + 3 * d)) ≤ M + c * ((2 ^ ℓ) ^ d) ^ 2 := by
  have hL : 2 ≤ 2 ^ ℓ := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) h.ell_pos
  have h1 := netparams_numOrbits_le (2 ^ ℓ) d M c O hL hO
  have h2 := h.orbit
  have h4 : 0 < 4 ^ d := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ h4
  calc 4 ^ d * (r * (2 ^ r * O * (d ^ 2 + 3 * d)))
      = r * 2 ^ r * (d ^ 2 + 3 * d) * (4 ^ d * O) := by ring
    _ ≤ r * 2 ^ r * (d ^ 2 + 3 * d) * (3 ^ d * (M + c * ((2 ^ ℓ) ^ d) ^ 2)) :=
        Nat.mul_le_mul_left _ h1
    _ = r * 2 ^ r * (d ^ 2 + 3 * d) * 3 ^ d * (M + c * ((2 ^ ℓ) ^ d) ^ 2) := by ring
    _ ≤ 4 ^ d * (M + c * ((2 ^ ℓ) ^ d) ^ 2) := Nat.mul_le_mul_right _ h2

@[blueprint "aux:netparams-sqrt-dim"
  (statement := /-- For admissible parameters, $T^4=2^{4r}\le\sqrt d\le2^{4r+4}$. -/)]
theorem sqrt_dim_bounds (h : NetAdmissible M ℓ d r) :
    (2 : ℝ) ^ (4 * r) ≤ Real.sqrt d ∧ Real.sqrt d ≤ (2 : ℝ) ^ (4 * r + 4) := by
  have h1 : ((2 ^ (8 * r) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h.pow_depth_le
  have h2 : (d : ℝ) ≤ ((2 ^ (8 * r + 8) : ℕ) : ℝ) := by exact_mod_cast h.dim_lt.le
  push_cast at h1 h2
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    calc ((2 : ℝ) ^ (4 * r)) ^ 2 = (2 : ℝ) ^ (8 * r) := by rw [← pow_mul]; congr 1; ring
      _ ≤ d := h1
  · rw [Real.sqrt_le_left (by positivity)]
    calc (d : ℝ) ≤ (2 : ℝ) ^ (8 * r + 8) := h2
      _ = ((2 : ℝ) ^ (4 * r + 4)) ^ 2 := by rw [← pow_mul]; congr 1; ring

@[blueprint "aux:netparams-crossing"
  (statement := /-- \textbf{The crossing exponent.} For admissible parameters, every depth
    $k\le r$ and every number $N$ of cells:
    $$(e\sqrt d)^{\,2\cdot2^kN/\sqrt d}\le2^{\,4N/r}.$$
    Indeed $2^k/\sqrt d\le T/T^4=8^{-r}$, $e\sqrt d\le4\cdot2^{4r+4}=2^{4r+6}$, and
    $(4r+6)\,r\le2\cdot8^r$. The left-hand side is the closed form of the number
    $\sum_{j\le J}\binom{2^kN}j2^j$, $J=\lfloor2\cdot2^kN/\sqrt d\rfloor$, of choices of
    crossing rows and pins in a good direction. (The paper: the enumeration exponent
    $O(TN\log d/\sqrt d)=o(N/\log d)$.) -/)]
theorem crossing_le (h : NetAdmissible M ℓ d r) (k Nc : ℕ) (hk : k ≤ r) :
    (Real.exp 1 * Real.sqrt d) ^ (2 * ((2 ^ k * Nc : ℕ) : ℝ) / Real.sqrt d)
      ≤ (2 : ℝ) ^ (4 * (Nc : ℝ) / r) := by
  obtain ⟨hs1, hs2⟩ := h.sqrt_dim_bounds
  have hr : (0 : ℝ) < r := by exact_mod_cast h.depth_pos
  have hs0 : 0 < Real.sqrt d := lt_of_lt_of_le (by positivity) hs1
  have hs1' : 1 ≤ Real.sqrt d := le_trans (one_le_pow₀ (by norm_num)) hs1
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
  have hbase1 : 1 ≤ Real.exp 1 * Real.sqrt d := one_le_mul_of_one_le_of_one_le he1 hs1'
  have hbase2 : Real.exp 1 * Real.sqrt d ≤ (2 : ℝ) ^ (4 * r + 6) := by
    calc Real.exp 1 * Real.sqrt d ≤ 4 * (2 : ℝ) ^ (4 * r + 4) :=
          mul_le_mul he4 hs2 hs0.le (by norm_num)
      _ = (2 : ℝ) ^ (4 * r + 6) := by ring
  /- Step 1: the exponent, $2\cdot2^kN/\sqrt d\le2N/8^r$. -/
  have hk' : (2 : ℝ) ^ k ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hk
  have h8 : (2 : ℝ) ^ r * 8 ^ r = 2 ^ (4 * r) := by
    rw [← mul_pow, pow_mul]
    norm_num
  have h3 : (2 : ℝ) ^ k * 8 ^ r ≤ Real.sqrt d :=
    (mul_le_mul_of_nonneg_right hk' (by positivity)).trans (h8.le.trans hs1)
  have hx : 2 * ((2 ^ k * Nc : ℕ) : ℝ) / Real.sqrt d ≤ 2 * (Nc : ℝ) / 8 ^ r := by
    rw [div_le_div_iff₀ hs0 (by positivity)]
    push_cast
    calc 2 * ((2 : ℝ) ^ k * Nc) * 8 ^ r = 2 * Nc * ((2 : ℝ) ^ k * 8 ^ r) := by ring
      _ ≤ 2 * Nc * Real.sqrt d := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hx0 : (0 : ℝ) ≤ 2 * (Nc : ℝ) / 8 ^ r := by positivity
  /- Step 2: $(4r+6)\cdot2N/8^r\le4N/r$. -/
  have hconst : ((4 * r + 6 : ℕ) : ℝ) * r ≤ 2 * 8 ^ r := by
    exact_mod_cast netparams_crossing_const r h.depth_pos
  have hexp : ((4 * r + 6 : ℕ) : ℝ) * (2 * (Nc : ℝ) / 8 ^ r) ≤ 4 * (Nc : ℝ) / r := by
    rw [le_div_iff₀ hr, mul_comm _ (r : ℝ), ← mul_assoc, mul_div_assoc',
      div_le_iff₀ (by positivity)]
    calc (r : ℝ) * ((4 * r + 6 : ℕ) : ℝ) * (2 * (Nc : ℝ))
        = ((4 * r + 6 : ℕ) : ℝ) * r * (2 * (Nc : ℝ)) := by ring
      _ ≤ 2 * 8 ^ r * (2 * (Nc : ℝ)) := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = 4 * (Nc : ℝ) * 8 ^ r := by ring
  /- Step 3: monotonicity in the exponent and in the base. -/
  calc (Real.exp 1 * Real.sqrt d) ^ (2 * ((2 ^ k * Nc : ℕ) : ℝ) / Real.sqrt d)
      ≤ (Real.exp 1 * Real.sqrt d) ^ (2 * (Nc : ℝ) / 8 ^ r) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hx
    _ ≤ ((2 : ℝ) ^ (4 * r + 6)) ^ (2 * (Nc : ℝ) / 8 ^ r) :=
        Real.rpow_le_rpow (by positivity) hbase2 hx0
    _ = (2 : ℝ) ^ (((4 * r + 6 : ℕ) : ℝ) * (2 * (Nc : ℝ) / 8 ^ r)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (4 * (Nc : ℝ) / r) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end NetAdmissible

@[blueprint "aux:netparams-table"
  (statement := /-- \textbf{The table factor.} $1+L\,2^\beta\le2^{\ell+\beta+1}$ for
    $L=2^\ell$ (the number of entries of the $L$ tables of a term, each indexed by at most
    $\beta=\lfloor2M^+/L\rfloor$ retained bits, plus one for the coefficient). -/)]
theorem netparams_table_le (ℓ β : ℕ) : 1 + 2 ^ ℓ * 2 ^ β ≤ 2 ^ (ℓ + β + 1) := by
  have h : 0 < 2 ^ ℓ * 2 ^ β := by positivity
  rw [pow_succ, pow_add]
  omega

namespace NetAdmissible

variable {M ℓ d r : ℕ}

@[blueprint "aux:netparams-width"
  (statement := /-- \textbf{The width factor.} For admissible parameters, a constant $c$,
    a depth $k\le r$, $\beta\le2M^+$ and $N\le M^+$ (with $M^+=M+cK^2$,
    $n=\lfloor\log_2M\rfloor$):
    $$(2^k-1)\beta+2^k(8d+1)N+2\ \le\ 2^r(8d+4)\,M^+\ \le\ (c+1)\,M^2\ \le\ 2^{\,c+2n+2}.$$
    So the width of every tuple representation (and every integer of the lifting) has
    polynomially many bits in $M$. -/)]
theorem width_le (h : NetAdmissible M ℓ d r) (c k β Nc : ℕ) (hk : k ≤ r)
    (hβ : β ≤ 2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2)) (hN : Nc ≤ M + c * ((2 ^ ℓ) ^ d) ^ 2) :
    (2 ^ k - 1) * β + 2 ^ k * ((8 * d + 1) * Nc) + 2 ≤ (c + 1) * M ^ 2 ∧
    (c + 1) * M ^ 2 ≤ 2 ^ (c + 2 * Nat.log 2 M + 2) := by
  have hk2 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hk
  have hpad := h.pad_le c
  have hM := h.card_pos
  constructor
  · have e1 : (2 ^ k - 1) * β ≤ 2 ^ r * (2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2)) :=
      Nat.mul_le_mul (le_trans (Nat.sub_le _ _) hk2) hβ
    have e2 : 2 ^ k * ((8 * d + 1) * Nc)
        ≤ 2 ^ r * ((8 * d + 1) * (M + c * ((2 ^ ℓ) ^ d) ^ 2)) :=
      Nat.mul_le_mul hk2 (Nat.mul_le_mul_left _ hN)
    have e3 : 2 ≤ 2 ^ r * (M + c * ((2 ^ ℓ) ^ d) ^ 2) := by
      have h2 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h.depth_pos
      calc 2 = 2 ^ 1 * 1 := by norm_num
        _ ≤ 2 ^ r * (M + c * ((2 ^ ℓ) ^ d) ^ 2) := Nat.mul_le_mul h2 (by omega)
    calc (2 ^ k - 1) * β + 2 ^ k * ((8 * d + 1) * Nc) + 2
        ≤ 2 ^ r * (2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2))
          + 2 ^ r * ((8 * d + 1) * (M + c * ((2 ^ ℓ) ^ d) ^ 2))
          + 2 ^ r * (M + c * ((2 ^ ℓ) ^ d) ^ 2) := by omega
      _ = 2 ^ r * (8 * d + 4) * (M + c * ((2 ^ ℓ) ^ d) ^ 2) := by ring
      _ ≤ M * ((c + 1) * M) := Nat.mul_le_mul h.width_factor_le hpad
      _ = (c + 1) * M ^ 2 := by ring
  · have h1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    have h2 : M ≤ 2 ^ (Nat.log 2 M + 1) := h.two_pow_log_le.2.le
    calc (c + 1) * M ^ 2 ≤ 2 ^ c * (2 ^ (Nat.log 2 M + 1)) ^ 2 :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
      _ = 2 ^ (c + 2 * Nat.log 2 M + 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring

@[blueprint "aux:netparams-exponent"
  (statement := /-- \textbf{The exponent of the charge.} For admissible parameters, a
    constant $c$, $M^+=M+cK^2$, $n=\lfloor\log_2M\rfloor$ and natural numbers
    $E_{\mathrm{orb}}$, $\beta$, $N$ with $r\,E_{\mathrm{orb}}\le M^+$, $L\beta\le2M^+$ and
    $N\le M^+$:
    $$r\,\bigl(r+2E_{\mathrm{orb}}+\ell+\beta+c+2n+5\bigr)+4N\le9\,(c+1)\,M .$$
    The four contributions: $2E_{\mathrm{orb}}$ (tuples and allocations), $4N/r$ (crossing
    rows and pins), $\beta$ (tables) and the lower-order terms $r+\ell+c+2n+5$ (levels,
    number of tables, width) are $O(M/r)$ each. -/)]
theorem exponent_le (h : NetAdmissible M ℓ d r) (c Eo β Nc : ℕ)
    (hE : r * Eo ≤ M + c * ((2 ^ ℓ) ^ d) ^ 2)
    (hβ : 2 ^ ℓ * β ≤ 2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2))
    (hN : Nc ≤ M + c * ((2 ^ ℓ) ^ d) ^ 2) :
    r * (r + (2 * Eo + ℓ + β + c + 2 * Nat.log 2 M + 5)) + 4 * Nc ≤ 9 * (c + 1) * M := by
  have hpad := h.pad_le c
  have hs := h.small_terms_le
  have hrc : r * c ≤ M * c := Nat.mul_le_mul_right _ h.depth_le_card
  have hrβ : r * β ≤ 2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2) :=
    le_trans (Nat.mul_le_mul_right _ h.depth_le) hβ
  have heq : r * (r + (2 * Eo + ℓ + β + c + 2 * Nat.log 2 M + 5)) + 4 * Nc
      = 2 * (r * Eo) + r * β + r * c + r * (ℓ + 2 * Nat.log 2 M + r + 5) + 4 * Nc := by ring
  rw [heq]
  nlinarith

@[blueprint "aux:netparams-loglog"
  (statement := /-- For admissible parameters, $\log_2\log_2(M+4)\le\ell$. -/)]
theorem logb_logb_le (h : NetAdmissible M ℓ d r) :
    Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) ≤ ℓ := by
  have hx : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have hlog : (0 : ℝ) < Real.logb 2 ((M : ℝ) + 4) :=
    Real.logb_pos (by norm_num) (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  rw [Real.logb_le_iff_le_rpow (by norm_num) hlog,
    Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast]
  have h2 : ((2 : ℝ) ^ ℓ) = ((2 ^ ℓ : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast]
  exact_mod_cast h.card_le

@[blueprint "aux:netparams-sparse"
  (statement := /-- \textbf{The depth against $\log\log M$.} For admissible parameters,
    $$\frac Mr\le34\cdot\frac{M}{\log_2\log_2(M+4)},$$
    because $\log_2\log_2(M+4)\le\ell\le34\,r$. (The descent blocks have
    $b=\lceil2M/r\rceil$ bits: this is the dominant term of the exponent.) -/)]
theorem div_depth_le (h : NetAdmissible M ℓ d r) :
    (M : ℝ) / r ≤ 34 * sparseExponent M := by
  have hr : (0 : ℝ) < r := by exact_mod_cast h.depth_pos
  have hll0 : (0 : ℝ) < Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) :=
    lt_of_lt_of_le one_pos (one_le_logb_logb_add_four M)
  have hll : Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) ≤ 34 * (r : ℝ) := by
    have h1 : ((ℓ : ℕ) : ℝ) ≤ ((34 * r : ℕ) : ℝ) := by exact_mod_cast h.ell_le
    push_cast at h1
    exact h.logb_logb_le.trans h1
  unfold sparseExponent
  calc (M : ℝ) / r = 34 * (M : ℝ) / (34 * r) := by field_simp
    _ ≤ 34 * (M : ℝ) / Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) :=
        div_le_div_of_nonneg_left (by positivity) hll0 hll
    _ = 34 * ((M : ℝ) / Real.logb 2 (Real.logb 2 ((M : ℝ) + 4))) := by ring

@[blueprint "aux:netparams-poly-absorb"
  (statement := /-- \textbf{Polynomial factors in $M$.} For admissible parameters,
    $$M\le2^{\,34\,M/\log_2\log_2(M+4)}$$
    (because $\log_2M<n+1\le M/r$): a polynomial factor $M^{a}$ in a resource bound only
    adds $34\,a$ to the constant of the exponent. -/)]
theorem natCast_le_two_rpow (h : NetAdmissible M ℓ d r) :
    (M : ℝ) ≤ (2 : ℝ) ^ (34 * sparseExponent M) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast h.depth_pos
  have h1 : (M : ℝ) ≤ ((2 ^ (Nat.log 2 M + 1) : ℕ) : ℝ) := by
    exact_mod_cast h.two_pow_log_le.2.le
  have h2 : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ (M : ℝ) / r := by
    rw [le_div_iff₀ hr]
    have h3 : (Nat.log 2 M + 1) * r ≤ M := by
      have hs := h.small_terms_le
      have h4 : r * (Nat.log 2 M + 1) ≤ r * (ℓ + 2 * Nat.log 2 M + r + 5) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_comm]
      omega
    exact_mod_cast h3
  calc (M : ℝ) ≤ ((2 ^ (Nat.log 2 M + 1) : ℕ) : ℝ) := h1
    _ = (2 : ℝ) ^ ((Nat.log 2 M + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ (34 * sparseExponent M) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (h2.trans h.div_depth_le)

end NetAdmissible

/-! ## The parameter functions and the formulas of the paper -/

@[blueprint "aux:netparams-ell-le-iff"
  (statement := /-- For natural numbers $M,m$: $\ell(M)\le m$ iff $M+4\le2^{2^m}$. Hence
    $\ell(M)$ is the least $m$ with $M+4\le2^{2^m}$. -/)]
theorem netEll_le_iff (M m : ℕ) : netEll M ≤ m ↔ M + 4 ≤ 2 ^ 2 ^ m := by
  unfold netEll
  rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.clog_le_iff_le_pow (by norm_num)]

@[blueprint "aux:netparams-ell-eq-ceil"
  (statement := /-- $\ell(M)=\lceil\log_2\log_2(M+4)\rceil$ with real logarithms: the
    integer definition is the parameter of the paper, $L=2^{\lceil\log\log(M+4)\rceil}$. -/)]
theorem netEll_eq_ceil (M : ℕ) :
    netEll M = ⌈Real.logb 2 (Real.logb 2 ((M : ℝ) + 4))⌉₊ := by
  refine eq_of_forall_ge_iff fun m => ?_
  have hx : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have hlog : (0 : ℝ) < Real.logb 2 ((M : ℝ) + 4) :=
    Real.logb_pos (by norm_num) (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  rw [netEll_le_iff, Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) hlog,
    Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast]
  have h2 : ((2 : ℝ) ^ m) = ((2 ^ m : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

@[blueprint "aux:netparams-dim-eq-floor"
  (statement := /-- $d(M)=\lfloor\log_2M/(3\,\ell(M))\rfloor$ with the real logarithm: the
    integer definition is the parameter of the paper, $d=\lfloor\log M/(3\log L)\rfloor$
    (the quotient of the two logarithms does not depend on their base). -/)]
theorem netDim_eq_floor (M : ℕ) :
    netDim M = ⌊Real.logb 2 (M : ℝ) / (3 * (netEll M : ℝ))⌋₊ := by
  have h1 : (3 * (netEll M : ℝ)) = ((3 * netEll M : ℕ) : ℝ) := by
    push_cast
    ring
  have h2 := Real.natFloor_logb_natCast 2 M
  rw [Nat.cast_ofNat] at h2
  rw [h1, Nat.floor_div_natCast, h2]
  rfl

@[blueprint "aux:netparams-depth-eq-floor"
  (statement := /-- $r(M)=\max(1,\lfloor\frac18\log_2d(M)\rfloor)$ with the real logarithm:
    the integer definition is the parameter of the paper. -/)]
theorem netDepth_eq_floor (M : ℕ) :
    netDepth M = max 1 ⌊Real.logb 2 (netDim M : ℝ) / 8⌋₊ := by
  have h2 := Real.natFloor_logb_natCast 2 (netDim M)
  rw [Nat.cast_ofNat] at h2
  rw [Nat.floor_div_ofNat, h2]
  rfl

/-! ## The parameters of the paper are admissible -/

@[blueprint "aux:netparams-admissible-core"
  (statement := /-- \textbf{Admissibility, in terms of the logarithms.} Let
    $n=\lfloor\log_2M\rfloor\ge2^{14}$ ($2^n\le M<2^{n+1}$), $q=\lceil\log_2(M+4)\rceil$
    ($2^{q-1}<M+4\le2^q$), $\ell=\lceil\log_2q\rceil$ ($2^{\ell-1}<q\le2^\ell$),
    $d=\lfloor n/(3\ell)\rfloor$, $\rho=\lfloor\log_2d\rfloor$ and
    $r=\max(1,\lfloor\rho/8\rfloor)$. Then $(M;\ell,d,r)$ is admissible. The steps:
    $2^{\ell-1}-1\le n<2^\ell$ and $\ell\ge15$; $n\ge768\,\ell$, so $d\ge256$, $\rho\ge8$
    and $r=\lfloor\rho/8\rfloor$; $K^2=2^{2\ell d}\le2^n\le M$; $r\le d\le n<L$; and
    $2^{\ell-1}\le n+1\le3\ell(d+1)\le3\ell\,2^{\rho+1}<2^{\lfloor\ell/2\rfloor+\rho+2}$
    gives $\ell\le2\rho+4\le16r+18\le34r$. -/)]
theorem netAdmissible_of_logs {M n q ℓ d ρ r : ℕ} (hn1 : 2 ^ n ≤ M) (hn2 : M < 2 ^ (n + 1))
    (hn14 : 2 ^ 14 ≤ n) (hq0 : 2 ^ (q - 1) < M + 4) (hq1 : M + 4 ≤ 2 ^ q) (hℓ1 : q ≤ 2 ^ ℓ)
    (hℓ2 : 2 ^ (ℓ - 1) < q) (hd : d = n / (3 * ℓ)) (hρ : ρ = Nat.log 2 d)
    (hr : r = max 1 (ρ / 8)) :
    NetAdmissible M ℓ d r := by
  /- Step 1: $n<2^\ell$, $q\le n+2$, so $2^{\ell-1}\le n+1$; $\ell\ge15$. -/
  have hcard : M + 4 ≤ 2 ^ 2 ^ ℓ := hq1.trans (Nat.pow_le_pow_right (by norm_num) hℓ1)
  have hnℓ : n < 2 ^ ℓ := by
    have h1 : 2 ^ n < 2 ^ 2 ^ ℓ := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
  have hq2 : q ≤ n + 2 := by
    by_contra hlt
    have h1 : 2 ^ (n + 2) ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega
  have hℓ15 : 15 ≤ ℓ := by
    by_contra hlt
    have h1 : 2 ^ ℓ ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  /- Step 2: $n\ge768\,\ell$, hence $d\ge256$. -/
  have h768 := netparams_linear_le_two_pow (ℓ - 1) (by omega)
  have hℓs : ℓ - 1 + 1 = ℓ := by omega
  rw [hℓs] at h768
  have hn768 : 768 * ℓ ≤ n := by omega
  have h3ℓ : 0 < 3 * ℓ := by omega
  have hd256 : 256 ≤ d := by
    rw [hd, Nat.le_div_iff_mul_le h3ℓ]
    omega
  have hd3 : 3 * ℓ * d ≤ n := by
    rw [hd]
    exact Nat.mul_div_le n (3 * ℓ)
  have hdn : n < 3 * ℓ * (d + 1) := by
    rw [hd]
    exact Nat.lt_mul_div_succ n h3ℓ
  /- Step 3: $\rho=\lfloor\log_2d\rfloor\ge8$ and $r=\lfloor\rho/8\rfloor$. -/
  have hd0 : d ≠ 0 := by omega
  have hρ1 : 2 ^ ρ ≤ d := by
    rw [hρ]
    exact Nat.pow_log_le_self 2 hd0
  have hρ2 : d < 2 ^ (ρ + 1) := by
    rw [hρ]
    exact Nat.lt_pow_succ_log_self (by norm_num) d
  have hρ8 : 8 ≤ ρ := by
    rw [hρ, Nat.le_log_iff_pow_le (by norm_num) hd0]
    omega
  have hr' : r = ρ / 8 := by
    rw [hr]
    exact max_eq_right (by omega)
  have hr1 : 1 ≤ r := by omega
  have hr8 : 8 * r ≤ ρ := by omega
  have hrρ : ρ + 1 ≤ 8 * r + 8 := by omega
  /- Step 4: $d\le n$ and $2\ell d\le n$. -/
  have hℓd : ℓ * d * 2 ≤ 3 * ℓ * d := by nlinarith
  have hdℓd : d ≤ ℓ * d := Nat.le_mul_of_pos_left d (by omega)
  have hρd : ρ < d := lt_of_lt_of_le Nat.lt_two_pow_self hρ1
  /- Step 5: $\ell\le2\rho+4$. -/
  have h6 := netparams_six_mul_lt_two_pow (ℓ / 2) (by omega)
  have hℓρ : ℓ ≤ 2 * ρ + 4 := by
    have h1 : 3 * ℓ * (d + 1) < 2 ^ (ℓ / 2 + 1) * 2 ^ (ρ + 1) :=
      calc 3 * ℓ * (d + 1) < 2 ^ (ℓ / 2 + 1) * (d + 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ ≤ 2 ^ (ℓ / 2 + 1) * 2 ^ (ρ + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ (ℓ - 1) < 2 ^ (ℓ / 2 + 1 + (ρ + 1)) := by
      rw [pow_add]
      omega
    have h3 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    omega
  exact
    { ell_pos := by omega
      depth_pos := hr1
      pow_depth_le := le_trans (Nat.pow_le_pow_right (by norm_num) hr8) hρ1
      dim_lt := lt_of_lt_of_le hρ2 (Nat.pow_le_pow_right (by norm_num) hrρ)
      words_sq_le := by
        calc ((2 ^ ℓ) ^ d) ^ 2 = 2 ^ (ℓ * d * 2) := by rw [← pow_mul, ← pow_mul, mul_assoc]
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ M := hn1
      depth_le := by omega
      ell_le := by omega
      card_le := hcard }

@[blueprint "aux:netparams-admissible"
  (statement := /-- \textbf{The parameters of the paper are admissible.} For
    $M\ge M_0=2^{2^{14}}$ the parameters $\ell(M)=\lceil\log_2\log_2(M+4)\rceil$,
    $d(M)=\lfloor\log_2M/(3\ell(M))\rfloor$ and
    $r(M)=\max(1,\lfloor\frac18\log_2d(M)\rfloor)$ of the proof of
    Theorem \texttt{thm:network} are admissible. In particular, for $M\ge M_0$:
    $d\ge256$, $T=2^r\le d^{1/8}$, $K^2\le M$, $r\le L$ and
    $\log_2\log_2(M+4)\le\ell\le34\,r$. (The conditions hold from
    $\lfloor\log_2M\rfloor\ge10752$ on and fail at $10751$, where $d=255$.) -/)]
theorem netAdmissible_of_threshold_le {M : ℕ} (hM : netThreshold ≤ M) :
    NetAdmissible M (netEll M) (netDim M) (netDepth M) := by
  have hM0 : M ≠ 0 := by
    have h : 0 < netThreshold := by
      unfold netThreshold
      positivity
    omega
  have hq : 1 < Nat.clog 2 (M + 4) := by
    rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
    omega
  exact netAdmissible_of_logs (n := Nat.log 2 M) (q := Nat.clog 2 (M + 4))
    (ρ := Nat.log 2 (netDim M)) (Nat.pow_log_le_self 2 hM0)
    (Nat.lt_pow_succ_log_self (by norm_num) M)
    ((Nat.le_log_iff_pow_le (by norm_num) hM0).2 hM)
    (Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := M + 4) (by omega))
    (Nat.le_pow_clog (by norm_num) _) (Nat.le_pow_clog (by norm_num) _)
    (Nat.pow_pred_clog_lt_self (by norm_num) hq) rfl rfl rfl

/-! ## Facts about the parameters of the paper for the assembly -/

@[blueprint "aux:netparams-words-cube"
  (statement := /-- $K^3=L^{3d}\le M$ for the parameters of the paper ($M\ge1$): the number
    of words is $K\le M^{1/3}$, so $K^2=o(M)$. -/)]
theorem netparams_words_cube_le {M : ℕ} (hM : M ≠ 0) :
    ((2 ^ netEll M) ^ netDim M) ^ 3 ≤ M := by
  have h1 : 3 * netEll M * netDim M ≤ Nat.log 2 M := Nat.mul_div_le _ _
  calc ((2 ^ netEll M) ^ netDim M) ^ 3 = 2 ^ (3 * netEll M * netDim M) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ ≤ 2 ^ Nat.log 2 M := Nat.pow_le_pow_right (by norm_num) h1
    _ ≤ M := Nat.pow_log_le_self 2 hM

@[blueprint "aux:netparams-depth-pos"
  (statement := /-- $r(M)\ge1$ for every $M$. -/)]
theorem netDepth_pos (M : ℕ) : 0 < netDepth M :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

@[blueprint "aux:netparams-block"
  (statement := /-- \textbf{The size of the descent blocks.} $b(M)=\lceil2M/r(M)\rceil$:
    $2M\le r\,b\le2M+r-1$. -/)]
theorem netBlock_spec (M : ℕ) :
    2 * M ≤ netDepth M * netBlock M ∧ netDepth M * netBlock M ≤ 2 * M + netDepth M - 1 := by
  have hr := netDepth_pos M
  have h1 : netDepth M * netBlock M ≤ 2 * M + netDepth M - 1 := Nat.mul_div_le _ _
  have h2 : 2 * M + netDepth M - 1 < netDepth M * (netBlock M + 1) :=
    Nat.lt_mul_div_succ _ hr
  rw [Nat.mul_succ] at h2
  exact ⟨by omega, h1⟩

@[blueprint "aux:netparams-block-le"
  (statement := /-- For $M\ge M_0$: $r\,b\le3M$, that is $b\le3M/r$. -/)]
theorem netDepth_mul_netBlock_le {M : ℕ} (hM : netThreshold ≤ M) :
    netDepth M * netBlock M ≤ 3 * M := by
  have h1 := (netBlock_spec M).2
  have h2 := (netAdmissible_of_threshold_le hM).depth_le_card
  omega

@[blueprint "aux:netparams-values"
  (statement := /-- \textbf{Bit length of the lifted values.} For $M\ge M_0$:
    $b\,(2^r-1)\le M^2$. By \texttt{lem:liftvaluebounds} the values of all the lifted
    functions $H_i$ are at most $2^{b(2^{r-i}-1)}$, so they have at most $M^2+1$ bits. -/)]
theorem netBlock_mul_two_pow_le {M : ℕ} (hM : netThreshold ≤ M) :
    netBlock M * (2 ^ netDepth M - 1) ≤ M ^ 2 := by
  have h := netAdmissible_of_threshold_le hM
  have h1 := netDepth_mul_netBlock_le hM
  have hr := netDepth_pos M
  have h2 : netBlock M ≤ netDepth M * netBlock M := Nat.le_mul_of_pos_left _ hr
  have h3 : 2 ^ netDepth M - 1 ≤ netDim M := le_trans (Nat.sub_le _ _) h.two_pow_depth_le
  have h4 := h.four_pow_dim_le
  have h5 : 3 * netDim M ≤ 4 ^ netDim M := by
    have h6 : netDim M < 2 ^ netDim M := Nat.lt_two_pow_self
    have h7 : (4 : ℕ) ^ netDim M = 2 ^ netDim M * 2 ^ netDim M := by
      rw [← mul_pow]
      norm_num
    have h8 := h.dim_ge
    rw [h7]
    nlinarith
  calc netBlock M * (2 ^ netDepth M - 1) ≤ 3 * M * netDim M := Nat.mul_le_mul (by omega) h3
    _ = M * (3 * netDim M) := by ring
    _ ≤ M * M := Nat.mul_le_mul_left _ (by omega)
    _ = M ^ 2 := by ring

/-! ## Below the threshold -/

@[blueprint "aux:netparams-small"
  (statement := /-- \textbf{Below the threshold.} For $M<M_0=2^{2^{14}}$:
    $\log_2\log_2(M+4)\le15$, hence
    $$M\le15\cdot\frac{M}{\log_2\log_2(M+4)} .$$
    So the enumeration of the $2M$ endpoint bits of a small network costs
    $2^{2M}\le2^{30\,M/\log_2\log_2(M+4)}$: the small instances fit in the same bound with the
    constant $30$, and no constant of the size of $M_0$ enters the final estimate. -/)]
theorem natCast_le_sparseExponent_of_lt_threshold {M : ℕ} (hM : M < netThreshold) :
    (M : ℝ) ≤ 15 * sparseExponent M := by
  /- Step 1: $M+4\le2^{2^{15}}$. -/
  have h1 : M + 4 ≤ 2 ^ 2 ^ 15 := by
    unfold netThreshold at hM
    have key : ∀ X : ℕ, 2 ^ 2 ≤ X → M < X → M + 4 ≤ X * X := by
      intro X hX hlt
      nlinarith
    have h2 : 2 ^ 2 ≤ 2 ^ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h4 : 2 ^ 15 = 2 ^ 14 + 2 ^ 14 := by norm_num
    have h3 : (2 : ℕ) ^ 2 ^ 15 = 2 ^ 2 ^ 14 * 2 ^ 2 ^ 14 := by
      rw [← pow_add, h4]
    rw [h3]
    exact key _ h2 hM
  /- Step 2: $\log_2\log_2(M+4)\le15$. -/
  have hx : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have hlog : (0 : ℝ) < Real.logb 2 ((M : ℝ) + 4) :=
    Real.logb_pos (by norm_num) (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  have hll : Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) ≤ ((15 : ℕ) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hlog,
      Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast]
    have h2 : ((2 : ℝ) ^ 15) = ((2 ^ 15 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast]
    exact_mod_cast h1
  have hll0 : (0 : ℝ) < Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) :=
    lt_of_lt_of_le one_pos (one_le_logb_logb_add_four M)
  /- Step 3: $M=\log_2\log_2(M+4)\cdot M/\log_2\log_2(M+4)$. -/
  unfold sparseExponent
  rw [← mul_div_assoc, le_div_iff₀ hll0]
  push_cast at hll
  exact mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg M) |>.trans (le_of_eq (by ring))

end TC0SubExp
