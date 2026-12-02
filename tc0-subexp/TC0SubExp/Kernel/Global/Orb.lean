import TC0SubExp.Kernel.Global.Cube
import TC0SubExp.Kernel.Tagged

/-!
# K5, part 2: the global decomposition (Lemma `lem:orb`)

`Atlas.wireEq_eq_prod_orbitWire`: `W = ∏_ω W_ω`; `Atlas.wireEq_eq_sign_mul_prod_det`:
`W = ε ∏_ω det M̃_ω(1)`; `Atlas.orb_decomposition`: `W = ∑_{λ ∈ Λ} ε A_λ`.

Section 0 computes the sign of the antipodal map of a cube (`sign_swapPerm_univ_eq_ite`: `-1`
if `D = 1`, `+1` otherwise) from the cycle type of a fixed-point-free involution; it is only
used for `Atlas.globalSign_eq`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Atlas

open Kernel

/-! ## 0. The sign of the antipodal map of a cube -/

section Sign

@[blueprint "aux:global-orb-cycle-type-involution"
  (statement := /-- Every cycle of a permutation $\sigma$ with $\sigma^2=1$ has length $2$:
    the cycle type of $\sigma$ is $(2,\dots,2)$. -/)]
lemma cycleType_eq_replicate_two_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (h : σ ^ 2 = 1) :
    σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 := by
  refine Multiset.eq_replicate_card.2 fun n hn => ?_
  have h1 : n ∣ 2 := (Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one h)
  have h2 : 2 ≤ n := Equiv.Perm.two_le_of_mem_cycleType hn
  exact le_antisymm (Nat.le_of_dvd (by norm_num) h1) h2

@[blueprint "aux:global-orb-sign-involution"
  (statement := /-- The sign of a permutation $\sigma$ with $\sigma^2=1$ is $(-1)^m$, where
    $m$ is the number of its cycles (transpositions). -/)]
lemma sign_eq_neg_one_pow_card_cycleType_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (h : σ ^ 2 = 1) :
    Equiv.Perm.sign σ = (-1) ^ Multiset.card σ.cycleType := by
  have hm := cycleType_eq_replicate_two_of_sq_eq_one σ h
  rw [Equiv.Perm.sign_of_cycleType']
  generalize Multiset.card σ.cycleType = m at hm ⊢
  rw [hm, Multiset.map_replicate, Multiset.prod_replicate]
  simp

@[blueprint "aux:global-orb-card-involution"
  (statement := /-- A permutation $\sigma$ of a finite set $X$ with $\sigma^2=1$ and without
    fixed points consists of $|X|/2$ transpositions. -/)]
lemma two_mul_card_cycleType_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (h : σ ^ 2 = 1) (hfix : ∀ a, σ a ≠ a) :
    2 * Multiset.card σ.cycleType = Fintype.card α := by
  have hm := cycleType_eq_replicate_two_of_sq_eq_one σ h
  have hs : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun a => Equiv.Perm.mem_support.2 (hfix a)
  have h1 := Equiv.Perm.sum_cycleType σ
  rw [hs, Finset.card_univ] at h1
  rw [← h1]
  generalize Multiset.card σ.cycleType = m at hm ⊢
  rw [hm, Multiset.sum_replicate, smul_eq_mul, mul_comm]

@[blueprint "aux:global-orb-antipode-sq"
  (statement := /-- The antipodal map $p\mapsto\bar p$ of the cube $\{0,1\}^D$ is an
    involution. -/)]
lemma swapPerm_univ_sq (D : ℕ) : (swapPerm (Finset.univ : Pos D)) ^ 2 = 1 := by
  refine Equiv.Perm.ext fun p => ?_
  simp [sq, swapPerm_apply]

@[blueprint "aux:global-orb-antipode-ne"
  (statement := /-- For $D\ge1$ the antipodal map of the cube $\{0,1\}^D$ has no fixed point:
    $\bar p\ne p$. -/)]
lemma antipode_ne_self {D : ℕ} (hD : 0 < D) (p : Pos D) : antipode p ≠ p := by
  intro h
  have hi : (⟨0, hD⟩ : Fin D) ∈ antipode p ↔ (⟨0, hD⟩ : Fin D) ∉ p := by
    simp [antipode, Finset.mem_symmDiff]
  rw [h] at hi
  exact iff_not_self hi

@[blueprint "aux:global-orb-sign-antipode-pos"
  (statement := /-- For $D\ge1$ the antipodal map of the cube $\{0,1\}^D$ is a product of
    $2^{D-1}$ transpositions: $\operatorname{sgn}(p\mapsto\bar p)=(-1)^{2^{D-1}}$. -/)]
lemma sign_swapPerm_univ_of_pos {D : ℕ} (hD : 0 < D) :
    Equiv.Perm.sign (swapPerm (Finset.univ : Pos D)) = (-1) ^ 2 ^ (D - 1) := by
  have h2 := swapPerm_univ_sq D
  have hc := two_mul_card_cycleType_of_sq_eq_one _ h2 fun p => antipode_ne_self hD p
  rw [Kernel.card_pos] at hc
  rw [sign_eq_neg_one_pow_card_cycleType_of_sq_eq_one _ h2]
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  rw [pow_succ] at hc
  have hk : Multiset.card (swapPerm (Finset.univ : Pos (k + 1))).cycleType = 2 ^ k := by
    omega
  rw [hk, Nat.add_sub_cancel]

@[blueprint "aux:global-orb-sign-antipode"
  (statement := /-- The sign of the antipodal map of the cube $\{0,1\}^D$ is $-1$ if $D=1$
    and $+1$ otherwise. -/)]
lemma sign_swapPerm_univ_eq_ite (D : ℕ) :
    ((Equiv.Perm.sign (swapPerm (Finset.univ : Pos D)) : ℤˣ) : ℤ)
      = if D = 1 then -1 else 1 := by
  rcases Nat.lt_or_ge D 1 with h0 | h1
  · obtain rfl : D = 0 := by omega
    have h : swapPerm (Finset.univ : Pos 0) = 1 := Subsingleton.elim _ _
    rw [h, Equiv.Perm.sign_one]
    simp
  · rw [sign_swapPerm_univ_of_pos (by omega)]
    by_cases h : D = 1
    · subst h
      simp
    · have he : Even (2 ^ (D - 1)) := Nat.even_pow.2 ⟨even_two, by omega⟩
      simp [h, he.neg_one_pow]

end Sign

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

section Labels

variable [Fintype E]

/-! ## 3. The wire function over the orbits -/

@[blueprint "aux:global-orb-wire-ite"
  (statement := /-- The wire function is the indicator of the equality of the two endpoint
    bits of every wire: $W(X)=[\forall e,\ x_e=y_e]$. -/)]
lemma wireEq_eq_ite (x y : E → Bool) : wireEq x y = if ∀ e, x e = y e then 1 else 0 := by
  unfold wireEq
  rw [Finset.prod_ite_zero]
  simp

@[blueprint "aux:global-orb-orbit-wire-ite"
  (statement := /-- The wire function of an orbit is an indicator:
    $W_\omega(X)=[\forall p,\ x^\omega_p=y^\omega_{\bar p}]$. -/)]
lemma orbitWire_eq_ite (A : Atlas G d L) (ω : A.Orbit) (x y : E → Bool) :
    A.orbitWire ω x y =
      if ∀ p : Pos (A.orbitDim ω), A.rowLabel ω x p = A.colLabel ω y (antipode p) then 1
      else 0 := by
  unfold Atlas.orbitWire
  rw [Finset.prod_ite_zero]
  simp

@[blueprint "aux:global-orb-prod-orbit-wire-ite"
  (statement := /-- The product of the wire functions of the orbits is an indicator:
    $\prod_\omega W_\omega(X)=[\forall\omega\ \forall p,\ x^\omega_p=y^\omega_{\bar p}]$. -/)]
lemma prod_orbitWire_eq_ite (A : Atlas G d L) (x y : E → Bool) :
    ∏ ω, A.orbitWire ω x y =
      if ∀ (ω : A.Orbit) (p : Pos (A.orbitDim ω)),
          A.rowLabel ω x p = A.colLabel ω y (antipode p) then 1
      else 0 := by
  rw [Finset.prod_congr rfl fun ω _ => orbitWire_eq_ite A ω x y, Finset.prod_ite_zero]
  simp

@[blueprint "aux:global-orb-labels-iff"
  (statement := /-- The labels of all the orbits are consistent iff the two endpoint bits of
    every wire are equal:
    $$\bigl(\forall\omega\ \forall p,\ x^\omega_p=y^\omega_{\bar p}\bigr)\iff
      \bigl(\forall e,\ x_e=y_e\bigr).$$
    A wire is the cell of one position of one orbit (its row is labelled $x_e$ and its
    column, at the antipodal position, $y_e$); a cell without wire is padded, and its row and
    its column are both labelled $0$. -/)]
lemma forall_rowLabel_eq_colLabel_iff (A : Atlas G d L) (x y : E → Bool) :
    (∀ (ω : A.Orbit) (p : Pos (A.orbitDim ω)),
        A.rowLabel ω x p = A.colLabel ω y (antipode p)) ↔ ∀ e, x e = y e := by
  constructor
  · intro h e
    have he := h (A.place e).orbit (A.place e).pos
    rwa [rowLabel_place, colLabel_place] at he
  · intro h ω p
    by_cases hc : ∃ e, (A.place e).orbit = ω ∧ ω.signature.cubePos (A.labU (G.src e)) = p
    · obtain ⟨e, rfl, rfl⟩ := hc
      exact ((A.rowLabel_place x e).trans (h e)).trans (A.colLabel_place y e).symm
    · have hp : ∀ e, (A.place e).orbit = ω → ω.signature.cubePos (A.labU (G.src e)) ≠ p :=
        fun e he hpe => hc ⟨e, he, hpe⟩
      rw [rowLabel_eq_false A ω x p hp, colLabel_eq_false A ω y p hp]

@[blueprint "aux:global-wire-prod"
  (statement := /-- \textbf{The wire function factors over the orbits.} For every atlas and
    every assignment $X$ of the endpoint bits,
    $$W(X)=\prod_\omega W_\omega(X),\qquad
      W_\omega(X)=\prod_{p}[x^\omega_p=y^\omega_{\bar p}] ,$$
    exactly: every wire is the cell of one position of one orbit, and a padded cell
    contributes the factor $[0=0]=1$. (Tested: T1.5.) -/)]
theorem wireEq_eq_prod_orbitWire (A : Atlas G d L) (x y : E → Bool) :
    wireEq x y = ∏ ω, A.orbitWire ω x y := by
  /-- Both sides are indicators, of equivalent conditions. -/
  rw [wireEq_eq_ite, prod_orbitWire_eq_ite]
  exact if_congr (forall_rowLabel_eq_colLabel_iff A x y).symm rfl rfl

omit [Fintype E] in
@[blueprint "aux:global-sign-sq"
  (statement := /-- $\varepsilon^2=1$ for the global sign $\varepsilon$ of an atlas (a
    product of signs of permutations). (Tested: T1.6.) -/)]
theorem globalSign_mul_self (A : Atlas G d L) : A.globalSign * A.globalSign = 1 := by
  classical
  unfold Atlas.globalSign Atlas.orbitSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ω _ => ?_
  have h : ∀ u : ℤˣ, ((u : ℤ) * (u : ℤ) = 1) := by
    intro u
    revert u
    decide
  exact h _

omit [Fintype E] in
@[blueprint "aux:global-sign"
  (statement := /-- The value of the global sign:
    $\varepsilon=(-1)^{\#\{\omega:\ d_\omega=1\}}$, because the antipodal map of the cube
    $\{0,1\}^D$ is a product of $2^{D-1}$ transpositions for $D\ge1$. (Not needed for the
    other statements.) (Tested: T1.6.) -/)]
theorem globalSign_eq (A : Atlas G d L) :
    A.globalSign = (-1) ^ (univ.filter fun ω : A.Orbit => A.orbitDim ω = 1).card := by
  /-- The sign of an orbit is $-1$ if $d_\omega=1$ and $+1$ otherwise. -/
  unfold Atlas.globalSign Atlas.orbitSign
  rw [Finset.prod_congr rfl fun ω _ => sign_swapPerm_univ_eq_ite (A.orbitDim ω),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

@[blueprint "aux:global-wire-det"
  (statement := /-- \textbf{The wire function as a product of orbit determinants.}
    $$W(X)=\varepsilon\prod_\omega\det\tilde M_\omega(1),$$
    where $\tilde M_\omega(t)$ is the masked layer pencil of the orbit $\omega$ for the
    labels $x^\omega,y^\omega$ and $\varepsilon=\prod_\omega\operatorname{sgn}(p\mapsto\bar p)$
    is the global sign. (Tested: T1.6.) -/)]
theorem wireEq_eq_sign_mul_prod_det (A : Atlas G d L) (x y : E → Bool) :
    wireEq x y = A.globalSign *
      ∏ ω, (pencil (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y)).det.eval 1 := by
  /-- In every orbit $\det\tilde M_\omega(1)=\operatorname{sgn}_\omega W_\omega$; take the
  product over the orbits and use $\varepsilon^2=1$. -/
  have h : ∀ ω : A.Orbit,
      (pencil (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y)).det.eval 1
        = A.orbitSign ω * A.orbitWire ω x y := fun ω => det_pencil_eval_one _ _ _
  have hs : ∏ ω, A.orbitSign ω = A.globalSign := rfl
  rw [Finset.prod_congr rfl fun ω _ => h ω, Finset.prod_mul_distrib, ← mul_assoc, hs,
    globalSign_mul_self, one_mul, wireEq_eq_prod_orbitWire A x y]

/-! ## 4. The global decomposition (Lemma `lem:orb`, identity) -/

@[blueprint "aux:global-orb-unsigned"
  (statement := /-- The global decomposition with the sign on the left: for cutoffs
    $w_\omega\ge\mathrm{bud}(d_\omega)$,
    $\varepsilon\,W(X)=\sum_{\lambda\in\Lambda}\prod_\omega[t^{k_\omega}z^{\alpha_\omega}]
    \det M_\omega(t,z)$. (Tested: T2.1.) -/)]
theorem orb_decomposition_unsigned (A : Atlas G d L) (w : A.Orbit → ℕ)
    (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω) (x y : E → Bool) :
    A.globalSign * wireEq x y = ∑ lam ∈ A.globalIndex w, A.globalCoeff lam x y := by
  /-- The tagged decomposition of every orbit, and the expansion of a product of sums as a
  sum over the product of the index sets. -/
  have h := Finset.prod_univ_sum (fun ω : A.Orbit => tagIndex (A.orbitDim ω) (w ω))
    (fun ω β => tagCoeff (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y) β)
  have hs : A.globalSign = ∏ ω, A.orbitSign ω := rfl
  rw [wireEq_eq_prod_orbitWire A x y, hs, ← Finset.prod_mul_distrib]
  refine Eq.trans (Finset.prod_congr rfl fun ω _ => ?_) h
  exact orbit_decomposition (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y) (hw ω)

@[blueprint "lem:orb"
  (statement := /-- \textbf{Global decomposition} (Lemma \texttt{lem:orb}, the identity). Let
    an atlas of the network be given, with orbits $\omega$ of dimensions $d_\omega$, and let
    $w_\omega\ge\mathrm{bud}(d_\omega)$ be cutoffs (for instance the sharp budget, or the
    paper's $\lceil 2q_\omega(\sqrt{d_\omega}+1)\rceil$). With
    $\Lambda=\prod_\omega\Lambda(d_\omega,w_\omega)$, for every assignment $X$ of the endpoint
    bits,
    $$W(X)=\sum_{\lambda\in\Lambda}\varepsilon\,A_\lambda(X),\qquad
      A_\lambda(X)=\prod_\omega[t^{k_\omega}z^{\alpha_\omega}]\det M_\omega(t,z),$$
    where $M_\omega$ is the tagged pencil of $\omega$ for the labels $x^\omega,y^\omega$
    (padded rows and columns labelled $0$) and
    $\varepsilon=\prod_\omega\operatorname{sgn}(p\mapsto\bar p)$. The paper absorbs
    $\varepsilon$ in the determinants. (Tested: T2.1.) -/)]
theorem orb_decomposition (A : Atlas G d L) (w : A.Orbit → ℕ)
    (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω) (x y : E → Bool) :
    wireEq x y = ∑ lam ∈ A.globalIndex w, A.globalSign * A.globalCoeff lam x y := by
  have h := orb_decomposition_unsigned A w hw x y
  have hsign : A.globalSign * A.globalSign = 1 := globalSign_mul_self A
  have key : wireEq x y = A.globalSign * (A.globalSign * wireEq x y) := by
    rw [← mul_assoc, hsign, one_mul]
  rw [key, h, Finset.mul_sum]

@[blueprint "aux:global-orb-paper"
  (statement := /-- The global decomposition with the paper's index set:
    $W=\sum_{\lambda\in\Lambda}\varepsilon A_\lambda$ for
    $w_\omega=\lceil 2q_\omega(\sqrt{d_\omega}+1)\rceil$. (Tested: T2.1.) -/)]
theorem orb_decomposition_paper (A : Atlas G d L) (x y : E → Bool) :
    wireEq x y = ∑ lam ∈ A.globalIndex A.paperCut, A.globalSign * A.globalCoeff lam x y :=
  orb_decomposition A A.paperCut (fun ω => degBudget_le_ceil (A.orbitDim ω)) x y

end Labels

end Atlas

end Atlas

end TC0SubExp
