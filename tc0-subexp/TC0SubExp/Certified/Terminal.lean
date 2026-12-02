import TC0SubExp.Certified.TerminalSum

/-!
# The certified layer: the orbit-labelled decomposition and the terminal expansion

Statements about the certified calculus `TC0SubExp.Cert` (definitions:
`TC0SubExp.Certified.Defs`).

* `orb_cert` (**`lem:orb`**, the certificate): `⟹ [[W]] = ε · ∑_λ ∏_ω Tab_{A_{ω,λ_ω}}(X_ω)`.
* `terminal_cert` (**`lem:terminal`**): `⟹ [[P]] = ∑_λ [[G_{r,λ}]]`, every leaf in its own
  direction.

Both statements are proved. The derivations are in the helper modules:

* `TC0SubExp.Certified.ProdSum`: general distributivity
  (`Cert.Derives.prod_sum`, `prod_sum_piFinset`) and the derived rules in budget form;
* `TC0SubExp.Certified.TerminalOrb`: `orb_core` (the wire tables regrouped by orbit, one
  truth table per orbit on its at most `2 ^ (d + 1)` variables, the signs, general
  distributivity); operation depth `5`;
* `TC0SubExp.Certified.TerminalBlock`, `TerminalLeaf`, `TerminalSum`: `terminal_core` (the
  orbit-local row-splitting identity as a truth table per orbit, general distributivity over
  the records, the interchange of the products over the orbits and over the physical blocks,
  one truth table per block and record; leaves without records are zero); operation depth
  `8`.

Each core derivation has a cost `p(B)` for a polynomially bounded function `p` of one budget
`B` (`Cert.Order.PolyBdd`); here the budget is chosen and the constant `K` extracted. The
validity of the judgements is proved independently in `TC0SubExp.Certified.Valid`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u₁ u₂ u₃

@[blueprint "aux:certified-terminal-le-mul5"
  (statement := /-- Each of five natural numbers $\ge1$ is at most their product. -/)]
theorem le_mul5 {a b c d e : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) : a ≤ a * b * c * d * e ∧ b ≤ a * b * c * d * e ∧ c ≤ a * b * c * d * e ∧
      d ≤ a * b * c * d * e ∧ e ≤ a * b * c * d * e := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have habc : 1 ≤ a * b * c := Nat.mul_pos hab hc
  have habcd : 1 ≤ a * b * c * d := Nat.mul_pos habc hd
  have t1 : a * b * c ≤ a * b * c * d * e :=
    (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ he)
  have t2 : a * b ≤ a * b * c * d * e := (Nat.le_mul_of_pos_right _ hc).trans t1
  exact ⟨(Nat.le_mul_of_pos_right _ hb).trans t2, (Nat.le_mul_of_pos_left _ ha).trans t2,
    (Nat.le_mul_of_pos_left _ hab).trans t1,
    (Nat.le_mul_of_pos_left _ habc).trans (Nat.le_mul_of_pos_right _ he),
    Nat.le_mul_of_pos_left _ habcd⟩

/-- **`lem:orb`, certified**: `W = ε ∑_{λ∈Λ} A_λ`. -/
@[blueprint "lem:orb-cert"
  (statement := /-- \textbf{Certified orbit-labelled decomposition} (Lemma \texttt{lem:orb},
    the certificate). There is an absolute constant $K$ such that for every atlas with words
    in $[L]^d$ and all cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$, with $\Lambda$ the index
    set:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,\bigl(2^{2^{d+1}}(|a|+|b|)\bigr)^K\bigr]\vdash\ \Rightarrow
      \underbrace{\prod\bigl(\mathrm{Tab}_{[x_e=y_e]}\bigr)_{e\in E}}_{a}
      =\underbrace{\underline\varepsilon\cdot\sum\Bigl(\prod\bigl(
      \mathrm{Tab}_{A_{\omega,\lambda_\omega}}(X_\omega)\bigr)_\omega
      \Bigr)_{\lambda\in\Lambda}}_{b}.$$
    The cost is polynomial in the explicit product expansion and the local tables, times the
    number $2^{|X_\omega|}\le2^{2^{d+1}}$ of rows of the truth table of one orbit. (Paper:
    ``the identity $W=\sum_{\lambda\in\Lambda}A_\lambda$ has a uniform fixed-depth
    integer-arithmetic proof of size polynomial in the explicit product expansion, the local
    tables, and $N$''; the sign $\varepsilon$ is kept explicit.) -/)]
theorem orb_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃) [Fintype E] [FinEnum E]
    [DecidableEq E] (G : Bigraph U V E) (d L : ℕ) (A : Atlas.Atlas G d L) [FinEnum A.Orbit]
      (w : A.Orbit → ℕ) [FinEnum ↥(A.globalIndex w)],
    (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) →
    Derives (∅ : Set (Judgement (E ⊕ E))) certDepth
      (K * (2 ^ 2 ^ (d + 1) * ((Network.wireExpr E).size + (A.orbSumExpr w).size)) ^ K)
      ([] ⟹ᶜ [.eq (Network.wireExpr E) (A.orbSumExpr w)]) := by
  /-- Step 1: the derivation with a budget (`orb\_core`): regroup the wire tables by orbit
  (a permutation and a grouping of a flat product), one truth table per orbit on its at most
  $2^{d+1}$ variables ($W_\omega=\varepsilon_\omega\sum_\beta A_{\omega,\beta}$), the signs
  (termwise products and a closed evaluation), and general distributivity
  $\prod_\omega\sum_{\beta\in\Lambda_\omega}=\sum_{\lambda\in\Lambda}\prod_\omega$; cost
  $p(W)$ for a polynomially bounded $p$ and every budget
  $W\ge2^{2^{d+1}},\,8(|a|+|b|)$; operation depth $5$. -/
  obtain ⟨p, hp, h⟩ := orb_core
  /-- Step 2: the budget $W=8\cdot2^{2^{d+1}}(|a|+|b|)$ and the constant $K$ of
  $p(8X)\le KX^K$. -/
  obtain ⟨K, hK⟩ := polyBdd_comp hp ((Order.PolyBdd.const 8).mul Order.PolyBdd.id)
  refine ⟨K, fun U V E _ _ _ G d L A _ w _ hw => ?_⟩
  have hT : 1 ≤ 2 ^ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hs : 1 ≤ (Network.wireExpr E).size + (A.orbSumExpr w).size := by
    have := (Network.wireExpr E).size_pos
    omega
  have hX : 1 ≤ 2 ^ 2 ^ (d + 1) * ((Network.wireExpr E).size + (A.orbSumExpr w).size) :=
    Nat.mul_pos hT hs
  refine (h U V E G d L A w certDepth
    (8 * (2 ^ 2 ^ (d + 1) * ((Network.wireExpr E).size + (A.orbSumExpr w).size))) ∅ hw
    (by unfold certDepth; omega) ?_ ?_).mono_cost (hK _ hX)
  · have := Nat.le_mul_of_pos_right (2 ^ 2 ^ (d + 1)) hs
    omega
  · exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ hT)

/-- **`lem:terminal`, certified**: `P = ∑_λ G_{r,λ}`, each leaf in its direction. -/
@[blueprint "lem:terminal"
  (statement := /-- \textbf{Certified terminal expansion} (Lemma \texttt{lem:terminal}). There
    is an absolute constant $K$ such that for every Boolean incidence network with an atlas
    (words in $[L]^d$), every family of adapted permutations, cutoffs
    $w_\omega\ge\mathrm{bud}(d_\omega)$ with index set $\Lambda$, every choice
    $\lambda\mapsto s(\lambda)$ of directions, and every bound $S_{\max}$ for the sizes of the
    representations $G_{r,\lambda}$ of the leaves $\varepsilon\Phi A_\lambda$ in their
    directions:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,\bigl(2^{2^{d+1}}\,(|\Lambda|+1)\,(S_{\max}+2)\,
      (N_{\mathrm{cells}}+1)\,(|[\![P]\!]|+2)\bigr)^K\bigr]\vdash\ \Rightarrow
      [\![P]\!]=\sum\bigl([\![G_{r,\lambda}]\!]\bigr)_{\lambda\in\Lambda}.$$
    The right side is the flat expression of the last level (no descent block). (Paper: ``the
    identity $P=\sum_\lambda G_{r,\lambda}$ has a fixed-depth threshold-Frege proof of
    polynomial overhead in the total sizes from Lemmas \texttt{lem:orb} and
    \texttt{lem:tuple}''. The identity holds for every choice of the directions; the good
    direction only matters for $S_{\max}$.) -/)]
theorem terminal_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃) [Fintype U] [FinEnum U]
    [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (N : Network U V E) (d L : ℕ) (A : Atlas.Atlas N.toBigraph d L) [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
      [FinEnum ↥(A.globalIndex w)]
    [FinEnum (Tuple ↥(A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)]
    (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
      [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)]
    [∀ lam : ↥(A.globalIndex w), FinEnum ↥(A.records (dir (Tuple.single lam)) lam.1)] (Smax : ℕ),
    IsAdaptedFamily π → (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) →
    (∀ lam, (N.tupleRep A π (dir lam) [] (fun p => (lam p).1)).size ≤ Smax) →
    Derives (∅ : Set (Judgement (E ⊕ E))) certDepth
      (K * (2 ^ 2 ^ (d + 1) * (Fintype.card (Tuple (A.globalIndex w) 0) + 1) * (Smax + 2)
        * (A.numCells + 1) * (N.targetExpr.size + 2)) ^ K)
      ([] ⟹ᶜ [.eq N.targetExpr (N.flatExpr A π w [] dir)]) := by
  /-- Step 1: the derivation with a budget (`terminal\_core`), of cost $p(B)$ for a
  polynomially bounded $p$ and every budget
  $B\ge2^{2^{d+1}},\,|\Lambda|+1,\,S_{\max}+2,\,N_{\mathrm{cells}}+1,\,|[\![P]\!]|+2$, and of
  operation depth $8$: the orbit-labelled decomposition multiplied by $[\![\Phi]\!]$; scalar
  distributivity over the sum over $\Lambda$; for every index $\lambda$ with direction
  $s=s(\lambda)$: if an orbit has no record the leaf is $\sum()$ (one orbit table is the zero
  table); otherwise one truth table per orbit (the row-splitting identity
  $A_{\omega,\lambda_\omega}=\sum_r\operatorname{sgn}(r)\prod_gh_{\omega,r,g}$), general
  distributivity over the records, the signs, the interchange of the products over the
  orbits and over the physical blocks, and one truth table per block and record
  ($[\![\Phi_{s,g}]\!]\cdot\prod_\omega h_{\omega,\rho_\omega,g}=
  \mathrm{Tab}_{f_{\lambda,\rho,g}}(X_g)$, $2^{|X_g|}\le4S_{\max}+1$ rows); finally the
  sum over $\Lambda$ is reindexed by the tuples of length one. -/
  obtain ⟨p, hp, h⟩ := terminal_core
  obtain ⟨K, hK⟩ := hp
  refine ⟨K, fun U V E _ _ _ _ _ _ _ _ _ N d L A _ π w _ _ dir _ _ Smax hπ hw hS => ?_⟩
  /-- Step 2: the budget $B=X$, the product of the five factors of the statement; every
  factor is at least $1$, hence at most $X$. -/
  have hcard : Fintype.card (Tuple (A.globalIndex w) 0) = Fintype.card ↥(A.globalIndex w) := by
    rw [Tuple.card]
    simp
  have hT : 1 ≤ 2 ^ 2 ^ (d + 1) := Nat.one_le_two_pow
  obtain ⟨h1, h2, h3, h4, h5⟩ := le_mul5 hT
    (Nat.le_add_left 1 (Fintype.card (Tuple (A.globalIndex w) 0)))
    (show 1 ≤ Smax + 2 by omega) (Nat.le_add_left 1 A.numCells)
    (show 1 ≤ N.targetExpr.size + 2 by omega)
  have hX : 1 ≤ 2 ^ 2 ^ (d + 1) * (Fintype.card (Tuple (A.globalIndex w) 0) + 1) * (Smax + 2)
      * (A.numCells + 1) * (N.targetExpr.size + 2) := le_trans hT h1
  exact (h U V E N d L A π w dir Smax certDepth _ ∅ hπ hw hS (by unfold certDepth; omega)
    h1 (by rw [← hcard]; exact h2) h3 h4 h5).mono_cost (hK _ hX)

end Certified

end TC0SubExp
