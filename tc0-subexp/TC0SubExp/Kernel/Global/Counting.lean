import TC0SubExp.Kernel.Global.Network
import TC0SubExp.Kernel.Global.Records

/-!
# K7, part 4: the block-product form of the number of solutions

`Network.numSolutions_eq_sum_blockSum` (`atlas:thm-21-3`) and the fixed-parameter form
`Network.counting_fixed_parameter`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Network

open Kernel Atlas

variable {U V E : Type*} {d L : ℕ} [Fintype U] [Fintype V]

@[blueprint "aux:global-phi-blocks"
  (statement := /-- \textbf{Vertex predicates are confined to one block.} For every
    direction $s$, $\Phi(X)=\prod_{g\in[L]}\Phi_{s,g}(X)$, and $\Phi_{s,g}$ only depends on
    the endpoint bits of the physical block $(s,g)$. (Tested: T3.5.) -/)]
theorem Phi_eq_prod_blockPhi (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) (s : Fin d)
    (x y : E → Bool) :
    N.Phi x y = ∏ g : Fin L, N.blockPhi A s g x y := by
  classical
  unfold Network.Phi Network.blockPhi
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun u => A.labU u s) (fun u _ => Finset.mem_univ _)
        (fun u => if N.evalU u x then 1 else 0)).symm
  · exact (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun v => A.labV v s) (fun v _ => Finset.mem_univ _)
        (fun v => if N.evalV v y then 1 else 0)).symm

@[blueprint "aux:global-block-phi-local"
  (statement := /-- $\Phi_{s,g}(X)$ only depends on the endpoint bits of the physical block
    $(s,g)$. (Tested: T3.5.) -/)]
theorem blockPhi_congr (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) (s : Fin d)
    (g : Fin L) {x x' y y' : E → Bool} (hx : ∀ e, A.labU (N.src e) s = g → x e = x' e)
    (hy : ∀ e, A.labV (N.tgt e) s = g → y e = y' e) :
    N.blockPhi A s g x y = N.blockPhi A s g x' y' := by
  classical
  unfold Network.blockPhi Network.evalU Network.evalV
  congr 1
  · apply Finset.prod_congr rfl
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hfun : (fun e : {e : E // N.src e = u} => x e.1) = (fun e => x' e.1) := by
      funext e
      exact hx e.1 (by rw [e.2]; exact hu)
    rw [hfun]
  · apply Finset.prod_congr rfl
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hfun : (fun e : {e : E // N.tgt e = v} => y e.1) = (fun e => y' e.1) := by
      funext e
      exact hy e.1 (by rw [e.2]; exact hv)
    rw [hfun]

@[blueprint "aux:global-block-product"
  (statement := /-- \textbf{Block-product representation of $\Phi A_\lambda$} (Lemma
    \texttt{lem:tuple} (iii) for $T=1$, without the size bound). For a family of adapted
    permutations, every direction $s$, every index $\lambda$ and every assignment $X$,
    $$\Phi(X)\,A_\lambda(X)=\sum_{\rho}\operatorname{sgn}(\rho)\prod_{g\in[L]}
      \Phi_{s,g}(X)\,\mathrm{wt}_{s,g}(\lambda,\rho;X),$$
    where the factor of the block $g$ only depends on the endpoint bits of the physical block
    $(s,g)$: an explicit integer block-product representation in the layout of the physical
    blocks of the direction $s$, with one term for every record. (Tested: T3.3.) -/)]
theorem Phi_mul_globalCoeff [Fintype E] (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (x y : E → Bool) :
    N.Phi x y * A.globalCoeff lam x y
      = ∑ ρ ∈ A.records s lam, A.recordSign π s ρ
          * ∏ g : Fin L, (N.blockPhi A s g x y * A.blockWeight π s g lam ρ x y) := by
  classical
  rw [N.Phi_eq_prod_blockPhi A s x y, A.globalCoeff_eq_sum_records π hπ s lam x y]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  rw [Finset.prod_mul_distrib]
  ring

variable [Fintype E] [DecidableEq E]

@[blueprint "aux:global-term-split"
  (statement := /-- \textbf{Block-product form of one term} (the case $T=1$ of Lemma
    \texttt{lem:tuple}; the semantic content of Lemma \texttt{lem:terminal}). For a family of
    adapted permutations, every direction $s$ and every index $\lambda$,
    $$\sum_X\Phi(X)\,A_\lambda(X)=\sum_{\rho}\operatorname{sgn}(\rho)\prod_{g\in[L]}
      S_{s,g}(\lambda,\rho),\qquad
      S_{s,g}(\lambda,\rho)=\sum_{X_g}\Phi_{s,g}(X_g)\,\mathrm{wt}_{s,g}(\lambda,\rho;X_g),$$
    the sum over the records $\rho$ of $\lambda$ in direction $s$ (crossing rows, pins,
    allocations). Every factor $S_{s,g}$ is a sum over the assignments of the bits of one
    physical block. (Tested: T3.7.) -/)]
theorem sum_Phi_mul_globalCoeff (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) :
    ∑ x : E → Bool, ∑ y : E → Bool, N.Phi x y * A.globalCoeff lam x y
      = ∑ ρ ∈ A.records s lam, A.recordSign π s ρ * ∏ g : Fin L, N.blockSum A π s g lam ρ := by
  calc ∑ x : E → Bool, ∑ y : E → Bool, N.Phi x y * A.globalCoeff lam x y
      = ∑ x : E → Bool, ∑ y : E → Bool, ∑ ρ ∈ A.records s lam, A.recordSign π s ρ
          * ∏ g : Fin L, (N.blockPhi A s g x y * A.blockWeight π s g lam ρ x y) := by
        /-- Step 1: the block-product representation of $\Phi A_\lambda$ at every
        assignment. -/
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          N.Phi_mul_globalCoeff A π hπ s lam x y
    _ = ∑ x : E → Bool, ∑ ρ ∈ A.records s lam, ∑ y : E → Bool, A.recordSign π s ρ
          * ∏ g : Fin L, (N.blockPhi A s g x y * A.blockWeight π s g lam ρ x y) := by
        /-- Step 2: the sum over the records is moved outside. -/
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ ρ ∈ A.records s lam, ∑ x : E → Bool, ∑ y : E → Bool, A.recordSign π s ρ
          * ∏ g : Fin L, (N.blockPhi A s g x y * A.blockWeight π s g lam ρ x y) :=
        Finset.sum_comm
    _ = ∑ ρ ∈ A.records s lam, A.recordSign π s ρ
          * ∏ g : Fin L, N.blockSum A π s g lam ρ := by
        /-- Step 3: for a fixed record the factor of the block $g$ only depends on the
        endpoint bits of the physical block $(s,g)$, so the sum over the assignments factors
        over the blocks. -/
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hfac : ∑ x : E → Bool, ∑ y : E → Bool,
              ∏ g : Fin L, (N.blockPhi A s g x y * A.blockWeight π s g lam ρ x y)
            = ∏ g : Fin L, N.blockSum A π s g lam ρ :=
          A.sum_prod_eq_prod_sum_blockAssign s
            (fun g x y => N.blockPhi A s g x y * A.blockWeight π s g lam ρ x y)
            (fun g x x' y y' hx hy => by
              show N.blockPhi A s g x y * A.blockWeight π s g lam ρ x y
                = N.blockPhi A s g x' y' * A.blockWeight π s g lam ρ x' y'
              rw [N.blockPhi_congr A s g hx hy, A.blockWeight_congr π hπ s g lam ρ hρ hx hy])
        rw [← hfac, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]

@[blueprint "atlas:thm-21-3"
  (statement := /-- \textbf{Counting identity} (K7; companion Theorem 21.3 without machines,
    in the organization of Lemma \texttt{lem:tuple} with $T=1$). Let $N$ be a Boolean incidence
    network, $A$ an atlas of its bipartite multigraph with words in $[L]^d$, $\pi$ a family
    of adapted permutations, $w_\omega\ge\mathrm{bud}(d_\omega)$ cutoffs, and
    $\lambda\mapsto s(\lambda)\in[d]$ \emph{any} choice of a direction for every index. Then
    the number of solutions of the network is
    $$Z=\sum_X\Phi(X)W(X)=\varepsilon\sum_{\lambda\in\Lambda}\
      \sum_{\rho\in\mathrm{Rec}(s(\lambda),\lambda)}\operatorname{sgn}(\rho)
      \prod_{g\in[L]}S_{s(\lambda),g}(\lambda,\rho),$$
    a signed sum, over the indices $\lambda$ and the row-splitting records $\rho$ (crossing
    rows, pins, allocations) of $\lambda$ in its direction, of products over the $L$ physical
    blocks of that direction of block-local sums. Both sides are finite sums over explicit
    finite sets. The number of terms is bounded in the statements on the number of terms,
    the number of bits of a block in the statement on the size of the blocks.
    (Tested: T4.1, T4.3.) -/)]
theorem numSolutions_eq_sum_blockSum (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (w : A.Orbit → ℕ) (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω) (dir : A.Index → Fin d) :
    N.numSolutions
      = A.globalSign * ∑ lam ∈ A.globalIndex w, ∑ ρ ∈ A.records (dir lam) lam,
          A.recordSign π (dir lam) ρ * ∏ g : Fin L, N.blockSum A π (dir lam) g lam ρ := by
  calc N.numSolutions
      = ∑ x : E → Bool, ∑ y : E → Bool, ∑ lam ∈ A.globalIndex w,
          A.globalSign * (N.Phi x y * A.globalCoeff lam x y) := by
        /-- Step 1: the global decomposition $W=\sum_\lambda\varepsilon A_\lambda$ at every
        assignment. -/
        unfold Network.numSolutions
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [A.orb_decomposition w hw x y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ => ?_
        ring
    _ = ∑ x : E → Bool, ∑ lam ∈ A.globalIndex w, ∑ y : E → Bool,
          A.globalSign * (N.Phi x y * A.globalCoeff lam x y) := by
        /-- Step 2: the sum over the indices is moved outside. -/
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ lam ∈ A.globalIndex w, ∑ x : E → Bool, ∑ y : E → Bool,
          A.globalSign * (N.Phi x y * A.globalCoeff lam x y) := Finset.sum_comm
    _ = ∑ lam ∈ A.globalIndex w, A.globalSign *
          ∑ x : E → Bool, ∑ y : E → Bool, N.Phi x y * A.globalCoeff lam x y := by
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
    _ = A.globalSign * ∑ lam ∈ A.globalIndex w, ∑ ρ ∈ A.records (dir lam) lam,
          A.recordSign π (dir lam) ρ * ∏ g : Fin L, N.blockSum A π (dir lam) g lam ρ := by
        /-- Step 3: the block-product form of every term, in its direction
        $s(\lambda)$. -/
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [N.sum_Phi_mul_globalCoeff A π hπ (dir lam) lam]

@[blueprint "aux:global-fixed-parameter"
  (statement := /-- \textbf{Counting, fixed-parameter form with explicit bounds.} Let $N$ be
    a network of maximum degree at most $\Delta$ with $M$ wires, $d\ge1$, $L=2^\ell$,
    $K=L^d$, and $\pi$ a family of adapted permutations. There are an atlas of $N$ with words
    in $[L]^d$, bounded with the constant $4\Delta$ (so $N_{\mathrm{cells}}\le M+4\Delta K^2$,
    $\#\text{orbits}\le\binom{L+1}2^d(\lfloor M/K^2\rfloor+4\Delta)$, at most
    $2(M+4\Delta K^2)/L$ endpoint bits in every physical block), and a choice of directions
    $s(\lambda)$ with $r_{s(\lambda)}(\lambda)\le 2N_{\mathrm{cells}}/\sqrt d$ for all
    $\lambda\in\Lambda$ (sharp cutoffs), such that the counting identity holds and its number
    of terms $(\lambda,\rho)$ is at most
    $$2^{\,2\,\#\text{orbits}\,(d^2+3d)}\cdot\sum_{j\le J}\binom{N_{\mathrm{cells}}}j2^j,
      \qquad J=\lfloor 2N_{\mathrm{cells}}/\sqrt d\rfloor .$$
    (Tested componentwise: T4.1 and T4.2 on random atlases; the atlas of
    \texttt{thm:atlasinput} itself is not constructed by the scripts.) -/)]
theorem counting_fixed_parameter [DecidableEq U] [DecidableEq V] (N : Network U V E)
    (Δ d ℓ : ℕ) (hd : 0 < d) (hΔ : N.MaxDegLE Δ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π) :
    ∃ (A : Atlas.Atlas N.toBigraph d (2 ^ ℓ)) (dir : A.Index → Fin d),
      A.Bounded (4 * Δ) ∧
      (∀ lam ∈ A.globalIndex A.sharpCut,
        (A.readVec lam (dir lam) : ℝ) ≤ 2 * A.numCells / Real.sqrt d) ∧
      N.numSolutions
        = A.globalSign * ∑ lam ∈ A.globalIndex A.sharpCut, ∑ ρ ∈ A.records (dir lam) lam,
            A.recordSign π (dir lam) ρ * ∏ g : Fin (2 ^ ℓ), N.blockSum A π (dir lam) g lam ρ ∧
      ∑ lam ∈ A.globalIndex A.sharpCut, (A.records (dir lam) lam).card
        ≤ 2 ^ (2 * A.numOrbits * (d ^ 2 + 3 * d))
          * ∑ j ∈ Finset.range (⌊2 * (A.numCells : ℝ) / Real.sqrt d⌋₊ + 1),
              A.numCells.choose j * 2 ^ j := by
  classical
  obtain ⟨A, hA⟩ := Atlas.exists_atlas N.toBigraph Δ d ℓ hΔ
  let dir : A.Index → Fin d := fun lam =>
    if h : lam ∈ A.globalIndex A.sharpCut then
      Classical.choose (Atlas.exists_dir_readVec_le_sqrt A hd lam h)
    else ⟨0, hd⟩
  have hdir : ∀ lam ∈ A.globalIndex A.sharpCut,
      (A.readVec lam (dir lam) : ℝ) ≤ 2 * A.numCells / Real.sqrt d := by
    intro lam hlam
    have h1 : dir lam = Classical.choose (Atlas.exists_dir_readVec_le_sqrt A hd lam hlam) := by
      dsimp only [dir]
      rw [dite_eq_left hlam]
    rw [h1]
    exact Classical.choose_spec (Atlas.exists_dir_readVec_le_sqrt A hd lam hlam)
  refine ⟨A, dir, hA, hdir, ?_, ?_⟩
  · exact Network.numSolutions_eq_sum_blockSum N A π hπ A.sharpCut
      (fun ω => le_refl _) dir
  · have hJ : ∀ lam ∈ A.globalIndex A.sharpCut,
        A.readVec lam (dir lam) ≤ ⌊2 * (A.numCells : ℝ) / Real.sqrt d⌋₊ := by
      intro lam hlam
      have h := hdir lam hlam
      have hlt := Nat.lt_floor_add_one (2 * (A.numCells : ℝ) / Real.sqrt d)
      have h2 : (A.readVec lam (dir lam) : ℝ)
          < (⌊2 * (A.numCells : ℝ) / Real.sqrt d⌋₊ : ℝ) + 1 := by
        linarith
      have h3 : A.readVec lam (dir lam) ≤ ⌊2 * (A.numCells : ℝ) / Real.sqrt d⌋₊ := by
        by_contra hc
        rw [not_le] at hc
        have h4 : ⌊2 * (A.numCells : ℝ) / Real.sqrt d⌋₊ + 1 ≤ A.readVec lam (dir lam) := by
          omega
        have h5 : ((⌊2 * (A.numCells : ℝ) / Real.sqrt d⌋₊ + 1 : ℕ) : ℝ)
            ≤ (A.readVec lam (dir lam) : ℝ) := by
          exact_mod_cast h4
        push_cast at h5
        linarith
      exact h3
    exact Atlas.sum_card_records_le A dir _ hJ

end Network

end TC0SubExp
