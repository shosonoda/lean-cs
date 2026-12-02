import TC0SubExp.Tuple.Defs
import TC0SubExp.Kernel.Global.Counting
import TC0SubExp.BlockProduct.Basic

/-!
# The terminal expansion (`lem:terminal`, semantic content, `T = 1`)

For a Boolean incidence network `N` with an atlas `A`, as functions of one assignment
`ξ : E ⊕ E → Bool` of the `2M` endpoint bits:

* `Network.target_eq_sum_leaf`: `P = ∑_{λ ∈ Λ} B_λ` with the leaves `B_λ = ε Φ A_λ`
  (`lem:orb`), and `Network.target_eq_ite`: `P` is the indicator of the solutions;
* `Network.leaf_eq_sum_records`, `Network.blockLeaf_congr`: in every direction `s` a leaf is
  a signed sum over the records of products of functions local to the physical blocks;
* `Network.eval_terminalRep`: the explicit block-product representation
  `N.terminalRep A π s lam` (one term per record, coefficient `ε sgn(ρ) = ±1`, tables
  `Φ_{s,g} wt_{s,g}`) represents `B_λ`;
* `Network.terminal_sem` (`lem:terminal-sem`): the statement of Lemma `lem:terminal` without
  its certificate: `P = ∑_λ G_{r,λ}` for any choice of a direction for every index.

The paper's lemma asserts a fixed-depth threshold-Frege proof of this identity; here only the
identity is proved.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Atlas

namespace Atlas

open Kernel

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "aux:tuple-phys-layout-inl"
  (statement := /-- The block of the bit $x_e$ in direction $s$ is the letter
    $\ell_U(\mathrm{src}\,e)_s$. -/)]
theorem physLayout_inl (A : Atlas G d L) (s : Fin d) (e : E) :
    A.physLayout s (Sum.inl e) = A.labU (G.src e) s := rfl

@[blueprint "aux:tuple-phys-layout-inr"
  (statement := /-- The block of the bit $y_e$ in direction $s$ is the letter
    $\ell_V(\mathrm{tgt}\,e)_s$. -/)]
theorem physLayout_inr (A : Atlas G d L) (s : Fin d) (e : E) :
    A.physLayout s (Sum.inr e) = A.labV (G.tgt e) s := rfl

@[blueprint "aux:tuple-card-phys-block"
  (statement := /-- The block of the letter $g$ of the layout of the direction $s$ consists
    of the endpoint bits of the physical block $(s,g)$: it has
    $b_{s,g}=|\{e:\ \ell_U(\mathrm{src}\,e)_s=g\}|+|\{e:\ \ell_V(\mathrm{tgt}\,e)_s=g\}|$
    variables. -/)]
theorem card_physLayout_block [Fintype E] (A : Atlas G d L) (s : Fin d) (g : Fin L) :
    (Finset.univ.filter fun v : E ⊕ E => A.physLayout s v = g).card
      = (A.blockBitsU s g).card + (A.blockBitsV s g).card := by
  classical
  unfold blockBitsU blockBitsV
  rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]
  rfl

@[blueprint "aux:tuple-abs-global-sign"
  (statement := /-- $|\varepsilon|=1$. -/)]
theorem abs_globalSign (A : Atlas G d L) : |A.globalSign| = 1 := by
  have h := A.globalSign_mul_self
  have h2 : |A.globalSign| * |A.globalSign| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg A.globalSign]

@[blueprint "aux:tuple-abs-record-sign"
  (statement := /-- The sign of a record is $\pm1$: $|\operatorname{sgn}(\rho)|=1$. -/)]
theorem abs_recordSign (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (ρ : A.Record) :
    |A.recordSign π s ρ| = 1 := by
  unfold recordSign
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun ω _ => ?_
  unfold orbitRecSign
  cases ω.signature.dirIndex s with
  | none => exact abs_one
  | some i =>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π (A.orbitDim ω) i (ρ ω).1)) with h | h <;>
      simp [h]

end Atlas

end Atlas

namespace Network

open Kernel Atlas

variable {U V E : Type*} {d L : ℕ} [Fintype U] [Fintype V] [Fintype E]

/-! ## The decomposition of the target function -/

@[blueprint "aux:tuple-target-sum-leaf"
  (statement := /-- \textbf{The decomposition of the target function.} For cutoffs
    $w_\omega\ge\mathrm{bud}(d_\omega)$ and every assignment $\xi$ of the endpoint bits,
    $$P(\xi)=\sum_{\lambda\in\Lambda}B_\lambda(\xi),\qquad
      B_\lambda=\varepsilon\,\Phi\,A_\lambda :$$
    the global decomposition of the wire-equality function multiplied by the local
    predicates. (Tested: T1.1.) -/)]
theorem target_eq_sum_leaf (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (w : A.Orbit → ℕ) (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω) (ξ : E ⊕ E → Bool) :
    N.target ξ = ∑ lam ∈ A.globalIndex w, N.leaf A lam ξ := by
  unfold Network.target Network.P Network.leaf
  rw [A.orb_decomposition w hw (endU ξ) (endV ξ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  ring

@[blueprint "aux:tuple-target-ite"
  (statement := /-- \textbf{The target function is the indicator of the solutions}:
    $P(\xi)=1$ if the two endpoint bits of every wire agree and their common values satisfy
    all the local predicates, and $P(\xi)=0$ otherwise. (Tested: T1.1.) -/)]
theorem target_eq_ite [DecidableEq E] (N : Network U V E) (ξ : E ⊕ E → Bool) :
    N.target ξ = if endU ξ = endV ξ ∧ endU ξ ∈ N.solutions then 1 else 0 := by
  unfold Network.target Network.P
  rw [N.Phi_eq_ite, TC0SubExp.wireEq_eq_ite]
  simp only [N.mem_solutions]
  by_cases h : endU ξ = endV ξ
  · rw [← h]
    simp
  · simp [h]

/-! ## A leaf in the physical blocks of a direction -/

@[blueprint "aux:tuple-block-leaf-local"
  (statement := /-- \textbf{The block factors are local.} For a family of adapted
    permutations and a record $\rho$ of $\lambda$ in direction $s$, the block factor
    $f_{\lambda,\rho,g}=\Phi_{s,g}\,\mathrm{wt}_{s,g}(\lambda,\rho)$ only depends on the
    variables of the block $g$ of the layout of the direction $s$. -/)]
theorem blockLeaf_congr (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ρ : A.Record) (hρ : ρ ∈ A.records s lam) (g : Fin L)
    {ξ ξ' : E ⊕ E → Bool} (h : ∀ v, A.physLayout s v = g → ξ v = ξ' v) :
    N.blockLeaf A π s lam ρ g ξ = N.blockLeaf A π s lam ρ g ξ' := by
  have hx : ∀ e, A.labU (N.src e) s = g → endU ξ e = endU ξ' e := fun e he => h (Sum.inl e) he
  have hy : ∀ e, A.labV (N.tgt e) s = g → endV ξ e = endV ξ' e := fun e he => h (Sum.inr e) he
  unfold Network.blockLeaf
  rw [N.blockPhi_congr A s g hx hy, A.blockWeight_congr π hπ s g lam ρ hρ hx hy]

@[blueprint "aux:tuple-leaf-sum-records"
  (statement := /-- \textbf{A leaf as a signed list of block products.} For a family of
    adapted permutations, every direction $s$ and every index $\lambda$,
    $$B_\lambda(\xi)=\sum_{\rho\in\mathrm{Rec}(s,\lambda)}\varepsilon\operatorname{sgn}(\rho)
      \prod_{g\in[L]}f_{\lambda,\rho,g}(\xi).$$ (Tested: T1.2.) -/)]
theorem leaf_eq_sum_records (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ξ : E ⊕ E → Bool) :
    N.leaf A lam ξ
      = ∑ ρ ∈ A.records s lam, (A.globalSign * A.recordSign π s ρ)
          * ∏ g : Fin L, N.blockLeaf A π s lam ρ g ξ := by
  unfold Network.leaf
  rw [N.Phi_mul_globalCoeff A π hπ s lam (endU ξ) (endV ξ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [mul_assoc]
  rfl

@[blueprint "aux:tuple-eval-terminal-rep"
  (statement := /-- \textbf{The terminal representation represents the leaf.} For a family of
    adapted permutations, every direction $s$ and every index $\lambda$, the representation
    with one term for every record of $\lambda$ in direction $s$ evaluates to $B_\lambda$:
    $G_{r,\lambda}(\xi)=\varepsilon\,\Phi(\xi)\,A_\lambda(\xi)$ for every $\xi$.
    (Tested: T1.2.) -/)]
theorem eval_terminalRep (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ξ : E ⊕ E → Bool) :
    (N.terminalRep A π s lam).eval ξ = N.leaf A lam ξ := by
  have hloc : ∀ (ρ : A.records s lam) (g : Fin L) (x y : E ⊕ E → Bool),
      (∀ v, A.physLayout s v = g → x v = y v) →
      N.blockLeaf A π s lam ρ.1 g x = N.blockLeaf A π s lam ρ.1 g y :=
    fun ρ g x y h => N.blockLeaf_congr A π hπ s lam ρ.1 ρ.2 g h
  rw [Network.terminalRep, BlockProduct.eval_ofFun _ _ hloc ξ,
    N.leaf_eq_sum_records A π hπ s lam ξ]
  exact Finset.sum_coe_sort (A.records s lam)
    (fun ρ => (A.globalSign * A.recordSign π s ρ) * ∏ g : Fin L, N.blockLeaf A π s lam ρ g ξ)

@[blueprint "aux:tuple-terminal-coeff-bound"
  (statement := /-- The coefficients of the terminal representation are $\pm1$. -/)]
theorem coeffBound_terminalRep (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index) :
    (N.terminalRep A π s lam).CoeffBound 1 := by
  intro ρ
  change |A.globalSign * A.recordSign π s ρ.1| ≤ 1
  rw [abs_mul, A.abs_globalSign, A.abs_recordSign, one_mul]

/-! ## The terminal expansion -/

@[blueprint "lem:terminal-sem"
  (statement := /-- \textbf{Terminal expansion, semantic content} (Lemma \texttt{lem:terminal}
    without its certificate; $T=1$, no summation). Let $N$ be a Boolean incidence network with
    an atlas, $\pi$ a family of adapted permutations, $w_\omega\ge\mathrm{bud}(d_\omega)$
    cutoffs and $\Lambda$ the global index set. As functions of the $2M$ endpoint bits
    $\xi\in\{0,1\}^{E\sqcup E}$:
    \begin{enumerate}
    \item $P=\sum_{\lambda\in\Lambda}B_\lambda$ with $B_\lambda=\varepsilon\Phi A_\lambda$;
    \item $P$ is the $0/1$ indicator of the solutions (both bits of every wire agree and all
      local predicates hold);
    \item for \emph{every} direction $s$ and index $\lambda$, $B_\lambda$ is the value of the
      explicit block-product representation $G_{r,\lambda}$ in the layout of the physical
      blocks of $s$ with one term for every record $\rho\in\mathrm{Rec}(s,\lambda)$,
      coefficient $\varepsilon\operatorname{sgn}(\rho)=\pm1$ and tables
      $\Phi_{s,g}\,\mathrm{wt}_{s,g}(\lambda,\rho)$; it has $|\mathrm{Rec}(s,\lambda)|$ terms;
    \item hence $P=\sum_{\lambda\in\Lambda}G_{r,\lambda}$ for any choice
      $\lambda\mapsto s(\lambda)$ of the direction of every index.
    \end{enumerate}
    The paper states (4) for ``its chosen good direction'' with a threshold-Frege certificate;
    the identity holds for every choice. (Tested: T1.1--T1.3.) -/)]
theorem terminal_sem [DecidableEq E] (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (w : A.Orbit → ℕ) (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω) (dir : A.Index → Fin d) :
    (∀ ξ, N.target ξ = ∑ l : A.globalIndex w, N.leaf A l.1 ξ) ∧
    (∀ ξ, N.target ξ = if endU ξ = endV ξ ∧ endU ξ ∈ N.solutions then 1 else 0) ∧
    (∀ (s : Fin d) (lam : A.Index),
      (∀ ξ, (N.terminalRep A π s lam).eval ξ = N.leaf A lam ξ) ∧
      (N.terminalRep A π s lam).CoeffBound 1 ∧
      Fintype.card (A.records s lam) = (A.records s lam).card) ∧
    ∀ ξ, N.target ξ = ∑ l : A.globalIndex w, (N.terminalRep A π (dir l.1) l.1).eval ξ := by
  /-- Step 1: the global decomposition $W=\sum_\lambda\varepsilon A_\lambda$, multiplied by
  $\Phi$. -/
  have h1 : ∀ ξ, N.target ξ = ∑ l : A.globalIndex w, N.leaf A l.1 ξ := fun ξ => by
    rw [N.target_eq_sum_leaf A w hw ξ]
    exact (Finset.sum_coe_sort (A.globalIndex w) (fun lam => N.leaf A lam ξ)).symm
  refine ⟨h1, fun ξ => N.target_eq_ite ξ, fun s lam => ⟨fun ξ => ?_, ?_, ?_⟩, fun ξ => ?_⟩
  · /-- Step 2: the row splitting of every orbit in the direction $s$, the product over the
    orbits and the regrouping by physical blocks give the representation of a leaf. -/
    exact N.eval_terminalRep A π hπ s lam ξ
  · exact N.coeffBound_terminalRep A π s lam
  · exact Fintype.card_coe _
  · /-- Step 3: replace every leaf by its representation in its direction. -/
    rw [h1 ξ]
    exact Finset.sum_congr rfl fun l _ => (N.eval_terminalRep A π hπ (dir l.1) l.1 ξ).symm

end Network

end TC0SubExp
