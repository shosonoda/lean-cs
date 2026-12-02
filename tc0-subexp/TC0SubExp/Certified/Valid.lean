import TC0SubExp.Certified.Basic
import TC0SubExp.Lift.Descent

/-!
# The certified layer: the judgements of the statements are valid

The acceptance test of the specification (the statement modules collected in
`TC0SubExp.Certified.Statements`; this module does not import them, only the definitions and
the semantic layer). For every statement "`J` has a certified derivation from `H`" of the
specification, the judgement `J` is proved here to
be semantically valid under the hypotheses `H` (for all assignments), from the semantic layer.
This is what `Cert.Derives.sound` would give once the statement is proved, so a statement whose
judgement fails this test would be false. Nothing here uses `sorry`.

| Statement | Validity | Semantic theorem used |
| --- | --- | --- |
| `restrict_eq_cert` | `restrict_eq_valid` | `Cert.Expr.eval_restrict` |
| `tablerestrict_cert` | `tablerestrict_valid` | `BlockProduct.eval_restrict` |
| `tablerestrict_syn_cert` | `tablerestrict_syn_valid` | `eval_restrict` (both) |
| `basis_cert` | `basis_valid` | `BlockProduct.PrefixBasis.den_mul_vec` |
| `common_cert` | `common_valid` | hypothesis `f ≡ 0` |
| `two_layout_cert` | `two_layout_valid` | hypothesis `f = g` |
| `orb_cert` | `orb_valid` | `Atlas.Atlas.orb_decomposition_unsigned` |
| `terminal_cert` | `terminal_valid` | `Network.target_eq_sum_leaf`, `eval_tupleRep` |
| `lift_cert` | `lift_valid` | `Lift.flatSum_cons`, `Network.eval_tupleRep` |
| `root_cert` | `root_valid` | `Lift.forall_sqLift_eq_zero_iff` |
| `descent_cert` | `descent_valid` | `Lift.descent_step`, `Lift.extendBy_restrict` |
| `network_lift_cert` | `network_lift_valid` | hypothesis `P ≡ 0` |
| `network_refute_cert` | `network_refute_valid` | `Network.forall_holds_constraintAtoms` |
| `cnf_of_network_cert` | `cnf_of_network_valid` | `CNF.eval_iff_mem_solutions` |

The validity of the hypotheses of the two statements that take a derivation as a hypothesis
(`network_refute_cert`, `cnf_of_network_cert`) is replaced by the validity of the judgement of
that derivation.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u

/-! ## Generalities -/

@[blueprint "aux:certified-holds-eq"
  (statement := /-- The judgement $\Rightarrow a=b$ holds under $\sigma$ if and only if
    $\mathrm{eval}_\sigma(a)=\mathrm{eval}_\sigma(b)$. -/)]
theorem holds_eq_iff {X : Type u} (a b : Expr X) (σ : X → Bool) :
    ([] ⟹ᶜ [.eq a b] : Judgement X).Holds σ ↔ a.eval σ = b.eval σ := by
  simp [Judgement.Holds, Atom.Holds]

@[blueprint "aux:certified-valid-eq"
  (statement := /-- The judgement $\Rightarrow a=b$ is valid if and only if $a$ and $b$ have
    the same value under every assignment. -/)]
theorem valid_eq_iff {X : Type u} (a b : Expr X) :
    ([] ⟹ᶜ [.eq a b] : Judgement X).Valid ↔ ∀ σ, a.eval σ = b.eval σ :=
  forall_congr' fun σ => holds_eq_iff a b σ

@[blueprint "aux:certified-override-lits"
  (statement := /-- If $\sigma$ satisfies a list of literals that contains the literal
    $v=\rho(v)$ for every variable fixed by a partial assignment $\rho$, then
    $\sigma[\rho]=\sigma$. -/)]
theorem override_eq_of_lits {X : Type u} (ρ : X → Option Bool) (ps : List (X × Bool))
    (hρ : ∀ v b, ρ v = some b → (v, b) ∈ ps) (σ : X → Bool)
    (hσ : ∀ P ∈ ps.map fun p => Atom.lit p.1 p.2, P.Holds σ) :
    (fun v => (ρ v).getD (σ v)) = σ := by
  funext v
  cases hv : ρ v with
  | none => rfl
  | some b =>
    have h := hσ (Atom.lit v b) (List.mem_map.2 ⟨(v, b), hρ v b hv, rfl⟩)
    exact h.symm

/-! ## `lem:tablerestrict` -/

@[blueprint "aux:certified-valid-restrict-eq"
  (statement := /-- \emph{Validity of the congruence under literals}: the judgement
    $\Gamma\Rightarrow e=e^\rho$ of \texttt{aux:certified-restrict-eq} is valid. -/)]
theorem restrict_eq_valid {X : Type u} (e : Expr X) (ρ : X → Option Bool)
    (ps : List (X × Bool)) (hρ : ∀ v b, ρ v = some b → (v, b) ∈ ps) :
    ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq e (e.restrict ρ)] : Judgement X).Valid := by
  intro σ hσ
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  change e.eval σ = (e.restrict ρ).eval σ
  rw [Expr.eval_restrict, override_eq_of_lits ρ ps hρ σ hσ]

section BlockProducts

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type*}

omit [Fintype X] in
@[blueprint "aux:certified-valid-tablerestrict"
  (statement := /-- \emph{Validity of} \texttt{lem:tablerestrict}: the judgement
    $\Gamma\Rightarrow[\![F]\!]=[\![F^\rho]\!]$ is valid. -/)]
theorem tablerestrict_valid [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (ρ : X → Option Bool)
    (ps : List (X × Bool)) (hρ : ∀ v b, ρ v = some b → (v, b) ∈ ps) :
    ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq F.toExpr (F.restrict ρ).toExpr] :
      Judgement X).Valid := by
  intro σ hσ
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  change F.toExpr.eval σ = (F.restrict ρ).toExpr.eval σ
  rw [BlockProduct.eval_toExpr, BlockProduct.eval_toExpr, BlockProduct.eval_restrict]
  exact congrArg F.eval (override_eq_of_lits ρ ps hρ σ hσ).symm

omit [Fintype X] in
@[blueprint "aux:certified-valid-tablerestrict-syn"
  (statement := /-- \emph{Validity of} \texttt{aux:certified-tablerestrict-syn}: the
    judgement $\Rightarrow[\![F]\!]^\rho=[\![F^\rho]\!]$ is valid. -/)]
theorem tablerestrict_syn_valid [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool) :
    ([] ⟹ᶜ [.eq (F.toExpr.restrict ρ) (F.restrict ρ).toExpr] : Judgement X).Valid := by
  rw [valid_eq_iff]
  intro σ
  rw [Expr.eval_restrict, BlockProduct.eval_toExpr, BlockProduct.eval_toExpr,
    BlockProduct.eval_restrict]
  rfl

/-! ## `lem:basis`, `thm:common`, `thm:two` -/

omit [Fintype X] in
@[blueprint "aux:certified-valid-basis"
  (statement := /-- \emph{Validity of} \texttt{lem:basis}: the judgement
    $\Rightarrow\underline{\Delta_j}\cdot V_{j,i}=\sum(\underline{(B_j)_{i,h}}\cdot C_{j,h})_h$
    is valid, for every prefix basis and every $j$ (also $j>L$). -/)]
theorem basis_valid [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι) {j : ℕ}
    (B : F.PrefixBasis j) (i : ι) :
    ([] ⟹ᶜ [.eq (.mul (.const B.den) (F.vecExpr j i))
        (.sum ((List.finRange B.rank).map fun h =>
          .mul (.const (B.mat i h)) (F.coordExpr B h)))] : Judgement X).Valid := by
  rw [valid_eq_iff]
  intro σ
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map, F.eval_vecExpr]
  rw [B.den_mul_vec σ i, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun h _ => ?_
  simp only [Function.comp, Expr.eval, F.eval_coordExpr]
  rfl

omit [Fintype X] in
@[blueprint "aux:certified-valid-common"
  (statement := /-- \emph{Validity of} \texttt{thm:common}: if $f\equiv0$ then
    $\Rightarrow[\![F]\!]=\underline0$ is valid. -/)]
theorem common_valid [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (hF : ∀ x, F.eval x = 0) :
    ([] ⟹ᶜ [.eq F.toExpr (.const 0)] : Judgement X).Valid := by
  rw [valid_eq_iff]
  intro σ
  rw [BlockProduct.eval_toExpr, hF σ]
  rfl

omit [Fintype X] in
@[blueprint "aux:certified-valid-two"
  (statement := /-- \emph{Validity of} \texttt{thm:two}: if two representations in two
    layouts represent the same function then $\Rightarrow[\![F]\!]=[\![G]\!]$ is valid. -/)]
theorem two_layout_valid {L' : ℕ} {blk' : X → Fin L'} {κ : Type*} [Fintype ι] [FinEnum ι]
    [Fintype κ] [FinEnum κ]
    (F : BlockProduct blk ι) (G : BlockProduct blk' κ) (h : ∀ x, F.eval x = G.eval x) :
    ([] ⟹ᶜ [.eq F.toExpr G.toExpr] : Judgement X).Valid := by
  rw [valid_eq_iff]
  intro σ
  rw [BlockProduct.eval_toExpr, BlockProduct.eval_toExpr, h σ]

end BlockProducts

/-! ## `lem:orb`, `lem:terminal` -/

@[blueprint "aux:certified-valid-orb"
  (statement := /-- \emph{Validity of} \texttt{lem:orb-cert}: for cutoffs
    $w_\omega\ge\mathrm{bud}(d_\omega)$ the judgement
    $\Rightarrow[\![W]\!]=\underline\varepsilon\cdot\sum(\prod_\omega
    \mathrm{Tab}_{A_{\omega,\lambda_\omega}})_{\lambda\in\Lambda}$ is valid. -/)]
theorem orb_valid {U V E : Type*} [Fintype E] [FinEnum E] [DecidableEq E] {G : Bigraph U V E}
    {d L : ℕ}
    (A : Atlas.Atlas G d L) [FinEnum A.Orbit] (w : A.Orbit → ℕ) [FinEnum ↥(A.globalIndex w)]
      (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω) :
    ([] ⟹ᶜ [.eq (Network.wireExpr E) (A.orbSumExpr w)] : Judgement (E ⊕ E)).Valid := by
  rw [valid_eq_iff]
  intro σ
  rw [Network.eval_wireExpr, A.eval_orbSumExpr,
    ← A.orb_decomposition_unsigned w hw (endU σ) (endV σ), ← mul_assoc, A.globalSign_mul_self,
    one_mul]

section Networks

variable {U V E : Type*} {d L : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
    [FinEnum E] [DecidableEq E]

@[blueprint "aux:certified-valid-terminal"
  (statement := /-- \emph{Validity of} \texttt{lem:terminal}: for a family of adapted
    permutations, cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$ and any directions, the
    judgement $\Rightarrow[\![P]\!]=\sum([\![G_{r,\lambda}]\!])_{\lambda\in\Lambda}$ is
    valid. -/)]
theorem terminal_valid [DecidableEq U] [DecidableEq V] (N : Network U V E)
    (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (w : A.Orbit → ℕ) [FinEnum (Tuple ↥(A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)]
      (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω)
    (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
      [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] :
    ([] ⟹ᶜ [.eq N.targetExpr (N.flatExpr A π w [] dir)] : Judgement (E ⊕ E)).Valid := by
  rw [valid_eq_iff]
  intro σ
  rw [N.eval_targetExpr, N.eval_flatExpr_eq_sqLift A π hπ w hw [] dir σ]
  rfl

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-valid-lift"
  (statement := /-- \emph{Validity of} \texttt{lem:lift}: for a family of adapted
    permutations, any cutoffs, any descent blocks and any directions, the judgement
    $\Rightarrow\mathrm{Flat}_{[D_1,\dots,D_{k+1}]}=
    \mathrm{SqSum}_{D_1}(\mathrm{Flat}_{[D_2,\dots,D_{k+1}]})$ is valid. -/)]
theorem lift_valid (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (w : A.Orbit → ℕ) (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E)))
      [FinEnum (Tuple (A.globalIndex w) (S :: Bs).length)]
    [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) (S :: Bs).length → Fin d)
      [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)]
    (dir' : Tuple (A.globalIndex w) Bs.length → Fin d)
      [∀ mu, FinEnum (A.tupleRecords (dir' mu) fun p => (mu p).1)] :
    ([] ⟹ᶜ [.eq (N.flatExpr A π w (S :: Bs) dir) (sqSumExpr S (N.flatExpr A π w Bs dir'))] :
      Judgement (E ⊕ E)).Valid := by
  rw [valid_eq_iff]
  intro σ
  rw [N.eval_flatExpr A π hπ w (S :: Bs) dir σ, eval_sqSumExpr, flatSum_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [N.eval_flatExpr A π hπ w Bs dir' (extendBy S σ a)]

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-valid-root"
  (statement := /-- \emph{Validity of} \texttt{aux:certified-root}: if $P\equiv0$ then for a
    family of adapted permutations, cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$, any descent
    blocks (covering or not) and any directions, $\Rightarrow\mathrm{Flat}=\underline0$ is
    valid. -/)]
theorem root_valid (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (w : A.Orbit → ℕ) (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω)
    (Bs : List (Finset (E ⊕ E))) [FinEnum (Tuple (A.globalIndex w) Bs.length)]
      (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
      [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)]
    (h0 : ∀ ξ, N.target ξ = 0) :
    ([] ⟹ᶜ [.eq (N.flatExpr A π w Bs dir) (.const 0)] : Judgement (E ⊕ E)).Valid := by
  rw [valid_eq_iff]
  intro σ
  rw [N.eval_flatExpr_eq_sqLift A π hπ w hw Bs dir σ]
  exact (forall_sqLift_eq_zero_iff N.target Bs).2 h0 σ

end Networks

/-! ## The descent -/

@[blueprint "aux:certified-descent-values"
  (statement := /-- \emph{The descent, pointwise.} Let $\sigma$ be an assignment under which
    all the adjacent-level judgements $\Rightarrow h_i=\mathrm{SqSum}_{B_{i+1}}(h_{i+1})$
    ($0\le i<r$) hold, and $\mathrm{eval}_\sigma(h_0)=0$. Then $\mathrm{eval}_\sigma(h_r)=0$:
    a vanishing sum of squares has vanishing terms, and the term of the assignment
    $a=\sigma|_{B_{i+1}}$ is $\mathrm{eval}_\sigma(h_{i+1})^2$. -/)]
theorem descent_values {X : Type u} [DecidableEq X] [FinEnum X] (σ : X → Bool) :
    ∀ (Ss : List (Finset X)) (hs : List (Expr X)), hs.length = Ss.length + 1 →
      (∀ J ∈ descentHyps Ss hs, J.Holds σ) → (hs.headD (.const 0)).eval σ = 0 →
      (hs.getLastD (.const 0)).eval σ = 0
  | [], hs, hlen, _, h0 => by
    match hs, hlen with
    | [h], _ => exact h0
  | S :: Ss, hs, hlen, hH, h0 => by
    match hs, hlen with
    | h :: h' :: hs', hlen' =>
      have h1 : ([] ⟹ᶜ [.eq h (sqSumExpr S h')] : Judgement X).Holds σ :=
        hH _ (by simp [descentHyps])
      rw [holds_eq_iff, eval_sqSumExpr] at h1
      have h2 : h'.eval σ = 0 := by
        have h3 := descent_step (F := fun x => h.eval x) (G := fun x => h'.eval x)
          (S := S) (x := σ) h1 h0 (fun v => σ v)
        rwa [extendBy_restrict] at h3
      have h4 := descent_values σ Ss (h' :: hs') (by simpa using hlen')
        (fun J hJ => hH J (by simp [descentHyps, hJ])) h2
      simpa [List.getLastD] using h4

@[blueprint "aux:certified-valid-descent"
  (statement := /-- \emph{Validity of the descent} (\texttt{aux:certified-descent}): under
    every assignment under which the root judgement $\Rightarrow h_0=\underline0$, the
    adjacent-level judgements and the terminal judgement $\Rightarrow P=h_r$ hold, the
    judgement $\Rightarrow P=\underline0$ holds. -/)]
theorem descent_valid {X : Type u} [DecidableEq X] [FinEnum X] (Ss : List (Finset X))
    (hs : List (Expr X))
    (P : Expr X) (hlen : hs.length = Ss.length + 1) (σ : X → Bool)
    (hH : ∀ J ∈ ({J | J ∈ descentHyps Ss hs} ∪
        {[] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)],
          [] ⟹ᶜ [.eq P (hs.getLastD (.const 0))]} : Set (Judgement X)), J.Holds σ) :
    ([] ⟹ᶜ [.eq P (.const 0)] : Judgement X).Holds σ := by
  have h0 := (holds_eq_iff _ _ σ).1 (hH _ (Or.inr (Or.inl rfl)))
  have hT := (holds_eq_iff _ _ σ).1 (hH _ (Or.inr (Or.inr rfl)))
  have h1 := descent_values σ Ss hs hlen (fun J hJ => hH J (Or.inl hJ)) h0
  rw [holds_eq_iff, hT, h1]
  rfl

/-! ## `prop:abstractlift`, `thm:network`, the passage to a CNF -/

section Networks

variable {U V E : Type*} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V]
  [DecidableEq E]

@[blueprint "aux:certified-valid-network-lift"
  (statement := /-- \emph{Validity of} \texttt{prop:abstractlift} (and of the first part of
    \texttt{thm:network}): if the network has $P\equiv0$ then
    $\Rightarrow[\![P]\!]=\underline0$ is valid; conversely, if this judgement is valid then
    $P\equiv0$. -/)]
theorem network_lift_valid (N : Network U V E) :
    ([] ⟹ᶜ [.eq N.targetExpr (.const 0)] : Judgement (E ⊕ E)).Valid ↔ ∀ ξ, N.target ξ = 0 := by
  rw [valid_eq_iff]
  refine forall_congr' fun σ => ?_
  rw [N.eval_targetExpr]
  rfl

omit [Fintype U] [Fintype V] in
@[blueprint "aux:certified-valid-network-refute"
  (statement := /-- \emph{Validity of} \texttt{aux:certified-network-refute}: if
    $\Rightarrow[\![P]\!]=\underline0$ is valid, then the judgement with the constraint atoms
    as antecedent and an empty succedent is valid (no assignment satisfies all the
    constraints). -/)]
theorem network_refute_valid (N : Network U V E)
    (h : ([] ⟹ᶜ [.eq N.targetExpr (.const 0)] : Judgement (E ⊕ E)).Valid) :
    (N.constraintAtoms ⟹ᶜ [] : Judgement (E ⊕ E)).Valid := by
  intro σ hσ
  have h1 := (N.forall_holds_constraintAtoms σ).1 hσ
  rw [(network_lift_valid N).1 h σ] at h1
  exact absurd h1 (by norm_num)

end Networks

@[blueprint "aux:certified-target-of-unsat"
  (statement := /-- The incidence network of an unsatisfiable CNF has $P\equiv0$: a
    wire-consistent endpoint assignment that satisfies all local predicates induces a
    satisfying assignment of the CNF. -/)]
theorem target_toNetwork_eq_zero {m : ℕ} (F : CNF m) (hF : ¬ F.Satisfiable)
    (ξ : F.Occ ⊕ F.Occ → Bool) : F.toNetwork.target ξ = 0 := by
  rw [Network.target_eq_ite]
  refine ite_eq_right fun h => hF ?_
  obtain ⟨-, hsol⟩ := h
  have hU := ((Network.mem_solutions _ _).1 hsol).1
  obtain ⟨σ₀, hσ₀⟩ := F.exists_assign_of_consistent (endU ξ) fun e e' hee' =>
    (F.evalU_toNetwork_iff (F.occLit e).1 (endU ξ)).1 (hU _) e e' rfl hee'.symm
  refine ⟨σ₀, (F.eval_iff_mem_solutions σ₀).2 ?_⟩
  have : (fun e : F.Occ => σ₀ (F.occLit e).1) = endU ξ := funext hσ₀
  rw [this]
  exact hsol

@[blueprint "aux:certified-valid-cnf-of-network"
  (statement := /-- \emph{Validity of} \texttt{aux:certified-cnf-of-network}: if the
    refutation judgement of the constraint atoms of the incidence network of a CNF $F$ is
    valid, then no assignment satisfies all clauses of $F$, i.e. the empty judgement holds
    under every assignment under which the judgements of the clauses hold. -/)]
theorem cnf_of_network_valid {m : ℕ} (F : CNF m)
    (h : (F.toNetwork.constraintAtoms ⟹ᶜ [] : Judgement (F.Occ ⊕ F.Occ)).Valid)
    (σ : Fin m → Bool) (hσ : ∀ J ∈ cnfHyps F, J.Holds σ) :
    ([] ⟹ᶜ [] : Judgement (Fin m)).Holds σ := by
  exfalso
  have hsat : F.eval σ = true := (forall_holds_cnfHyps_iff F σ).1 hσ
  have hsol := (F.eval_iff_mem_solutions σ).1 hsat
  let ξ : F.Occ ⊕ F.Occ → Bool := Sum.elim (fun e => σ (F.occLit e).1) (fun e => σ (F.occLit e).1)
  have h1 : F.toNetwork.target ξ = 1 := by
    rw [Network.target_eq_ite]
    exact ite_eq_left ⟨rfl, hsol⟩
  obtain ⟨Q, hQ, -⟩ := h ξ ((F.toNetwork.forall_holds_constraintAtoms ξ).2 h1)
  exact absurd hQ List.not_mem_nil

end Certified

end TC0SubExp
