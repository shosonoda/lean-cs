import TC0SubExp.Certified.TerminalBlock

/-!
# The certified layer: the derivation of the terminal expansion

Theorem module: the derivations behind `Certified.terminal_cert`
(`TC0SubExp.Certified.Terminal`), from the pieces of `TC0SubExp.Certified.TerminalBlock`.

* Generic rules (namespace `Cert.Derives`): `tab_const₀`, `prod_eq_zero₀` (a product with a
  provably zero factor is zero), `scalar_shuffle₀` (from `Φ · F = R` derive
  `Φ · (a · (b · F)) = (ab) · R`).
* `Certified.phi_blocks`: `[[Φ]] = ∏_g [[Φ_{s,g}]]` (regrouping of the predicate tables by
  physical block).
* `Certified.leaf_zero`: a leaf without records is `0` (one orbit table is the zero table).
* `Certified.coeff_expand`: `A_λ = ∑_ρ sgn(ρ) · ∏_g ∏_ω h_{ω,ρ_ω,g}`: one truth table per
  orbit (the row-splitting identity), general distributivity over the records, separation
  of the signs and interchange of the two products.
* `Certified.block_tables`: for every record,
  `[[Φ]] · ∏_g ∏_ω h_{ω,ρ_ω,g} = ∏_g Tab_{f_{λ,ρ,g}}`: one truth table per physical block.
* `Certified.leaf_expand`: `[[Φ]] · (ε · A_λ) = [[G_{r,λ}]]` for a leaf with records;
  `Certified.leaf_reindex`: the terminal representation and the representation of the tuple
  of length one; `Certified.terminal_core`: the sum over the indices.

Costs: polynomially bounded functions of one budget (`Order.PolyBdd`); operation depth `8`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Cert Certified Kernel Lift

universe u u₁ u₂ u₃

namespace Cert

namespace Derives

open _root_.TC0SubExp.Cert.Expr

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ}

/-! ### Three generic rules -/

@[blueprint "aux:certified-terminal-tab-const"
  (statement := /-- \emph{Constant tables, budget form.} For a table term with a constant
    table $f\equiv k$ and $|\mathrm{Tab}_f(\mathbf x)|+|\underline k|+2\le W$:
    $\mathsf{Cert}[c,\ (W+1)W]\vdash\ \Rightarrow\mathrm{Tab}_f(\mathbf x)=\underline k$. -/)]
theorem tab_const₀ (xs : List V) (f : List Bool → ℤ) (k : ℤ) {W : ℕ}
    (hf : ∀ a : List Bool, a.length = xs.length → f a = k)
    (hW : (tab xs f).size + (const k : Expr V).size + 2 ≤ W) :
    Derives H c ((W + 1) * W) ([] ⟹ᶜ [.eq (tab xs f) (const k)]) := by
  refine (tab_const (Γ := []) xs f k hf (Example.depthList_nil_le c)).mono_cost ?_
  have h2 : 2 ^ xs.length ≤ (tab xs f).size := by
    simp only [Expr.size]
    exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul (by omega) hW

@[blueprint "aux:certified-terminal-prod-eq-zero"
  (statement := /-- \emph{A product with a zero factor.} Let $\mathbf e$ be a list of
    expressions of operation depth $\le c-5$ with $|\mathbf e|+4\le W$, and $e$ an entry
    with $\mathsf{Cert}[c,s]\vdash\ \Rightarrow e=\underline0$. Then
    $\mathsf{Cert}[c,\ 10^9(W+4)^2+10^7s]\vdash\ \Rightarrow\prod(\mathbf e)=\underline0$:
    split the list at $e$, $\prod(\mathbf a,e,\mathbf b)=\prod(\mathbf a)\cdot
    (e\cdot\prod(\mathbf b))$, and $\underline0\cdot x=x\cdot\underline0=\underline0$. -/)]
theorem prod_eq_zero₀ (es : List (Expr V)) {e : Expr V} (he : e ∈ es) {s W dd : ℕ}
    (h : Derives H c s ([] ⟹ᶜ [.eq e (const 0)])) (hW : sizeList es + 4 ≤ W)
    (hd : opDepthList es ≤ dd) (hc : dd + 5 ≤ c) :
    Derives H c (10 ^ 9 * (W + 4) ^ 2 + 10 ^ 7 * s) ([] ⟹ᶜ [.eq (prod es) (const 0)]) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  simp only [sizeList_append, sizeList] at hW
  simp only [opDepthList_append, opDepthList] at hd
  have a1 := prod_append₀ (H := H) (c := c) l₁ (e :: l₂) (W := W)
    (by simp only [sizeList]; omega) (by simp only [opDepthList]; omega)
  have a2 := prod_cons₀ (H := H) (c := c) e l₂ (W := W) (by omega) (by omega)
  have a3 := mul_right₀ (prod l₂) (W := W) (by simp only [Expr.size]; omega) h
    (by simp only [opDepth]; omega)
  have a4 := zero_mul₀ (H := H) (c := c) (prod l₂) (W := W) (by simp only [Expr.size]; omega)
    (by simp only [opDepth]; omega)
  have a5 := (a2.eq_trans₀ a3).eq_trans₀ a4
  have a6 := mul_left₀ (prod l₁) (W := W) (by simp only [Expr.size]; omega) a5
    (by simp only [opDepth, opDepthList]; omega)
  have a7 := mul_zero₀ (H := H) (c := c) (prod l₁) (W := W) (by simp only [Expr.size]; omega)
    (by simp only [opDepth]; omega)
  refine ((a1.eq_trans₀ a6).eq_trans₀ a7).mono_cost ?_
  linarith [Nat.zero_le (W ^ 2), Nat.zero_le W, Nat.zero_le s]

@[blueprint "aux:certified-terminal-scalar-shuffle"
  (statement := /-- \emph{Two constant factors.} From
    $\mathsf{Cert}[c,s]\vdash\ \Rightarrow\Phi\cdot F=R$, with
    $|\Phi|+|F|+|\underline a|+|\underline b|+|\underline{ab}|+8\le W$ and
    $\mathrm{od}(\Phi),\mathrm{od}(F)\le c-3$, $\mathrm{od}(R)<c$:
    $$\mathsf{Cert}[c,\ 10^{10}(W+1)+200s]\vdash\ \Rightarrow
      \Phi\cdot(\underline a\cdot(\underline b\cdot F))=\underline{ab}\cdot R$$
    (associativity and commutativity of the product, and one closed evaluation). -/)]
theorem scalar_shuffle₀ (Φ F R : Expr V) (a b : ℤ) {s W : ℕ}
    (h : Derives H c s ([] ⟹ᶜ [.eq (mul Φ F) R]))
    (hW : Φ.size + F.size + (const a : Expr V).size + (const b : Expr V).size
      + (const (a * b) : Expr V).size + 8 ≤ W)
    (hc : max Φ.opDepth F.opDepth + 3 ≤ c) (hR : R.opDepth + 1 ≤ c) :
    Derives H c (10 ^ 10 * (W + 1) + 200 * s)
      ([] ⟹ᶜ [.eq (mul Φ (mul (const a) (mul (const b) F))) (mul (const (a * b)) R)]) := by
  have s1 := (mul_assoc₀ (H := H) (c := c) (const a) (const b) F (W := W) (by omega)
    (by simp only [opDepth]; omega)).eq_symm₀
  have s2 := closed_eq₀ (H := H) (c := c) (mul (const a) (const b)) (const (a * b)) (W := W)
    (by simp only [Expr.size] at hW ⊢; omega) rfl rfl (fun σ => by simp [eval])
    (by simp only [opDepth]; omega)
  have s2' := mul_right₀ F (W := W) (by omega) s2 (by simp only [opDepth]; omega)
  have s12 := s1.eq_trans₀ s2'
  have s3 := mul_left₀ Φ (W := W) (by omega) s12 (by simp only [opDepth]; omega)
  have s4 := (mul_assoc₀ (H := H) (c := c) Φ (const (a * b)) F (W := W) (by omega)
    (by simp only [opDepth]; omega)).eq_symm₀
  have s5 := mul_right₀ F (W := W) (by omega)
    (mul_comm₀ (H := H) (c := c) Φ (const (a * b)) (W := W) (by omega)
      (by simp only [opDepth]; omega)) (by simp only [opDepth]; omega)
  have s6 := mul_assoc₀ (H := H) (c := c) (const (a * b)) Φ F (W := W) (by omega)
    (by simp only [opDepth]; omega)
  have s7 := mul_left₀ (const (a * b)) (W := W) (by omega) h (by simp only [opDepth]; omega)
  refine ((((s3.eq_trans₀ s4).eq_trans₀ s5).eq_trans₀ s6).eq_trans₀ s7).mono_cost ?_
  linarith [Nat.zero_le W, Nat.zero_le s]

end Derives

@[blueprint "aux:certified-terminal-size-map-prod"
  (statement := /-- For a list $P$ of $q$ indices and lists $g_f$ of expressions:
    $\sum_{f\in P}|\prod(g_f)|=\sum_{f\in P}|g_f|+q$. -/)]
theorem sizeList_map_prod_eq {V : Type u} {β : Type*} (P : List β) (g : β → List (Expr V)) :
    Expr.sizeList (P.map fun f => Expr.prod (g f)) = Expr.sizeList (P.flatMap g) + P.length := by
  induction P with
  | nil => simp [Expr.sizeList]
  | cons f P ih =>
    simp only [List.map_cons, Expr.sizeList, Expr.size, ih, List.flatMap_cons,
      Expr.sizeList_append, List.length_cons]
    omega

end Cert

/-! ### The predicates: operation depth, regrouping by physical block -/

namespace Network

variable {U V E : Type*} {d L : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
    [FinEnum E] [DecidableEq E]
  [DecidableEq U] [DecidableEq V]

omit [Fintype U] [Fintype V] [Fintype E] in
@[blueprint "aux:certified-terminal-depth-phi"
  (statement := /-- The expression of $\Phi$ has operation depth at most $1$ (a flat
    product of tables). -/)]
theorem opDepth_phiExpr_le (N : Network U V E) : N.phiExpr.opDepth ≤ 1 := by
  have h1 : Expr.opDepthList ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr) ≤ 0 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
  simp only [phiExpr, Expr.opDepth]
  omega

omit [Fintype U] [Fintype V] [Fintype E] in
@[blueprint "aux:certified-terminal-depth-phi-block"
  (statement := /-- The expressions of the $\Phi_{s,g}$ have operation depth at most $1$. -/)]
theorem opDepth_phiBlockExpr_le (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (s : Fin d) (g : Fin L) : (N.phiBlockExpr A s g).opDepth ≤ 1 := by
  have h2 : Expr.opDepthList (((enum U).filter fun u => A.labU u s = g).map N.predUExpr ++
      ((enum V).filter fun v => A.labV v s = g).map N.predVExpr) ≤ 0 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
  simp only [phiBlockExpr, Expr.opDepth]
  omega

end Network

namespace Certified

open Atlas

section PhiBlocks

variable {U V E : Type*} {d L : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
    [FinEnum E] [DecidableEq E]
  [DecidableEq U] [DecidableEq V]

omit [Fintype U] [Fintype V] [Fintype E] in
/-- The expression of `Φ` is the product over the physical blocks of the expressions of
their predicates: the predicate tables regrouped by physical block. -/
@[blueprint "aux:certified-terminal-phi-blocks"
  (statement := /-- \textbf{The predicates regrouped by physical block.} For a network with
    an atlas, a direction $s$, $c\ge3$ and $|[\![\Phi]\!]|+L\le W$:
    $$\mathsf{Cert}\bigl[c,\ 13\bigl(600(W+1)^2(W+4)+6300(W+1)(W+4)\bigr)\bigr]\vdash\
      \Rightarrow[\![\Phi]\!]=\prod\bigl([\![\Phi_{s,g}]\!]\bigr)_{g\in[L]}$$
    (a permutation of the flat product of the predicate tables, and a grouping). -/)]
theorem phi_blocks (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) (s : Fin d)
    {c W : ℕ} {H : Set (Judgement (E ⊕ E))} (hc : 3 ≤ c) (hW : N.phiExpr.size + L ≤ W) :
    Derives H c (13 * (600 * (W + 1) ^ 2 * (W + 4) + 9 * (700 * (W + 1) * (W + 4))))
      ([] ⟹ᶜ [.eq N.phiExpr (.prod ((List.finRange L).map fun g => N.phiBlockExpr A s g))]) := by
  have hperm := N.perm_phiBlocks A s
  have hs := Lists.sizeList_perm hperm
  have hsz : N.phiExpr.size
      = Expr.sizeList ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr) + 1 := by
    simp only [Network.phiExpr, Expr.size]
  have d1 : Expr.opDepthList ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr) ≤ 0 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
  have d2 := Lists.opDepthList_perm hperm
  have e1 := Derives.prod_perm₀ (H := H) (c := c) hperm.symm (W := W) (by omega) (by omega)
  have e2 := Derives.prod_flatMap₀ (H := H) (c := c) (List.finRange L)
    (fun g => ((enum U).filter fun u => A.labU u s = g).map N.predUExpr ++
      ((enum V).filter fun v => A.labV v s = g).map N.predVExpr) (W := W)
    (by rw [hs, List.length_finRange]; omega) (by omega)
  exact e1.eq_trans₀ e2.eq_symm₀

end PhiBlocks

/-! ### A leaf without records -/

/-- **A leaf without records is zero.** -/
@[blueprint "aux:certified-terminal-leaf-zero"
  (statement := /-- \textbf{A leaf without records.} There is a polynomially bounded $p$ such
    that for every network with an atlas, family of adapted permutations, direction $s$ and
    index $\lambda$ such that some orbit $\omega_0$ has no record for $\lambda_{\omega_0}$ in
    direction $s$, every $c\ge5$ and $W\ge|[\![\Phi]\!]|+|[\![A_\lambda]\!]|+16$:
    $$\mathsf{Cert}[c,\ p(W)]\vdash\ \Rightarrow[\![\Phi]\!]\cdot
      (\underline\varepsilon\cdot[\![A_\lambda]\!])=\sum().$$
    The table of $A_{\omega_0,\lambda_{\omega_0}}$ is the zero table (a truth table on
    $X_{\omega_0}$, whose cost is at most the square of the size of the table), a product
    with a zero factor is zero, and $x\cdot\underline0=\underline0$ twice. (Paper,
    Proposition \texttt{prop:jointrefine}: empty lists of records are discarded.) -/)]
theorem leaf_zero : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V]
    [DecidableEq E] (N : Network U V E) (d L : ℕ) (A : Atlas.Atlas N.toBigraph d L)
    [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ω₀ : A.Orbit) (c W : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → orbitRecs (ω₀.signature.dirIndex s) (lam ω₀) = ∅ → 5 ≤ c →
    N.phiExpr.size + (A.coeffExpr lam).size + 16 ≤ W →
    Derives H c (p W) ([] ⟹ᶜ [.eq (.mul N.phiExpr (.mul (.const A.globalSign)
      (A.coeffExpr lam))) (.sum [])]) := by
  refine ⟨?p, ?hp, ?main⟩
  case main =>
    intro U V E _ _ _ _ _ _ _ _ _ N d L A _ π s lam ω₀ c W H hπ h0 hc hW
    have hsc : (A.coeffExpr lam).size
        = Expr.sizeList ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (lam ω)) + 1 := by
      simp only [Atlas.Atlas.coeffExpr, Expr.size]
    have hω : (A.orbitCoeffExpr ω₀ (lam ω₀)).size
        ≤ Expr.sizeList ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (lam ω)) :=
      Expr.size_le_sizeList (List.mem_map_of_mem (f := fun ω => A.orbitCoeffExpr ω (lam ω))
        (mem_enum ω₀))
    have hε : (Expr.const A.globalSign : Expr (E ⊕ E)).size ≤ 3 :=
      Atlas.Atlas.size_const_le (by rw [A.natAbs_globalSign])
    have h0s : (Expr.const 0 : Expr (E ⊕ E)).size = 2 := by simp [Expr.size]
    have dΦ := N.opDepth_phiExpr_le
    have dL : Expr.opDepthList ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (lam ω)) ≤ 0 :=
      opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
    have z1 : Derives H c ((W + 1) * W)
        ([] ⟹ᶜ [.eq (A.orbitCoeffExpr ω₀ (lam ω₀)) (.const 0)]) :=
      Derives.tab_const₀ _ _ 0
        (fun a _ => A.tagCoeff_eq_zero_of_recs_empty π hπ s ω₀ _ h0 _ _)
        (by
          have h1 : (A.orbitCoeffExpr ω₀ (lam ω₀)).size + 4 ≤ W := by omega
          rw [h0s]
          exact h1)
    have z2 := Derives.prod_eq_zero₀ (H := H) (c := c)
      ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (lam ω))
      (List.mem_map_of_mem (f := fun ω => A.orbitCoeffExpr ω (lam ω)) (mem_enum ω₀)) z1
      (W := W) (by omega) dL (by omega)
    have z3 := Derives.mul_left₀ (Expr.const A.globalSign) (W := W) (by omega) z2
      (by simp only [Expr.opDepth]; omega)
    have z4 := Derives.mul_zero₀ (H := H) (c := c) (Expr.const A.globalSign : Expr (E ⊕ E))
      (W := W) (by omega) (by simp only [Expr.opDepth]; omega)
    have z5 := Derives.mul_left₀ N.phiExpr (W := W) (by omega) (z3.eq_trans₀ z4)
      (by simp only [Expr.opDepth]; omega)
    have z6 := Derives.mul_zero₀ (H := H) (c := c) N.phiExpr (W := W) (by omega) (by omega)
    have z7 := Derives.closed_eq₀ (H := H) (c := c) (Expr.const 0 : Expr (E ⊕ E)) (.sum [])
      (W := W) (by simp only [Expr.size, Expr.sizeList] at h0s ⊢; omega) rfl rfl
      (fun σ => by simp [Expr.eval, Expr.evalList])
      (by simp only [Expr.opDepth, Expr.opDepthList]; omega)
    exact (z5.eq_trans₀ z6).eq_trans₀ z7
  case hp => polyBdd_tac

end Certified

/-! ### The expansion of a coefficient over the records -/

namespace Atlas

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E] [FinEnum E] [DecidableEq E]

/-- The product over the physical blocks of the products over the orbits of the tables of
their factors, for a record. -/
@[blueprint "aux:certified-terminal-hw-expr"
  (statement := /-- For an index $\lambda$ and a record $\rho$ in direction $s$: the
    expression $\prod\bigl(\prod(h_{\omega,\rho_\omega,g})_\omega\bigr)_{g\in[L]}$ of
    $\prod_g\mathrm{wt}_{s,g}(\lambda,\rho)$, of operation depth $2$. -/)]
noncomputable def hwExpr (A : Atlas G d L) [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) : Expr (E ⊕ E) :=
  .prod ((List.finRange L).map fun g =>
    .prod ((enum A.Orbit).map fun ω => A.blockTermExpr π s lam ω (ρ ω) g))

@[blueprint "aux:certified-terminal-size-hw"
  (statement := /-- If there are at most $B$ orbits, $L\le B$ and every table
    $h_{\omega,r,g}$ has size at most $B$, then for every record the list of the products
    $\prod(h_{\omega,\rho_\omega,g})_\omega$, $g\in[L]$, has total size at most $B(B^2+1)$,
    and so has the list of the products $\prod(h_{\omega,\rho_\omega,g})_g$,
    $\omega$ an orbit. -/)]
theorem sizeList_hw_le (A : Atlas G d L) [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) {B : ℕ} (hn : (enum A.Orbit).length ≤ B) (hL : L ≤ B)
    (hh : ∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B) :
    Expr.sizeList ((List.finRange L).map fun g =>
        Expr.prod ((enum A.Orbit).map fun ω => A.blockTermExpr π s lam ω (ρ ω) g))
        ≤ B * (B * B + 1) ∧
      Expr.sizeList ((enum A.Orbit).map fun ω =>
        Expr.prod ((List.finRange L).map fun g => A.blockTermExpr π s lam ω (ρ ω) g))
        ≤ B * (B * B + 1) := by
  constructor
  · have h := sizeList_map_le (List.finRange L)
      (fun g => Expr.prod ((enum A.Orbit).map fun ω => A.blockTermExpr π s lam ω (ρ ω) g))
      (B * B + 1) (fun g _ => by
        have := sizeList_map_le (enum A.Orbit)
          (fun ω => A.blockTermExpr π s lam ω (ρ ω) g) B (fun ω _ => hh ω _ g)
        have h2 := Nat.mul_le_mul_right B hn
        simp only [Expr.size]
        omega)
    rw [List.length_finRange] at h
    exact h.trans (Nat.mul_le_mul_right _ hL)
  · have h := sizeList_map_le (enum A.Orbit)
      (fun ω => Expr.prod ((List.finRange L).map fun g => A.blockTermExpr π s lam ω (ρ ω) g))
      (B * B + 1) (fun ω _ => by
        have := sizeList_map_le (List.finRange L)
          (fun g => A.blockTermExpr π s lam ω (ρ ω) g) B (fun g _ => hh ω _ g)
        rw [List.length_finRange] at this
        have h2 := Nat.mul_le_mul_right B hL
        simp only [Expr.size]
        omega)
    exact h.trans (Nat.mul_le_mul_right _ hn)

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "aux:certified-terminal-natabs-record-sign"
  (statement := /-- The sign of a record is $\pm1$; its constant has size at most $3$. -/)]
theorem size_const_recordSign_le {X : Type*} (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (ρ : A.Record) :
    (Expr.const (A.recordSign π s ρ) : Expr X).size ≤ 3 := by
  refine size_const_le ?_
  have h := A.abs_recordSign π s ρ
  rw [← Int.natCast_natAbs] at h
  exact le_of_eq (by exact_mod_cast h)

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "aux:certified-terminal-size-leaf-coeff"
  (statement := /-- The coefficient $\varepsilon\operatorname{sgn}(\rho)$ of a term of the
    terminal representation is $\pm1$; its constant has size at most $3$. -/)]
theorem size_const_leafCoeff_le {X : Type*} (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (ρ : A.Record) :
    (Expr.const (A.globalSign * A.recordSign π s ρ) : Expr X).size ≤ 3 := by
  refine size_const_le ?_
  have h := A.abs_recordSign π s ρ
  rw [← Int.natCast_natAbs] at h
  have h' : (A.recordSign π s ρ).natAbs = 1 := by exact_mod_cast h
  rw [Int.natAbs_mul, A.natAbs_globalSign, h']

end Atlas

end Atlas

namespace Certified

open Atlas

/-- **The coefficient of an index as a sum over its records.** -/
@[blueprint "aux:certified-terminal-coeff-expand"
  (statement := /-- \textbf{The expansion of a coefficient over the records.} There is a
    polynomially bounded $p$ such that for every atlas, family of adapted permutations,
    direction $s$ and index $\lambda$ all of whose orbits have a record, every $c\ge7$ and
    every $B$ at least $2^{2^{d+1}}$, the number of orbits, $L$, the number of records of
    $\lambda$, and the sizes of the tables $\mathrm{Tab}_{A_{\omega,\lambda_\omega}}$ and
    $h_{\omega,r,g}$:
    $$\mathsf{Cert}[c,\ p(B)]\vdash\ \Rightarrow[\![A_\lambda]\!]=
      \sum\Bigl(\underline{\operatorname{sgn}(\rho)}\cdot\prod\bigl(\prod(
      h_{\omega,\rho_\omega,g})_\omega\bigr)_{g\in[L]}\Bigr)_{\rho\in\mathrm{Rec}(s,\lambda)}.$$
    Steps: (1) for every orbit the truth table
    $\mathrm{Tab}_{A_{\omega,\lambda_\omega}}=\sum(\underline{\operatorname{sgn}(r)}\cdot
    \prod(h_{\omega,r,g})_g)_{r}$ on $X_\omega$ (the row-splitting identity);
    (2) general distributivity over the records; (3) for every record the signs are
    separated and evaluated, and the two products are interchanged. -/)]
theorem coeff_expand : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype E] [FinEnum E] [DecidableEq E] (G : Bigraph U V E) (d L : ℕ)
    (A : Atlas.Atlas G d L) [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (lam : A.Index) [FinEnum ↥(A.records s lam)] (c B : ℕ)
    (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → (∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).Nonempty) →
    7 ≤ c → 2 ^ 2 ^ (d + 1) ≤ B → Fintype.card A.Orbit ≤ B → L ≤ B →
    Fintype.card ↥(A.records s lam) ≤ B → (∀ ω, (A.orbitCoeffExpr ω (lam ω)).size ≤ B) →
    (∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B) →
    Derives H c (p B) ([] ⟹ᶜ [.eq (A.coeffExpr lam)
      (.sum ((enum ↥(A.records s lam)).map fun ρ =>
        .mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1)))]) := by
  refine ⟨?p, ?hp, ?main⟩
  case main =>
    intro U V E _ _ _ G d L A _ π s lam _ c B H hπ hne hc hT hn hL hR hA hh
    let _ : FinEnum ↥(Fintype.piFinset fun ω : A.Orbit =>
        orbitRecs (ω.signature.dirIndex s) (lam ω)) := inferInstanceAs (FinEnum ↥(A.records s lam))
    have hB : 1 ≤ B := le_trans Nat.one_le_two_pow hT
    have p0 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
    have p1 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num) B
    have p2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have p3 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have hn' : (enum A.Orbit).length ≤ B := by rw [length_enum]; exact hn
    have hR' : (enum ↥(A.records s lam)).length ≤ B := by rw [length_enum]; exact hR
    have hL' : (List.finRange L).length ≤ B := by rw [List.length_finRange]; exact hL
    /- sizes -/
    have c1 : ∀ (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)),
        (A.recTermExpr π s lam ω r).size ≤ B * B + 5 := fun ω r => by
      have h1 := sizeList_map_le (List.finRange L)
        (fun g => A.blockTermExpr π s lam ω r g) B (fun g _ => hh ω r g)
      rw [List.length_finRange] at h1
      have h2 := Nat.mul_le_mul_right B hL
      have h3 := Atlas.Atlas.size_const_orbitRecSign_le (X := E ⊕ E)
        (ω.signature.dirIndex s) (π (A.orbitDim ω)) r
      simp only [Atlas.Atlas.recTermExpr, Expr.size] at h3 ⊢
      omega
    have c2 : Expr.sizeList ((enum ↥(Fintype.piFinset fun ω : A.Orbit =>
        orbitRecs (ω.signature.dirIndex s) (lam ω))).map fun f =>
          Expr.prod ((enum A.Orbit).map fun ω => A.recTermExpr π s lam ω (f.1 ω)))
        ≤ 7 * B ^ 4 := by
      have h1 := sizeList_map_le (enum ↥(Fintype.piFinset fun ω : A.Orbit =>
          orbitRecs (ω.signature.dirIndex s) (lam ω)))
        (fun f => Expr.prod ((enum A.Orbit).map fun ω => A.recTermExpr π s lam ω (f.1 ω)))
        (B * (B * B + 5) + 1) (fun f _ => by
          have h2 := sizeList_map_le (enum A.Orbit)
            (fun ω => A.recTermExpr π s lam ω (f.1 ω)) (B * B + 5) (fun ω _ => c1 ω _)
          have h3 := Nat.mul_le_mul_right (B * B + 5) hn'
          simp only [Expr.size]
          omega)
      have h4 : (enum ↥(Fintype.piFinset fun ω : A.Orbit =>
          orbitRecs (ω.signature.dirIndex s) (lam ω))).length * (B * (B * B + 5) + 1)
          ≤ B * (B * (B * B + 5) + 1) := Nat.mul_le_mul_right _ hR'
      have h5 : B * (B * (B * B + 5) + 1) ≤ 7 * B ^ 4 := by linarith
      omega
    obtain ⟨hsums, -⟩ := sizeList_sums_le_piFinset
      (fun ω : A.Orbit => orbitRecs (ω.signature.dirIndex s) (lam ω))
      (fun ω => A.recTermExpr π s lam ω) hne
    have hS : ∀ ω : A.Orbit, (Expr.sum ((orbitRecs (ω.signature.dirIndex s) (lam ω)).toList.map
        (A.recTermExpr π s lam ω))).size ≤ Expr.sizeList ((enum A.Orbit).map fun ω =>
          Expr.sum ((orbitRecs (ω.signature.dirIndex s) (lam ω)).toList.map
            (A.recTermExpr π s lam ω))) := fun ω =>
      Expr.size_le_sizeList (List.mem_map_of_mem (f := fun ω : A.Orbit =>
        Expr.sum ((orbitRecs (ω.signature.dirIndex s) (lam ω)).toList.map
          (A.recTermExpr π s lam ω))) (mem_enum ω))
    have c4 : ∀ ρ : A.Record, Expr.sizeList ((enum A.Orbit).map fun ω =>
        Expr.prod ((List.finRange L).map fun g => A.blockTermExpr π s lam ω (ρ ω) g))
        ≤ 2 * B ^ 4 := fun ρ => by
      have h1 := (A.sizeList_hw_le π s lam ρ hn' hL hh).2
      have h2 : B * (B * B + 1) ≤ 2 * B ^ 4 := by linarith
      omega
    have c4' : ∀ ρ : A.Record, Expr.sizeList ((List.finRange L).map fun g =>
        Expr.prod ((enum A.Orbit).map fun ω => A.blockTermExpr π s lam ω (ρ ω) g))
        ≤ 2 * B ^ 4 := fun ρ => by
      have h1 := (A.sizeList_hw_le π s lam ρ hn' hL hh).1
      have h2 : B * (B * B + 1) ≤ 2 * B ^ 4 := by linarith
      omega
    have c5 : ∀ ρ : A.Record, Expr.sizeList ((enum A.Orbit).map fun ω =>
        (Expr.const (orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) (ρ ω)) :
          Expr (E ⊕ E))) ≤ 3 * B ^ 4 := fun ρ => by
      have h1 := sizeList_map_le (enum A.Orbit) (fun ω =>
        (Expr.const (orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) (ρ ω)) :
          Expr (E ⊕ E))) 3 (fun ω _ => Atlas.Atlas.size_const_orbitRecSign_le _ _ _)
      omega
    /- operation depths -/
    have dh : ∀ (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)), Expr.opDepthList
        ((List.finRange L).map fun g => A.blockTermExpr π s lam ω r g) ≤ 0 := fun ω r =>
      opDepthList_map_le _ _ fun g _ => le_of_eq rfl
    have dt : ∀ (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)),
        (A.recTermExpr π s lam ω r).opDepth ≤ 2 := fun ω r => by
      have := dh ω r
      simp only [Atlas.Atlas.recTermExpr, Expr.opDepth]
      omega
    have dS : ∀ ω : A.Orbit, (Expr.sum ((orbitRecs (ω.signature.dirIndex s)
        (lam ω)).toList.map (A.recTermExpr π s lam ω))).opDepth ≤ 3 := fun ω => by
      have : Expr.opDepthList ((orbitRecs (ω.signature.dirIndex s) (lam ω)).toList.map
          (A.recTermExpr π s lam ω)) ≤ 2 := opDepthList_map_le _ _ fun r _ => dt ω r
      simp only [Expr.opDepth]
      omega
    have dT : Expr.opDepthList ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (lam ω)) ≤ 0 :=
      opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
    have dP : ∀ ρ : A.Record, (Expr.prod ((enum A.Orbit).map fun ω =>
        A.recTermExpr π s lam ω (ρ ω))).opDepth ≤ 3 := fun ρ => by
      have : Expr.opDepthList ((enum A.Orbit).map fun ω => A.recTermExpr π s lam ω (ρ ω))
          ≤ 2 := opDepthList_map_le _ _ fun ω _ => dt ω _
      simp only [Expr.opDepth]
      omega
    have dHo : ∀ ρ : A.Record, Expr.opDepthList ((enum A.Orbit).map fun ω =>
        Expr.prod ((List.finRange L).map fun g => A.blockTermExpr π s lam ω (ρ ω) g)) ≤ 1 :=
      fun ρ => opDepthList_map_le _ _ fun ω _ => by
        have := dh ω (ρ ω)
        simp only [Expr.opDepth]
        omega
    have dHW : ∀ ρ : A.Record, (A.hwExpr π s lam ρ).opDepth ≤ 2 := fun ρ => by
      have : Expr.opDepthList ((List.finRange L).map fun g => Expr.prod ((enum A.Orbit).map
          fun ω => A.blockTermExpr π s lam ω (ρ ω) g)) ≤ 1 :=
        opDepthList_map_le _ _ fun g _ => by
          have : Expr.opDepthList ((enum A.Orbit).map fun ω =>
              A.blockTermExpr π s lam ω (ρ ω) g) ≤ 0 :=
            opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
          simp only [Expr.opDepth]
          omega
      simp only [Atlas.Atlas.hwExpr, Expr.opDepth]
      omega
    have dC : ∀ ρ : A.Record, Expr.opDepthList ((enum A.Orbit).map fun ω =>
        (Expr.const (orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) (ρ ω)) :
          Expr (E ⊕ E))) ≤ 0 := fun ρ => opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
    /- (1) the truth table of every orbit -/
    have B1 := Derives.congr_prod₀ (H := H) (c := c) (enum A.Orbit)
      (fun ω => A.orbitCoeffExpr ω (lam ω))
      (fun ω => Expr.sum ((orbitRecs (ω.signature.dirIndex s) (lam ω)).toList.map
        (A.recTermExpr π s lam ω)))
      (W := 40 * B ^ 4) (by omega)
      (fun ω _ => Derives.tt_eq₀ (A.orbitVars ω) _ _ (W := 40 * B ^ 4)
        (by have := A.two_pow_length_orbitVars_le ω; omega)
        (by have h1 := hA ω; have h2 := hS ω; omega)
        (by simp [Atlas.Atlas.orbitCoeffExpr, tabOf, Expr.vars])
        (by
          simp only [Expr.vars]
          exact varsList_map_subset _ _ _ fun r _ => A.vars_recTermExpr_subset π s lam ω r)
        (fun σ => by rw [A.eval_orbitCoeffExpr, A.eval_recSum π hπ s lam ω σ])
        (by have := dS ω; exact max_le (Nat.zero_le _) (by omega)))
      (by
        have : Expr.opDepthList ((enum A.Orbit).map fun ω =>
            Expr.sum ((orbitRecs (ω.signature.dirIndex s) (lam ω)).toList.map
              (A.recTermExpr π s lam ω))) ≤ 3 := opDepthList_map_le _ _ fun ω _ => dS ω
        omega)
    /- (2) general distributivity over the records -/
    have B2 := Derives.prod_sum_piFinset (H := H) (c := c)
      (fun ω : A.Orbit => orbitRecs (ω.signature.dirIndex s) (lam ω))
      (fun ω => A.recTermExpr π s lam ω) hne (d := 2) (fun ω r _ => dt ω r) (by omega)
      (W := 40 * B ^ 4) (by omega)
    /- (3) the signs and the interchange of the two products, for every record -/
    have B3 := Derives.congr_sum₀ (H := H) (c := c) (enum ↥(A.records s lam))
      (fun ρ => Expr.prod ((enum A.Orbit).map fun ω => A.recTermExpr π s lam ω (ρ.1 ω)))
      (fun ρ => Expr.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1))
      (W := 40 * B ^ 4) (by omega)
      (fun ρ _ => by
        have b31 := Derives.prod_mul_prod₀ (H := H) (c := c) (enum A.Orbit)
          (fun ω => (Expr.const (orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω))
            (ρ.1 ω)) : Expr (E ⊕ E)))
          (fun ω => Expr.prod ((List.finRange L).map fun g =>
            A.blockTermExpr π s lam ω (ρ.1 ω) g))
          (W := 40 * B ^ 4) (by have := c4 ρ.1; have := c5 ρ.1; omega)
          (by have := dHo ρ.1; have := dC ρ.1; omega)
        have b32 := Derives.closed_eq₀ (H := H) (c := c)
          (Expr.prod ((enum A.Orbit).map fun ω =>
            (Expr.const (orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) (ρ.1 ω)) :
              Expr (E ⊕ E))))
          (.const (A.recordSign π s ρ.1)) (W := 40 * B ^ 4)
          (by
            have := c5 ρ.1
            have := A.size_const_recordSign_le (X := E ⊕ E) π s ρ.1
            simp only [Expr.size] at this ⊢
            omega)
          (by
            simp only [Expr.vars]
            exact Lists.varsList_eq_nil_iff.2 fun e he => by
              obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he
              rfl)
          rfl
          (fun σ => by
            simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
            rw [prod_map_enum]
            rfl)
          (by have := dC ρ.1; simp only [Expr.opDepth]; omega)
        have b33 := Derives.prod_comm₀ (H := H) (c := c) (enum A.Orbit) (List.finRange L)
          (fun ω g => A.blockTermExpr π s lam ω (ρ.1 ω) g) (d := 0) (W := 40 * B ^ 4)
          (by omega) (by omega) (by have := c4 ρ.1; omega) (fun _ _ _ _ => le_of_eq rfl)
          (by omega)
        exact b31.eq_trans₀ (Derives.congr_mul₀ b32 b33 (by
          have h1 := dHo ρ.1
          have h2 := dC ρ.1
          have h3 := dHW ρ.1
          simp only [Atlas.Atlas.hwExpr, Expr.opDepth] at h3 ⊢
          omega)))
      (by
        have h1 : Expr.opDepthList ((enum ↥(A.records s lam)).map fun ρ =>
            Expr.prod ((enum A.Orbit).map fun ω => A.recTermExpr π s lam ω (ρ.1 ω))) ≤ 3 :=
          opDepthList_map_le _ _ fun ρ _ => dP ρ.1
        have h2 : Expr.opDepthList ((enum ↥(A.records s lam)).map fun ρ =>
            Expr.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1)) ≤ 3 :=
          opDepthList_map_le _ _ fun ρ _ => by
            have := dHW ρ.1
            simp only [Expr.opDepth]
            omega
        omega)
    exact (B1.eq_trans₀ B2).eq_trans₀ B3
  case hp => polyBdd_tac

end Certified

/-! ### The truth tables of the physical blocks -/

namespace Network

variable {U V E : Type*} {d L : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
    [FinEnum E] [DecidableEq E]

@[blueprint "aux:certified-terminal-eval-block-lhs"
  (statement := /-- For a family of adapted permutations and a record $\rho$ of $\lambda$:
    the expression $[\![\Phi_{s,g}]\!]\cdot\prod(h_{\omega,\rho_\omega,g})_\omega$ has the
    value $f_{\lambda,\rho,g}(\xi)=\Phi_{s,g}(\xi)\,\mathrm{wt}_{s,g}(\lambda,\rho;\xi)$. -/)]
theorem eval_block_lhs [DecidableEq U] [DecidableEq V] (N : Network U V E)
    (A : Atlas.Atlas N.toBigraph d L) [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ρ : ↥(A.records s lam)) (g : Fin L) (σ : E ⊕ E → Bool) :
    (Expr.mul (N.phiBlockExpr A s g) (.prod ((enum A.Orbit).map fun ω =>
        A.blockTermExpr π s lam ω (ρ.1 ω) g))).eval σ = N.blockLeaf A π s lam ρ.1 g σ := by
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [N.eval_phiBlockExpr, prod_map_enum]
  unfold Network.blockLeaf Atlas.Atlas.blockWeight
  refine congrArg (N.blockPhi A s g (endU σ) (endV σ) * ·) ?_
  exact Finset.prod_congr rfl fun ω _ =>
    A.eval_blockTermExpr π hπ s lam ω (ρ.1 ω) (Fintype.mem_piFinset.1 ρ.2 ω) g σ

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-terminal-eval-terminal-tab"
  (statement := /-- For a family of adapted permutations and a record $\rho$ of $\lambda$,
    the table of the block $g$ of the term $\rho$ of the terminal representation has the
    value $f_{\lambda,\rho,g}(\xi)$ (the block factor is local). -/)]
theorem eval_terminal_tab (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ρ : ↥(A.records s lam)) (g : Fin L) (σ : E ⊕ E → Bool) :
    ((N.terminalRep A π s lam).tabExpr ρ g).eval σ = N.blockLeaf A π s lam ρ.1 g σ := by
  rw [BlockProduct.eval_tabExpr]
  exact N.blockLeaf_congr A π hπ s lam ρ.1 ρ.2 g fun v hv => by
    simp [Layout.extend, Layout.restr, hv]

end Network

namespace Certified

open Atlas

/-- **The block products are the tables of the terminal representation.** -/
@[blueprint "aux:certified-terminal-block-tables"
  (statement := /-- \textbf{The truth tables of the physical blocks.} There is a polynomially
    bounded $p$ such that for every network with an atlas, family of adapted permutations,
    direction $s$, index $\lambda$ and record $\rho$ of $\lambda$, every $c\ge5$ and every
    $B$ at least the number of orbits, $L$, $|[\![\Phi]\!]|$ and the sizes of the tables
    $h_{\omega,r,g}$ and of the tables $\mathrm{Tab}_{f_{\lambda,\rho,g}}$ of the term
    $\rho$:
    $$\mathsf{Cert}[c,\ p(B)]\vdash\ \Rightarrow[\![\Phi]\!]\cdot
      \prod\bigl(\prod(h_{\omega,\rho_\omega,g})_\omega\bigr)_{g\in[L]}=
      \prod\bigl(\mathrm{Tab}_{f_{\lambda,\rho,g}}(X_g)\bigr)_{g\in[L]}.$$
    Steps: the predicates regrouped by block; the product of termwise products backwards;
    for every block the truth table
    $[\![\Phi_{s,g}]\!]\cdot\prod(h_{\omega,\rho_\omega,g})_\omega=
    \mathrm{Tab}_{f_{\lambda,\rho,g}}(X_g)$ on the variables of the block: $2^{|X_g|}$ rows,
    and $2^{|X_g|}$ is at most the size of the table on the right. (Paper: ``Replace each
    product in a block by its local truth table, justified by enumeration of that
    block.'') -/)]
theorem block_tables : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V]
    [DecidableEq E] (N : Network U V E) (d L : ℕ) (A : Atlas.Atlas N.toBigraph d L)
    [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : ↥(A.records s lam)) (c B : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → 5 ≤ c → 1 ≤ B → Fintype.card A.Orbit ≤ B → L ≤ B →
    N.phiExpr.size ≤ B → (∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B) →
    (∀ g, ((N.terminalRep A π s lam).tabExpr ρ g).size ≤ B) →
    Derives H c (p B) ([] ⟹ᶜ [.eq (.mul N.phiExpr (A.hwExpr π s lam ρ.1))
      (.prod ((List.finRange L).map fun g => (N.terminalRep A π s lam).tabExpr ρ g))]) := by
  refine ⟨?p, ?hp, ?main⟩
  case main =>
    intro U V E _ _ _ _ _ _ _ _ _ N d L A _ π s lam ρ c B H hπ hc hB hn hL hΦ hh htab
    have p0 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
    have p1 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num) B
    have p2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have p3 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have hn' : (enum A.Orbit).length ≤ B := by rw [length_enum]; exact hn
    have hL' : (List.finRange L).length ≤ B := by rw [List.length_finRange]; exact hL
    /- sizes -/
    have hsΦ : N.phiExpr.size
        = Expr.sizeList ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr) + 1 := by
      simp only [Network.phiExpr, Expr.size]
    have hpb : Expr.sizeList ((List.finRange L).map fun g => N.phiBlockExpr A s g)
        = Expr.sizeList ((List.finRange L).flatMap fun g =>
            ((enum U).filter fun u => A.labU u s = g).map N.predUExpr ++
              ((enum V).filter fun v => A.labV v s = g).map N.predVExpr)
          + (List.finRange L).length := sizeList_map_prod_eq _ _
    rw [Lists.sizeList_perm (N.perm_phiBlocks A s), List.length_finRange] at hpb
    have hw1 : Expr.sizeList ((List.finRange L).map fun g => Expr.prod ((enum A.Orbit).map
        fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) g)) ≤ 2 * B ^ 4 := by
      have h1 := (A.sizeList_hw_le π s lam ρ.1 hn' hL hh).1
      have h2 : B * (B * B + 1) ≤ 2 * B ^ 4 := by linarith
      omega
    have hw : (A.hwExpr π s lam ρ.1).size ≤ 2 * B ^ 4 + 1 := by
      simp only [Atlas.Atlas.hwExpr, Expr.size]
      omega
    have hpg : ∀ g : Fin L, (N.phiBlockExpr A s g).size
        ≤ Expr.sizeList ((List.finRange L).map fun g => N.phiBlockExpr A s g) := fun g =>
      Expr.size_le_sizeList (List.mem_map_of_mem (f := fun g => N.phiBlockExpr A s g)
        (List.mem_finRange g))
    have hwg : ∀ g : Fin L, (Expr.prod ((enum A.Orbit).map fun ω =>
        A.blockTermExpr π s lam ω (ρ.1 ω) g)).size
        ≤ Expr.sizeList ((List.finRange L).map fun g => Expr.prod ((enum A.Orbit).map
          fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) g)) := fun g =>
      Expr.size_le_sizeList (List.mem_map_of_mem (f := fun g => Expr.prod ((enum A.Orbit).map
        fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) g)) (List.mem_finRange g))
    have h2x : ∀ g : Fin L, 2 ^ (Layout.blockVars (A.physLayout s) g).length
        ≤ ((N.terminalRep A π s lam).tabExpr ρ g).size := fun g =>
      two_pow_length_le_size_tabOf _ _
    /- operation depths -/
    have dΦ := N.opDepth_phiExpr_le
    have dpb : Expr.opDepthList ((List.finRange L).map fun g => N.phiBlockExpr A s g) ≤ 1 :=
      opDepthList_map_le _ _ fun g _ => N.opDepth_phiBlockExpr_le A s g
    have dwg : ∀ g : Fin L, (Expr.prod ((enum A.Orbit).map fun ω =>
        A.blockTermExpr π s lam ω (ρ.1 ω) g)).opDepth ≤ 1 := fun g => by
      have : Expr.opDepthList ((enum A.Orbit).map fun ω =>
          A.blockTermExpr π s lam ω (ρ.1 ω) g) ≤ 0 :=
        opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
      simp only [Expr.opDepth]
      omega
    have dw : Expr.opDepthList ((List.finRange L).map fun g => Expr.prod ((enum A.Orbit).map
        fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) g)) ≤ 1 :=
      opDepthList_map_le _ _ fun g _ => dwg g
    have dtab : Expr.opDepthList ((List.finRange L).map fun g =>
        (N.terminalRep A π s lam).tabExpr ρ g) ≤ 0 :=
      opDepthList_map_le _ _ fun g _ => le_of_eq rfl
    /- the predicates regrouped by block -/
    have q1 := phi_blocks (H := H) N A s (c := c) (W := 40 * B ^ 4) (by omega) (by omega)
    have q1' := Derives.mul_right₀ (A.hwExpr π s lam ρ.1) (W := 40 * B ^ 4) (by omega) q1
      (by simp only [Atlas.Atlas.hwExpr, Expr.opDepth]; omega)
    have q2 := Derives.prod_mul_prod₀ (H := H) (c := c) (List.finRange L)
      (fun g => N.phiBlockExpr A s g)
      (fun g => Expr.prod ((enum A.Orbit).map fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) g))
      (W := 40 * B ^ 4) (by omega) (by omega)
    /- the truth table of every block -/
    have q3 := Derives.congr_prod₀ (H := H) (c := c) (List.finRange L)
      (fun g => Expr.mul (N.phiBlockExpr A s g) (.prod ((enum A.Orbit).map fun ω =>
        A.blockTermExpr π s lam ω (ρ.1 ω) g)))
      (fun g => (N.terminalRep A π s lam).tabExpr ρ g) (W := 40 * B ^ 4) (by omega)
      (fun g _ => Derives.tt_eq₀ (Layout.blockVars (A.physLayout s) g) _ _ (W := 40 * B ^ 4)
        (by have := h2x g; have := htab g; omega)
        (by
          have h1 := hpg g
          have h2 := hwg g
          have h3 := htab g
          simp only [Expr.size] at h2 ⊢
          omega)
        (by
          simp only [Expr.vars]
          exact List.append_subset.2 ⟨N.vars_phiBlockExpr_subset A s g,
            varsList_map_subset _ _ _ fun ω _ => (A.vars_blockTermExpr π s lam ω _ g).2⟩)
        (fun v hv => hv)
        (fun σ => by rw [N.eval_block_lhs A π hπ s lam ρ g σ, N.eval_terminal_tab A π hπ])
        (by
          have h1 := N.opDepth_phiBlockExpr_le A s g
          have h2 := dwg g
          have h3 : ((N.terminalRep A π s lam).tabExpr ρ g).opDepth = 0 := rfl
          simp only [Expr.opDepth] at h2 ⊢
          omega))
      (by
        have h1 : Expr.opDepthList ((List.finRange L).map fun g =>
            Expr.mul (N.phiBlockExpr A s g) (.prod ((enum A.Orbit).map fun ω =>
              A.blockTermExpr π s lam ω (ρ.1 ω) g))) ≤ 2 :=
          opDepthList_map_le _ _ fun g _ => by
            have h1 := N.opDepth_phiBlockExpr_le A s g
            have h2 := dwg g
            simp only [Expr.opDepth] at h2 ⊢
            omega
        omega)
    exact (q1'.eq_trans₀ q2.eq_symm₀).eq_trans₀ q3
  case hp => polyBdd_tac

/-! ### A leaf with records, and the tuple of length one -/

/-- **A leaf with records** is the expression of its terminal representation. -/
@[blueprint "aux:certified-terminal-leaf-expand"
  (statement := /-- \textbf{The terminal representation of a leaf with records.} There is a
    polynomially bounded $p$ such that for every network with an atlas, family of adapted
    permutations, direction $s$ and index $\lambda$ all of whose orbits have a record, every
    $c\ge8$ and every $B$ at least $2^{2^{d+1}}$, the number of orbits, $L$, the number of
    records of $\lambda$, $|[\![\Phi]\!]|$ and the sizes of the tables
    $\mathrm{Tab}_{A_{\omega,\lambda_\omega}}$, $h_{\omega,r,g}$ and
    $\mathrm{Tab}_{f_{\lambda,\rho,g}}$:
    $$\mathsf{Cert}[c,\ p(B)]\vdash\ \Rightarrow[\![\Phi]\!]\cdot
      (\underline\varepsilon\cdot[\![A_\lambda]\!])=[\![G_{r,\lambda}]\!]=
      \sum\Bigl(\underline{\varepsilon\operatorname{sgn}(\rho)}\cdot\prod\bigl(
      \mathrm{Tab}_{f_{\lambda,\rho,g}}(X_g)\bigr)_{g\in[L]}\Bigr)_{\rho}.$$
    Steps: the expansion of $[\![A_\lambda]\!]$ over the records; scalar distributivity for
    $\underline\varepsilon$ and for $[\![\Phi]\!]$; for every record the two constant
    factors are multiplied and moved to the front, and the block products are replaced by
    the tables. The deepest line is
    $[\![\Phi]\!]\cdot\sum(\underline\varepsilon\cdot(\underline{\operatorname{sgn}(\rho)}
    \cdot\prod\prod h))_\rho$, of operation depth $6$; scalar distributivity needs
    $8$. -/)]
theorem leaf_expand : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V]
    [DecidableEq E] (N : Network U V E) (d L : ℕ) (A : Atlas.Atlas N.toBigraph d L)
    [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    [FinEnum ↥(A.records s lam)]
    (c B : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → (∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).Nonempty) →
    8 ≤ c → 2 ^ 2 ^ (d + 1) ≤ B → Fintype.card A.Orbit ≤ B → L ≤ B →
    Fintype.card ↥(A.records s lam) ≤ B → N.phiExpr.size ≤ B →
    (∀ ω, (A.orbitCoeffExpr ω (lam ω)).size ≤ B) →
    (∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B) →
    (∀ ρ g, ((N.terminalRep A π s lam).tabExpr ρ g).size ≤ B) →
    Derives H c (p B) ([] ⟹ᶜ [.eq (.mul N.phiExpr (.mul (.const A.globalSign)
      (A.coeffExpr lam))) (N.terminalRep A π s lam).toExpr]) := by
  obtain ⟨pc, hpc, hce⟩ := coeff_expand
  obtain ⟨pb, hpb, hbt⟩ := block_tables
  refine ⟨?p, ?hp, ?main⟩
  case main =>
    intro U V E _ _ _ _ _ _ _ _ _ N d L A _ π s lam _ c B H hπ hne hc hT hn hL hR hΦ hA hh htab
    have hB : 1 ≤ B := le_trans Nat.one_le_two_pow hT
    have p0 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
    have p1 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num) B
    have p2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have p3 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have hn' : (enum A.Orbit).length ≤ B := by rw [length_enum]; exact hn
    have hR' : (enum ↥(A.records s lam)).length ≤ B := by rw [length_enum]; exact hR
    have C1 := hce U V E N.toBigraph d L A π s lam c B H hπ hne (by omega) hT hn hL hR hA hh
    /- sizes -/
    have hε : (Expr.const A.globalSign : Expr (E ⊕ E)).size ≤ 3 :=
      Atlas.Atlas.size_const_le (by rw [A.natAbs_globalSign])
    have hw : ∀ ρ : A.Record, (A.hwExpr π s lam ρ).size ≤ B * (B * B + 1) + 1 := fun ρ => by
      have h1 := (A.sizeList_hw_le π s lam ρ hn' hL hh).1
      simp only [Atlas.Atlas.hwExpr, Expr.size]
      omega
    have q1 : B * (B * B + 1) ≤ 2 * B ^ 4 := by linarith
    have sR1 : Expr.sizeList ((enum ↥(A.records s lam)).map fun ρ =>
        Expr.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1)) ≤ 7 * B ^ 4 := by
      have h1 := sizeList_map_le (enum ↥(A.records s lam))
        (fun ρ => Expr.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1))
        (B * (B * B + 1) + 5) (fun ρ _ => by
          have h2 := hw ρ.1
          have h3 := A.size_const_recordSign_le (X := E ⊕ E) π s ρ.1
          simp only [Expr.size] at h3 ⊢
          omega)
      have h4 := Nat.mul_le_mul_right (B * (B * B + 1) + 5) hR'
      have h5 : B * (B * (B * B + 1) + 5) ≤ 7 * B ^ 4 := by linarith
      omega
    have sR2 : Expr.sizeList ((enum ↥(A.records s lam)).map fun ρ =>
        Expr.mul (.const A.globalSign) (.mul (.const (A.recordSign π s ρ.1))
          (A.hwExpr π s lam ρ.1))) ≤ 11 * B ^ 4 := by
      have h1 := sizeList_map_le (enum ↥(A.records s lam))
        (fun ρ => Expr.mul (.const A.globalSign) (.mul (.const (A.recordSign π s ρ.1))
          (A.hwExpr π s lam ρ.1)))
        (B * (B * B + 1) + 9) (fun ρ _ => by
          have h2 := hw ρ.1
          have h3 := A.size_const_recordSign_le (X := E ⊕ E) π s ρ.1
          simp only [Expr.size] at h3 hε ⊢
          omega)
      have h4 := Nat.mul_le_mul_right (B * (B * B + 1) + 9) hR'
      have h5 : B * (B * (B * B + 1) + 9) ≤ 11 * B ^ 4 := by linarith
      omega
    /- operation depths -/
    have dΦ := N.opDepth_phiExpr_le
    have dco : (A.coeffExpr lam).opDepth ≤ 1 := by
      have : Expr.opDepthList ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (lam ω)) ≤ 0 :=
        opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
      simp only [Atlas.Atlas.coeffExpr, Expr.opDepth]
      omega
    have dHW : ∀ ρ : A.Record, (A.hwExpr π s lam ρ).opDepth ≤ 2 := fun ρ => by
      have : Expr.opDepthList ((List.finRange L).map fun g => Expr.prod ((enum A.Orbit).map
          fun ω => A.blockTermExpr π s lam ω (ρ ω) g)) ≤ 1 :=
        opDepthList_map_le _ _ fun g _ => by
          have : Expr.opDepthList ((enum A.Orbit).map fun ω =>
              A.blockTermExpr π s lam ω (ρ ω) g) ≤ 0 :=
            opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
          simp only [Expr.opDepth]
          omega
      simp only [Atlas.Atlas.hwExpr, Expr.opDepth]
      omega
    have dR1 : Expr.opDepthList ((enum ↥(A.records s lam)).map fun ρ =>
        Expr.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1)) ≤ 3 :=
      opDepthList_map_le _ _ fun ρ _ => by
        have := dHW ρ.1
        simp only [Expr.opDepth]
        omega
    have dR2 : Expr.opDepthList ((enum ↥(A.records s lam)).map fun ρ =>
        Expr.mul (.const A.globalSign) (.mul (.const (A.recordSign π s ρ.1))
          (A.hwExpr π s lam ρ.1))) ≤ 4 :=
      opDepthList_map_le _ _ fun ρ _ => by
        have := dHW ρ.1
        simp only [Expr.opDepth]
        omega
    have dR3 : Expr.opDepthList ((enum ↥(A.records s lam)).map fun ρ =>
        Expr.mul N.phiExpr (.mul (.const A.globalSign) (.mul (.const (A.recordSign π s ρ.1))
          (A.hwExpr π s lam ρ.1)))) ≤ 5 :=
      opDepthList_map_le _ _ fun ρ _ => by
        have := dHW ρ.1
        simp only [Expr.opDepth]
        omega
    have dterm : Expr.opDepthList ((enum ↥(A.records s lam)).map fun ρ =>
        (N.terminalRep A π s lam).termExpr ρ) ≤ 2 :=
      opDepthList_map_le _ _ fun ρ _ => BlockProduct.opDepth_termExpr_le _ ρ
    /- scalar distributivity -/
    have m1 := Derives.mul_left₀ (Expr.const A.globalSign) (W := 40 * B ^ 4) (by omega) C1
      (by simp only [Expr.opDepth]; omega)
    have m2 : Derives H c (5002 * (40 * B ^ 4 + 1) * (40 * B ^ 4 + 2) ^ 2)
        ([] ⟹ᶜ [.eq (Expr.mul (.const A.globalSign) (.sum ((enum ↥(A.records s lam)).map
          fun ρ => Expr.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1))))
          (.sum ((enum ↥(A.records s lam)).map fun ρ => Expr.mul (.const A.globalSign)
            (.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1))))]) := by
      have h := Derives.mul_sum₀ (H := H) (c := c) (Expr.const A.globalSign)
        ((enum ↥(A.records s lam)).map fun ρ =>
          Expr.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1))
        (W := 40 * B ^ 4) (by omega) (by omega) (by simp only [Expr.opDepth]; omega)
      rw [List.map_map] at h
      exact h
    have m3 := Derives.mul_left₀ N.phiExpr (W := 40 * B ^ 4) (by omega) (m1.eq_trans₀ m2)
      (by simp only [Expr.opDepth]; omega)
    have m4 : Derives H c (5002 * (40 * B ^ 4 + 1) * (40 * B ^ 4 + 2) ^ 2)
        ([] ⟹ᶜ [.eq (Expr.mul N.phiExpr (.sum ((enum ↥(A.records s lam)).map fun ρ =>
          Expr.mul (.const A.globalSign) (.mul (.const (A.recordSign π s ρ.1))
            (A.hwExpr π s lam ρ.1)))))
          (.sum ((enum ↥(A.records s lam)).map fun ρ => Expr.mul N.phiExpr
            (.mul (.const A.globalSign) (.mul (.const (A.recordSign π s ρ.1))
              (A.hwExpr π s lam ρ.1)))))]) := by
      have h := Derives.mul_sum₀ (H := H) (c := c) N.phiExpr
        ((enum ↥(A.records s lam)).map fun ρ => Expr.mul (.const A.globalSign)
          (.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1)))
        (W := 40 * B ^ 4) (by omega) (by omega) (by omega)
      rw [List.map_map] at h
      exact h
    /- every record: the constants, and the tables of the blocks -/
    have m5 := Derives.congr_sum₀ (H := H) (c := c) (enum ↥(A.records s lam))
      (fun ρ => Expr.mul N.phiExpr (.mul (.const A.globalSign)
        (.mul (.const (A.recordSign π s ρ.1)) (A.hwExpr π s lam ρ.1))))
      (fun ρ => (N.terminalRep A π s lam).termExpr ρ) (W := 40 * B ^ 4) (by omega)
      (fun ρ _ => Derives.scalar_shuffle₀ N.phiExpr (A.hwExpr π s lam ρ.1)
        (.prod ((List.finRange L).map fun g => (N.terminalRep A π s lam).tabExpr ρ g))
        A.globalSign (A.recordSign π s ρ.1)
        (hbt U V E N d L A π s lam ρ c B H hπ (by omega) hB hn hL hΦ hh (htab ρ))
        (W := 40 * B ^ 4)
        (by
          have h1 := hw ρ.1
          have h2 := A.size_const_recordSign_le (X := E ⊕ E) π s ρ.1
          have h3 := A.size_const_leafCoeff_le (X := E ⊕ E) π s ρ.1
          omega)
        (by have := dHW ρ.1; omega)
        (by
          have : Expr.opDepthList ((List.finRange L).map fun g =>
              (N.terminalRep A π s lam).tabExpr ρ g) ≤ 0 :=
            opDepthList_map_le _ _ fun g _ => le_of_eq rfl
          simp only [Expr.opDepth]
          omega))
      (by omega)
    exact (m3.eq_trans₀ m4).eq_trans₀ m5
  case hp => polyBdd_tac

section Reindex

variable {U V E : Type*} {d L : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
    [FinEnum E] [DecidableEq E]

omit [FinEnum U] [FinEnum V] in
/-- The terminal representation and the representation of the tuple of length one. -/
@[blueprint "aux:certified-terminal-leaf-reindex"
  (statement := /-- For no descent block and a tuple $(\lambda)$ of length one, $c\ge5$ and
    $W\ge|[\![R_s(\lambda)]\!]|$:
    $$\mathsf{Cert}[c,\ 600(W+1)^2(W+4)]\vdash\ \Rightarrow
      [\![G_{r,\lambda}]\!]=[\![R_s(\lambda)]\!],$$
    the expression of the terminal representation of $\lambda$ and the expression of the
    representation of the tuple $(\lambda)$: the same terms, indexed by the records
    $\rho$ and by the families $(\rho)$ (a reindexing of the sum). -/)]
theorem leaf_reindex (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) [FinEnum ↥(A.tupleRecords s μ)] [FinEnum ↥(A.records s (μ default))]
    {c W : ℕ} {H : Set (Judgement (E ⊕ E))} (hc : 5 ≤ c)
    (hW : (N.tupleRep A π s [] μ).toExpr.size ≤ W) :
    Derives H c (600 * (W + 1) ^ 2 * (W + 4))
      ([] ⟹ᶜ [.eq (N.terminalRep A π s (μ default)).toExpr
        (N.tupleRep A π s [] μ).toExpr]) := by
  have hperm := N.perm_terms_tupleRep_nil A π s μ
  have hs := Lists.sizeList_perm hperm
  have hsz : (N.tupleRep A π s [] μ).toExpr.size
      = Expr.sizeList ((enum ↥(A.tupleRecords s μ)).map (N.tupleRep A π s [] μ).termExpr)
        + 1 := by
    simp only [BlockProduct.toExpr, Expr.size]
    rfl
  have hd : Expr.opDepthList ((enum ↥(A.records s (μ default))).map
      (N.terminalRep A π s (μ default)).termExpr) ≤ 2 :=
    opDepthList_map_le _ _ fun ρ _ => BlockProduct.opDepth_termExpr_le _ ρ
  exact Derives.sum_perm₀ hperm (W := W) (by omega) (by omega)

end Reindex

end Certified

end TC0SubExp
