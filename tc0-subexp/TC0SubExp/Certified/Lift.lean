import TC0SubExp.Certified.Defs
import TC0SubExp.Certified.TwoLayout
import TC0SubExp.Certified.CommonLin
import TC0SubExp.Certified.RepAlgebra
import TC0SubExp.Tuple.Rep

/-!
# The certified layer: the adjacent-level identities (`lem:lift`)

Statement about the certified calculus `TC0SubExp.Cert` (definitions:
`TC0SubExp.Certified.Defs`).

* `lift_cert` (**`lem:lift`**): `⟹ Flat_{[D_1,…,D_{k+1}]} = SqSum_{D_1}(Flat_{[D_2,…,D_{k+1}]})`,
  the identity `H_i(ξ) = ∑_a H_{i+1}(ξ,a)²` between the flat definitions of two adjacent
  levels.

The statement is **proved** from the two-layout certificate `two_layout_cert` (`thm:two`) and
the representation algebra (`TC0SubExp.Certified.RepAlgebra`); the validity of its judgement
is also proved directly in `TC0SubExp.Certified.Valid`.

## The derivation

Write `R_s(μ)` for the representation of the tuple `μ` in the direction `s`, `a` for the
`2^{|S|}` assignments of the root block `S` and `e^a` for the restriction of an expression
(`Cert.Expr.restrict (Layout.fix S a)`). The helper lemmas are in the namespace
`Certified.LiftCert`; they are stated with a budget `W` for all sizes and a cost `C · W^K`
(the bookkeeping of `TC0SubExp.Certified.CommonLin`, tactic `cert_bd`).

* `LiftCert.restrict_transport` (**child transport**): for representations `F`, `G` of the
  same function in two layouts and a partial assignment `ρ`: `⟹ [[F]]^ρ = [[G]]^ρ`. The
  two-layout certificate is applied to the *restricted representations* `F^ρ`, `G^ρ`
  (representations in the same two layouts), and `[[F]]^ρ = [[F^ρ]]` is the syntactic form of
  `lem:tablerestrict` (`BlockProduct.toExpr_restrict`). No derivation is specialized.
* `LiftCert.parent_cert` (**parent identity**, `eq:parent`): for a parent `F` and two children
  `F₁`, `F₂` in one layout with `f = ∑_a f₁^a f₂^a`, and representations `G₁`, `G₂` of the
  children in two other layouts: `⟹ [[F]] = ∑_a [[G₁]]^a · [[G₂]]^a`. The two-layout
  certificate with equal layouts for `F` and `∑_a (F₁ · F₂)^a`
  (`BlockProduct.sumRestrict`), the rule `BlockProduct.toExpr_sumRestrict_mul` of the
  representation algebra, and the child transport for the `2 · 2^{|S|}` restricted pairs.
* `LiftCert.assembly` (**sum over the parents**): from `p_λ = ∑_a g_{λ_L}^a · g_{λ_R}^a` for
  all `λ`: `⟹ ∑_λ p_λ = SqSum_S(∑_μ g_μ)`. Congruence of the sum over `λ`, interchange of the
  two sums, reindexing `λ ↦ (λ_L, λ_R)`, the double sum as a sum over pairs, and the
  rectangular distributivity `(∑_μ g_μ^a) · (∑_ν g_ν^a) = ∑_μ ∑_ν g_μ^a · g_ν^a` backwards.

**Operation depth**: the own lines of the derivation have depth `≤ 8` (rectangular
distributivity for operands of depth `3`); the representation algebra needs `7`; everything
else is the depth of `two_layout_cert`, stated with `certDepth = 16`. **Cost**: for every
parent tuple one two-layout certificate for representations of sizes `S_max` and
`≤ 2^{|S|} S_max²`, and `2 · 2^{|S|}` two-layout certificates for restricted children; the
reindexing of the flat sums is polynomial in the number of parent tuples (which is the number
of pairs of child tuples) and `2^{|S|}`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u v v' u₁ u₂ u₃

namespace LiftCert

/-! ## Sizes of the representation of the right-hand side of the parent identity -/

section Sizes

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v}
  {κ : Type v'} [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]

omit [FinEnum X] [FinEnum ι] [FinEnum κ] in
/-- The explicit size of the sum of the restrictions of a product of two representations. -/
@[blueprint "aux:certified-lift-size-sumrestrict-mul"
  (statement := /-- For representations $F$, $G$ in the same layout and a finite set $S$ of
    variables:
    $$\mathrm{size}\Bigl(\sum_{a\in\{0,1\}^S}(F\cdot G)^{S\mapsto a}\Bigr)
      \le2^{|S|}\,\mathrm{size}(F)\,\mathrm{size}(G).$$
    (It has $2^{|S|}ss'$ terms and width at most the sum of the widths.) -/)]
theorem size_sumRestrict_mul_le (F : BlockProduct blk ι) (G : BlockProduct blk κ)
    (S : Finset X) : ((F.mul G).sumRestrict S).size ≤ 2 ^ S.card * (F.size * G.size) := by
  have hmul := F.width_mul_le G
  have hw : ((F.mul G).sumRestrict S).width ≤ F.width + G.width := by
    rw [BlockProduct.width_le_iff]
    refine ⟨fun p => ?_, fun p j a => ?_⟩
    · exact lt_of_lt_of_le ((F.mul G).natAbs_coeff_lt p.2)
        (Nat.pow_le_pow_right (by norm_num) hmul)
    · exact lt_of_lt_of_le ((F.mul G).natAbs_tab_lt p.2 j _)
        (Nat.pow_le_pow_right (by norm_num) hmul)
  have hc : Fintype.card (Σ _ : S → Bool, ι × κ)
      = 2 ^ S.card * (Fintype.card ι * Fintype.card κ) := by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, BlockProduct.card_assign,
      Fintype.card_prod, smul_eq_mul]
  unfold BlockProduct.size
  rw [hc]
  generalize ((F.mul G).sumRestrict S).width = w at hw
  generalize F.width = wF at hw
  generalize G.width = wG at hw
  generalize Layout.cells blk = cl
  generalize Fintype.card ι = n
  generalize Fintype.card κ = m
  generalize 2 ^ S.card = q
  have h1 : w + 1 ≤ (wF + 1) * (wG + 1) := by nlinarith
  have h2 : 1 + cl ≤ (1 + cl) * (1 + cl) := Nat.le_mul_self _
  calc q * (n * m) * (1 + cl) * (w + 1)
      = q * (n * m) * ((1 + cl) * (w + 1)) := by ring
    _ ≤ q * (n * m) * (((1 + cl) * (1 + cl)) * ((wF + 1) * (wG + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
    _ = q * (n * (1 + cl) * (wF + 1) * (m * (1 + cl) * (wG + 1))) := by ring

end Sizes

/-! ## The square sum of a sum -/

/-- The square sum of an iterated sum, with the restrictions distributed over the entries. -/
@[blueprint "aux:certified-lift-sqsum-sum"
  (statement := /-- For a finite set $S$ of variables and a list of expressions
    $(g_\mu)_{\mu\in l}$, the expression $\mathrm{SqSum}_S\bigl(\sum(g_\mu)_{\mu\in l}\bigr)$
    is, syntactically,
    $$\sum\Bigl(\bigl(\textstyle\sum(g_\mu^{S\mapsto a})_{\mu\in l}\bigr)\cdot
      \bigl(\textstyle\sum(g_\mu^{S\mapsto a})_{\mu\in l}\bigr)\Bigr)_{a\in\{0,1\}^S}$$
    (the restriction of an iterated sum is the iterated sum of the restrictions). -/)]
theorem sqSumExpr_sum_map {X : Type u} [DecidableEq X] [FinEnum X] {Q : Type v} (S : Finset X)
    (l : List Q) (g : Q → Expr X) :
    sqSumExpr S (.sum (l.map g)) = .sum ((enum (S → Bool)).map fun a =>
      .mul (.sum (l.map fun mu => (g mu).restrict (Layout.fix S a)))
        (.sum (l.map fun mu => (g mu).restrict (Layout.fix S a)))) := by
  simp only [sqSumExpr, Expr.restrict, Expr.restrictList_eq_map, List.map_map]
  rfl

/-! ## Child transport -/

/-- **Child transport**: the restrictions of the expressions of two representations of the
same function in two layouts are certifiably equal. -/
@[blueprint "aux:certified-lift-restrict-transport"
  (statement := /-- \textbf{Transport of a restricted representation.} There are absolute
    constants $C,K$ such that for all block-product representations $F$, $G$ of the same
    function in two possibly different layouts, every partial assignment $\rho$ and every
    budget $W\ge1$ with $\mathrm{size}(F),\mathrm{size}(G)\le W$:
    $$\mathsf{Cert}[c_\ast,\ C\,W^K]\vdash\ \Rightarrow[\![F]\!]^{\rho}=[\![G]\!]^{\rho}.$$
    The two-layout certificate (\texttt{thm:two}) is applied to the restricted
    representations $F^\rho$, $G^\rho$, which are representations of the same function in the
    same two layouts and are not larger; $[\![F]\!]^\rho=[\![F^\rho]\!]$ and
    $[\![G^\rho]\!]=[\![G]\!]^\rho$ are the syntactic form of \texttt{lem:tablerestrict}.
    (Paper, Lemma \texttt{lem:lift}: the comparison proof is ``specialized by substituting
    constants''; here no derivation is specialized.) -/)]
theorem restrict_transport : ∃ C K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X]
    (L L' : ℕ) (blk : X → Fin L) (blk' : X → Fin L') (ι : Type v) (κ : Type v') [Fintype ι]
      [FinEnum ι]
    [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ) (ρ : X → Option Bool)
    (W : ℕ), 1 ≤ W → F.size ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) →
    Derives (∅ : Set (Judgement X)) certDepth (C * W ^ K)
      ([] ⟹ᶜ [.eq (F.toExpr.restrict ρ) (G.toExpr.restrict ρ)]) := by
  obtain ⟨K₀, h₀⟩ := two_layout_cert.{u, v, v'}
  exact ⟨_, _, fun X _ _ _ L L' blk blk' ι κ _ _ _ _ F G ρ W hW hF hG h => by
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ certDepth := Nat.zero_le _
    have s1 := F.toExpr_restrict (H := (∅ : Set (Judgement X))) (c := certDepth) (Γ := []) ρ
      hΓ (by decide)
    have s2 := h₀ X L L' blk blk' ι κ (F.restrict ρ) (G.restrict ρ) fun x => by
      rw [BlockProduct.eval_restrict, BlockProduct.eval_restrict, h]
    have s3 := Derives.eq_symm (G.toExpr_restrict (H := (∅ : Set (Judgement X)))
      (c := certDepth) (Γ := []) ρ hΓ (by decide))
    have b1 := F.size_toExpr_le
    have b2 := G.size_toExpr_le
    have b3 := F.size_restrict_le ρ
    have b4 := G.size_restrict_le ρ
    have b5 := Literals.size_restrict_le ρ F.toExpr
    have b6 := Literals.size_restrict_le ρ G.toExpr
    have b7 := F.size_toExpr_restrict_le ρ
    have b8 := G.size_toExpr_restrict_le ρ
    refine (Derives.eq_trans s1 (Derives.eq_trans s2 s3)).mono_cost ?_
    cert_bd⟩

/-! ## The parent identity -/

/-- **The parent identity** `eq:parent`, with the children in layouts of their own. -/
@[blueprint "aux:certified-lift-parent"
  (statement := /-- \textbf{The parent identity, certified.} There are absolute constants
    $C,K$ such that the following holds. Let $F$, $F_1$, $F_2$ be block-product
    representations in one layout, $S$ a finite set of variables with
    $f(x)=\sum_{a\in\{0,1\}^S}f_1(x[S\mapsto a])\,f_2(x[S\mapsto a])$ (as representations:
    $\sum_a(F_1\cdot F_2)^{S\mapsto a}$ and $F$ represent the same function), and $G_1$,
    $G_2$ representations of $f_1$, $f_2$ in two other layouts. For every budget $W\ge1$ with
    $2^{|S|}\le W$ and all five sizes $\le W$:
    $$\mathsf{Cert}[c_\ast,\ C\,W^K]\vdash\ \Rightarrow[\![F]\!]
      =\sum\bigl([\![G_1]\!]^{S\mapsto a}\cdot[\![G_2]\!]^{S\mapsto a}\bigr)_{a\in\{0,1\}^S}.$$
    (i) The two-layout certificate with equal layouts for $F$ and
    $\sum_a(F_1\cdot F_2)^{S\mapsto a}$, a representation of size
    $\le2^{|S|}\mathrm{size}(F_1)\mathrm{size}(F_2)$; (ii) the representation algebra:
    $[\![\sum_a(F_1\cdot F_2)^{S\mapsto a}]\!]=\sum_a[\![F_1]\!]^{S\mapsto a}\cdot
    [\![F_2]\!]^{S\mapsto a}$; (iii) the transport $[\![F_i]\!]^{S\mapsto a}
    =[\![G_i]\!]^{S\mapsto a}$ of the $2\cdot2^{|S|}$ restricted children. (Paper:
    \texttt{eq:parent}, ``verified by common-layout certificates'', and the comparison of the
    two representations of a child in the layouts of two directions.) -/)]
theorem parent_cert : ∃ C K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X]
    (L L₁ L₂ : ℕ)
    (blk : X → Fin L) (blk₁ : X → Fin L₁) (blk₂ : X → Fin L₂) (ι κ₁ κ₂ η₁ η₂ : Type v)
    [Fintype ι] [FinEnum ι] [Fintype κ₁] [FinEnum κ₁] [Fintype κ₂] [FinEnum κ₂] [Fintype η₁]
      [FinEnum η₁] [Fintype η₂] [FinEnum η₂] (F : BlockProduct blk ι)
    (F₁ : BlockProduct blk κ₁) (F₂ : BlockProduct blk κ₂) (G₁ : BlockProduct blk₁ η₁)
    (G₂ : BlockProduct blk₂ η₂) (S : Finset X) (W : ℕ),
    1 ≤ W → 2 ^ S.card ≤ W → F.size ≤ W → F₁.size ≤ W → F₂.size ≤ W → G₁.size ≤ W →
    G₂.size ≤ W → (∀ x, ((F₁.mul F₂).sumRestrict S).eval x = F.eval x) →
    (∀ x, F₁.eval x = G₁.eval x) → (∀ x, F₂.eval x = G₂.eval x) →
    Derives (∅ : Set (Judgement X)) certDepth (C * W ^ K)
      ([] ⟹ᶜ [.eq F.toExpr (.sum ((enum (S → Bool)).map fun a =>
        .mul (G₁.toExpr.restrict (Layout.fix S a))
          (G₂.toExpr.restrict (Layout.fix S a))))]) := by
  obtain ⟨K₀, h₀⟩ := two_layout_cert.{u, v, max u v}
  obtain ⟨C₁, K₁, h₁⟩ := restrict_transport.{u, v, v}
  exact ⟨_, _, fun X _ _ _ L L₁ L₂ blk blk₁ blk₂ ι κ₁ κ₂ η₁ η₂ _ _ _ _ _ _ _ _ _ _ F F₁ F₂ G₁
      G₂ S W hW hS hF hF₁ hF₂ hG₁ hG₂ hpar h1 h2 => by
    have hcd : certDepth = 16 := rfl
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ certDepth := Nat.zero_le _
    have hla : (enum (S → Bool)).length ≤ W := by
      rw [length_enum, BlockProduct.card_assign]
      exact hS
    have hdF₁ : ∀ a : S → Bool, (F₁.toExpr.restrict (Layout.fix S a)).opDepth ≤ 3 :=
      fun a => by rw [Literals.opDepth_restrict]; exact F₁.opDepth_toExpr_le
    have hdF₂ : ∀ a : S → Bool, (F₂.toExpr.restrict (Layout.fix S a)).opDepth ≤ 3 :=
      fun a => by rw [Literals.opDepth_restrict]; exact F₂.opDepth_toExpr_le
    have hdG₁ : ∀ a : S → Bool, (G₁.toExpr.restrict (Layout.fix S a)).opDepth ≤ 3 :=
      fun a => by rw [Literals.opDepth_restrict]; exact G₁.opDepth_toExpr_le
    have hdG₂ : ∀ a : S → Bool, (G₂.toExpr.restrict (Layout.fix S a)).opDepth ≤ 3 :=
      fun a => by rw [Literals.opDepth_restrict]; exact G₂.opDepth_toExpr_le
    have s1 := h₀ X L L blk blk ι (Σ _ : S → Bool, κ₁ × κ₂) F ((F₁.mul F₂).sumRestrict S)
      fun x => (hpar x).symm
    have s2 := BlockProduct.toExpr_sumRestrict_mul (H := (∅ : Set (Judgement X)))
      (c := certDepth) (Γ := []) F₁ F₂ S hΓ (by omega)
    have s3 := Derives.congr_sum_map (H := (∅ : Set (Judgement X))) (c := certDepth)
      (Γ := []) (enum (S → Bool))
      (fun a => Expr.mul (F₁.toExpr.restrict (Layout.fix S a))
        (F₂.toExpr.restrict (Layout.fix S a)))
      (fun a => Expr.mul (G₁.toExpr.restrict (Layout.fix S a))
        (G₂.toExpr.restrict (Layout.fix S a))) _
      (fun a _ => Derives.congr_mul
        (h₁ X L L₁ blk blk₁ κ₁ η₁ F₁ G₁ (Layout.fix S a) W hW hF₁ hG₁ h1)
        (h₁ X L L₂ blk blk₂ κ₂ η₂ F₂ G₂ (Layout.fix S a) W hW hF₂ hG₂ h2) (by cert_od))
      hΓ (by cert_od)
    have b0 := size_sumRestrict_mul_le F₁ F₂ S
    have b1 := F.size_toExpr_le
    have b2 := F₁.size_toExpr_le
    have b3 := F₂.size_toExpr_le
    have b4 := G₁.size_toExpr_le
    have b5 := G₂.size_toExpr_le
    have b6 := ((F₁.mul F₂).sumRestrict S).size_toExpr_le
    have b7 : ∀ a : S → Bool, (F₁.toExpr.restrict (Layout.fix S a)).size ≤ F₁.toExpr.size :=
      fun a => Literals.size_restrict_le _ _
    have b8 : ∀ a : S → Bool, (F₂.toExpr.restrict (Layout.fix S a)).size ≤ F₂.toExpr.size :=
      fun a => Literals.size_restrict_le _ _
    have b9 : ∀ a : S → Bool, (G₁.toExpr.restrict (Layout.fix S a)).size ≤ G₁.toExpr.size :=
      fun a => Literals.size_restrict_le _ _
    have b10 : ∀ a : S → Bool, (G₂.toExpr.restrict (Layout.fix S a)).size ≤ G₂.toExpr.size :=
      fun a => Literals.size_restrict_le _ _
    refine (Derives.eq_trans s1 (Derives.eq_trans s2 s3)).mono_cost ?_
    cert_bd⟩

/-! ## The sum over the parents -/

/-- **The sum over the parents**: from the parent identities with the children in a common
family, the flat sum of the parents is the square sum of the flat sum of the children. -/
@[blueprint "aux:certified-lift-assembly"
  (statement := /-- \textbf{From the parent identities to the adjacent-level identity.} There
    are absolute constants $C,K$ such that the following holds. Let $P$, $Q$ be finite index
    sets with a bijection $\lambda\mapsto(\lambda_L,\lambda_R)$ of $P$ onto $Q\times Q$, $S$ a
    finite set of variables, $(p_\lambda)_{\lambda\in P}$ and $(g_\mu)_{\mu\in Q}$ expressions
    of operation depth $\le3$, $c\ge8$, and $W\ge1$ a budget for $2^{|S|}$, $|P|$, the sizes
    of all $p_\lambda$, $g_\mu$ and the costs of derivations of the judgements
    $\Rightarrow p_\lambda=\sum\bigl(g_{\lambda_L}^{S\mapsto a}\cdot g_{\lambda_R}^{S\mapsto a}
    \bigr)_{a\in\{0,1\}^S}$. Then
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum(p_\lambda)_{\lambda\in P}
      =\mathrm{SqSum}_S\bigl(\textstyle\sum(g_\mu)_{\mu\in Q}\bigr).$$
    Congruence of the sum over $\lambda$; interchange of the sums over $\lambda$ and $a$; for
    every $a$ the reindexing along the bijection, the double sum over $Q$ as a sum over
    $Q\times Q$, and the rectangular distributivity
    $(\sum_\mu g_\mu^{a})\cdot(\sum_\nu g_\nu^{a})=\sum_\mu\sum_\nu g_\mu^{a}\cdot g_\nu^{a}$
    backwards (lines of operation depth $8$). The number of pairs of child indices is $|P|$,
    so the cost is polynomial in $|P|$. (Paper, Lemma \texttt{lem:lift}: ``expand the square
    of the flat sum and regroup the pairs of tuples''.) -/)]
theorem assembly : ∃ C K : ℕ, ∀ {X : Type u} [DecidableEq X] [FinEnum X] {P Q : Type v} [Fintype P]
    [FinEnum P]
    [Fintype Q] [FinEnum Q] (H : Set (Judgement X)) (c : ℕ) (e : P ≃ Q × Q) (S : Finset X)
    (p : P → Expr X) (g : Q → Expr X) (W : ℕ),
    1 ≤ W → 8 ≤ c → 2 ^ S.card ≤ W → Fintype.card P ≤ W → (∀ lam, (p lam).size ≤ W) →
    (∀ mu, (g mu).size ≤ W) → (∀ lam, (p lam).opDepth ≤ 3) → (∀ mu, (g mu).opDepth ≤ 3) →
    (∀ lam, Derives H c W ([] ⟹ᶜ [.eq (p lam) (.sum ((enum (S → Bool)).map fun a =>
      .mul ((g (e lam).1).restrict (Layout.fix S a))
        ((g (e lam).2).restrict (Layout.fix S a))))])) →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.sum ((enum P).map p)) (sqSumExpr S (.sum ((enum Q).map g)))]) :=
  ⟨_, _, fun {X} _ _ {P Q} _ _ _ _ H c e S p g W hW hc hS hP hp hg hdp hdg hpar => by
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ c := Nat.zero_le _
    have hlP : (enum P).length ≤ W := by
      rw [length_enum]
      exact hP
    have hQQ : Fintype.card (Q × Q) ≤ W := by
      rw [← Fintype.card_congr e]
      exact hP
    have hQ : Fintype.card Q ≤ W := by
      refine le_trans ?_ hQQ
      rw [Fintype.card_prod]
      exact Nat.le_mul_self _
    have hlQ : (enum Q).length ≤ W := by
      rw [length_enum]
      exact hQ
    have hlQQ : (enum (Q × Q)).length ≤ W := by
      rw [length_enum]
      exact hQQ
    have hla : (enum (S → Bool)).length ≤ W := by
      rw [length_enum, BlockProduct.card_assign]
      exact hS
    have hgr : ∀ (mu : Q) (a : S → Bool), ((g mu).restrict (Layout.fix S a)).size ≤ W :=
      fun mu a => (Literals.size_restrict_le _ _).trans (hg mu)
    have hdgr : ∀ (mu : Q) (a : S → Bool), ((g mu).restrict (Layout.fix S a)).opDepth ≤ 3 :=
      fun mu a => by rw [Literals.opDepth_restrict]; exact hdg mu
    -- (1) the parent identities, summed over the parents
    have s1 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) (enum P) p
      (fun lam => .sum ((enum (S → Bool)).map fun a =>
        .mul ((g (e lam).1).restrict (Layout.fix S a))
          ((g (e lam).2).restrict (Layout.fix S a))))
      (fun _ => W) (fun lam _ => hpar lam) hΓ (by cert_od)
    -- (2) interchange of the sums over the parents and over the assignments
    have s2 := Derives.sum_comm (H := H) (c := c) (Γ := []) (enum P) (enum (S → Bool))
      (fun lam a => Expr.mul ((g (e lam).1).restrict (Layout.fix S a))
        ((g (e lam).2).restrict (Layout.fix S a)))
      (d := 4) (fun lam _ a _ => by cert_od) hΓ (by omega)
    -- (3) for every assignment: reindexing, pairs, rectangular distributivity backwards
    have s3 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) (enum (S → Bool))
      (fun a => .sum ((enum P).map fun lam =>
        Expr.mul ((g (e lam).1).restrict (Layout.fix S a))
          ((g (e lam).2).restrict (Layout.fix S a))))
      (fun a => .mul (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))
        (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))) _
      (fun a _ => by
        have q1 := sum_enum_equiv (H := H) (c := c) (Γ := []) e
          (fun q : Q × Q => Expr.mul ((g q.1).restrict (Layout.fix S a))
            ((g q.2).restrict (Layout.fix S a)))
          (d := 4) (fun q => by cert_od) hΓ (by omega)
        have q2 := sum_enum_prod (H := H) (c := c) (Γ := [])
          (fun q : Q × Q => Expr.mul ((g q.1).restrict (Layout.fix S a))
            ((g q.2).restrict (Layout.fix S a)))
          (d := 4) (fun q => by cert_od) hΓ (by omega)
        have q3 := Example.sum_mul_sum (H := H) (c := c)
          ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a))
          ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)) (by cert_od)
        have e3 : (((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)).map fun x =>
            Expr.sum (((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)).map
              (Expr.mul x))) =
            (enum Q).map fun mu => Expr.sum ((enum Q).map fun nu =>
              Expr.mul ((g mu).restrict (Layout.fix S a))
                ((g nu).restrict (Layout.fix S a))) := by
          simp only [List.map_map]
          rfl
        rw [e3] at q3
        exact Derives.eq_trans q1 (Derives.eq_trans (Derives.eq_symm q2) (Derives.eq_symm q3)))
      hΓ (by cert_od)
    rw [sqSumExpr_sum_map]
    refine (Derives.eq_trans s1 (Derives.eq_trans s2 s3)).mono_cost ?_
    cert_bd⟩

end LiftCert

/-- **`lem:lift`, certified**: the flat expression of a level is the square sum of the flat
expression of the next level. -/
@[blueprint "lem:lift"
  (statement := /-- \textbf{Coefficient tuple lifting, certified} (Lemma \texttt{lem:lift}).
    There is an absolute constant $K$ such that for every Boolean incidence network with an
    atlas, every family of adapted permutations, any cutoffs with index set $\Lambda$, descent
    blocks $D_1,D_2,\dots,D_{k+1}$, directions $s(\boldsymbol\lambda)$ for the tuples of
    length $2^{k+1}$ and $s'(\boldsymbol\mu)$ for the tuples of length $2^k$, and every bound
    $S_{\max}$ for the sizes of the representations of (a) every parent tuple in its
    direction, (b) both halves of every parent tuple in the direction of the parent, (c)
    every child tuple in its own direction:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,\bigl(2^{|D_1|}\,(|\Lambda|^{2^{k+1}}+1)\,(S_{\max}+2)
      \bigr)^K\bigr]\vdash\ \Rightarrow
      \mathrm{Flat}_{[D_1,\dots,D_{k+1}]}=\mathrm{SqSum}_{D_1}\bigl(
      \mathrm{Flat}_{[D_2,\dots,D_{k+1}]}\bigr).$$
    This is the identity $H_i(\xi)=\sum_{a}H_{i+1}(\xi,a)^2$ between the flat definitions of
    two adjacent levels. (Paper: ``the identities defining $H_i$ have fixed-depth
    threshold-Frege certificates with polynomial overhead in that charge and $2^b$'',
    \texttt{eq:specializationcost}.) -/)]
theorem lift_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃) [Fintype U] [FinEnum U]
    [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E] (N : Network U V E) (d L : ℕ)
    (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E)))
      [FinEnum (Tuple (A.globalIndex w) (S :: Bs).length)]
    [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) (S :: Bs).length → Fin d)
      [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)]
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (Tuple.left lam p).1)]
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (Tuple.right lam p).1)]
    (dir' : Tuple (A.globalIndex w) Bs.length → Fin d)
      [∀ mu, FinEnum (A.tupleRecords (dir' mu) fun p => (mu p).1)] (Smax : ℕ),
    IsAdaptedFamily π →
    (∀ lam, (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1)).size ≤ Smax) →
    (∀ lam, (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.left lam p).1)).size ≤ Smax) →
    (∀ lam, (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.right lam p).1)).size ≤ Smax) →
    (∀ mu, (N.tupleRep A π (dir' mu) Bs (fun p => (mu p).1)).size ≤ Smax) →
    Derives (∅ : Set (Judgement (E ⊕ E))) certDepth
      (K * (2 ^ S.card * (Fintype.card (Tuple (A.globalIndex w) (S :: Bs).length) + 1)
        * (Smax + 2)) ^ K)
      ([] ⟹ᶜ [.eq (N.flatExpr A π w (S :: Bs) dir)
        (sqSumExpr S (N.flatExpr A π w Bs dir'))]) := by
  obtain ⟨C₁, K₁, hpar⟩ := LiftCert.parent_cert.{u₃, 0}
  obtain ⟨C₂, K₂, hasm⟩ := LiftCert.assembly.{u₃, 0}
  /-- Step 0 (the constant): with the budget
  $W=2^{|D_1|}(|\Lambda|^{2^{k+1}}+1)(S_{\max}+2)$, every parent identity costs at most
  $C_1W^{K_1}$ and the expressions of the representations have size $\le4W+1$; the assembly
  with the budget $4W+1+C_1W^{K_1}$ costs $C_2(4W+1+C_1W^{K_1})^{K_2}\le C\,W^K$. Take
  $\max(C,K)$. -/
  obtain ⟨C, K, hCK⟩ : ∃ C K : ℕ, ∀ W : ℕ, 1 ≤ W →
      C₂ * (4 * W + 1 + C₁ * W ^ K₁) ^ K₂ ≤ C * W ^ K := ⟨_, _, fun W hW => by cert_bd⟩
  refine ⟨max C K, fun U V E _ _ _ _ _ _ _ N d L A π w S Bs _ _ dir _ _ _ dir' _ Smax hπ hP hL hR
    hC => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card (Tuple (A.globalIndex w) (S :: Bs).length) :=
    ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = 2 ^ S.card * (n + 1) * (Smax + 2) := ⟨_, rfl⟩
  rw [← hn, ← hWdef]
  have h2 : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  have hWe : W = 2 ^ S.card * ((n + 1) * (Smax + 2)) := by rw [hWdef, Nat.mul_assoc]
  have hSW : 2 ^ S.card ≤ W := by
    rw [hWe]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hnm : (n + 1) * (Smax + 2) ≤ W := by
    rw [hWe]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hnW : n ≤ W :=
    le_trans (le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ (by omega))) hnm
  have hmW : Smax ≤ W :=
    le_trans (le_trans (by omega) (Nat.le_mul_of_pos_left (Smax + 2) (Nat.succ_pos n))) hnm
  have hW : 1 ≤ W := le_trans h2 hSW
  /-- Step 1 (the parent identities): for every parent tuple $\boldsymbol\lambda$ with
  direction $s=s(\boldsymbol\lambda)$,
  $[\![R_s(\boldsymbol\lambda)]\!]=\sum_a[\![R_{s'(\boldsymbol\lambda_L)}
  (\boldsymbol\lambda_L)]\!]^{a}\cdot[\![R_{s'(\boldsymbol\lambda_R)}
  (\boldsymbol\lambda_R)]\!]^{a}$: the parent identity \texttt{eq:parent} between
  $R_s(\boldsymbol\lambda)$ and $\sum_a(R_s(\boldsymbol\lambda_L)\cdot
  R_s(\boldsymbol\lambda_R))^{a}$ is an equality of two representations in the layout of the
  direction $s$ (two-layout certificate with equal layouts), the right side is rewritten by
  the representation algebra, and each child in the direction $s$ is replaced by the child in
  its own direction, by the two-layout certificate for the $2\cdot2^{|D_1|}$ restricted
  pairs of representations (all representations of a tuple contraction have the same
  value, in every direction). -/
  have hstep : ∀ lam : Tuple (A.globalIndex w) (S :: Bs).length,
      Derives (∅ : Set (Judgement (E ⊕ E))) certDepth (4 * W + 1 + C₁ * W ^ K₁)
        ([] ⟹ᶜ [.eq (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1)).toExpr
          (.sum ((enum (S → Bool)).map fun a => .mul
            ((N.tupleRep A π (dir' (Tuple.left lam)) Bs
              (fun p => (Tuple.left lam p).1)).toExpr.restrict (Layout.fix S a))
            ((N.tupleRep A π (dir' (Tuple.right lam)) Bs
              (fun p => (Tuple.right lam p).1)).toExpr.restrict (Layout.fix S a))))]) :=
    fun lam => (hpar (E ⊕ E) L L L (A.physLayout (dir lam))
      (A.physLayout (dir' (Tuple.left lam))) (A.physLayout (dir' (Tuple.right lam))) _ _ _ _ _
      (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1))
      (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.left lam p).1))
      (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.right lam p).1))
      (N.tupleRep A π (dir' (Tuple.left lam)) Bs (fun p => (Tuple.left lam p).1))
      (N.tupleRep A π (dir' (Tuple.right lam)) Bs (fun p => (Tuple.right lam p).1))
      S W hW hSW ((hP lam).trans hmW) ((hL lam).trans hmW) ((hR lam).trans hmW)
      ((hC (Tuple.left lam)).trans hmW) ((hC (Tuple.right lam)).trans hmW)
      (fun x => N.eval_parent_rep A π hπ (dir lam) S Bs (fun p => (lam p).1) x)
      (fun x => by rw [N.eval_tupleRep A π hπ, N.eval_tupleRep A π hπ])
      (fun x => by rw [N.eval_tupleRep A π hπ, N.eval_tupleRep A π hπ])).mono_cost
        (Nat.le_add_left _ _)
  /-- Step 2 (the sum over the parents): sum the parent identities over all parent tuples,
  interchange the sums over $\boldsymbol\lambda$ and $a$, reindex
  $\boldsymbol\lambda\mapsto(\boldsymbol\lambda_L,\boldsymbol\lambda_R)$
  ($\Lambda^{2T}\simeq\Lambda^T\times\Lambda^T$), and apply the rectangular distributivity
  backwards: $\sum_a\bigl(\sum_{\boldsymbol\mu}[\![R(\boldsymbol\mu)]\!]^{a}\bigr)\cdot
  \bigl(\sum_{\boldsymbol\nu}[\![R(\boldsymbol\nu)]\!]^{a}\bigr)$, which is
  $\mathrm{SqSum}_{D_1}$ of the flat expression of the children (restriction commutes with
  the iterated sum, syntactically). -/
  have key := hasm (∅ : Set (Judgement (E ⊕ E))) certDepth
    (Tuple.splitEquiv (A.globalIndex w) Bs.length) S
    (fun lam : Tuple (A.globalIndex w) (S :: Bs).length =>
      (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1)).toExpr)
    (fun mu : Tuple (A.globalIndex w) Bs.length =>
      (N.tupleRep A π (dir' mu) Bs (fun p => (mu p).1)).toExpr)
    (4 * W + 1 + C₁ * W ^ K₁) (by omega) (by decide) (by omega)
    ((le_of_eq hn.symm).trans (by omega))
    (fun lam => (BlockProduct.size_toExpr_le _).trans (by have := hP lam; omega))
    (fun mu => (BlockProduct.size_toExpr_le _).trans (by have := hC mu; omega))
    (fun lam => BlockProduct.opDepth_toExpr_le _) (fun mu => BlockProduct.opDepth_toExpr_le _)
    hstep
  /-- Step 3 (cost): $C_2(4W+1+C_1W^{K_1})^{K_2}\le C\,W^K\le\max(C,K)\,W^{\max(C,K)}$. -/
  exact key.mono_cost ((hCK W hW).trans (Bd.final C K hW))

end Certified

end TC0SubExp
