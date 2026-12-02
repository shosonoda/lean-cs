import TC0SubExp.Certified.Defs
import TC0SubExp.Certified.TwoLayoutRep

/-!
# The certified layer: the two-layout certificate (`thm:two`)

Statement about the certified calculus `TC0SubExp.Cert` (definitions:
`TC0SubExp.Certified.Defs`).

* `two_layout_cert` (**`thm:two`**): `⟹ [[F]] = [[G]]` for two block-product representations
  of the same function in two layouts.

The statement is proved; the validity of its judgement is also proved directly in
`TC0SubExp.Certified.Valid`.

## The derivation

If `F` has no terms, `[[F]]` is the empty sum and `[[G]] = 0` by `thm:common`
(`two_layout_empty`). Otherwise (`two_layout_main`) choose prefix bases `B_j` of `F`, with
`Δ_j`, `M_j`, basis prefixes `p_{j,h}` and coordinate expressions `C_{j,h}`, and write
`[[G]]^{p}` for the syntactic restriction of the expression of `G` to a prefix assignment of
the layout of `F`. The derivation proves the invariant (`BlockProduct.twoJ`)

`Δ_j · [[G]] = ∑_h C_{j,h} · [[G]]^{p_{j,h}}`    (level `j ≤ L`)

by induction on `j`; the invariant of a level is one line, used once by the next level (chain
rule), so the costs of the levels add up (modules `TC0SubExp.Certified.TwoLayoutRep` for the
levels, `TC0SubExp.Certified.TwoLayoutLin` for the rules of the calculus):

1. **transition tests** (`BlockProduct.two_test`): for every level `j < L`, column `k` and
   assignment `a` of the block `j` of `F`, the zero test of `thm:common` for the difference
   representation `BlockProduct.transDiff` in the layout of `G`, rewritten by the
   representation algebra as
   `Δ_{j+1} · [[G]]^{(p_{j,k},a)} = ∑_h (M_{j+1} D_j(a) B_j)_{hk} · [[G]]^{p_{j+1,h}}`;
2. **symbolic next block** (`BlockProduct.two_trans`): the case split over the `2^{|X_j|}`
   assignments of the block gives `Δ_{j+1} · [[G]]^{p_{j,k}} = ∑_h E_{kh} · [[G]]^{p_{j+1,h}}`
   with table terms `E_{kh}` on the block;
3. **step** (`BlockProduct.two_level_succ`): multiply the invariant by `Δ_{j+1}`, substitute
   2, exchange the sums, use `∑_k C_{j,k} · E_{kh} = Δ_j · C_{j+1,h}`
   (`BlockProduct.two_coord`, from the flattened prefix identities of `lem:basis`) and cancel
   `Δ_j ≠ 0`; level `0` is `BlockProduct.two_level_zero`;
4. **last level** (`BlockProduct.two_level_last`): the restrictions `[[G]]^{p_{L,h}}` fix all
   variables and are certifiably the constants `g(p_{L,h}) = f(p_{L,h})`; compare with
   `Δ_L · [[F]] = ∑_{i'} (uᵀ P_L)_{i'} · V_{L,i'}` and cancel `Δ_L ≠ 0`.

**Operation depth `8`** for the lines of this certificate (the deepest lines are
`∑_k C_{j,k} · ∑_h E_{kh} · [[G]]^{p_{j+1,h}}`, of depth `7`, and the lines of the derived
rule for the exchange of the two sums; the difference of the two sides of a transition test
also needs `8`); the statement is at `certDepth = 16`, as `thm:common`, whose derivation is
used as stated. **Cost** `C · W ^ K` with `W = bud(F) + size(G) + 2` polynomial in
`size F + size G`: there are `L · r · 2^{|X_j|} ≤ bud(F)^3` zero tests, each for a
representation of size `≤ (r + 1)(bud(F) + 1) · size(G)`; the number of assignments of one
block of `F` is at most `cells ≤ size F`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u v v'

/-- The two-layout certificate for a representation without terms. -/
@[blueprint "aux:certified-two-empty"
  (statement := /-- \textbf{The two-layout certificate, no terms.} There are absolute
    constants $C,K$ such that for representations $F$ without terms and $G$ of the same
    function and every $R\ge\max(1,\mathrm{size}(G))$:
    $\mathsf{Cert}[c_\ast,\ C\,R^K]\vdash\ \Rightarrow[\![F]\!]=[\![G]\!]$. ($[\![F]\!]$ is the
    empty sum, which is $\underline0$ by a closed evaluation, and $g\equiv0$, so
    $[\![G]\!]=\underline0$ by \texttt{thm:common}. The semantic two-layout test is vacuous in
    this case; the certificate is not.) -/)]
theorem two_layout_empty : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [Fintype κ] [FinEnum κ]
    [IsEmpty ι] (F : BlockProduct blk ι) (G : BlockProduct blk' κ) (R : ℕ),
    (∀ x, F.eval x = G.eval x) → 1 ≤ R → G.size ≤ R →
    Derives (∅ : Set (Judgement X)) certDepth (C * R ^ K) ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨K₀, hcommon⟩ := common_cert.{u, v'}
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G R hFG hR hGR => by
    have he : enum ι = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_enum, Fintype.card_eq_zero])
    have e : F.toExpr = .sum [] := by
      unfold BlockProduct.toExpr
      rw [he]
      rfl
    rw [e]
    have hG0 : ∀ x, G.eval x = 0 := fun x => by
      rw [← hFG x]
      simp [BlockProduct.eval]
    have h1 := Derives.sum_nil (H := (∅ : Set (Judgement X))) (c := certDepth) (Γ := [])
      (Example.depthList_nil_le _) (by decide)
    have h2 := hcommon X L' blk' κ G hG0
    refine (Derives.eq_trans h1 (Derives.eq_symm h2)).mono_cost ?_
    have hs := G.size_toExpr_le
    cert_bd⟩

/-- The two-layout certificate for a representation with at least one term. -/
@[blueprint "aux:certified-two-main"
  (statement := /-- \textbf{The two-layout certificate, at least one term.} There are
    absolute constants $C,K$ such that for representations $F$ (with a term) and $G$ of the
    same function and every $R\ge\max(\mathrm{size}(F)+2,\mathrm{size}(G))$:
    $\mathsf{Cert}[c_\ast,\ C\,R^K]\vdash\ \Rightarrow[\![F]\!]=[\![G]\!]$. -/)]
theorem two_layout_main : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (_i₀ : ι)
    (R : ℕ), (∀ x, F.eval x = G.eval x) → F.size + 2 ≤ R → G.size ≤ R →
    Derives (∅ : Set (Judgement X)) certDepth (C * R ^ K) ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨C₁, K₁, hzero⟩ := BlockProduct.two_level_zero.{u, v, v'}
  obtain ⟨C₂, K₂, hsucc⟩ := BlockProduct.two_level_succ.{u, v, v'}
  obtain ⟨C₃, K₃, hlast⟩ := BlockProduct.two_level_last.{u, v, v'}
  obtain ⟨C₄, K₄, hbud⟩ := BlockProduct.flatBudget_le.{u, v}
  /-- Step 0 (the constants): with the budget $W=C_4R^{K_4}+R\ge\mathrm{bud}(F)+
  \mathrm{size}(G)$, the total cost $C_1W^{K_1}+W\cdot C_2W^{K_2}+C_3W^{K_3}$ (level $0$, at
  most $L\le W$ steps, the last level) is at most $C\,R^K$. -/
  obtain ⟨C, K, hCK⟩ : ∃ C K : ℕ, ∀ R : ℕ, 1 ≤ R →
      C₁ * (C₄ * R ^ K₄ + R) ^ K₁ + (C₄ * R ^ K₄ + R) * (C₂ * (C₄ * R ^ K₄ + R) ^ K₂)
        + C₃ * (C₄ * R ^ K₄ + R) ^ K₃ ≤ C * R ^ K := ⟨_, _, fun R hR => by cert_bd⟩
  refine ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G i₀ R hFG hFR hGR => ?_⟩
  have hR : 1 ≤ R := by omega
  have : Nonempty ι := ⟨i₀⟩
  /-- Step 1 (prefix bases): choose a prefix basis $B_j$ of $F$ of every length, with
  denominators $\Delta_j\ne0$, matrices $M_j$, basis prefixes $p_{j,h}$ and coordinate
  expressions $C_{j,h}$. All sizes are bounded by the budget $W$. -/
  have B : (j : ℕ) → F.PrefixBasis j :=
    fun j => Classical.choice (BlockProduct.exists_prefixBasis F j)
  obtain ⟨W, hWdef⟩ : ∃ W, W = C₄ * R ^ K₄ + R := ⟨_, rfl⟩
  have hbF : F.flatBudget ≤ W := by
    have h1 := hbud F (Fintype.card_pos_iff.2 ⟨i₀⟩)
    have h2 : C₄ * (F.size + 2) ^ K₄ ≤ C₄ * R ^ K₄ :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFR _)
    omega
  have hGW : G.size ≤ W := by omega
  have hW : 1 ≤ W := by omega
  /-- Step 2 (the invariant, by induction on $j\le L$): $\Rightarrow\underline{\Delta_j}\cdot
  [\![G]\!]=\sum_hC_{j,h}\cdot[\![G]\!]^{p_{j,h}}$. Level $0$: no variable is fixed and
  $\sum_hc_{0,h}=\Delta_0$. Step $j\to j+1$: for every column $k$ of $B_j$ and every
  assignment $a$ of the block $j$ of $F$, the transition test is a zero test in the layout
  of $G$ (\texttt{thm:common} for the difference representation, rewritten by the
  representation algebra as
  $\underline{\Delta_{j+1}}\cdot[\![G]\!]^{(p_{j,k},a)}=\sum_h
  \underline{(M_{j+1}D_j(a)B_j)_{hk}}\cdot[\![G]\!]^{p_{j+1,h}}$); the case split over the
  $2^{|X_j|}$ assignments of the block gives the symbolic transition
  $\underline{\Delta_{j+1}}\cdot[\![G]\!]^{p_{j,k}}=\sum_hE_{kh}\cdot[\![G]\!]^{p_{j+1,h}}$;
  multiplying the invariant by $\underline{\Delta_{j+1}}$, substituting, exchanging the two
  sums and using $\sum_kC_{j,k}\cdot E_{kh}=\underline{\Delta_j}\cdot C_{j+1,h}$ (from the
  flattened prefix identities of \texttt{lem:basis}), one cancellation of $\Delta_j\ne0$
  gives the invariant of level $j+1$. The invariant of a level is derived once and is a
  hypothesis of the next step (chain rule): the costs of the levels add up, and the
  operation depth does not depend on $j$. -/
  have hlev : ∀ j ≤ L, Derives (∅ : Set (Judgement X)) certDepth
      (C₁ * W ^ K₁ + j * (C₂ * W ^ K₂)) (BlockProduct.twoJ F G B j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact (hzero F G B ∅ W hW hbF hGW).mono_cost (by omega)
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hsucc F G B (insert (BlockProduct.twoJ F G B j) ∅) j i₀ W hW hbF hGW hFG
        (by omega) (Set.mem_insert _ _)
      refine (Derives.chain h1 h2).mono_cost ?_
      have e : (j + 1) * (C₂ * W ^ K₂) = j * (C₂ * W ^ K₂) + C₂ * W ^ K₂ := by ring
      omega
  /-- Step 3 (the last level): the restrictions $[\![G]\!]^{p_{L,h}}$ fix all variables;
  each is certifiably the constant $g(p_{L,h})=f(p_{L,h})$ (one truth table per table, then
  a closed evaluation). With the flattened prefix identities of level $L$ of $F$:
  $\underline{\Delta_L}\cdot[\![F]\!]=\sum_{i'}\underline{(u^TP_L)_{i'}}\cdot V_{L,i'}
  =\sum_h\underline{f(p_{L,h})}\cdot C_{L,h}=\underline{\Delta_L}\cdot[\![G]\!]$, and one
  cancellation of $\Delta_L\ne0$. -/
  have hfin := hlast F G B (insert (BlockProduct.twoJ F G B L) ∅) W hW hbF hGW hFG
    (Set.mem_insert _ _)
  /-- Step 4 (cost): $L\le\mathrm{bud}(F)\le W$ steps. -/
  refine (Derives.chain (hlev L le_rfl) hfin).mono_cost ?_
  have hLW : L ≤ W := F.blocks_le_flatBudget.trans hbF
  calc C₁ * W ^ K₁ + L * (C₂ * W ^ K₂) + C₃ * W ^ K₃
      ≤ C₁ * W ^ K₁ + W * (C₂ * W ^ K₂) + C₃ * W ^ K₃ :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLW) _) _
    _ ≤ C * R ^ K := by
        rw [hWdef]
        exact hCK R hR

/-- **`thm:two`, certified**: two block-product representations of the same function in two
layouts are certifiably equal. -/
@[blueprint "thm:two"
  (statement := /-- \textbf{Two-layout identity certificate} (Theorem \texttt{thm:two}).
    There is an absolute constant $K$ such that for all block-product representations $F$,
    $G$ of the same function on the same variables, in two possibly different layouts:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,(\mathrm{size}(F)+\mathrm{size}(G)+2)^K\bigr]\vdash\
      \Rightarrow[\![F]\!]=[\![G]\!].$$
    No common refinement of the two partitions is used, and the operation depth does not
    depend on the numbers of blocks. (Paper: ``when true, produce a fixed-depth
    threshold-Frege proof with polynomial overhead in their explicit sizes''. The case of a
    representation without terms, excluded by the semantic theorem, is covered: then both
    sides are certifiably $0$.) -/)]
theorem two_layout_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X] (L L' : ℕ)
    (blk : X → Fin L) (blk' : X → Fin L') (ι : Type v) (κ : Type v') [Fintype ι] [FinEnum ι]
    [Fintype κ] [FinEnum κ]
    (F : BlockProduct blk ι) (G : BlockProduct blk' κ), (∀ x, F.eval x = G.eval x) →
    Derives (∅ : Set (Judgement X)) certDepth (K * (F.size + G.size + 2) ^ K)
      ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨C₁, K₁, hempty⟩ := two_layout_empty.{u, v, v'}
  obtain ⟨C₂, K₂, hmain⟩ := two_layout_main.{u, v, v'}
  /-- Step 0 (the constant): the maximum of the constants of the two cases. -/
  refine ⟨max (max C₁ K₁) (max C₂ K₂), fun X _ _ _ L L' blk blk' ι κ _ _ _ _ F G hFG => ?_⟩
  have hR : 1 ≤ F.size + G.size + 2 := by omega
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · /-- Step 1 (no terms): $[\![F]\!]$ is the empty sum, $\sum()=\underline0$ is a closed
    evaluation, and $g\equiv0$, so $\Rightarrow[\![G]\!]=\underline0$ by
    \texttt{thm:common}. -/
    refine (hempty F G (F.size + G.size + 2) hFG hR (by omega)).mono_cost ?_
    exact Nat.mul_le_mul (le_max_of_le_left (le_max_left _ _))
      (Nat.pow_le_pow_right hR (le_max_of_le_left (le_max_right _ _)))
  · /-- Step 2 (at least one term): with prefix bases $B_j$ of $F$, the invariant
    $\Rightarrow\underline{\Delta_j}\cdot[\![G]\!]=\sum_hC_{j,h}\cdot[\![G]\!]^{p_{j,h}}$ by
    induction on $j\le L$ (transition tests as zero tests in the layout of $G$, the symbolic
    next block by a case split over the assignments of the block $j$ of $F$, one
    cancellation of $\Delta_j$ per level), then the comparison at $j=L$, where the
    restrictions of $[\![G]\!]$ are the constants $g(p_{L,h})=f(p_{L,h})$, and the
    cancellation of $\Delta_L$. -/
    refine (hmain F G i₀ (F.size + G.size + 2) hFG (by omega) (by omega)).mono_cost ?_
    exact Nat.mul_le_mul (le_max_of_le_right (le_max_left _ _))
      (Nat.pow_le_pow_right hR (le_max_of_le_right (le_max_right _ _)))

end Certified

end TC0SubExp
