import TC0SubExp.Uniform.Cert.CommonFlat
import TC0SubExp.Certified.Common

/-!
# Prefix bases and the common-layout certificate, with the lists named (stage U5, parts M)

The two producing statements of `Certified/Common.lean` as packs `P.X.pack` whose witness is
the generator `P.X.gen`, the realized statements `LRealizes.X`, and the library statements
recovered (`example : type_of% @Certified.X`).

* `basis_cert` (`lem:basis`): the generator of `flat_levels` on the generator of
  `stated_of_flat`, for every family of prefix bases `B` (an argument, as in the library).
* `common_cert` (`thm:common`): the library chooses a prefix basis of every length by the axiom
  of choice (`Classical.choice (exists_prefixBasis F j)`). The twin `LRealizes.common_cert`
  takes the family `B` as an argument (and `[DecidableEq ι]`, which the library gets from
  `classical`); its generator is the empty sum for a representation without terms (a test on
  the enumeration, not a choice), otherwise the generator of `flat_levels` at the level `L` on
  the zero test (`Lin.common_zero`). The library statement is recovered with the chosen
  family; the certificate (`CommonCert.lean`) is stated at the computed family
  `prefixBasisOf`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift BlockProduct

universe u v

namespace P

/-- `Certified.basis_cert`. -/
noncomputable def basisCert.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
      {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → ℕ → ι → List (FStep X) //
    ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X] (L : ℕ)
      (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι), j ≤ L →
      LRealizes (σ F B j i) (∅ : Set (Judgement X)) certDepth (K * (F.size + 2) ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
          (.sum ((List.finRange (B j).rank).map fun h =>
            .mul (.const ((B j).mat i h)) (F.coordExpr (B j) h)))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hlev⟩ := LRealizes.flat_levels.{u, v}
    obtain ⟨C₂, K₂, hst⟩ := LRealizes.stated_of_flat.{u, v}
    obtain ⟨C₃, K₃, hbud⟩ := BlockProduct.flatBudget_le.{u, v}
    obtain ⟨C, K, hCK⟩ : ∃ C K : ℕ, ∀ R b : ℕ, 1 ≤ R → b ≤ C₃ * R ^ K₃ →
        C₁ * b ^ K₁ + C₂ * b ^ K₂ ≤ C * R ^ K := ⟨_, _, fun R b hR hb => by cert_bd⟩
    exact ⟨max C K, fun X _ _ _ L blk ι _ _ _ F B j i hj => by
      have hline := hst F B j (∅ ∪ {J' | J' ∈ (enum ι).map (BlockProduct.flatJ F B j)}) i
        (Or.inr (List.mem_map.2 ⟨i, mem_enum i, rfl⟩))
      have hall := hlev F B j hj _ _ _ hline
      have hR : 1 ≤ F.size + 2 := by omega
      exact hall.mono (show 6 ≤ certDepth by decide)
        ((hCK _ _ hR (hbud F (Fintype.card_pos_iff.2 ⟨i⟩))).trans (Bd.final C K hR))⟩⟩

/-- The generator of `basis_cert`: the generator of `flat_levels` on the generator of
`stated_of_flat`. -/
noncomputable def basisCert.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι) :
    List (FStep X) :=
  basisCert.pack.1 F B j i

end P

@[blueprint "uni:common-basis-cert"
  (statement := /-- \textbf{\texttt{lem:basis}, with the list named}: there is an absolute
    constant $K$ such that for every representation $F$, every family of prefix bases
    $(B_j)_j$, every $j\le L$ and every term $i$, the generator (the flattened identities of
    the levels $0,\dots,j$, then the line $(j,i)$ and the composition of the two constant
    linear combinations) realizes the conclusion of \texttt{Certified.basis\_cert} with the
    cost $K(\mathrm{size}(F)+2)^K$. -/)]
theorem LRealizes.basis_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X]
    (L : ℕ) (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι), j ≤ L →
    LRealizes (P.basisCert.gen F B j i) (∅ : Set (Judgement X)) certDepth
      (K * (F.size + 2) ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
        (.sum ((List.finRange (B j).rank).map fun h =>
          .mul (.const ((B j).mat i h)) (F.coordExpr (B j) h)))]) :=
  P.basisCert.pack.2

example : type_of% @Certified.basis_cert.{u, v} := by
  obtain ⟨K, h⟩ := LRealizes.basis_cert.{u, v}
  exact ⟨K, fun X _ _ _ L blk ι _ _ _ F B j i hj => (h X L blk ι F B j i hj).derives⟩

namespace P

/-- The generator of `common_cert` for a representation with terms: the generator of
`flat_levels` at the level `L` on the generator of the zero test. -/
noncomputable def commonCert.genT {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) : List (FStep X) :=
  P.flatLevels.gen F B L
    ([] ⟹ᶜ [.eq (.sum ((enum ι).map fun i => .mul (.const (F.coeff i)) (F.vecExpr L i)))
      (.const 0)])
    (Lin.L.commonZero.gen (enum ι) (B L).den F.coeff (B L).proj (F.vecExpr L)
      fun i => P.flatHyp.gen F B L i)

/-- The generator of `common_cert`: the empty sum if there is no term, the generator for a
representation with terms otherwise (a test on the enumeration of the terms). -/
noncomputable def commonCert.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) : List (FStep X) :=
  if (enum ι).isEmpty then Cert.L.sumNil.gen [] else commonCert.genT F B

/-- `Certified.common_cert`, with the family of prefix bases as an argument. -/
noncomputable def commonCert.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X]
      [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι]
      [DecidableEq ι] (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → List (FStep X) //
    ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X] (L : ℕ)
      (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j), (∀ x, F.eval x = 0) →
      LRealizes (σ F B) (∅ : Set (Judgement X)) certDepth (K * (F.size + 2) ^ K)
        ([] ⟹ᶜ [.eq F.toExpr (.const 0)])} :=
  ⟨fun F B => commonCert.gen F B, by
    obtain ⟨C₁, K₁, hlev⟩ := LRealizes.flat_levels.{u, v}
    obtain ⟨C₂, K₂, hhyp⟩ := LRealizes.flat_hyp.{u, v}
    obtain ⟨C₃, K₃, hzero⟩ := Lin.LRealizes.common_zero.{u, v}
    obtain ⟨C₄, K₄, hbud⟩ := BlockProduct.flatBudget_le.{u, v}
    obtain ⟨C, K, hCK⟩ : ∃ C K : ℕ, ∀ R b : ℕ, 1 ≤ R → b ≤ C₄ * R ^ K₄ →
        C₁ * b ^ K₁ + C₃ * (b + C₂ * b ^ K₂) ^ K₃ ≤ C * R ^ K :=
      ⟨_, _, fun R b hR hb => by cert_bd⟩
    refine ⟨max (max C K) 12, fun X _ _ _ L blk ι _ _ _ F B h0 => ?_⟩
    have hR : 1 ≤ F.size + 2 := by omega
    have hpow : 1 ≤ (F.size + 2) ^ max (max C K) 12 := Nat.one_le_pow _ _ hR
    beta_reduce
    unfold commonCert.gen
    by_cases he : enum ι = []
    · have e : F.toExpr = .sum [] := by
        unfold BlockProduct.toExpr
        rw [he]
        rfl
      rw [e, he]
      simp only [List.isEmpty_nil, ↓reduceIte]
      refine (LRealizes.sum_nil (Example.depthList_nil_le _) (by decide)).mono_cost ?_
      calc Atom.sizeList ([] : List (Atom X)) + 12 = 12 * 1 := by simp
        _ ≤ max (max C K) 12 * (F.size + 2) ^ max (max C K) 12 :=
          Nat.mul_le_mul (le_max_right _ _) hpow
    · obtain ⟨i₀, -⟩ := List.exists_mem_of_ne_nil _ he
      have hne : (enum ι).isEmpty = false := List.isEmpty_eq_false_iff.2 he
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have e : F.toExpr
          = .sum ((enum ι).map fun i => .mul (.const (F.coeff i)) (F.vecExpr L i)) := by
        unfold BlockProduct.toExpr
        congr 1
        exact List.map_congr_left fun i _ => F.termExpr_eq i
      rw [e]
      have hb1 : F.flatBudget ≤ F.flatBudget + C₂ * F.flatBudget ^ K₂ := Nat.le_add_right _ _
      have hz := hzero (∅ ∪ {J' | J' ∈ (enum ι).map (BlockProduct.flatJ F B L)}) 6 (enum ι)
        (B L).den F.coeff (B L).proj (F.vecExpr L) (F.flatBudget + C₂ * F.flatBudget ^ K₂)
        (fun i => P.flatHyp.gen F B L i)
        (F.one_le_flatBudget.trans hb1) le_rfl (F.length_enum_le_flatBudget.trans hb1)
        ((B L).size_den_le_flatBudget.trans hb1)
        (fun i => (F.size_coeff_le_flatBudget i).trans hb1)
        (fun i i' => ((B L).size_proj_le_flatBudget i i').trans hb1)
        (fun i => (F.size_vecExpr_le_flatBudget L i).trans hb1) (F.opDepth_vecExpr_le L)
        (B L).den_ne_zero ((B L).coeff_proj_eq_zero h0)
        (fun i => (hhyp F B L _ i (Or.inr (List.mem_map.2 ⟨i, mem_enum i, rfl⟩))).mono_cost
          (Nat.le_add_left _ _))
      have hall := hlev F B L le_rfl _ _ _ hz
      refine hall.mono (by decide) ?_
      calc C₁ * F.flatBudget ^ K₁ + C₃ * (F.flatBudget + C₂ * F.flatBudget ^ K₂) ^ K₃
          ≤ C * (F.size + 2) ^ K := hCK _ _ hR (hbud F (Fintype.card_pos_iff.2 ⟨i₀⟩))
        _ ≤ max C K * (F.size + 2) ^ max C K := Bd.final C K hR
        _ ≤ max (max C K) 12 * (F.size + 2) ^ max (max C K) 12 :=
          Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hR (le_max_left _ _))⟩

end P

@[blueprint "uni:common-common-cert"
  (statement := /-- \textbf{\texttt{thm:common}, with the list named and the prefix bases as
    an argument}: there is an absolute constant $K$ such that for every representation $F$
    with $f\equiv0$ and every family of prefix bases $(B_j)_j$, the generator (the empty sum
    if $F$ has no term; otherwise the flattened identities of all levels and the zero test)
    realizes $\Rightarrow[\![F]\!]=\underline0$ with the cost $K(\mathrm{size}(F)+2)^K$. -/)]
theorem LRealizes.common_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X]
    (L : ℕ) (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j), (∀ x, F.eval x = 0) →
    LRealizes (P.commonCert.gen F B) (∅ : Set (Judgement X)) certDepth (K * (F.size + 2) ^ K)
      ([] ⟹ᶜ [.eq F.toExpr (.const 0)]) :=
  P.commonCert.pack.2

/-- The library statement, recovered with a family of prefix bases chosen by the axiom of
choice (as in the library's proof). -/
example : type_of% @Certified.common_cert.{u, v} := by
  obtain ⟨K, h⟩ := LRealizes.common_cert.{u, v}
  exact ⟨K, fun X _ _ _ L blk ι _ _ F h0 => by
    classical
    exact (h X L blk ι F (fun j => Classical.choice (BlockProduct.exists_prefixBasis F j))
      h0).derives⟩

end Certified

end TC0SubExp
