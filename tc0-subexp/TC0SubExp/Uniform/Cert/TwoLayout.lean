import TC0SubExp.Uniform.Cert.TwoLayoutRep
import TC0SubExp.Certified.TwoLayout

/-!
# The two-layout certificate (`thm:two`), with the lists named (stage U5, parts M4)

The three producing statements of `Certified/TwoLayout.lean`: generators `P.X.gen`, realized
statements `LRealizes.X`, the library statements recovered.

* The library chooses prefix bases by the axiom of choice: of `F` in `two_layout_main`, of `G`
  in `two_layout_empty` (inside `common_cert`), of the difference representations of the
  transition tests (inside `common_cert`, through `two_test`). The twins take the three
  families as arguments: `B` (bases of `F`), `BG` (bases of `G`) and `Bd` (bases of the
  difference representations); the library statements are recovered with the families chosen
  by the axiom of choice.
* The levels of the induction of `two_layout_main` are one generator `P.twoLevels.gen`, total
  in the level (the step of a level `j ≥ L` is the empty list: a test, never read by the
  statement, which uses the levels `j ≤ L`).
* `two_layout_cert`: the case split of the library (`isEmpty_or_nonempty ι`) is a test on the
  enumeration of the terms; the term `i₀` of `two_layout_main` is the first term of the
  enumeration.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift BlockProduct

universe u v v'

namespace P

/-- The generator of `two_layout_empty`: the empty sum and the zero test of `G`. -/
noncomputable def twoEmpty.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L' : ℕ}
    {blk' : X → Fin L'} {κ : Type v'} [Fintype κ] [FinEnum κ] [DecidableEq κ]
    (G : BlockProduct blk' κ) (BG : (j : ℕ) → G.PrefixBasis j) : List (FStep X) :=
  Cert.L.eqTrans.gen [] (.sum []) (.const 0) G.toExpr (Cert.L.sumNil.gen [])
    (Cert.L.eqSymm.gen [] G.toExpr (.const 0) (commonCert.gen G BG))

end P

@[blueprint "uni:tl-two-layout-empty"
  (statement := /-- \texttt{two\_layout\_empty}, with the list named and the prefix bases of
    $G$ as an argument: the generator realizes $\Rightarrow[\![F]\!]=[\![G]\!]$ for a
    representation $F$ without terms, with the constants of the library. -/)]
theorem LRealizes.two_layout_empty : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [Fintype κ] [FinEnum κ] [DecidableEq κ]
    [IsEmpty ι] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (BG : (j : ℕ) → G.PrefixBasis j) (R : ℕ),
    (∀ x, F.eval x = G.eval x) → 1 ≤ R → G.size ≤ R →
    LRealizes (P.twoEmpty.gen G BG) (∅ : Set (Judgement X)) certDepth (C * R ^ K)
      ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨K₀, hcommon⟩ := LRealizes.common_cert.{u, v'}
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ _ F G BG R hFG hR hGR => by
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
    have h1 := LRealizes.sum_nil (H := (∅ : Set (Judgement X))) (c := certDepth) (Γ := [])
      (Example.depthList_nil_le _) (by decide)
    have h2 := hcommon X L' blk' κ G BG hG0
    refine (LRealizes.eq_trans h1 (LRealizes.eq_symm h2)).mono_cost ?_
    have hs := G.size_toExpr_le
    cert_bd⟩

/-- The library statement, recovered with the prefix bases of `G` chosen by the axiom of
choice. -/
example : type_of% @two_layout_empty.{u, v, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_layout_empty.{u, v, v'}
  exact ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G R hFG hR hGR => by
    classical
    exact (h F G (fun j => Classical.choice (exists_prefixBasis G j)) R hFG hR hGR).derives⟩

namespace P

/-- The levels `0, …, j` of the invariant: level `0`, then one step per level (the empty list
for a level `≥ L`, never used). -/
noncomputable def twoLevels.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (i₀ : ι) : ℕ → List (FStep X)
  | 0 => BlockProduct.P.levelZero.gen F G B
  | j + 1 => twoLevels.gen F G B Bd i₀ j ++
      (if hj : j < L then BlockProduct.P.levelSucc.gen F G B Bd j hj i₀ else [])

/-- The generator of `two_layout_main`: the levels `0, …, L` and the last level. -/
noncomputable def twoMain.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (i₀ : ι) : List (FStep X) :=
  twoLevels.gen F G B Bd i₀ L ++ BlockProduct.P.levelLast.gen F G B

end P

@[blueprint "uni:tl-two-layout-main"
  (statement := /-- \texttt{two\_layout\_main}, with the list named and the prefix bases as
    arguments: the generator (the levels $0,\dots,L$ of the invariant, chained, and the last
    level) realizes $\Rightarrow[\![F]\!]=[\![G]\!]$ with the constants of the library, for all
    families $B$, $B^d$. -/)]
theorem LRealizes.two_layout_main : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (i₀ : ι) (R : ℕ), (∀ x, F.eval x = G.eval x) → F.size + 2 ≤ R → G.size ≤ R →
    LRealizes (P.twoMain.gen F G B Bd i₀) (∅ : Set (Judgement X)) certDepth (C * R ^ K)
      ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨C₁, K₁, hzero⟩ := BlockProduct.LRealizes.two_level_zero.{u, v, v'}
  obtain ⟨C₂, K₂, hsucc⟩ := BlockProduct.LRealizes.two_level_succ.{u, v, v'}
  obtain ⟨C₃, K₃, hlast⟩ := BlockProduct.LRealizes.two_level_last.{u, v, v'}
  obtain ⟨C₄, K₄, hbud⟩ := BlockProduct.flatBudget_le.{u, v}
  obtain ⟨C, K, hCK⟩ : ∃ C K : ℕ, ∀ R : ℕ, 1 ≤ R →
      C₁ * (C₄ * R ^ K₄ + R) ^ K₁ + (C₄ * R ^ K₄ + R) * (C₂ * (C₄ * R ^ K₄ + R) ^ K₂)
        + C₃ * (C₄ * R ^ K₄ + R) ^ K₃ ≤ C * R ^ K := ⟨_, _, fun R hR => by cert_bd⟩
  refine ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ _ F G B Bd i₀ R hFG hFR hGR =>
    ?_⟩
  have hR : 1 ≤ R := by omega
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = C₄ * R ^ K₄ + R := ⟨_, rfl⟩
  have hbF : F.flatBudget ≤ W := by
    have h1 := hbud F (Fintype.card_pos_iff.2 ⟨i₀⟩)
    have h2 : C₄ * (F.size + 2) ^ K₄ ≤ C₄ * R ^ K₄ :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFR _)
    omega
  have hGW : G.size ≤ W := by omega
  have hW : 1 ≤ W := by omega
  have hlev : ∀ j ≤ L, LRealizes (P.twoLevels.gen F G B Bd i₀ j) (∅ : Set (Judgement X))
      certDepth (C₁ * W ^ K₁ + j * (C₂ * W ^ K₂)) (BlockProduct.twoJ F G B j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact (hzero F G B ∅ W hW hbF hGW).mono_cost (by omega)
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hsucc F G B Bd (insert (BlockProduct.twoJ F G B j) ∅) j i₀ W (by omega) hW
        hbF hGW hFG (Set.mem_insert _ _)
      have hj' : j < L := by omega
      simp only [P.twoLevels.gen, hj', ↓reduceDIte]
      refine (LRealizes.chain h1 h2).mono_cost ?_
      have e : (j + 1) * (C₂ * W ^ K₂) = j * (C₂ * W ^ K₂) + C₂ * W ^ K₂ := by ring
      omega
  have hfin := hlast F G B (insert (BlockProduct.twoJ F G B L) ∅) W hW hbF hGW hFG
    (Set.mem_insert _ _)
  refine (LRealizes.chain (hlev L le_rfl) hfin).mono_cost ?_
  have hLW : L ≤ W := F.blocks_le_flatBudget.trans hbF
  calc C₁ * W ^ K₁ + L * (C₂ * W ^ K₂) + C₃ * W ^ K₃
      ≤ C₁ * W ^ K₁ + W * (C₂ * W ^ K₂) + C₃ * W ^ K₃ :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLW) _) _
    _ ≤ C * R ^ K := by
        rw [hWdef]
        exact hCK R hR

/-- The library statement, recovered with the prefix bases chosen by the axiom of choice. -/
example : type_of% @two_layout_main.{u, v, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_layout_main.{u, v, v'}
  exact ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G i₀ R hFG hFR hGR => by
    classical
    exact (h F G (fun j => Classical.choice (exists_prefixBasis F j))
      (fun j k y j' => Classical.choice (exists_prefixBasis _ j')) i₀ R hFG hFR hGR).derives⟩

namespace P

/-- The generator of `thm:two`: the case of a representation without terms (a test on the
enumeration of the terms), otherwise the generator of `two_layout_main` at the first term. -/
noncomputable def twoLayoutCert.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j) (BG : (j : ℕ) → G.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j') : List (FStep X) :=
  if h : enum ι = [] then twoEmpty.gen G BG else twoMain.gen F G B Bd ((enum ι).head h)

end P

@[blueprint "uni:tl-two-layout-cert"
  (statement := /-- \textbf{\texttt{thm:two}, with the list named and the prefix bases as
    arguments}: there is an absolute constant $K$ such that for all representations $F$, $G$
    of the same function in two layouts and all families $B$, $B^G$, $B^d$ of prefix bases (of
    $F$, of $G$, of the difference representations of the transition tests), the generator
    realizes $\Rightarrow[\![F]\!]=[\![G]\!]$ with the cost
    $K(\mathrm{size}(F)+\mathrm{size}(G)+2)^K$. -/)]
theorem LRealizes.two_layout_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X]
    [DecidableEq X] (L L' : ℕ)
    (blk : X → Fin L) (blk' : X → Fin L') (ι : Type v) (κ : Type v') [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ]
    (F : BlockProduct blk ι) (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (BG : (j : ℕ) → G.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j'),
    (∀ x, F.eval x = G.eval x) →
    LRealizes (P.twoLayoutCert.gen F G B BG Bd) (∅ : Set (Judgement X)) certDepth
      (K * (F.size + G.size + 2) ^ K) ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨C₁, K₁, hempty⟩ := LRealizes.two_layout_empty.{u, v, v'}
  obtain ⟨C₂, K₂, hmain⟩ := LRealizes.two_layout_main.{u, v, v'}
  refine ⟨max (max C₁ K₁) (max C₂ K₂), fun X _ _ _ L L' blk blk' ι κ _ _ _ _ _ _ F G B BG Bd
    hFG => ?_⟩
  have hR : 1 ≤ F.size + G.size + 2 := by omega
  unfold P.twoLayoutCert.gen
  by_cases he : enum ι = []
  · have : IsEmpty ι := ⟨fun i => by simpa [he] using mem_enum i⟩
    rw [dite_eq_left_of_eq_true (eq_true he)]
    refine (hempty F G BG (F.size + G.size + 2) hFG hR (by omega)).mono_cost ?_
    exact Nat.mul_le_mul (le_max_of_le_left (le_max_left _ _))
      (Nat.pow_le_pow_right hR (le_max_of_le_left (le_max_right _ _)))
  · rw [dite_eq_right_of_eq_false (eq_false he)]
    refine (hmain F G B Bd _ (F.size + G.size + 2) hFG (by omega) (by omega)).mono_cost ?_
    exact Nat.mul_le_mul (le_max_of_le_right (le_max_left _ _))
      (Nat.pow_le_pow_right hR (le_max_of_le_right (le_max_right _ _)))

/-- **`thm:two`, recovered**: the library statement, with the three families of prefix bases
chosen by the axiom of choice. -/
example : type_of% @two_layout_cert.{u, v, v'} := by
  obtain ⟨K, h⟩ := LRealizes.two_layout_cert.{u, v, v'}
  exact ⟨K, fun X _ _ _ L L' blk blk' ι κ _ _ _ _ F G hFG => by
    classical
    exact (h X L L' blk blk' ι κ F G (fun j => Classical.choice (exists_prefixBasis F j))
      (fun j => Classical.choice (exists_prefixBasis G j))
      (fun j k y j' => Classical.choice (exists_prefixBasis _ j')) hFG).derives⟩

end Certified

end TC0SubExp
