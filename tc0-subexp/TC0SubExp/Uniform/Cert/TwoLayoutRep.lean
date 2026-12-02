import TC0SubExp.Uniform.Cert.TwoLayoutLin
import TC0SubExp.Uniform.Cert.Common
import TC0SubExp.Uniform.Cert.RepAlgebraB
import TC0SubExp.Uniform.Cert.Descent
import TC0SubExp.Certified.TwoLayoutRep

/-!
# The levels of the two-layout certificate, with the lists named (stage U5, parts M4)

The nine producing statements of `Certified/TwoLayoutRep.lean`: for each, the generator
`P.X.gen` (an explicit function of the data, written from the library's proof with the names of
the lemmas replaced by their realized forms), the realized statement `LRealizes.X` and the
library statement recovered (`example : type_of% @BlockProduct.X`).

* The library's `two_test` applies `thm:common` (`common_cert`) to the difference
  representation `F.transDiff (B j) (B (j + 1)) G k y` of a transition test; `common_cert`
  chooses prefix bases by the axiom of choice. Its twin `Certified.LRealizes.common_cert` takes
  the family of prefix bases as an argument, so the twins of `two_test`, `two_trans` and
  `two_level_succ` take a **family `Bd` of prefix bases of the difference representations**
  (indexed by the level `j`, the column `k` and the assignment `y`), and `[DecidableEq κ]`
  (the library gets it from `classical`). The library statements are recovered with the family
  chosen by the axiom of choice.
* The part of the generator of `two_test` that depends on `G` only (and on integers and partial
  assignments computed from `F`) is its own generator `P.tdTest.gen`, over the difference
  representation `tdRep G k₀ ρ₀ k ρ` (definitionally `F.transDiff`): its certificate is stated in
  the layout of `G` alone.
* The hypothesis `j < L` of `two_level_succ` is an argument `hj` of the generator (the
  generator reads the block `⟨j, hj⟩`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace BlockProduct

open Certified Cert CertFO Matrix

universe u v v'

/-! ### The difference representation of a test -/

/-- The difference representation `k₀ · G^{ρ₀} - ∑_h k_h · G^{ρ_h}` of a transition test, as a
function of `G`, the integers and the partial assignments. -/
@[blueprint "uni:tl-td-rep"
  (statement := /-- The difference representation
    $k_0\cdot G^{\rho_0}-\sum_{h<r}k_h\cdot G^{\rho_h}$ in the layout of $G$ (the
    representation \texttt{transDiff} of a transition test, as a function of $G$, the integers
    and the partial assignments). -/)]
def tdRep {X : Type u} {L' : ℕ} {blk' : X → Fin L'} {κ : Type v'} (G : BlockProduct blk' κ)
    {r : ℕ} (k₀ : ℤ) (ρ₀ : X → Option Bool) (k : Fin r → ℤ) (ρ : Fin r → X → Option Bool) :
    BlockProduct blk' (κ ⊕ (Σ _ : Fin r, κ)) :=
  (smul k₀ (G.restrict ρ₀)).sub (sigma fun h => smul (k h) (G.restrict (ρ h)))

@[blueprint "uni:tl-trans-diff-eq"
  (statement := /-- The difference representation of a transition test is the representation
    \texttt{tdRep} at the denominator $\Delta_{j+1}$, the mixed prefix of $p_{j,k}$ and $y$, the
    entries of the transition matrix and the prefixes of $B_{j+1}$. -/)]
theorem transDiff_eq_tdRep {X : Type u} {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (G : BlockProduct blk' κ) {j : ℕ} (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (k : Fin B.rank) (y : X → Bool) :
    F.transDiff B B' G k y = tdRep G B'.den
      (Layout.prefixAssign blk (j + 1) (Layout.mix blk j (B.pre k) y))
      (fun h => (B'.inv * (Matrix.diagonal (F.diag j y) * B.mat)) h k)
      (fun h => Layout.prefixAssign blk (j + 1) (B'.pre h)) := rfl

/-! ### Restrictions of the expression of a representation -/

namespace P

/-- The generator of `toExpr_eq_restrict_none`: congruence under no literal. -/
noncomputable def restrictNone.gen {X : Type u} [DecidableEq X] [Fintype X] [FinEnum X] {L' : ℕ}
    {blk' : X → Fin L'} {κ : Type v'} [Fintype κ] [FinEnum κ] (G : BlockProduct blk' κ)
    (ρ : X → Option Bool) : List (FStep X) :=
  Cert.L.restrictEq.gen [] G.toExpr ρ

end P

@[blueprint "uni:tl-restrict-none"
  (statement := /-- \texttt{toExpr\_eq\_restrict\_none}, with the list named: the generator
    of congruence under no literal realizes $\Rightarrow[\![G]\!]=[\![G]\!]^\rho$ for a
    partial assignment $\rho$ that fixes no variable, with the constants of the library. -/)]
theorem LRealizes.toExpr_eq_restrict_none : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L' : ℕ} {blk' : X → Fin L'} {κ : Type v'} [Fintype κ] [FinEnum κ]
    (G : BlockProduct blk' κ) (H : Set (Judgement X)) (c : ℕ) (ρ : X → Option Bool) (W : ℕ),
    1 ≤ W → 3 ≤ c → G.size ≤ W → (∀ v, ρ v = none) →
    LRealizes (P.restrictNone.gen G ρ) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq G.toExpr (G.toExpr.restrict ρ)]) :=
  ⟨_, _, fun {X} _ _ _ {L'} {blk'} {κ} _ _ G H c ρ W hW hc hG hρ => by
    have hd := G.opDepth_toExpr_le
    have h := LRealizes.restrict_eq (H := H) (c := c) (Γ := []) G.toExpr ρ
      (fun v _ b hb => by rw [hρ v] at hb; exact absurd hb (by simp))
      (Example.depthList_nil_le c) (by omega)
    refine h.mono_cost ?_
    have hs := G.size_toExpr_le
    cert_bd⟩

example : type_of% @BlockProduct.toExpr_eq_restrict_none.{u, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.toExpr_eq_restrict_none.{u, v'}
  exact ⟨C, K, fun {X} _ _ _ {L'} {blk'} {κ} _ _ G H c ρ W hW hc hG hρ =>
    (h G H c ρ W hW hc hG hρ).derives⟩

namespace P

/-- The generator of `toExpr_restrict_total`: `[[G]]^ρ = [[G^ρ]]`, the closed expression of
`G^ρ`, and the closed evaluation at the constant `g(p)`. -/
noncomputable def restrictTotal.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L' : ℕ} {blk' : X → Fin L'} {κ : Type v'} [Fintype κ] [FinEnum κ] (G : BlockProduct blk' κ)
    (ρ : X → Option Bool) (p : X → Bool) : List (FStep X) :=
  Cert.L.eqTrans.gen [] (G.toExpr.restrict ρ) (G.restrict ρ).constExpr (.const (G.eval p))
    (Cert.L.eqTrans.gen [] (G.toExpr.restrict ρ) (G.restrict ρ).toExpr (G.restrict ρ).constExpr
      (P.toExprRestrict.gen [] G ρ) (L.toExprEqConstExprCert.gen (G.restrict ρ)))
    (Cert.L.closedEq.gen [] (G.restrict ρ).constExpr (.const (G.eval p)))

end P

@[blueprint "uni:tl-restrict-total"
  (statement := /-- \texttt{toExpr\_restrict\_total}, with the list named: for a total
    assignment $p$ (as a partial assignment $\rho$), the generator (the restriction rule of the
    representation algebra, the closed expression of $G^\rho$, a closed evaluation) realizes
    $\Rightarrow[\![G]\!]^\rho=\underline{g(p)}$ with the constants of the library. -/)]
theorem LRealizes.toExpr_restrict_total : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L' : ℕ} {blk' : X → Fin L'} {κ : Type v'} [Fintype κ] [FinEnum κ]
    (G : BlockProduct blk' κ) (H : Set (Judgement X)) (c : ℕ) (ρ : X → Option Bool)
    (p : X → Bool) (W : ℕ),
    1 ≤ W → 3 ≤ c → G.size ≤ W → (∀ v, ρ v = some (p v)) →
    LRealizes (P.restrictTotal.gen G ρ p) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (G.toExpr.restrict ρ) (.const (G.eval p))]) :=
  ⟨_, _, fun {X} _ _ _ {L'} {blk'} {κ} _ _ G H c ρ p W hW hc hG hρ => by
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ c := Example.depthList_nil_le c
    have hconst : ∀ i j a b, (G.restrict ρ).tab i j a = (G.restrict ρ).tab i j b :=
      fun i j a b => by simp only [restrict_tab, hρ, Option.getD_some]
    have c1 := LRealizes.toExpr_restrict G (H := H) (c := c) (Γ := []) ρ hΓ hc
    have c2 := LRealizes.toExpr_eq_constExpr_cert (H := H) (c := c) hc (G.restrict ρ) hconst
    have hval : ∀ σ : X → Bool, (G.restrict ρ).constExpr.eval σ = G.eval p := fun σ => by
      have hv := Derives.valid (LRealizes.toExpr_eq_constExpr_cert
        (H := (∅ : Set (Judgement X))) (c := c) hc (G.restrict ρ) hconst).derives σ
      obtain ⟨Q, hQ, hQh⟩ := hv fun P hP => absurd hP List.not_mem_nil
      obtain rfl := List.mem_singleton.1 hQ
      have hQ' : (G.restrict ρ).toExpr.eval σ = (G.restrict ρ).constExpr.eval σ := hQh
      rw [← hQ', eval_toExpr, BlockProduct.eval_restrict]
      congr 1
      funext v
      simp only [Layout.override, hρ, Option.getD_some]
    have hdc := opDepth_constExpr_le (G.restrict ρ)
    have c3 := LRealizes.closed_eq (H := H) (c := c) (Γ := []) (G.restrict ρ).constExpr
      (.const (G.eval p)) (vars_constExpr _) rfl hval hΓ (by cert_od)
    refine (LRealizes.eq_trans (LRealizes.eq_trans c1 c2) c3).mono_cost ?_
    have hs := G.size_toExpr_le
    have hsr := Literals.size_restrict_le ρ G.toExpr
    have hr := G.size_restrict_le ρ
    have hrs := (G.restrict ρ).size_toExpr_le
    have hce := size_constExpr_le (G.restrict ρ)
    have hq := G.natAbs_size_eval_le p
    cert_bd⟩

example : type_of% @BlockProduct.toExpr_restrict_total.{u, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.toExpr_restrict_total.{u, v'}
  exact ⟨C, K, fun {X} _ _ _ {L'} {blk'} {κ} _ _ G H c ρ p W hW hc hG hρ =>
    (h G H c ρ p W hW hc hG hρ).derives⟩

/-! ### The transition tests -/

namespace P

/-- The generator of a transition test in the layout of `G`: the zero test of `thm:common`
for the difference representation (at the family `Bd` of its prefix bases), the rule of the
representation algebra for its expression, and `eq_of_sub_eq_zero`. -/
noncomputable def tdTest.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L' : ℕ}
    {blk' : X → Fin L'} {κ : Type v'} [Fintype κ] [FinEnum κ] [DecidableEq κ]
    (G : BlockProduct blk' κ) {r : ℕ} (k₀ : ℤ) (ρ₀ : X → Option Bool) (k : Fin r → ℤ)
    (ρ : Fin r → X → Option Bool) (Bd : (j : ℕ) → (tdRep G k₀ ρ₀ k ρ).PrefixBasis j) :
    List (FStep X) :=
  Cert.L.eqOfSubEqZero.gen [] (.mul (.const k₀) (G.toExpr.restrict ρ₀))
    (.sum ((enum (Fin r)).map fun h => .mul (.const (k h)) (G.toExpr.restrict (ρ h))))
    (Cert.L.eqTrans.gen []
      (.add (.mul (.const k₀) (G.toExpr.restrict ρ₀))
        (.neg (.sum ((enum (Fin r)).map fun h => .mul (.const (k h)) (G.toExpr.restrict (ρ h))))))
      (tdRep G k₀ ρ₀ k ρ).toExpr (.const 0)
      (Cert.L.eqSymm.gen [] (tdRep G k₀ ρ₀ k ρ).toExpr
        (.add (.mul (.const k₀) (G.toExpr.restrict ρ₀))
          (.neg (.sum ((enum (Fin r)).map fun h =>
            .mul (.const (k h)) (G.toExpr.restrict (ρ h))))))
        (P.toExprSubSigmaSmulRestrict.gen [] k₀ ρ₀ k ρ G))
      (Certified.P.commonCert.gen (tdRep G k₀ ρ₀ k ρ) Bd))

/-- The generator of `two_test`. -/
noncomputable def twoTest.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (j : ℕ) (k : Fin (B j).rank) (y : X → Bool) : List (FStep X) :=
  tdTest.gen G (B (j + 1)).den
    (Layout.prefixAssign blk (j + 1) (Layout.mix blk j ((B j).pre k) y))
    (fun h => ((B (j + 1)).inv * (Matrix.diagonal (F.diag j y) * (B j).mat)) h k)
    (fun h => Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)) (Bd j k y)

end P

@[blueprint "uni:tl-two-test"
  (statement := /-- \texttt{two\_test}, with the list named and the prefix bases of the
    difference representations as an argument: the generator realizes the transition test
    $\Rightarrow\underline{\Delta_{j+1}}\cdot[\![G]\!]^{(p_{j,k},y_j)}=\sum_h
    \underline{(M_{j+1}D_j(y)B_j)_{hk}}\cdot[\![G]\!]^{p_{j+1,h}}$ with the constants of the
    library, for every family $B$ of prefix bases of $F$ and every family $B^d$ of prefix
    bases of the difference representations. -/)]
theorem LRealizes.two_test : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (H : Set (Judgement X)) (j : ℕ) (k : Fin (B j).rank) (y : X → Bool) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) →
    LRealizes (P.twoTest.gen F G B Bd j k y) H certDepth (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.mul (.const (B (j + 1)).den) (G.toExpr.restrict
          (Layout.prefixAssign blk (j + 1) (Layout.mix blk j ((B j).pre k) y))))
        (.sum ((enum (Fin (B (j + 1)).rank)).map fun h =>
          .mul (.const (((B (j + 1)).inv * (Matrix.diagonal (F.diag j y) * (B j).mat)) h k))
            (G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))))]) := by
  obtain ⟨K₀, hcommon⟩ := Certified.LRealizes.common_cert.{u, v'}
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ _ F G B Bd H j k y W hW hF hG
      hFG => by
    have hcd : certDepth = 16 := rfl
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ certDepth := Example.depthList_nil_le _
    have hz := (hcommon X L' blk' _ (F.transDiff (B j) (B (j + 1)) G k y) (Bd j k y)
      (eval_transDiff_eq_zero F G hFG (B j) (B (j + 1)) k y)).mono_hyps (Set.empty_subset H)
    have halg := LRealizes.toExpr_sub_sigma_smul_restrict (H := H) (c := certDepth) (Γ := [])
      (B (j + 1)).den (Layout.prefixAssign blk (j + 1) (Layout.mix blk j ((B j).pre k) y))
      (fun h => ((B (j + 1)).inv * (Matrix.diagonal (F.diag j y) * (B j).mat)) h k)
      (fun h => Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)) G F.flatBudget
      (B (j + 1)).size_den_le_flatBudget
      (fun h => (B j).size_trans_le_flatBudget (B (j + 1)) y h k) hΓ (by decide)
    have hdr : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have h := LRealizes.eq_of_sub_eq_zero (LRealizes.eq_trans (LRealizes.eq_symm halg) hz)
      (by cert_od)
    refine h.mono_cost ?_
    clear h halg hz
    have htd := size_transDiff_le F G (B j) (B (j + 1)) k y
    have htde := (F.transDiff (B j) (B (j + 1)) G k y).size_toExpr_le
    have htd' := htd
    have htde' := htde
    unfold BlockProduct.transDiff at htd' htde'
    have hr : (B (j + 1)).rank ≤ F.flatBudget := by
      have := (B (j + 1)).length_enum_le_flatBudget
      rwa [length_enum, Fintype.card_fin] at this
    have hcard : Fintype.card (Fin (B (j + 1)).rank) ≤ F.flatBudget := by
      rw [Fintype.card_fin]
      exact hr
    have hlen := (B (j + 1)).length_enum_le_flatBudget
    have hΔ := (B (j + 1)).size_den_le_flatBudget
    have hkW := fun h => (B j).size_trans_le_flatBudget (B (j + 1)) y h k
    have hs := G.size_toExpr_le
    have hsr : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).size ≤ G.toExpr.size :=
      fun ρ => Literals.size_restrict_le ρ _
    cert_bd⟩

/-- The library statement, recovered with the prefix bases of the difference representations
chosen by the axiom of choice. -/
example : type_of% @BlockProduct.two_test.{u, v, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_test.{u, v, v'}
  exact ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H j k y W hW hF hG hFG => by
    classical
    exact (h F G B (fun j k y j' => Classical.choice (exists_prefixBasis _ j')) H j k y W hW hF
      hG hFG).derives⟩

/-! ### The symbolic transitions and the coordinate identities -/

namespace P

/-- The generator of `two_trans`: the case split over the assignments of the block `j` of
`F`, the transition test of every assignment in its case. -/
noncomputable def twoTrans.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (j : ℕ) (hj : j < L) (k : Fin (B j).rank) : List (FStep X) :=
  Lin.L.twoTransCases.gen (Layout.blockVars blk ⟨j, hj⟩) (enum (Fin (B (j + 1)).rank))
    (B (j + 1)).den (G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre k)))
    (fun a v => if blk v = ⟨j, hj⟩ then some (a v) else none)
    (fun h => G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))
    (fun h => F.transTab hj (B j) (B (j + 1)) k h)
    (fun a h => ((B (j + 1)).inv * (Matrix.diagonal (F.diag j a) * (B j).mat)) h k)
    (fun a => twoTest.gen F G B Bd j k a)

end P

@[blueprint "uni:tl-two-trans"
  (statement := /-- \texttt{two\_trans}, with the list named: the generator (the case split
    over the assignments of the block $j$, a transition test in each case) realizes the
    symbolic transition $\Rightarrow\underline{\Delta_{j+1}}\cdot[\![G]\!]^{p_{j,k}}=\sum_h
    E_{kh}\cdot[\![G]\!]^{p_{j+1,h}}$ with the constants of the library, for all families
    $B$, $B^d$ of prefix bases. -/)]
theorem LRealizes.two_trans : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (H : Set (Judgement X)) (j : ℕ) (hj : j < L) (k : Fin (B j).rank) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) →
    LRealizes (P.twoTrans.gen F G B Bd j hj k) H certDepth (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.mul (.const (B (j + 1)).den)
          (G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre k))))
        (.sum ((enum (Fin (B (j + 1)).rank)).map fun h =>
          .mul (F.transTab hj (B j) (B (j + 1)) k h)
            (G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))))]) := by
  obtain ⟨C₁, K₁, hcases⟩ := Lin.LRealizes.two_trans_cases.{u, 0}
  obtain ⟨C₂, K₂, htest⟩ := LRealizes.two_test.{u, v, v'}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b * (b + 2) + (4 * b + 1) + C₂ * b ^ K₂ ≤ Cw * b ^ Kw := ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ _ F G B Bd H j hj k W hW hF hG
      hFG => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hsG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).size ≤ Cw * W ^ Kw := fun ρ => by
      have h1 := Literals.size_restrict_le ρ G.toExpr
      have h2 := G.size_toExpr_le
      omega
    have hdG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have h := hcases H certDepth 3 (Layout.blockVars blk ⟨j, hj⟩)
      (enum (Fin (B (j + 1)).rank)) (B (j + 1)).den
      (G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre k)))
      (fun a v => if blk v = ⟨j, hj⟩ then some (a v) else none)
      (fun h => G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))
      (fun h => F.transTab hj (B j) (B (j + 1)) k h)
      (fun a h => ((B (j + 1)).inv * (Matrix.diagonal (F.diag j a) * (B j).mat)) h k)
      (Cw * W ^ Kw) (fun a => P.twoTest.gen F G B Bd j k a) (by omega) (by decide)
      ((F.two_pow_blockVars_le_flatBudget ⟨j, hj⟩).trans hbW)
      ((B (j + 1)).length_enum_le_flatBudget.trans hbW)
      ((B (j + 1)).size_den_le_flatBudget.trans hbW) (hsG _) (fun h => hsG _)
      (fun h => (F.size_transTab_le hj (B j) (B (j + 1)) k h).trans
        ((Nat.mul_le_mul hF (Nat.add_le_add_right hF 2)).trans (by omega)))
      (fun a h => ((B j).size_trans_le_flatBudget (B (j + 1)) a h k).trans hbW)
      (hdG _) (fun h => hdG _) (fun h => Nat.zero_le _)
      (fun a v b hb => by
        split_ifs at hb with hv
        exact ⟨(Layout.mem_blockVars blk ⟨j, hj⟩ v).2 hv, (Option.some.inj hb).symm⟩)
      (fun h => List.Subset.refl _)
      (fun a σ h hσ => by
        rw [eval_transTab, F.diag_congr fun v hv =>
          hσ v ((Layout.mem_blockVars blk ⟨j, hj⟩ v).2 (Fin.ext hv))])
      (fun a => by
        rw [Expr.restrict_restrict, prefixAssign_or_block blk hj]
        exact (htest F G B Bd H j k a W hW hF hG hFG).mono_cost (by omega))
    refine h.mono_cost ?_
    clear h
    cert_bd⟩

example : type_of% @BlockProduct.two_trans.{u, v, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_trans.{u, v, v'}
  exact ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H j hj k W hW hF hG
    hFG => by
    classical
    exact (h F G B (fun j k y j' => Classical.choice (exists_prefixBasis _ j')) H j hj k W hW
      hF hG hFG).derives⟩

namespace P

/-- The generator of `two_coord_tt`: one truth-table equation on the block `j`. -/
noncomputable def coordTt.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L)
    (h : Fin (B (j + 1)).rank) (i : ι) : List (FStep X) :=
  Cert.L.ttEq.gen (Layout.blockVars blk ⟨j, hj⟩)
    (.sum ((enum (Fin (B j).rank)).map fun k =>
      .mul (F.transTab hj (B j) (B (j + 1)) k h) (.const ((B j).inv k i))))
    (.sum ((enum ι).map fun i' =>
      .mul (.mul (.const ((B (j + 1)).inv h i')) (F.tabExpr i' ⟨j, hj⟩))
        (.const ((B j).proj i' i))))

end P

@[blueprint "uni:tl-two-coord-tt"
  (statement := /-- \texttt{two\_coord\_tt}, with the list named: one truth-table equation on
    the variables of the block $j$, with the constants of the library. -/)]
theorem LRealizes.two_coord_tt : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (c j : ℕ)
    (hj : j < L) (h : Fin (B (j + 1)).rank) (i : ι) (W : ℕ),
    1 ≤ W → 3 ≤ c → F.flatBudget ≤ W →
    LRealizes (P.coordTt.gen F B j hj h i) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.sum ((enum (Fin (B j).rank)).map fun k =>
          .mul (F.transTab hj (B j) (B (j + 1)) k h) (.const ((B j).inv k i))))
        (.sum ((enum ι).map fun i' =>
          .mul (.mul (.const ((B (j + 1)).inv h i')) (F.tabExpr i' ⟨j, hj⟩))
            (.const ((B j).proj i' i))))]) :=
  ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B H c j hj h i W hW hc hF => by
    have hl := F.length_enum_le_flatBudget
    have hr := (B j).length_enum_le_flatBudget
    have hM := fun k => (B j).size_inv_le_flatBudget k i
    have hM' := (B (j + 1)).size_inv_le_flatBudget h
    have hP := fun i' => (B j).size_proj_le_flatBudget i' i
    have hT : ∀ i', (F.tabExpr i' ⟨j, hj⟩).size ≤ F.flatBudget :=
      fun i' => F.size_tabExpr_le_flatBudget i' _
    have hE := fun k => F.size_transTab_le hj (B j) (B (j + 1)) k h
    have h2 := F.two_pow_blockVars_le_flatBudget ⟨j, hj⟩
    have hdT : ∀ i', (F.tabExpr i' ⟨j, hj⟩).opDepth ≤ 0 := fun _ => le_rfl
    have hdE : ∀ k, (F.transTab hj (B j) (B (j + 1)) k h).opDepth ≤ 0 := fun _ => le_rfl
    have htt := LRealizes.tt_eq (H := H) (c := c) (Layout.blockVars blk ⟨j, hj⟩)
      (.sum ((enum (Fin (B j).rank)).map fun k =>
        .mul (F.transTab hj (B j) (B (j + 1)) k h) (.const ((B j).inv k i))))
      (.sum ((enum ι).map fun i' =>
        .mul (.mul (.const ((B (j + 1)).inv h i')) (F.tabExpr i' ⟨j, hj⟩))
          (.const ((B j).proj i' i))))
      (Lin.varsList_map_subset _ _ _ fun k => by simp [Expr.vars, vars_transTab])
      (Lin.varsList_map_subset _ _ _ fun i' => by simp [Expr.vars, vars_tabExpr])
      (fun σ => by
        rw [Lin.eval_sum_map, Lin.eval_sum_map]
        simp only [Expr.eval, eval_tabExpr, eval_transTab]
        exact (B j).trans_mul_inv (B (j + 1)) hj σ h i)
      (by cert_od)
    refine htt.mono_cost ?_
    cert_bd⟩

example : type_of% @BlockProduct.two_coord_tt.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_coord_tt.{u, v}
  exact ⟨C, K, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B H c j hj h' i W hW hc hF =>
    (h F B H c j hj h' i W hW hc hF).derives⟩

namespace P

/-- The generator of `two_coord`: the coordinate step of `TwoLayoutLin` on the recurrences,
the flattened prefix identities of level `j` and the truth tables of `two_coord_tt`. -/
noncomputable def twoCoord.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L) (i₀ : ι)
    (h : Fin (B (j + 1)).rank) : List (FStep X) :=
  Lin.L.twoCoordStep.gen (enum ι) (enum (Fin (B j).rank)) i₀ (B j).den (B j).proj
    (fun k i => (B j).inv k i) (fun i => (B (j + 1)).inv h i) (F.vecExpr j)
    (F.vecExpr (j + 1)) (fun i => F.tabExpr i ⟨j, hj⟩)
    (fun k => F.transTab hj (B j) (B (j + 1)) k h) (fun i => P.flatRec.gen F hj i)
    (fun i => P.flatLine.gen F B j i) (fun i => coordTt.gen F B j hj h i)

end P

@[blueprint "uni:tl-two-coord"
  (statement := /-- \texttt{two\_coord}, with the list named: the generator realizes the
    coordinate identity $\Rightarrow\sum_kC_{j,k}\cdot E_{kh}=\underline{\Delta_j}\cdot
    C_{j+1,h}$ with the constants of the library. -/)]
theorem LRealizes.two_coord : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (c j : ℕ)
    (hj : j < L) (i₀ : ι) (h : Fin (B (j + 1)).rank) (W : ℕ),
    1 ≤ W → 6 ≤ c → F.flatBudget ≤ W →
    LRealizes (P.twoCoord.gen F B j hj i₀ h) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.sum ((enum (Fin (B j).rank)).map fun k =>
          .mul (F.coordExpr (B j) k) (F.transTab hj (B j) (B (j + 1)) k h)))
        (.mul (.const (B j).den) (F.coordExpr (B (j + 1)) h))]) := by
  obtain ⟨C₁, K₁, hstep⟩ := Lin.LRealizes.two_coord_step.{u, v, 0}
  obtain ⟨C₂, K₂, hline⟩ := LRealizes.flat_line.{u, v}
  obtain ⟨C₃, K₃, htt⟩ := LRealizes.two_coord_tt.{u, v}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b * (b + 2) + (4 * b + 3) + C₂ * b ^ K₂ + C₃ * b ^ K₃ ≤ Cw * b ^ Kw :=
    ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B H c j hj i₀ h W hW hc hF => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hst := hstep H c (enum ι) (enum (Fin (B j).rank)) i₀ (B j).den (B j).proj
      (fun k i => (B j).inv k i) (fun i => (B (j + 1)).inv h i) (F.vecExpr j)
      (F.vecExpr (j + 1)) (fun i => F.tabExpr i ⟨j, hj⟩)
      (fun k => F.transTab hj (B j) (B (j + 1)) k h) (Cw * W ^ Kw)
      (fun i => P.flatRec.gen F hj i) (fun i => P.flatLine.gen F B j i)
      (fun i => P.coordTt.gen F B j hj h i) (by omega) hc
      (F.length_enum_le_flatBudget.trans hbW) ((B j).length_enum_le_flatBudget.trans hbW)
      ((B j).size_den_le_flatBudget.trans hbW)
      (fun i i' => ((B j).size_proj_le_flatBudget i i').trans hbW)
      (fun k i => ((B j).size_inv_le_flatBudget k i).trans hbW)
      (fun i => ((B (j + 1)).size_inv_le_flatBudget h i).trans hbW)
      (fun i => (F.size_vecExpr_le_flatBudget j i).trans hbW)
      (fun i => (F.size_vecExpr_le_flatBudget (j + 1) i).trans hbW)
      (fun i => (F.size_tabExpr_le_flatBudget i ⟨j, hj⟩).trans hbW)
      (fun k => (F.size_transTab_le hj (B j) (B (j + 1)) k h).trans
        ((Nat.mul_le_mul hF (Nat.add_le_add_right hF 2)).trans (by omega)))
      (F.opDepth_vecExpr_le j) (F.opDepth_vecExpr_le (j + 1)) (fun _ => le_rfl)
      (fun _ => le_rfl)
      (fun i => (LRealizes.flat_rec F hj i H (by omega)).mono_cost (by
        have := F.size_vecExpr_le_flatBudget j i
        have := F.size_tabExpr_le_flatBudget i ⟨j, hj⟩
        omega))
      (fun i => ((hline F B j hj.le i).mono_hyps (Set.empty_subset H)).mono hc
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF _)).trans (by omega)))
      (fun i => (htt F B H c j hj h i W hW (by omega) hF).mono_cost (by omega))
    refine hst.mono_cost ?_
    clear hst
    cert_bd⟩

example : type_of% @BlockProduct.two_coord.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_coord.{u, v}
  exact ⟨C, K, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B H c j hj i₀ h' W hW hc hF =>
    (h F B H c j hj i₀ h' W hW hc hF).derives⟩

/-! ### The levels -/

namespace P

/-- The generator of `two_level_succ`: the step of `TwoLayoutLin` on the symbolic
transitions and the coordinate identities. -/
noncomputable def levelSucc.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (j : ℕ) (hj : j < L) (i₀ : ι) : List (FStep X) :=
  Lin.L.twoStep.gen (enum (Fin (B j).rank)) (enum (Fin (B (j + 1)).rank))
    (B j).den (B (j + 1)).den G.toExpr (fun k => F.coordExpr (B j) k)
    (fun k => G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre k)))
    (fun h => F.coordExpr (B (j + 1)) h)
    (fun h => G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))
    (fun k h => F.transTab hj (B j) (B (j + 1)) k h)
    (fun k => twoTrans.gen F G B Bd j hj k) (fun h => twoCoord.gen F B j hj i₀ h)

end P

@[blueprint "uni:tl-two-level-succ"
  (statement := /-- \texttt{two\_level\_succ}, with the list named: if the invariant of level
    $j<L$ is a hypothesis, the generator (the step of \texttt{TwoLayoutLin} on the symbolic
    transitions and the coordinate identities) realizes the invariant of level $j+1$ with the
    constants of the library, for all families $B$, $B^d$ of prefix bases. -/)]
theorem LRealizes.two_level_succ : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j')
    (H : Set (Judgement X)) (j : ℕ) (i₀ : ι) (W : ℕ) (hj : j < L),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) →
    twoJ F G B j ∈ H →
    LRealizes (P.levelSucc.gen F G B Bd j hj i₀) H certDepth (C * W ^ K) (twoJ F G B (j + 1)) := by
  obtain ⟨C₁, K₁, hstep⟩ := Lin.LRealizes.two_step.{u, 0, 0}
  obtain ⟨C₂, K₂, htrans⟩ := LRealizes.two_trans.{u, v, v'}
  obtain ⟨C₃, K₃, hcoord⟩ := LRealizes.two_coord.{u, v}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b * (2 * b + 3) + 1 + b * (b + 2) + (4 * b + 1) + C₂ * b ^ K₂ + C₃ * b ^ K₃
        ≤ Cw * b ^ Kw := ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ _ F G B Bd H j i₀ W hj hW hF hG
      hFG hI => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hsg : G.toExpr.size ≤ Cw * W ^ Kw := by
      have := G.size_toExpr_le
      omega
    have hsG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).size ≤ Cw * W ^ Kw :=
      fun ρ => (Literals.size_restrict_le ρ G.toExpr).trans hsg
    have hdG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have hsC : ∀ {j : ℕ} (h : Fin (B j).rank), (F.coordExpr (B j) h).size ≤ Cw * W ^ Kw :=
      fun h => (F.size_coordExpr_le _ h).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul hF
          (show 2 * F.flatBudget + 3 ≤ 2 * W + 3 by omega)) 1).trans (by omega))
    have h := hstep H certDepth 3 (enum (Fin (B j).rank)) (enum (Fin (B (j + 1)).rank))
      (B j).den (B (j + 1)).den G.toExpr (fun k => F.coordExpr (B j) k)
      (fun k => G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre k)))
      (fun h => F.coordExpr (B (j + 1)) h)
      (fun h => G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))
      (fun k h => F.transTab hj (B j) (B (j + 1)) k h) (Cw * W ^ Kw)
      (fun k => P.twoTrans.gen F G B Bd j hj k) (fun h => P.twoCoord.gen F B j hj i₀ h)
      (by omega) (by decide)
      ((B j).length_enum_le_flatBudget.trans hbW)
      ((B (j + 1)).length_enum_le_flatBudget.trans hbW)
      ((B j).size_den_le_flatBudget.trans hbW) ((B (j + 1)).size_den_le_flatBudget.trans hbW)
      hsg (fun k => hsC k) (fun k => hsG _) (fun h => hsC h) (fun h => hsG _)
      (fun k h => (F.size_transTab_le hj (B j) (B (j + 1)) k h).trans
        ((Nat.mul_le_mul hF (Nat.add_le_add_right hF 2)).trans (by omega)))
      G.opDepth_toExpr_le (fun k => F.opDepth_coordExpr_le _ k) (fun k => hdG _)
      (fun h => F.opDepth_coordExpr_le _ h) (fun h => hdG _) (fun k h => Nat.zero_le _)
      (B j).den_ne_zero hI
      (fun k => (htrans F G B Bd H j hj k W hW hF hG hFG).mono_cost (by omega))
      (fun h => (hcoord F B H certDepth j hj i₀ h W hW (by decide) hF).mono_cost (by omega))
    refine h.mono_cost ?_
    clear h
    cert_bd⟩

example : type_of% @BlockProduct.two_level_succ.{u, v, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_level_succ.{u, v, v'}
  exact ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H j i₀ W hW hF hG hFG hj
    hI => by
    classical
    exact (h F G B (fun j k y j' => Classical.choice (exists_prefixBasis _ j')) H j i₀ W hj hW
      hF hG hFG hI).derives⟩

namespace P

/-- The generator of `two_level_zero`: the base of `TwoLayoutLin` on the congruences under no
literal. -/
noncomputable def levelZero.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j) : List (FStep X) :=
  Lin.L.twoBase.gen (enum (Fin (B 0).rank)) (B 0).den G.toExpr
    (fun h => F.coordExpr (B 0) h)
    (fun h => G.toExpr.restrict (Layout.prefixAssign blk 0 ((B 0).pre h)))
    (fun h => restrictNone.gen G (Layout.prefixAssign blk 0 ((B 0).pre h)))

end P

@[blueprint "uni:tl-two-level-zero"
  (statement := /-- \texttt{two\_level\_zero}, with the list named: the generator realizes
    the invariant of level $0$ with the constants of the library. -/)]
theorem LRealizes.two_level_zero : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] [Nonempty ι] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W →
    LRealizes (P.levelZero.gen F G B) H certDepth (C * W ^ K) (twoJ F G B 0) := by
  obtain ⟨C₁, K₁, hbase⟩ := Lin.LRealizes.two_base.{u, 0}
  obtain ⟨C₂, K₂, hnone⟩ := LRealizes.toExpr_eq_restrict_none.{u, v'}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b * (2 * b + 3) + 1 + (4 * b + 1) + C₂ * b ^ K₂ ≤ Cw * b ^ Kw :=
    ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ _ F G B H W hW hF hG => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hsg : G.toExpr.size ≤ Cw * W ^ Kw := by
      have := G.size_toExpr_le
      omega
    have hdG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have h := hbase H certDepth 3 (enum (Fin (B 0).rank)) (B 0).den G.toExpr
      (fun h => F.coordExpr (B 0) h)
      (fun h => G.toExpr.restrict (Layout.prefixAssign blk 0 ((B 0).pre h))) (Cw * W ^ Kw)
      (fun h => P.restrictNone.gen G (Layout.prefixAssign blk 0 ((B 0).pre h)))
      (by omega) (by decide) ((B 0).length_enum_le_flatBudget.trans hbW)
      ((B 0).size_den_le_flatBudget.trans hbW) hsg
      (fun h => (F.size_coordExpr_le _ h).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul hF
          (show 2 * F.flatBudget + 3 ≤ 2 * W + 3 by omega)) 1).trans (by omega)))
      (fun h => (Literals.size_restrict_le _ G.toExpr).trans hsg) G.opDepth_toExpr_le
      (fun h => F.opDepth_coordExpr_le _ h) (fun h => hdG _)
      (fun h => F.vars_coordExpr_zero (B 0) h)
      (fun σ => by
        simp only [eval_coordExpr]
        exact (B 0).sum_coord_zero_enum σ)
      (fun h => (hnone G H certDepth _ W hW (by decide) hG
        (fun v => by simp [Layout.prefixAssign])).mono_cost (by omega))
    refine h.mono_cost ?_
    clear h
    cert_bd⟩

example : type_of% @BlockProduct.two_level_zero.{u, v, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_level_zero.{u, v, v'}
  exact ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ _ F G B H W hW hF hG =>
    (h F G B H W hW hF hG).derives⟩

namespace P

/-- The generator of `two_level_last`: the final step of `TwoLayoutLin` on the closed
restrictions of `[[G]]` and the flattened prefix identities of level `L`. -/
noncomputable def levelLast.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j) : List (FStep X) :=
  Lin.L.twoFinal.gen (enum ι) (enum (Fin (B L).rank)) (B L).den G.toExpr F.coeff
    (B L).proj (fun h i => (B L).inv h i) (fun h => G.eval ((B L).pre h))
    (fun i' => ((enum (Fin (B L).rank)).map fun h =>
      G.eval ((B L).pre h) * (B L).inv h i').sum)
    (F.vecExpr L) (fun h => G.toExpr.restrict (Layout.prefixAssign blk L ((B L).pre h)))
    (fun h => restrictTotal.gen G (Layout.prefixAssign blk L ((B L).pre h)) ((B L).pre h))
    (fun i => P.flatLine.gen F B L i)

end P

@[blueprint "uni:tl-two-level-last"
  (statement := /-- \texttt{two\_level\_last}, with the list named: if the invariant of level
    $L$ is a hypothesis, the generator realizes $\Rightarrow[\![F]\!]=[\![G]\!]$ with the
    constants of the library. -/)]
theorem LRealizes.two_level_last : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) →
    twoJ F G B L ∈ H →
    LRealizes (P.levelLast.gen F G B) H certDepth (C * W ^ K)
      ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨C₁, K₁, hfinal⟩ := Lin.LRealizes.two_final.{u, v, 0}
  obtain ⟨C₂, K₂, hclosed⟩ := LRealizes.toExpr_restrict_total.{u, v'}
  obtain ⟨C₃, K₃, hline⟩ := LRealizes.flat_line.{u, v}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b + (4 * b + 1) + (4 * b + 1) ^ 4 + (b * (2 * b + 5) + 1) ^ 3 + C₂ * b ^ K₂
        + C₃ * b ^ K₃ ≤ Cw * b ^ Kw := ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H W hW hF hG hFG hI => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hs := G.size_toExpr_le
    have hs' : G.toExpr.size ≤ 4 * W + 1 := by omega
    have hsg : G.toExpr.size ≤ Cw * W ^ Kw := by omega
    have hdG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have e : F.toExpr
        = .sum ((enum ι).map fun i => .mul (.const (F.coeff i)) (F.vecExpr L i)) := by
      unfold BlockProduct.toExpr
      congr 1
      exact List.map_congr_left fun i _ => F.termExpr_eq i
    rw [e]
    have hwv : ∀ i', ((enum (Fin (B L).rank)).map fun h =>
        G.eval ((B L).pre h) * (B L).inv h i').sum
        = ((enum ι).map fun i => F.coeff i * (B L).proj i i').sum := fun i' => by
      rw [(B L).coeff_proj_eq i']
      simp only [hFG]
    have hwb : ∀ i', ((enum (Fin (B L).rank)).map fun h =>
        G.eval ((B L).pre h) * (B L).inv h i').sum.natAbs.size ≤ Cw * W ^ Kw := fun i' => by
      rw [hwv i']
      exact ((B L).size_coeff_proj_le i').trans ((Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul hF
          (show 2 * F.flatBudget + 5 ≤ 2 * W + 5 by omega)) 1) 3).trans (by omega))
    have h := hfinal H certDepth 3 (enum ι) (enum (Fin (B L).rank)) (B L).den G.toExpr F.coeff
      (B L).proj (fun h i => (B L).inv h i) (fun h => G.eval ((B L).pre h))
      (fun i' => ((enum (Fin (B L).rank)).map fun h =>
        G.eval ((B L).pre h) * (B L).inv h i').sum)
      (F.vecExpr L) (fun h => G.toExpr.restrict (Layout.prefixAssign blk L ((B L).pre h)))
      (Cw * W ^ Kw)
      (fun h => P.restrictTotal.gen G (Layout.prefixAssign blk L ((B L).pre h)) ((B L).pre h))
      (fun i => P.flatLine.gen F B L i)
      (by omega) (by decide) le_rfl (F.length_enum_le_flatBudget.trans hbW)
      ((B L).length_enum_le_flatBudget.trans hbW) ((B L).size_den_le_flatBudget.trans hbW) hsg
      (fun i => (F.size_coeff_le_flatBudget i).trans hbW)
      (fun i i' => ((B L).size_proj_le_flatBudget i i').trans hbW)
      (fun h i => ((B L).size_inv_le_flatBudget h i).trans hbW)
      (fun h => (G.natAbs_size_eval_le _).trans
        ((Nat.pow_le_pow_left hs' 4).trans (by omega)))
      hwb (fun i => (F.size_vecExpr_le_flatBudget L i).trans hbW)
      (fun h => (Literals.size_restrict_le _ G.toExpr).trans hsg) G.opDepth_toExpr_le
      (F.opDepth_vecExpr_le L) (fun h => hdG _) (B L).den_ne_zero
      (fun i' => (hwv i').symm) (fun i' => rfl) hI
      (fun h => (hclosed G H certDepth _ ((B L).pre h) W hW (by decide) hG
        (fun v => by simp [Layout.prefixAssign])).mono_cost (by omega))
      (fun i => ((hline F B L le_rfl i).mono_hyps (Set.empty_subset H)).mono (by decide)
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF _)).trans (by omega)))
    refine h.mono_cost ?_
    clear h
    cert_bd⟩

example : type_of% @BlockProduct.two_level_last.{u, v, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_level_last.{u, v, v'}
  exact ⟨C, K, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H W hW hF hG hFG hI =>
    (h F G B H W hW hF hG hFG hI).derives⟩

end BlockProduct

end TC0SubExp
