import TC0SubExp.Uniform.Cert.RepAlgebraA

/-!
# The representation algebra with its lists named, part B (stage U5, parts M2)

Every producing statement of `Certified/RepAlgebra.lean` as a pack `X.pack` whose witness is
the generator `X.gen` of a list of flat first-order steps, and whose property is the library's
statement with `Derives` replaced by `LRealizes`; the realized statement is `LRealizes.X`, and
the library's statement is recovered from it (`example : type_of% @X`).

Names: `Certified.x_y` ↦ `Certified.LRealizes.x_y` with generator `Certified.L.xY.gen`;
`BlockProduct.x_y` ↦ `BlockProduct.LRealizes.x_y` with generator `BlockProduct.P.xY.gen` (the
namespace `L` would clash with the number `L` of blocks). The packs are the library's proofs
with the names of the callees replaced by their realized forms. The statements of the sum rules
take `[DecidableEq X]` (the generator of a permutation decides equality of first-order forms);
the library's statements are recovered with `classical`.

Part A: the sums over enumerations, restriction, sums, scalar multiples, negatives,
differences and finite sums. Part B (`RepAlgebraB.lean`): sums of restrictions, linear
combinations of restrictions, reindexing and products.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Cert CertFO

/-- Closes side goals on operation depths (the macro of `Certified/RepAlgebra.lean`). -/
local macro "depth_tac" : tactic =>
  `(tactic| ((try simp only [Atom.depthList, Atom.depth, Expr.opDepth, Expr.opDepthList,
      Expr.opDepthList_append, List.map_append, List.map_cons, List.map_nil] at *); omega))

/-- Unfolds the sizes of the displayed judgements in a cost bound (the macro of
`Certified/RepAlgebra.lean`). -/
local macro "size_simp" : tactic =>
  `(tactic| simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
      Expr.size, Expr.sizeList, Expr.sizeList_append, List.length_append, List.length_cons,
      List.length_nil, List.length_map] at *)

namespace BlockProduct

open Certified

universe u

variable {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι κ : Type*}

section Rules

namespace P

/-- `BlockProduct.toExpr_sumRestrict`. -/
noncomputable def toExprSumRestrict.pack [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (S : Finset X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 5 ≤ c → LRealizes gπ H c
          (46000 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3)
          (Γ ⟹ᶜ
          [.eq (F.sumRestrict S).toExpr
          (.sum ((enum (S → Bool)).map fun a => (F.restrict (Layout.fix S a)).toExpr))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have h := LRealizes.toExpr_sigma (H := H) (c := c) (Γ := Γ)
      (fun a : S → Bool => F.restrict (Layout.fix S a)) hΓ hc
    refine LRealizes.mono_cost h ?_
    have hs := size_toExpr_sumRestrict_le F S
    have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
    have hF := Expr.size_pos F.toExpr
    rw [card_assign]
    change 5700 * ((F.sumRestrict S).toExpr.size + 2 ^ S.card + Atom.sizeList Γ) ^ 3 ≤ _
    have h1 : (F.sumRestrict S).toExpr.size + 2 ^ S.card + Atom.sizeList Γ ≤
        2 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) := by
      have : Atom.sizeList Γ ≤ 2 ^ S.card * Atom.sizeList Γ := Nat.le_mul_of_pos_left _ hpos
      have : 2 ^ S.card ≤ 2 ^ S.card * F.toExpr.size := Nat.le_mul_of_pos_right _ hF
      rw [Nat.mul_add]
      omega
    calc 5700 * ((F.sumRestrict S).toExpr.size + 2 ^ S.card + Atom.sizeList Γ) ^ 3
        ≤ 5700 * (2 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ))) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
      _ ≤ 46000 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3 := by
          rw [Nat.mul_pow]
          nlinarith [Nat.zero_le ((2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3)]⟩

/-- The generator of `toExpr_sumRestrict`. -/
noncomputable def toExprSumRestrict.gen [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (S : Finset X) : List (FStep X) :=
  (toExprSumRestrict.pack Γ F S).1

end P

@[blueprint "uni:rep-toexpr-sumrestrict"
  (statement := /-- The rule \texttt{toExpr\_sumRestrict} of the representation algebra, with the
      list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.toExpr_sumRestrict {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} [Fintype ι]
    [FinEnum ι] (F : BlockProduct blk ι) (S : Finset X) (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    LRealizes (P.toExprSumRestrict.gen Γ F S) H c
        (46000 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3)
        (Γ ⟹ᶜ
        [.eq (F.sumRestrict S).toExpr
        (.sum ((enum (S → Bool)).map fun a => (F.restrict (Layout.fix S a)).toExpr))]) :=
  (P.toExprSumRestrict.pack Γ F S).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_sumRestrict_syn`. -/
noncomputable def toExprSumRestrictSyn.pack [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (S : Finset X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 5 ≤ c → LRealizes gπ H c
          (47000 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3)
          (Γ ⟹ᶜ
          [.eq (F.sumRestrict S).toExpr
          (.sum ((enum (S → Bool)).map fun a => F.toExpr.restrict (Layout.fix S a)))])} :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hw]
    have hF := Expr.size_pos F.toExpr
    have t1 := LRealizes.toExpr_sumRestrict (H := H) (c := c) (Γ := Γ) F S hΓ hc
    rw [← hw] at t1
    have hd1 : Expr.opDepthList ((enum (S → Bool)).map fun a =>
        (F.restrict (Layout.fix S a)).toExpr) ≤ 3 :=
      opDepthList_map_of_le _ _ fun a _ => opDepth_toExpr_le _
    have hd2 : Expr.opDepthList ((enum (S → Bool)).map fun a =>
        F.toExpr.restrict (Layout.fix S a)) ≤ 3 :=
      opDepthList_map_of_le _ _ fun a _ => by
        rw [Literals.opDepth_restrict]
        exact F.opDepth_toExpr_le
    have t2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum (S → Bool))
      (fun a => (F.restrict (Layout.fix S a)).toExpr)
      (fun a => F.toExpr.restrict (Layout.fix S a)) _ (fun _ => 70 * w ^ 3)
      (fun a _ => (LRealizes.eq_symm
        (LRealizes.toExpr_restrict F (Layout.fix S a) hΓ (by omega))).mono_cost (by
          have h1 := Literals.size_restrict_le (Layout.fix S a) F.toExpr
          have h2 := F.size_toExpr_restrict_le (Layout.fix S a)
          rw [← hw]
          have h3 : w ≤ w ^ 3 := Nat.le_self_pow (by norm_num) w
          have h4 : 1 ≤ w ^ 3 := Nat.one_le_pow _ _ (by omega)
          omega))
      hΓ (by omega)
    refine (LRealizes.eq_trans t1 t2).mono_cost ?_
    have hs := size_toExpr_sumRestrict_le F S
    have hN1 := Certified.sizeList_map_le (enum (S → Bool))
      (fun a => (F.restrict (Layout.fix S a)).toExpr) F.toExpr.size
      fun a _ => size_toExpr_restrict_le F _
    have hN2 := Certified.sizeList_map_le (enum (S → Bool))
      (fun a => F.toExpr.restrict (Layout.fix S a)) F.toExpr.size
      fun a _ => Literals.size_restrict_le _ _
    have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, card_assign,
      Expr.size] at hN1 hN2 ⊢
    generalize Expr.sizeList ((enum (S → Bool)).map fun a =>
      (F.restrict (Layout.fix S a)).toExpr) = N1 at *
    generalize Expr.sizeList ((enum (S → Bool)).map fun a =>
      F.toExpr.restrict (Layout.fix S a)) = N2 at *
    generalize (F.sumRestrict S).toExpr.size = s at *
    generalize 2 ^ S.card = m at *
    generalize F.toExpr.size = e at *
    generalize Atom.sizeList Γ = g at *
    obtain ⟨V, hV⟩ : ∃ V, V = m * w := ⟨_, rfl⟩
    rw [← hV]
    have hmV : m ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (by omega)
    have hwV : w ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (by omega)
    have heV : m * e ≤ V := hV ▸ Nat.mul_le_mul_left _ (by omega)
    have c1 : m * (70 * w ^ 3) ≤ 70 * V ^ 3 := by
      have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      have h2 := Nat.mul_le_mul_right (w ^ 3) h1
      rw [hV, Nat.mul_pow]
      nlinarith [h2]
    have c2 := Nat.mul_le_mul (show 2 * m + 2 ≤ 4 * V by omega)
      (show 2 * (N1 + N2) + g + m + 4 ≤ 10 * V by omega)
    have h3 : V ^ 2 ≤ V ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4 : V ≤ V ^ 3 := Nat.le_self_pow (by norm_num) V
    have h5 : 1 ≤ V ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith [c1, c2, h3, h4, h5]⟩

/-- The generator of `toExpr_sumRestrict_syn`. -/
noncomputable def toExprSumRestrictSyn.gen [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (S : Finset X) : List (FStep X) :=
  (toExprSumRestrictSyn.pack Γ F S).1

end P

@[blueprint "uni:rep-toexpr-sumrestrict-syn"
  (statement := /-- The rule \texttt{toExpr\_sumRestrict\_syn} of the representation algebra, with
      the list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.toExpr_sumRestrict_syn {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (S : Finset X) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 5 ≤ c) :
    LRealizes (P.toExprSumRestrictSyn.gen Γ F S) H c
        (47000 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3)
        (Γ ⟹ᶜ
        [.eq (F.sumRestrict S).toExpr
        (.sum ((enum (S → Bool)).map fun a => F.toExpr.restrict (Layout.fix S a)))]) :=
  (P.toExprSumRestrictSyn.pack Γ F S).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_smul_restrict`. -/
noncomputable def toExprSmulRestrict.pack [Fintype ι] [FinEnum ι] (Γ : List (Atom X)) (k : ℤ)
    (F : BlockProduct blk ι) (ρ : X → Option Bool) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 6 ≤ c → LRealizes gπ H c
          (51000 * (F.toExpr.size + k.natAbs.size + Atom.sizeList Γ) ^ 3)
          (Γ ⟹ᶜ [.eq (smul k (F.restrict ρ)).toExpr (.mul (.const k) (F.toExpr.restrict ρ))])} :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + k.natAbs.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    have h1 := LRealizes.toExpr_smul (H := H) (c := c) (Γ := Γ) k (F.restrict ρ) hΓ hc
    have h2 := LRealizes.eq_symm
        (LRealizes.toExpr_restrict F (H := H) (c := c) (Γ := Γ) ρ hΓ (by omega))
    have hd1 := (F.restrict ρ).opDepth_toExpr_le
    have hd2 := Literals.opDepth_restrict ρ F.toExpr
    have hd3 := F.opDepth_toExpr_le
    have h3 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) (c := c) (Γ := Γ) (Expr.const k) hΓ
      (Nat.zero_le c)) h2 (by simp only [Expr.opDepth]; omega)
    refine (LRealizes.eq_trans h1 h3).mono_cost ?_
    have hr := Literals.size_restrict_le ρ F.toExpr
    have hr' := F.size_toExpr_restrict_le ρ
    have hs := size_toExpr_smul_le k (F.restrict ρ)
    have hn := F.card_lt_size_toExpr
    have hF := Expr.size_pos F.toExpr
    simp only [Expr.size]
    generalize (smul k (F.restrict ρ)).toExpr.size = s at *
    generalize (F.restrict ρ).toExpr.size = f' at *
    generalize (F.toExpr.restrict ρ).size = fr at *
    generalize F.toExpr.size = e at *
    generalize k.natAbs.size = pk at *
    generalize Fintype.card ι = n at *
    generalize Atom.sizeList Γ = g at *
    have hnk : n * pk ≤ W * W := Nat.mul_le_mul (by omega) (by omega)
    have b1 : 50000 * (f' + pk + g) ^ 3 ≤ 50000 * W ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have b2 : 40 * (e + g) ^ 3 ≤ 40 * W ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
    have h5 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hww : W * W = W ^ 2 := by ring
    linarith [b1, b2, h3, h4, h5, hnk]⟩

/-- The generator of `toExpr_smul_restrict`. -/
noncomputable def toExprSmulRestrict.gen [Fintype ι] [FinEnum ι] (Γ : List (Atom X)) (k : ℤ)
    (F : BlockProduct blk ι) (ρ : X → Option Bool) : List (FStep X) :=
  (toExprSmulRestrict.pack Γ k F ρ).1

end P

@[blueprint "uni:rep-toexpr-smul-restrict"
  (statement := /-- The rule \texttt{toExpr\_smul\_restrict} of the representation algebra, with the
      list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.toExpr_smul_restrict {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    [Fintype ι] [FinEnum ι] (k : ℤ) (F : BlockProduct blk ι) (ρ : X → Option Bool)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 6 ≤ c) :
    LRealizes (P.toExprSmulRestrict.gen Γ k F ρ) H c
        (51000 * (F.toExpr.size + k.natAbs.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq (smul k (F.restrict ρ)).toExpr (.mul (.const k) (F.toExpr.restrict ρ))]) :=
  (P.toExprSmulRestrict.pack Γ k F ρ).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_sigma_smul_restrict`. -/
noncomputable def toExprSigmaSmulRestrict.pack [Fintype ι] [FinEnum ι] {η : Type*} [Fintype η]
    [FinEnum η] (Γ : List (Atom X)) (k : η → ℤ) (F : BlockProduct blk ι) (ρ : η → X → Option Bool) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ} (B : ℕ),
      (∀ h, (k h).natAbs.size ≤ B) → Atom.depthList Γ ≤ c → 6 ≤ c → LRealizes gπ H c
          (57000 * ((Fintype.card η + 1) * (F.toExpr.size + B + Atom.sizeList Γ)) ^ 6)
          (Γ ⟹ᶜ
          [.eq (sigma fun h => smul (k h) (F.restrict (ρ h))).toExpr
          (.sum ((enum η).map fun h => .mul (.const (k h)) (F.toExpr.restrict (ρ h))))])} :=
  ⟨_, fun {H c} B hk hΓ hc => by
    obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + B + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hw]
    have hF := Expr.size_pos F.toExpr
    have hn := F.card_lt_size_toExpr
    have t1 := LRealizes.toExpr_sigma (H := H) (c := c) (Γ := Γ)
      (fun h => smul (k h) (F.restrict (ρ h))) hΓ (by omega)
    have hd1 : Expr.opDepthList ((enum η).map fun h =>
        (smul (k h) (F.restrict (ρ h))).toExpr) ≤ 3 :=
      opDepthList_map_of_le _ _ fun h _ => opDepth_toExpr_le _
    have hd2 : Expr.opDepthList ((enum η).map fun h =>
        Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) ≤ 4 :=
      opDepthList_map_of_le _ _ fun h _ => by
        have := F.opDepth_toExpr_le
        simp only [Expr.opDepth, Literals.opDepth_restrict]
        omega
    have t2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum η)
      (fun h => (smul (k h) (F.restrict (ρ h))).toExpr)
      (fun h => Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) _ (fun _ => 51000 * w ^ 3)
      (fun h _ => (LRealizes.toExpr_smul_restrict (k h) F (ρ h) hΓ hc).mono_cost
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hk h; omega) 3)))
      hΓ (by omega)
    refine (LRealizes.eq_trans t1 t2).mono_cost ?_
    have hs := size_toExpr_sigma fun h => smul (k h) (F.restrict (ρ h))
    have hN1 := Certified.sizeList_map_le (enum η)
      (fun h => (smul (k h) (F.restrict (ρ h))).toExpr) (w * w) fun h _ => by
        have h1 := size_toExpr_smul_le (k h) (F.restrict (ρ h))
        have h2 := F.size_toExpr_restrict_le (ρ h)
        have h3 := hk h
        have h4 : Fintype.card ι * (k h).natAbs.size ≤ F.toExpr.size * B :=
          Nat.mul_le_mul (by omega) h3
        have h5 : F.toExpr.size * (B + 1) ≤ w * w := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h5
        omega
    have hN2 := Certified.sizeList_map_le (enum η)
      (fun h => Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) (w + 3) fun h _ => by
        have h1 := Literals.size_restrict_le (ρ h) F.toExpr
        have h3 := hk h
        simp only [Expr.size]
        omega
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, Expr.size]
      at hN1 hN2 ⊢
    generalize Expr.sizeList ((enum η).map fun h =>
      (smul (k h) (F.restrict (ρ h))).toExpr) = N1 at *
    generalize Expr.sizeList ((enum η).map fun h =>
      Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) = N2 at *
    generalize (sigma fun h => smul (k h) (F.restrict (ρ h))).toExpr.size = s at *
    generalize Fintype.card η = m at *
    generalize F.toExpr.size = e at *
    generalize Atom.sizeList Γ = g at *
    obtain ⟨V, hV⟩ : ∃ V, V = (m + 1) * w := ⟨_, rfl⟩
    rw [← hV]
    have hw1 : 1 ≤ w := by omega
    have hwV : w ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (by omega)
    have hmV : m + 1 ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (by omega)
    have hmw : m * w ≤ V := hV ▸ Nat.mul_le_mul_right _ (by omega)
    have hVV : (m + 1) * (w * w) ≤ V * V := by
      calc (m + 1) * (w * w) = (m + 1) * w * w := by ring
        _ ≤ (m + 1) * w * ((m + 1) * w) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = V * V := by rw [hV]
    have hww : w ≤ w * w := Nat.le_mul_of_pos_left _ (by omega)
    have hN1V : N1 + w * w ≤ V * V := by
      have : m * (w * w) + w * w = (m + 1) * (w * w) := by ring
      omega
    have hN2V : N2 ≤ 4 * V := by
      have h1 : m * (w + 3) ≤ m * (4 * w) := Nat.mul_le_mul_left _ (by omega)
      have h2 : m * (4 * w) = 4 * (m * w) := by ring
      omega
    have c0 : 5700 * (s + m + g) ^ 3 ≤ 5700 * V ^ 6 := by
      calc 5700 * (s + m + g) ^ 3 ≤ 5700 * (V * V) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
        _ = 5700 * V ^ 6 := by ring
    have c1 : m * (51000 * w ^ 3) ≤ 51000 * V ^ 3 := by
      have h1 : m ≤ (m + 1) ^ 3 :=
        (Nat.le_succ m).trans (Nat.le_self_pow (by norm_num) (m + 1))
      have h2 := Nat.mul_le_mul_right (w ^ 3) h1
      rw [hV, Nat.mul_pow]
      linarith [h2]
    have c2 := Nat.mul_le_mul (show 2 * m + 2 ≤ 2 * V by omega)
      (show 2 * (N1 + N2) + g + m + 4 ≤ 2 * (V * V) + 14 * V by omega)
    have hV1 : 1 ≤ V := by omega
    have q1 : V ≤ V ^ 6 := Nat.le_self_pow (by norm_num) V
    have q2 : V ^ 2 ≤ V ^ 6 := Nat.pow_le_pow_right hV1 (by norm_num)
    have q3 : V ^ 3 ≤ V ^ 6 := Nat.pow_le_pow_right hV1 (by norm_num)
    have q0 : 1 ≤ V ^ 6 := Nat.one_le_pow _ _ hV1
    linarith [c0, c1, c2, q0, q1, q2, q3, hN1V, hN2V]⟩

/-- The generator of `toExpr_sigma_smul_restrict`. -/
noncomputable def toExprSigmaSmulRestrict.gen [Fintype ι] [FinEnum ι] {η : Type*} [Fintype η]
    [FinEnum η] (Γ : List (Atom X)) (k : η → ℤ) (F : BlockProduct blk ι) (ρ : η → X → Option Bool) :
    List (FStep X) :=
  (toExprSigmaSmulRestrict.pack Γ k F ρ).1

end P

@[blueprint "uni:rep-toexpr-sigma-smul-restrict"
  (statement := /-- The rule \texttt{toExpr\_sigma\_smul\_restrict} of the representation algebra,
      with the list named: under the hypotheses and with the cost of the library's rule, the
      generator realizes its judgement. -/)]
theorem LRealizes.toExpr_sigma_smul_restrict {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    [Fintype ι] [FinEnum ι] {η : Type*} [Fintype η] [FinEnum η] (k : η → ℤ) (F : BlockProduct blk ι)
    (ρ : η → X → Option Bool) (B : ℕ) (hk : ∀ h, (k h).natAbs.size ≤ B) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 6 ≤ c) :
    LRealizes (P.toExprSigmaSmulRestrict.gen Γ k F ρ) H c
        (57000 * ((Fintype.card η + 1) * (F.toExpr.size + B + Atom.sizeList Γ)) ^ 6)
        (Γ ⟹ᶜ
        [.eq (sigma fun h => smul (k h) (F.restrict (ρ h))).toExpr
        (.sum ((enum η).map fun h => .mul (.const (k h)) (F.toExpr.restrict (ρ h))))]) :=
  (P.toExprSigmaSmulRestrict.pack Γ k F ρ).2 B hk hΓ hc

namespace P

/-- `BlockProduct.toExpr_sub_sigma_smul_restrict`. -/
noncomputable def toExprSubSigmaSmulRestrict.pack [Fintype ι] [FinEnum ι] {η : Type*} [Fintype η]
    [FinEnum η] (Γ : List (Atom X)) (k₀ : ℤ) (ρ₀ : X → Option Bool) (k : η → ℤ)
    (ρ : η → X → Option Bool) (F : BlockProduct blk ι) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ} (B : ℕ),
      k₀.natAbs.size ≤ B → (∀ h, (k h).natAbs.size ≤ B) → Atom.depthList Γ ≤ c → 7 ≤ c → LRealizes
          gπ H c (540000 * ((Fintype.card η + 1) * (F.toExpr.size + B + Atom.sizeList Γ)) ^ 6)
          (Γ ⟹ᶜ
          [.eq ((smul k₀ (F.restrict ρ₀)).sub (sigma fun h => smul (k h) (F.restrict (ρ h)))).toExpr
          (.add (.mul (.const k₀) (F.toExpr.restrict ρ₀))
          (.neg (.sum ((enum η).map fun h => .mul (.const (k h)) (F.toExpr.restrict (ρ h))))))])} :=
  ⟨_, fun {H c} B hk₀ hk hΓ hc => by
    obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + B + Atom.sizeList Γ := ⟨_, rfl⟩
    have hF := Expr.size_pos F.toExpr
    have hn := F.card_lt_size_toExpr
    have hdF := F.opDepth_toExpr_le
    have a1 := LRealizes.toExpr_sub (H := H) (c := c) (Γ := Γ) (smul k₀ (F.restrict ρ₀))
      (sigma fun h => smul (k h) (F.restrict (ρ h))) hΓ (by omega)
    have a2 := LRealizes.toExpr_smul_restrict (H := H) (c := c) (Γ := Γ) k₀ F ρ₀ hΓ (by omega)
    have a3 := LRealizes.toExpr_sigma_smul_restrict (H := H) (c := c) (Γ := Γ) k F ρ B hk hΓ
        (by omega)
    have hd0 := (smul k₀ (F.restrict ρ₀)).opDepth_toExpr_le
    have hd1 := (sigma fun h => smul (k h) (F.restrict (ρ h))).opDepth_toExpr_le
    have hd2 : Expr.opDepthList ((enum η).map fun h =>
        Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) ≤ 4 :=
      opDepthList_map_of_le _ _ fun h _ => by
        simp only [Expr.opDepth, Literals.opDepth_restrict]
        omega
    have hd3 := Literals.opDepth_restrict ρ₀ F.toExpr
    have a4 := LRealizes.congr_neg a3 (by simp only [Expr.opDepth]; omega)
    have a5 := LRealizes.congr_add a2 a4 (by simp only [Expr.opDepth]; omega)
    refine (LRealizes.eq_trans a1 a5).mono_cost ?_
    have hsub := size_toExpr_sub (smul k₀ (F.restrict ρ₀))
      (sigma fun h => smul (k h) (F.restrict (ρ h)))
    have hs0 := size_toExpr_smul_le k₀ (F.restrict ρ₀)
    have hr0 := F.size_toExpr_restrict_le ρ₀
    have hrr := Literals.size_restrict_le ρ₀ F.toExpr
    have h4 : Fintype.card ι * k₀.natAbs.size ≤ F.toExpr.size * B :=
      Nat.mul_le_mul (by omega) hk₀
    have h5 : F.toExpr.size * (B + 1) ≤ w * w := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h5
    have hs := size_toExpr_sigma fun h => smul (k h) (F.restrict (ρ h))
    have hN1 := Certified.sizeList_map_le (enum η)
      (fun h => (smul (k h) (F.restrict (ρ h))).toExpr) (w * w) fun h _ => by
        have h1 := size_toExpr_smul_le (k h) (F.restrict (ρ h))
        have h2 := F.size_toExpr_restrict_le (ρ h)
        have h3 := hk h
        have h4 : Fintype.card ι * (k h).natAbs.size ≤ F.toExpr.size * B :=
          Nat.mul_le_mul (by omega) h3
        omega
    have hN2 := Certified.sizeList_map_le (enum η)
      (fun h => Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) (w + 3) fun h _ => by
        have h1 := Literals.size_restrict_le (ρ h) F.toExpr
        have h3 := hk h
        simp only [Expr.size]
        omega
    simp only [length_enum, Expr.size] at hN1 hN2 ⊢
    rw [← hw]
    generalize Expr.sizeList ((enum η).map fun h =>
      (smul (k h) (F.restrict (ρ h))).toExpr) = N1 at *
    generalize Expr.sizeList ((enum η).map fun h =>
      Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) = N2 at *
    generalize ((smul k₀ (F.restrict ρ₀)).sub
      (sigma fun h => smul (k h) (F.restrict (ρ h)))).toExpr.size = sd at *
    generalize (sigma fun h => smul (k h) (F.restrict (ρ h))).toExpr.size = s at *
    generalize (smul k₀ (F.restrict ρ₀)).toExpr.size = s0 at *
    generalize (F.restrict ρ₀).toExpr.size = f' at *
    generalize (F.toExpr.restrict ρ₀).size = fr at *
    generalize Fintype.card η = m at *
    generalize Fintype.card ι = n at *
    generalize F.toExpr.size = e at *
    generalize k₀.natAbs.size = pk at *
    generalize Atom.sizeList Γ = g at *
    obtain ⟨V, hV⟩ : ∃ V, V = (m + 1) * w := ⟨_, rfl⟩
    rw [← hV]
    have hw1 : 1 ≤ w := by omega
    have hwV : w ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (by omega)
    have hmV : m + 1 ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (by omega)
    have hmw : m * w ≤ V := hV ▸ Nat.mul_le_mul_right _ (by omega)
    have hVV : (m + 1) * (w * w) ≤ V * V := by
      calc (m + 1) * (w * w) = (m + 1) * w * w := by ring
        _ ≤ (m + 1) * w * ((m + 1) * w) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = V * V := by rw [hV]
    have hww : w ≤ w * w := Nat.le_mul_of_pos_left _ (by omega)
    have hN1V : N1 + w * w ≤ V * V := by
      have : m * (w * w) + w * w = (m + 1) * (w * w) := by ring
      omega
    have hN2V : N2 ≤ 4 * V := by
      have h1 : m * (w + 3) ≤ m * (4 * w) := Nat.mul_le_mul_left _ (by omega)
      have h2 : m * (4 * w) = 4 * (m * w) := by ring
      omega
    have c0 : 53000 * (s0 + s + g) ^ 3 ≤ 424000 * V ^ 6 := by
      calc 53000 * (s0 + s + g) ^ 3 ≤ 53000 * (2 * (V * V)) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
        _ = 424000 * V ^ 6 := by ring
    have c1 : 51000 * (e + pk + g) ^ 3 ≤ 51000 * V ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have hV1 : 1 ≤ V := by omega
    have q1 : V ≤ V ^ 6 := Nat.le_self_pow (by norm_num) V
    have q2 : V ^ 2 ≤ V ^ 6 := Nat.pow_le_pow_right hV1 (by norm_num)
    have q3 : V ^ 3 ≤ V ^ 6 := Nat.pow_le_pow_right hV1 (by norm_num)
    have q0 : 1 ≤ V ^ 6 := Nat.one_le_pow _ _ hV1
    have hVV2 : V * V = V ^ 2 := by ring
    linarith [c0, c1, q0, q1, q2, q3, hN1V, hN2V]⟩

/-- The generator of `toExpr_sub_sigma_smul_restrict`. -/
noncomputable def toExprSubSigmaSmulRestrict.gen [Fintype ι] [FinEnum ι] {η : Type*} [Fintype η]
    [FinEnum η] (Γ : List (Atom X)) (k₀ : ℤ) (ρ₀ : X → Option Bool) (k : η → ℤ)
    (ρ : η → X → Option Bool) (F : BlockProduct blk ι) : List (FStep X) :=
  (toExprSubSigmaSmulRestrict.pack Γ k₀ ρ₀ k ρ F).1

end P

@[blueprint "uni:rep-toexpr-sub-sigma-smul-restrict"
  (statement := /-- The rule \texttt{toExpr\_sub\_sigma\_smul\_restrict} of the representation
      algebra, with the list named: under the hypotheses and with the cost of the library's rule,
      the generator realizes its judgement. -/)]
theorem LRealizes.toExpr_sub_sigma_smul_restrict {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    [Fintype ι] [FinEnum ι] {η : Type*} [Fintype η] [FinEnum η] (k₀ : ℤ) (ρ₀ : X → Option Bool)
    (k : η → ℤ) (ρ : η → X → Option Bool) (F : BlockProduct blk ι) (B : ℕ)
    (hk₀ : k₀.natAbs.size ≤ B) (hk : ∀ h, (k h).natAbs.size ≤ B) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 7 ≤ c) :
    LRealizes (P.toExprSubSigmaSmulRestrict.gen Γ k₀ ρ₀ k ρ F) H c
        (540000 * ((Fintype.card η + 1) * (F.toExpr.size + B + Atom.sizeList Γ)) ^ 6)
        (Γ ⟹ᶜ
        [.eq ((smul k₀ (F.restrict ρ₀)).sub (sigma fun h => smul (k h) (F.restrict (ρ h)))).toExpr
        (.add (.mul (.const k₀) (F.toExpr.restrict ρ₀))
        (.neg (.sum ((enum η).map fun h => .mul (.const (k h)) (F.toExpr.restrict (ρ h))))))]) :=
  (P.toExprSubSigmaSmulRestrict.pack Γ k₀ ρ₀ k ρ F).2 B hk₀ hk hΓ hc

namespace P

/-- `BlockProduct.toExpr_reindex`. -/
noncomputable def toExprReindex.pack [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
    (Γ : List (Atom X)) (e : ι ≃ κ) (F : BlockProduct blk ι) (G : BlockProduct blk κ) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      (∀ i, G.termExpr (e i) = F.termExpr i) → Atom.depthList Γ ≤ c → 5 ≤ c → LRealizes gπ H c
          (2400 * (G.toExpr.size + Atom.sizeList Γ) ^ 3) (Γ ⟹ᶜ [.eq F.toExpr G.toExpr])} :=
  ⟨_, fun {H c} h hΓ hc => by
    have h1 := LRealizes.sum_enum_equiv (H := H) (c := c) (Γ := Γ) e G.termExpr (d := 2)
      (fun x => le_of_eq (opDepth_termExpr _ x)) hΓ (by omega)
    have e1 : (fun a => G.termExpr (e a)) = F.termExpr := funext h
    rw [e1] at h1
    refine LRealizes.mono_cost h1 ?_
    have hn := G.card_lt_size_toExpr
    have hN := G.size_toExpr
    obtain ⟨W, hW⟩ : ∃ W, W = G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    generalize Expr.sizeList ((enum κ).map G.termExpr) = N at *
    have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left 600
      (Nat.pow_le_pow_left (show Fintype.card κ + 1 ≤ W by omega) 2))
      (show N + Atom.sizeList Γ + 4 ≤ 4 * W by omega)
    nlinarith [b1]⟩

/-- The generator of `toExpr_reindex`. -/
noncomputable def toExprReindex.gen [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
    (Γ : List (Atom X)) (e : ι ≃ κ) (F : BlockProduct blk ι) (G : BlockProduct blk κ) : List
    (FStep X) :=
  (toExprReindex.pack Γ e F G).1

end P

@[blueprint "uni:rep-toexpr-reindex"
  (statement := /-- The rule \texttt{toExpr\_reindex} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.toExpr_reindex {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} [Fintype ι]
    [FinEnum ι] [Fintype κ] [FinEnum κ] (e : ι ≃ κ) (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (h : ∀ i, G.termExpr (e i) = F.termExpr i) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 5 ≤ c) :
    LRealizes (P.toExprReindex.gen Γ e F G) H c (2400 * (G.toExpr.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq F.toExpr G.toExpr]) :=
  (P.toExprReindex.pack Γ e F G).2 h hΓ hc

namespace P

/-- `BlockProduct.toExpr_eq_sum_of_perm`. -/
noncomputable def toExprEqSumOfPerm.pack [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (l : List ι) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      (enum ι).Perm l → Atom.depthList Γ ≤ c → 5 ≤ c → LRealizes gπ H c
          (2400 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
          (Γ ⟹ᶜ [.eq F.toExpr (.sum (l.map F.termExpr))])} :=
  ⟨_, fun {H c} hl hΓ hc => by
    have h1 := LRealizes.sum_map_perm (H := H) (c := c) (Γ := Γ) hl F.termExpr (d := 2)
      (fun i _ => le_of_eq (opDepth_termExpr _ i)) hΓ (by omega)
    refine LRealizes.mono_cost h1 ?_
    have hn := F.card_lt_size_toExpr
    have hN := F.size_toExpr
    rw [length_enum]
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    generalize Expr.sizeList ((enum ι).map F.termExpr) = N at *
    have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left 600
      (Nat.pow_le_pow_left (show Fintype.card ι + 1 ≤ W by omega) 2))
      (show N + Atom.sizeList Γ + 4 ≤ 4 * W by omega)
    nlinarith [b1]⟩

/-- The generator of `toExpr_eq_sum_of_perm`. -/
noncomputable def toExprEqSumOfPerm.gen [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (l : List ι) : List (FStep X) :=
  (toExprEqSumOfPerm.pack Γ F l).1

end P

@[blueprint "uni:rep-toexpr-eq-sum-of-perm"
  (statement := /-- The rule \texttt{toExpr\_eq\_sum\_of\_perm} of the representation algebra, with
      the list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.toExpr_eq_sum_of_perm {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) {l : List ι} (hl : (enum ι).Perm l)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    LRealizes (P.toExprEqSumOfPerm.gen Γ F l) H c (2400 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq F.toExpr (.sum (l.map F.termExpr))]) :=
  (P.toExprEqSumOfPerm.pack Γ F l).2 hl hΓ hc

namespace P

/-- `BlockProduct.termExpr_mul`. -/
noncomputable def termExprMul.pack (Γ : List (Atom X)) (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (i : ι) (i' : κ) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 4 ≤ c → LRealizes gπ H c
          (10000 * ((F.termExpr i).size + (G.termExpr i').size + Atom.sizeList Γ) ^ 3)
          (Γ ⟹ᶜ [.eq (.mul (F.termExpr i) (G.termExpr i')) ((F.mul G).termExpr (i, i'))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have hda := F.opDepthList_tabExpr i (List.finRange L)
    have hdb := G.opDepthList_tabExpr i' (List.finRange L)
    have hdt := (F.mul G).opDepthList_tabExpr (i, i') (List.finRange L)
    have hdm : Expr.opDepthList ((List.finRange L).map fun j =>
        Expr.mul (F.tabExpr i j) (G.tabExpr i' j)) ≤ 1 :=
      opDepthList_map_of_le _ _ fun _ _ => le_of_eq rfl
    have m1 := LRealizes.mul_mul_mul_comm_cert (H := H) (c := c) (Γ := Γ) (.const (F.coeff i))
      (.prod ((List.finRange L).map fun j => F.tabExpr i j)) (.const (G.coeff i'))
      (.prod ((List.finRange L).map fun j => G.tabExpr i' j)) hΓ
      (by simp only [Expr.opDepth, hda, hdb]; omega)
    have m2 := LRealizes.prod_mul_prod (H := H) (c := c) (Γ := Γ) (List.finRange L)
      (fun j => F.tabExpr i j) (fun j => G.tabExpr i' j) hΓ (by rw [hda, hdb]; omega)
    have m3 := Lists.LRealizes.weaken (Γ := Γ)
        (Example.LRealizes.prod_congr_tt (H := H) (c := c) (List.finRange L)
      (Layout.blockVars blk) (fun j => Expr.mul (F.tabExpr i j) (G.tabExpr i' j))
      (fun j => (F.mul G).tabExpr (i, i') j)
      (fun j _ => List.append_subset.2 ⟨List.Subset.refl _, List.Subset.refl _⟩)
      (fun j _ => List.Subset.refl _)
      (fun j _ σ => by
        simp only [Expr.eval]
        rw [eval_tabExpr, eval_tabExpr, eval_tabExpr]
        rfl)
      (by rw [hdt]; omega)) hΓ
    have m4 := LRealizes.closed_eq (H := H) (c := c) (Γ := Γ)
      (Expr.mul (.const (F.coeff i)) (.const (G.coeff i'))) (.const (F.coeff i * G.coeff i'))
      rfl rfl (fun _ => rfl) hΓ (by simp only [Expr.opDepth]; omega)
    have e5 := LRealizes.eq_trans (LRealizes.eq_symm m2) m3
    have e6 := LRealizes.congr_mul m4 e5 (by simp only [Expr.opDepth, hda, hdb, hdt]; omega)
    refine (LRealizes.eq_trans m1 e6).mono_cost ?_
    have hT := F.size_termExpr i
    have hT' := G.size_termExpr i'
    have hC := sizeList_map_le_add (List.finRange L) (fun j => (F.mul G).tabExpr (i, i') j)
      (fun j => F.tabExpr i j) (fun j => G.tabExpr i' j)
      fun j _ => size_tabExpr_mul_le F G (i, i') j
    have hAB := Lists.sizeList_map_op .times (List.finRange L) (fun j => F.tabExpr i j)
      (fun j => G.tabExpr i' j)
    simp only [Lists.Kind.op] at hAB
    have hn := Expr.length_le_sizeList ((List.finRange L).map fun j => F.tabExpr i j)
    rw [List.length_map] at hn
    have hS := sum_tt_cost_le (List.finRange L) (fun j => (Layout.blockVars blk j).length)
      (fun j => (Expr.mul (F.tabExpr i j) (G.tabExpr i' j)).size +
        ((F.mul G).tabExpr (i, i') j).size + 2)
      (fun j => F.tabExpr i j)
      (2 * Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) +
        2 * Expr.sizeList ((List.finRange L).map fun j => G.tabExpr i' j) + 3)
      (fun j _ => by have := F.two_pow_le_size_tabExpr i j; omega)
      (fun j hj => by
        have h1 : ((F.mul G).tabExpr (i, i') j).size ≤
            (F.tabExpr i j).size + (G.tabExpr i' j).size := size_tabExpr_mul_le F G (i, i') j
        have h2 := Expr.size_le_sizeList (List.mem_map_of_mem (f := fun j => F.tabExpr i j) hj)
        have h3 := Expr.size_le_sizeList (List.mem_map_of_mem (f := fun j => G.tabExpr i' j) hj)
        simp only [Expr.size]
        omega)
    have huu := natAbs_size_mul_le (F.coeff i) (G.coeff i')
    rw [hT, hT']
    size_simp
    generalize Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) = A at *
    generalize Expr.sizeList ((List.finRange L).map fun j => G.tabExpr i' j) = B at *
    generalize Expr.sizeList ((List.finRange L).map fun j => (F.mul G).tabExpr (i, i') j) = C at *
    generalize Expr.sizeList ((List.finRange L).map fun j =>
      Expr.mul (F.tabExpr i j) (G.tabExpr i' j)) = AB at *
    generalize (List.map (fun j => 2 ^ (Layout.blockVars blk j).length *
      ((F.tabExpr i j).size + (G.tabExpr i' j).size + 1 +
        ((F.mul G).tabExpr (i, i') j).size + 2)) (List.finRange L)).sum = S at *
    generalize (F.coeff i).natAbs.size = u at *
    generalize (G.coeff i').natAbs.size = u' at *
    generalize (F.coeff i * G.coeff i').natAbs.size = uu at *
    generalize Atom.sizeList Γ = g at *
    generalize (List.finRange L).length = n at *
    obtain ⟨W, hW⟩ : ∃ W, W = u + A + 4 + (u' + B + 4) + g := ⟨_, rfl⟩
    rw [← hW]
    have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9000
      (Nat.pow_le_pow_left (show n + 1 ≤ W by omega) 2)) (show A + B + g + 4 ≤ W by omega)
    have b2 : S ≤ W * (2 * W) :=
      hS.trans (Nat.mul_le_mul (show A ≤ W by omega) (show 2 * A + 2 * B + 3 ≤ 2 * W by omega))
    have b3 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
      (show 2 * (AB + C) + n + 4 ≤ 7 * W by omega)
    have h8 : 8 ≤ W := by omega
    have hW2 : 8 * W ^ 2 ≤ W ^ 3 := by
      calc 8 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ h8
        _ = W ^ 3 := by ring
    have hW1 : 64 * W ≤ W ^ 3 := by nlinarith [hW2]
    have hW0 : 512 ≤ W ^ 3 := by nlinarith [hW1]
    linarith [b1, b2, b3, hW2, hW1, hW0]⟩

/-- The generator of `termExpr_mul`. -/
noncomputable def termExprMul.gen (Γ : List (Atom X)) (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (i : ι) (i' : κ) : List (FStep X) :=
  (termExprMul.pack Γ F G i i').1

end P

@[blueprint "uni:rep-termexpr-mul"
  (statement := /-- The rule \texttt{termExpr\_mul} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.termExpr_mul {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    (F : BlockProduct blk ι) (G : BlockProduct blk κ) (i : ι) (i' : κ) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 4 ≤ c) :
    LRealizes (P.termExprMul.gen Γ F G i i') H c
        (10000 * ((F.termExpr i).size + (G.termExpr i').size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq (.mul (F.termExpr i) (G.termExpr i')) ((F.mul G).termExpr (i, i'))]) :=
  (P.termExprMul.pack Γ F G i i').2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_mul`. -/
noncomputable def toExprMul.pack [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (G : BlockProduct blk κ) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 7 ≤ c → LRealizes gπ H c
          (30000 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 6)
          (Γ ⟹ᶜ [.eq (F.mul G).toExpr (.mul F.toExpr G.toExpr)])} :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    have hdF := F.opDepthList_termExpr_le (enum ι)
    have hdG := G.opDepthList_termExpr_le (enum κ)
    have hn := F.card_lt_size_toExpr
    have hm := G.card_lt_size_toExpr
    have hNF := F.size_toExpr
    have hNG := G.size_toExpr
    have hpair : ∀ i i', (F.termExpr i).size + (G.termExpr i').size + 2 +
        Atom.sizeList Γ ≤ W := fun i i' => by
      have := F.size_termExpr_lt_toExpr i
      have := G.size_termExpr_lt_toExpr i'
      omega
    -- (1) rectangular distributivity
    have s1 := Lists.LRealizes.weaken (Γ := Γ) (Example.LRealizes.sum_mul_sum (H := H) (c := c)
      ((enum ι).map F.termExpr) ((enum κ).map G.termExpr) (by omega)) hΓ
    have e : (((enum ι).map F.termExpr).map fun a =>
        Expr.sum (((enum κ).map G.termExpr).map (Expr.mul a))) =
        (enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
          Expr.mul (F.termExpr i) (G.termExpr i')) := by
      simp only [List.map_map]
      rfl
    rw [e] at s1
    -- sizes and depths of the inner lists
    have hin1 : ∀ i, Expr.sizeList ((enum κ).map fun i' =>
        Expr.mul (F.termExpr i) (G.termExpr i')) ≤ Fintype.card κ * W := fun i => by
      have h := Certified.sizeList_map_le (enum κ)
        (fun i' => Expr.mul (F.termExpr i) (G.termExpr i')) W fun i' _ => by
          have := hpair i i'
          simp only [Expr.size]
          omega
      rwa [length_enum] at h
    have hin2 : ∀ i, Expr.sizeList ((enum κ).map fun i' => (F.mul G).termExpr (i, i')) ≤
        Fintype.card κ * W := fun i => by
      have h := Certified.sizeList_map_le (enum κ) (fun i' => (F.mul G).termExpr (i, i')) W
        fun i' _ => by
          have h1 : ((F.mul G).termExpr (i, i')).size ≤
              (F.termExpr i).size + (G.termExpr i').size := size_termExpr_mul_le F G (i, i')
          have := hpair i i'
          omega
      rwa [length_enum] at h
    have hd1 : ∀ i, Expr.opDepthList ((enum κ).map fun i' =>
        Expr.mul (F.termExpr i) (G.termExpr i')) ≤ 3 := fun i =>
      opDepthList_map_of_le _ _ fun i' _ => by
        simp only [Expr.opDepth, opDepth_termExpr]
        omega
    have hd2 : ∀ i, Expr.opDepthList ((enum κ).map fun i' => (F.mul G).termExpr (i, i')) ≤ 2 :=
      fun i => opDepthList_map_of_le _ _ fun i' _ => le_of_eq (opDepth_termExpr _ _)
    have hmW : Fintype.card κ + 2 ≤ W := by omega
    -- (2) the product of two terms, for every pair
    have s2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum ι)
      (fun i => Expr.sum ((enum κ).map fun i' => Expr.mul (F.termExpr i) (G.termExpr i')))
      (fun i => Expr.sum ((enum κ).map fun i' => (F.mul G).termExpr (i, i')))
      _ (fun _ => 10020 * W ^ 4)
      (fun i _ => (LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum κ)
        (fun i' => Expr.mul (F.termExpr i) (G.termExpr i'))
        (fun i' => (F.mul G).termExpr (i, i')) _ (fun _ => 10000 * W ^ 3)
        (fun i' _ => (LRealizes.termExpr_mul F G i i' hΓ (by omega)).mono_cost
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hpair i i'; omega) 3)))
        hΓ (by have := hd1 i; have := hd2 i; omega)).mono_cost (by
          have h1 := hin1 i
          have h2 := hin2 i
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum]
          generalize Expr.sizeList ((enum κ).map fun i' =>
            Expr.mul (F.termExpr i) (G.termExpr i')) = A at *
          generalize Expr.sizeList ((enum κ).map fun i' => (F.mul G).termExpr (i, i')) = B at *
          generalize Fintype.card κ = m at *
          generalize Atom.sizeList Γ = g at *
          have b1 : m * (10000 * W ^ 3) ≤ W * (10000 * W ^ 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have hmW' : m * W ≤ W * W := Nat.mul_le_mul_right _ (by omega)
          have b2 := Nat.mul_le_mul (show 2 * m + 2 ≤ 2 * W by omega)
            (show 2 * (A + B) + g + m + 4 ≤ 4 * (W * W) + 2 * W by omega)
          have h3 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have h2 : W ^ 2 ≤ W ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
          nlinarith [b1, b2, h3, h2]))
      hΓ (by
        have h1 : Expr.opDepthList ((enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
            Expr.mul (F.termExpr i) (G.termExpr i'))) ≤ 4 :=
          opDepthList_map_of_le _ _ fun i _ => by
            have := hd1 i
            simp only [Expr.opDepth]
            omega
        have h2 : Expr.opDepthList ((enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
            (F.mul G).termExpr (i, i'))) ≤ 3 :=
          opDepthList_map_of_le _ _ fun i _ => by
            have := hd2 i
            simp only [Expr.opDepth]
            omega
        omega)
    -- (3) the double sum as a sum over the pairs
    have s3 := LRealizes.sum_enum_prod (H := H) (c := c) (Γ := Γ) (F.mul G).termExpr (d := 2)
      (fun p => le_of_eq (opDepth_termExpr _ p)) hΓ (by omega)
    refine (LRealizes.eq_symm (LRealizes.eq_trans s1 (LRealizes.eq_trans s2 s3))).mono_cost ?_
    have hR := Certified.sizeList_map_le (enum ι) (fun i => Expr.sum ((enum κ).map fun i' =>
      Expr.mul (F.termExpr i) (G.termExpr i'))) (Fintype.card κ * W + 1) fun i _ => by
        have := hin1 i
        simp only [Expr.size]
        omega
    have hR' := Certified.sizeList_map_le (enum ι) (fun i => Expr.sum ((enum κ).map fun i' =>
      (F.mul G).termExpr (i, i'))) (Fintype.card κ * W + 1) fun i _ => by
        have := hin2 i
        simp only [Expr.size]
        omega
    have hP := sizeList_termExpr_mul_le F G
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, List.length_map,
      Expr.size, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
      Fintype.card_prod] at hR hR' ⊢
    generalize Expr.sizeList ((enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
      Expr.mul (F.termExpr i) (G.termExpr i'))) = R at *
    generalize Expr.sizeList ((enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
      (F.mul G).termExpr (i, i'))) = R' at *
    generalize Expr.sizeList ((enum (ι × κ)).map (F.mul G).termExpr) = P at *
    generalize Expr.sizeList ((enum ι).map F.termExpr) = NF at *
    generalize Expr.sizeList ((enum κ).map G.termExpr) = NG at *
    generalize Fintype.card ι = n at *
    generalize Fintype.card κ = m at *
    generalize Atom.sizeList Γ = g at *
    have hn1 : n + 1 ≤ W := by omega
    have hm1 : m + 1 ≤ W := by omega
    have hRQ : R ≤ W * (W * W + 1) := hR.trans (Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_right W (by omega)) 1))
    have hRQ' : R' ≤ W * (W * W + 1) := hR'.trans (Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_right W (by omega)) 1))
    have hPW : P ≤ W * W + W * W := hP.trans (Nat.add_le_add
      (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega)))
    have b1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20000 hn1) hm1)
      (show NF + 1 + (NG + 1) + 1 + (R + 1) ≤ W + W * (W * W + 1) + 2 by omega)
    have b2 : n * (10020 * W ^ 4) ≤ W * (10020 * W ^ 4) := Nat.mul_le_mul_right _ (by omega)
    have b3 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
      (show 2 * (R + R') + g + n + 4 ≤ 4 * (W * (W * W + 1)) + 2 * W by omega)
    have hnm : n * m + n + 1 ≤ W * W := by nlinarith [Nat.mul_le_mul hn1 hm1]
    have b4 := Nat.mul_le_mul (Nat.mul_le_mul_left 1400 (Nat.pow_le_pow_left hnm 2))
      (show P + n + g + 4 ≤ 2 * (W * W) + 2 * W by omega)
    have hW2 : 2 ≤ W := by omega
    have p1 : 2 * W ≤ W ^ 2 := by
      calc 2 * W ≤ W * W := Nat.mul_le_mul_right _ hW2
        _ = W ^ 2 := by ring
    have p2 : 2 * W ^ 2 ≤ W ^ 3 := by
      calc 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ hW2
        _ = W ^ 3 := by ring
    have p3 : 2 * W ^ 3 ≤ W ^ 4 := by
      calc 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ hW2
        _ = W ^ 4 := by ring
    have p4 : 2 * W ^ 4 ≤ W ^ 5 := by
      calc 2 * W ^ 4 ≤ W * W ^ 4 := Nat.mul_le_mul_right _ hW2
        _ = W ^ 5 := by ring
    have p5 : 2 * W ^ 5 ≤ W ^ 6 := by
      calc 2 * W ^ 5 ≤ W * W ^ 5 := Nat.mul_le_mul_right _ hW2
        _ = W ^ 6 := by ring
    linarith [b1, b2, b3, b4, hRQ, hRQ', hPW, p1, p2, p3, p4, p5]⟩

/-- The generator of `toExpr_mul`. -/
noncomputable def toExprMul.gen [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (G : BlockProduct blk κ) : List (FStep X) :=
  (toExprMul.pack Γ F G).1

end P

@[blueprint "uni:rep-toexpr-mul"
  (statement := /-- The rule \texttt{toExpr\_mul} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.toExpr_mul {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} [Fintype ι]
    [FinEnum ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk κ)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 7 ≤ c) :
    LRealizes (P.toExprMul.gen Γ F G) H c
        (30000 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 6)
        (Γ ⟹ᶜ [.eq (F.mul G).toExpr (.mul F.toExpr G.toExpr)]) :=
  (P.toExprMul.pack Γ F G).2 hΓ hc

namespace P

/-- One term of `BlockProduct.toExpr_sumRestrict_mul`: the step of the library's proof for one
assignment `a` (the derivation `hper a`). -/
noncomputable def sumRestrictMulTerm.pack [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
    (Γ : List (Atom X)) (F : BlockProduct blk ι) (G : BlockProduct blk κ) (S : Finset X)
    (a : S → Bool) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 7 ≤ c →
      LRealizes gπ H c (30200 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 6)
        (Γ ⟹ᶜ [.eq ((F.mul G).restrict (Layout.fix S a)).toExpr
          (.mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a)))])} :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hw]
    have hF := Expr.size_pos F.toExpr
    have hG := Expr.size_pos G.toExpr
    have hdF := F.opDepth_toExpr_le
    have hdG := G.opDepth_toExpr_le
    have hfg : 2 * F.toExpr.size * G.toExpr.size + Atom.sizeList Γ ≤ w * w := by
      rw [hw]
      nlinarith [Nat.zero_le (F.toExpr.size * F.toExpr.size),
        Nat.zero_le (G.toExpr.size * G.toExpr.size),
        Nat.zero_le (Atom.sizeList Γ * Atom.sizeList Γ),
        Nat.zero_le (G.toExpr.size * Atom.sizeList Γ),
        Nat.mul_le_mul_right (Atom.sizeList Γ) hF]
    rw [restrict_mul]
    have p1 := LRealizes.toExpr_mul (H := H) (c := c) (Γ := Γ) (F.restrict (Layout.fix S a))
      (G.restrict (Layout.fix S a)) hΓ hc
    have q1 := LRealizes.eq_symm (LRealizes.toExpr_restrict F (H := H) (c := c) (Γ := Γ)
      (Layout.fix S a) hΓ (by omega))
    have q2 := LRealizes.eq_symm (LRealizes.toExpr_restrict G (H := H) (c := c) (Γ := Γ)
      (Layout.fix S a) hΓ (by omega))
    have hd1 := (F.restrict (Layout.fix S a)).opDepth_toExpr_le
    have hd2 := (G.restrict (Layout.fix S a)).opDepth_toExpr_le
    have hd3 := Literals.opDepth_restrict (Layout.fix S a) F.toExpr
    have hd4 := Literals.opDepth_restrict (Layout.fix S a) G.toExpr
    have p2 := LRealizes.congr_mul q1 q2 (by omega)
    refine (LRealizes.eq_trans p1 p2).mono_cost ?_
    have h1 := Literals.size_restrict_le (Layout.fix S a) F.toExpr
    have h2 := F.size_toExpr_restrict_le (Layout.fix S a)
    have h3 := Literals.size_restrict_le (Layout.fix S a) G.toExpr
    have h4 := G.size_toExpr_restrict_le (Layout.fix S a)
    have h5 := size_toExpr_mul_le (F.restrict (Layout.fix S a)) (G.restrict (Layout.fix S a))
    have h6 : 2 * (F.restrict (Layout.fix S a)).toExpr.size *
        (G.restrict (Layout.fix S a)).toExpr.size ≤ 2 * F.toExpr.size * G.toExpr.size :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h4
    simp only [Expr.size]
    generalize ((F.restrict (Layout.fix S a)).mul (G.restrict (Layout.fix S a))).toExpr.size
      = sm at *
    generalize (F.restrict (Layout.fix S a)).toExpr.size = f' at *
    generalize (G.restrict (Layout.fix S a)).toExpr.size = g' at *
    generalize (F.toExpr.restrict (Layout.fix S a)).size = fr at *
    generalize (G.toExpr.restrict (Layout.fix S a)).size = gr at *
    generalize F.toExpr.size = f at *
    generalize G.toExpr.size = gg at *
    generalize Atom.sizeList Γ = γ at *
    have b1 : 30000 * (f' + g' + γ) ^ 6 ≤ 30000 * w ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
    have b2 : 40 * (f + γ) ^ 3 ≤ 40 * w ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have b3 : 40 * (gg + γ) ^ 3 ≤ 40 * w ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have hw2 : 2 ≤ w := by omega
    have p1 : 2 * w ≤ w ^ 2 := by
      calc 2 * w ≤ w * w := Nat.mul_le_mul_right _ hw2
        _ = w ^ 2 := by ring
    have q2 : 4 ≤ w ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hw2 2)
    have q3 : 8 ≤ w ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hw2 3)
    have p3 : 4 * w ^ 2 ≤ w ^ 4 := by
      calc 4 * w ^ 2 ≤ w ^ 2 * w ^ 2 := Nat.mul_le_mul_right _ q2
        _ = w ^ 4 := by ring
    have p4 : 8 * w ^ 3 ≤ w ^ 6 := by
      calc 8 * w ^ 3 ≤ w ^ 3 * w ^ 3 := Nat.mul_le_mul_right _ q3
        _ = w ^ 6 := by ring
    have p5 : 4 * w ^ 4 ≤ w ^ 6 := by
      calc 4 * w ^ 4 ≤ w ^ 2 * w ^ 4 := Nat.mul_le_mul_right _ q2
        _ = w ^ 6 := by ring
    linarith [b1, b2, b3, p1, p3, p4, p5]⟩

/-- The generator of one term of `toExpr_sumRestrict_mul`. -/
noncomputable def sumRestrictMulTerm.gen [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
    (Γ : List (Atom X)) (F : BlockProduct blk ι) (G : BlockProduct blk κ) (S : Finset X)
    (a : S → Bool) : List (FStep X) :=
  (sumRestrictMulTerm.pack Γ F G S a).1

end P

@[blueprint "uni:rep-sum-restrict-mul-term"
  (statement := /-- One term of the sum of the restrictions of a product, with the list named:
    for an assignment $a$ of $S$ and $c\ge7$, the generator realizes
    $\mathsf{Cert}[c,\ 30200(|[\![F]\!]|+|[\![G]\!]|+|\Gamma|)^6]\vdash\Gamma\Rightarrow
    [\![(F\cdot G)^{S\mapsto a}]\!]=[\![F]\!]^{S\mapsto a}\cdot[\![G]\!]^{S\mapsto a}$
    (the step of the library's proof of \texttt{toExpr\_sumRestrict\_mul}). -/)]
theorem LRealizes.sumRestrict_mul_term {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (S : Finset X) (a : S → Bool) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 7 ≤ c) :
    LRealizes (P.sumRestrictMulTerm.gen Γ F G S a) H c
      (30200 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 6)
      (Γ ⟹ᶜ [.eq ((F.mul G).restrict (Layout.fix S a)).toExpr
        (.mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a)))]) :=
  (P.sumRestrictMulTerm.pack Γ F G S a).2 hΓ hc


namespace P

/-- `BlockProduct.toExpr_sumRestrict_mul`. -/
noncomputable def toExprSumRestrictMul.pack [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
    (Γ : List (Atom X)) (F : BlockProduct blk ι) (G : BlockProduct blk κ) (S : Finset X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 7 ≤ c → LRealizes gπ H c
          (80000 * (2 ^ S.card * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ)) ^ 6)
          (Γ ⟹ᶜ
          [.eq ((F.mul G).sumRestrict S).toExpr
          (.sum
          ((enum (S → Bool)).map fun a => .mul (F.toExpr.restrict (Layout.fix S a))
          (G.toExpr.restrict (Layout.fix S a))))])} :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hw]
    have hF := Expr.size_pos F.toExpr
    have hG := Expr.size_pos G.toExpr
    have hdF := F.opDepth_toExpr_le
    have hdG := G.opDepth_toExpr_le
    have hmul := size_toExpr_mul_le F G
    have hfg : 2 * F.toExpr.size * G.toExpr.size + Atom.sizeList Γ ≤ w * w := by
      rw [hw]
      nlinarith [Nat.zero_le (F.toExpr.size * F.toExpr.size),
        Nat.zero_le (G.toExpr.size * G.toExpr.size),
        Nat.zero_le (Atom.sizeList Γ * Atom.sizeList Γ),
        Nat.zero_le (G.toExpr.size * Atom.sizeList Γ),
        Nat.mul_le_mul_right (Atom.sizeList Γ) hF]
    have t1 := LRealizes.toExpr_sumRestrict (H := H) (c := c) (Γ := Γ) (F.mul G) S hΓ (by omega)
    have hper : ∀ a : S → Bool, LRealizes (P.sumRestrictMulTerm.gen Γ F G S a) H c
        (30200 * w ^ 6)
        (Γ ⟹ᶜ [.eq ((F.mul G).restrict (Layout.fix S a)).toExpr
          (.mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a)))]) :=
      fun a => by
        rw [hw]
        exact LRealizes.sumRestrict_mul_term F G S a hΓ hc
    have hd1 : Expr.opDepthList ((enum (S → Bool)).map fun a =>
        ((F.mul G).restrict (Layout.fix S a)).toExpr) ≤ 3 :=
      opDepthList_map_of_le _ _ fun a _ => opDepth_toExpr_le _
    have hd2 : Expr.opDepthList ((enum (S → Bool)).map fun a =>
        Expr.mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a))) ≤ 4 :=
      opDepthList_map_of_le _ _ fun a _ => by
        simp only [Expr.opDepth, Literals.opDepth_restrict]
        omega
    have t2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum (S → Bool))
      (fun a => ((F.mul G).restrict (Layout.fix S a)).toExpr)
      (fun a => Expr.mul (F.toExpr.restrict (Layout.fix S a))
        (G.toExpr.restrict (Layout.fix S a))) _ (fun _ => 30200 * w ^ 6) (fun a _ => hper a)
      hΓ (by omega)
    refine (LRealizes.eq_trans t1 t2).mono_cost ?_
    have hs := size_toExpr_sumRestrict_le (F.mul G) S
    have hN1 := Certified.sizeList_map_le (enum (S → Bool))
      (fun a => ((F.mul G).restrict (Layout.fix S a)).toExpr) (F.mul G).toExpr.size
      fun a _ => size_toExpr_restrict_le _ _
    have hN2 := Certified.sizeList_map_le (enum (S → Bool))
      (fun a => Expr.mul (F.toExpr.restrict (Layout.fix S a))
        (G.toExpr.restrict (Layout.fix S a))) (F.toExpr.size + G.toExpr.size + 1)
      fun a _ => by
        have h1 := Literals.size_restrict_le (Layout.fix S a) F.toExpr
        have h3 := Literals.size_restrict_le (Layout.fix S a) G.toExpr
        simp only [Expr.size]
        omega
    have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, card_assign,
      Expr.size] at hN1 hN2 ⊢
    generalize Expr.sizeList ((enum (S → Bool)).map fun a =>
      ((F.mul G).restrict (Layout.fix S a)).toExpr) = N1 at *
    generalize Expr.sizeList ((enum (S → Bool)).map fun a =>
      Expr.mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a)))
      = N2 at *
    generalize ((F.mul G).sumRestrict S).toExpr.size = s at *
    generalize (F.mul G).toExpr.size = sm at *
    generalize 2 ^ S.card = m at *
    generalize F.toExpr.size = f at *
    generalize G.toExpr.size = gg at *
    generalize Atom.sizeList Γ = γ at *
    obtain ⟨V, hV⟩ : ∃ V, V = m * w := ⟨_, rfl⟩
    rw [← hV]
    have hmV : m ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (by omega)
    have hwV : w ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (by omega)
    have hV2 : 2 ≤ V := by omega
    have hmww : m * (w * w) ≤ V * V := by
      calc m * (w * w) = m * w * w := by ring
        _ ≤ m * w * (m * w) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = V * V := by rw [hV]
    have hU : m * (sm + γ) ≤ V * V :=
      (Nat.mul_le_mul_left m (show sm + γ ≤ w * w by omega)).trans hmww
    have hms : m * sm ≤ V * V :=
      (Nat.mul_le_mul_left m (show sm ≤ w * w by omega)).trans hmww
    have hmf : m * (f + gg + 1) ≤ 2 * V := by
      have := Nat.mul_le_mul_left m (show f + gg + 1 ≤ 2 * w by omega)
      rw [hV]
      linarith [this]
    have c0 : 46000 * (m * (sm + γ)) ^ 3 ≤ 46000 * V ^ 6 := by
      calc 46000 * (m * (sm + γ)) ^ 3 ≤ 46000 * (V * V) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 3)
        _ = 46000 * V ^ 6 := by ring
    have c1 : m * (30200 * w ^ 6) ≤ 30200 * V ^ 6 := by
      have h1 : m ≤ m ^ 6 := Nat.le_self_pow (by norm_num) m
      have h2 := Nat.mul_le_mul_right (w ^ 6) h1
      rw [hV, Nat.mul_pow]
      linarith [h2]
    have c2 := Nat.mul_le_mul (show 2 * m + 2 ≤ 4 * V by omega)
      (show 2 * (N1 + N2) + γ + m + 4 ≤ 2 * (V * V) + 10 * V by omega)
    have q3 : 8 ≤ V ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hV2 3)
    have q4 : 16 ≤ V ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hV2 4)
    have q5 : 32 ≤ V ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left hV2 5)
    have q6 : 64 ≤ V ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hV2 6)
    have p1 : 32 * V ≤ V ^ 6 := by
      calc 32 * V ≤ V ^ 5 * V := Nat.mul_le_mul_right _ q5
        _ = V ^ 6 := by ring
    have p2 : 16 * V ^ 2 ≤ V ^ 6 := by
      calc 16 * V ^ 2 ≤ V ^ 4 * V ^ 2 := Nat.mul_le_mul_right _ q4
        _ = V ^ 6 := by ring
    have p3 : 8 * V ^ 3 ≤ V ^ 6 := by
      calc 8 * V ^ 3 ≤ V ^ 3 * V ^ 3 := Nat.mul_le_mul_right _ q3
        _ = V ^ 6 := by ring
    linarith [c0, c1, c2, p1, p2, p3, q6, hU, hms, hmf]⟩

/-- The generator of `toExpr_sumRestrict_mul`. -/
noncomputable def toExprSumRestrictMul.gen [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
    (Γ : List (Atom X)) (F : BlockProduct blk ι) (G : BlockProduct blk κ) (S : Finset X) : List
    (FStep X) :=
  (toExprSumRestrictMul.pack Γ F G S).1

end P

@[blueprint "uni:rep-toexpr-sumrestrict-mul"
  (statement := /-- The rule \texttt{toExpr\_sumRestrict\_mul} of the representation algebra, with
      the list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.toExpr_sumRestrict_mul {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (S : Finset X) (hΓ : Atom.depthList Γ ≤ c) (hc : 7 ≤ c) :
    LRealizes (P.toExprSumRestrictMul.gen Γ F G S) H c
        (80000 * (2 ^ S.card * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ)) ^ 6)
        (Γ ⟹ᶜ
        [.eq ((F.mul G).sumRestrict S).toExpr
        (.sum
        ((enum (S → Bool)).map fun a => .mul (F.toExpr.restrict (Layout.fix S a))
        (G.toExpr.restrict (Layout.fix S a))))]) :=
  (P.toExprSumRestrictMul.pack Γ F G S).2 hΓ hc

end Rules

/-! ### The library's statements, recovered -/

section Recovered

example : type_of% @BlockProduct.toExpr_sumRestrict := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_sumRestrict <;> assumption

example : type_of% @BlockProduct.toExpr_sumRestrict_syn := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_sumRestrict_syn <;> assumption

example : type_of% @BlockProduct.toExpr_smul_restrict := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_smul_restrict <;> assumption

example : type_of% @BlockProduct.toExpr_sigma_smul_restrict := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_sigma_smul_restrict <;> assumption

example : type_of% @BlockProduct.toExpr_sub_sigma_smul_restrict := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_sub_sigma_smul_restrict <;> assumption

example : type_of% @BlockProduct.toExpr_reindex := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_reindex <;> assumption

example : type_of% @BlockProduct.toExpr_eq_sum_of_perm := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_eq_sum_of_perm <;> assumption

example : type_of% @BlockProduct.termExpr_mul := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.termExpr_mul <;> assumption

example : type_of% @BlockProduct.toExpr_mul := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_mul <;> assumption

example : type_of% @BlockProduct.toExpr_sumRestrict_mul := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_sumRestrict_mul <;> assumption

end Recovered

end BlockProduct

end TC0SubExp
