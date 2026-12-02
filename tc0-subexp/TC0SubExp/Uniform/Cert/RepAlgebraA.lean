import TC0SubExp.Uniform.Cert.Literals
import TC0SubExp.Certified.RepAlgebra

/-!
# The representation algebra with its lists named, part A (stage U5, parts M2)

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

namespace Certified

universe u

/-! ## Sums over enumerations -/

section SumRules

variable {X : Type u} [DecidableEq X]

namespace L

/-- `Certified.sum_map_perm`. -/
def sumMapPerm.pack {γ : Type*} (Γ : List (Atom X)) (l₁ l₂ : List γ) (f : γ → Expr X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ} {d : ℕ},
      l₁.Perm l₂ → (∀ a ∈ l₁, (f a).opDepth ≤ d) → Atom.depthList Γ ≤ c → d + 3 ≤ c → LRealizes gπ H
          c (600 * (l₁.length + 1) ^ 2 * (Expr.sizeList (l₁.map f) + Atom.sizeList Γ + 4))
          (Γ ⟹ᶜ [.eq (.sum (l₁.map f)) (.sum (l₂.map f))])} :=
  ⟨_, fun {H c d} hp hd hΓ hc => by
    have h := LRealizes.sum_perm (H := H) (c := c) (Γ := Γ) (hp.map f) hΓ
      (by have := opDepthList_map_of_le l₁ f hd; omega)
    rwa [List.length_map] at h⟩

/-- The generator of `sum_map_perm`. -/
def sumMapPerm.gen {γ : Type*} (Γ : List (Atom X)) (l₁ l₂ : List γ) (f : γ → Expr X) : List
    (FStep X) :=
  (sumMapPerm.pack Γ l₁ l₂ f).1

end L

@[blueprint "uni:rep-sum-map-perm"
  (statement := /-- The rule \texttt{sum\_map\_perm} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.sum_map_perm {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} {γ : Type*}
    {l₁ l₂ : List γ} (hp : l₁.Perm l₂) (f : γ → Expr X) {d : ℕ} (hd : ∀ a ∈ l₁, (f a).opDepth ≤ d)
    (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    LRealizes (L.sumMapPerm.gen Γ l₁ l₂ f) H c
        (600 * (l₁.length + 1) ^ 2 * (Expr.sizeList (l₁.map f) + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (.sum (l₁.map f)) (.sum (l₂.map f))]) :=
  (L.sumMapPerm.pack Γ l₁ l₂ f).2 hp hd hΓ hc

namespace L

/-- `Certified.sum_enum_equiv`. -/
def sumEnumEquiv.pack {α β : Type*} [FinEnum α] [Fintype β] [FinEnum β] (Γ : List (Atom X))
    (e : α ≃ β) (f : β → Expr X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ} {d : ℕ},
      (∀ b, (f b).opDepth ≤ d) → Atom.depthList Γ ≤ c → d + 3 ≤ c → LRealizes gπ H c
          (600 * (Fintype.card β + 1) ^ 2 * (Expr.sizeList ((enum β).map f) + Atom.sizeList Γ + 4))
          (Γ ⟹ᶜ [.eq (.sum ((enum α).map fun a => f (e a))) (.sum ((enum β).map f))])} :=
  ⟨_, fun {H c d} hd hΓ hc => by
    have hp : ((enum α).map fun a => f (e a)).Perm ((enum β).map f) := by
      have h := (enum_equiv_perm e).map f
      rw [List.map_map] at h
      exact h
    have h := LRealizes.sum_perm (H := H) (c := c) (Γ := Γ) hp hΓ
      (by have := opDepthList_map_of_le (enum α) (fun a => f (e a)) (fun a _ => hd (e a)); omega)
    rw [Lists.sizeList_perm hp, List.length_map, length_enum, Fintype.card_congr e] at h
    exact h⟩

/-- The generator of `sum_enum_equiv`. -/
def sumEnumEquiv.gen {α β : Type*} [FinEnum α] [Fintype β] [FinEnum β] (Γ : List (Atom X))
    (e : α ≃ β) (f : β → Expr X) : List (FStep X) :=
  (sumEnumEquiv.pack Γ e f).1

end L

@[blueprint "uni:rep-sum-enum-equiv"
  (statement := /-- The rule \texttt{sum\_enum\_equiv} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.sum_enum_equiv {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} {α β : Type*}
    [FinEnum α] [Fintype β] [FinEnum β] (e : α ≃ β) (f : β → Expr X) {d : ℕ}
    (hd : ∀ b, (f b).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    LRealizes (L.sumEnumEquiv.gen Γ e f) H c
        (600 * (Fintype.card β + 1) ^ 2 * (Expr.sizeList ((enum β).map f) + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (.sum ((enum α).map fun a => f (e a))) (.sum ((enum β).map f))]) :=
  (L.sumEnumEquiv.pack Γ e f).2 hd hΓ hc

namespace L

/-- `Certified.sum_enum_sum`. -/
def sumEnumSum.pack {α β : Type*} [Fintype α] [FinEnum α] [Fintype β] [FinEnum β]
    (Γ : List (Atom X)) (f : α ⊕ β → Expr X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ} {d : ℕ},
      (∀ x, (f x).opDepth ≤ d) → Atom.depthList Γ ≤ c → d + 3 ≤ c → LRealizes gπ H c
          (1100 * (Fintype.card (α ⊕ β) + 1) ^ 2 *
          (Expr.sizeList ((enum (α ⊕ β)).map f) + Atom.sizeList Γ + 4))
          (Γ ⟹ᶜ
          [.eq (.sum ((enum (α ⊕ β)).map f))
          (.add (.sum ((enum α).map fun a => f (.inl a)))
          (.sum ((enum β).map fun b => f (.inr b))))])} :=
  ⟨_, fun {H c d} hd hΓ hc => by
    have hp : ((enum (α ⊕ β)).map f).Perm
        (((enum α).map fun a => f (.inl a)) ++ ((enum β).map fun b => f (.inr b))) := by
      have h := ((enum_sum_perm α β).map f).symm
      rw [List.map_append, List.map_map, List.map_map] at h
      exact h
    have hs := Lists.sizeList_perm hp
    rw [Expr.sizeList_append] at hs
    have hd0 := opDepthList_map_of_le (enum (α ⊕ β)) f fun x _ => hd x
    have hd1 := opDepthList_map_of_le (enum α) (fun a => f (.inl a)) fun a _ => hd _
    have hd2 := opDepthList_map_of_le (enum β) (fun b => f (.inr b)) fun b _ => hd _
    have p1 := LRealizes.sum_perm (H := H) (c := c) (Γ := Γ) hp hΓ (by omega)
    have p2 := LRealizes.sum_append (H := H) (c := c) (Γ := Γ) ((enum α).map fun a => f (.inl a))
      ((enum β).map fun b => f (.inr b)) hΓ (by omega)
    refine (LRealizes.eq_trans p1 p2).mono_cost ?_
    have hn : Fintype.card β ≤ Fintype.card (α ⊕ β) := by
      rw [Fintype.card_sum]
      omega
    simp only [List.length_map, length_enum, Expr.size, Expr.sizeList_append]
    rw [← hs]
    obtain ⟨M, hM⟩ : ∃ M, M = Expr.sizeList ((enum (α ⊕ β)).map f) + Atom.sizeList Γ + 4 :=
      ⟨_, rfl⟩
    rw [← hM]
    obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (α ⊕ β) := ⟨_, rfl⟩
    rw [← hn'] at hn ⊢
    have h1 : (Fintype.card β + 1) * M ≤ (n + 1) ^ 2 * M :=
      Nat.mul_le_mul_right _ (by nlinarith)
    have h2 : M ≤ (n + 1) ^ 2 * M := Nat.le_mul_of_pos_left _ (by positivity)
    nlinarith [h1, h2]⟩

/-- The generator of `sum_enum_sum`. -/
def sumEnumSum.gen {α β : Type*} [Fintype α] [FinEnum α] [Fintype β] [FinEnum β] (Γ : List (Atom X))
    (f : α ⊕ β → Expr X) : List (FStep X) :=
  (sumEnumSum.pack Γ f).1

end L

@[blueprint "uni:rep-sum-enum-sum"
  (statement := /-- The rule \texttt{sum\_enum\_sum} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.sum_enum_sum {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} {α β : Type*}
    [Fintype α] [FinEnum α] [Fintype β] [FinEnum β] (f : α ⊕ β → Expr X) {d : ℕ}
    (hd : ∀ x, (f x).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    LRealizes (L.sumEnumSum.gen Γ f) H c
        (1100 * (Fintype.card (α ⊕ β) + 1) ^ 2 *
        (Expr.sizeList ((enum (α ⊕ β)).map f) + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ
        [.eq (.sum ((enum (α ⊕ β)).map f))
        (.add (.sum ((enum α).map fun a => f (.inl a))) (.sum ((enum β).map fun b => f (.inr b))))])
        :=
  (L.sumEnumSum.pack Γ f).2 hd hΓ hc

namespace L

/-- `Certified.sum_flatMap_perm`. -/
def sumFlatMapPerm.pack {γ : Type*} (Γ : List (Atom X)) (l : List γ) (g : γ → List (Expr X))
    (bs : List (Expr X)) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ} {d : ℕ},
      (l.flatMap g).Perm bs → (∀ e ∈ bs, e.opDepth ≤ d) → Atom.depthList Γ ≤ c → d + 3 ≤ c →
          LRealizes gπ H c
          (1400 * (bs.length + l.length + 1) ^ 2 *
          (Expr.sizeList bs + l.length + Atom.sizeList Γ + 4))
          (Γ ⟹ᶜ [.eq (.sum (l.map fun k => .sum (g k))) (.sum bs)])} :=
  ⟨_, fun {H c d} hp hd hΓ hc => by
    have hd0 : Expr.opDepthList (l.flatMap g) ≤ d := by
      rw [Lists.opDepthList_perm hp]
      exact Expr.opDepthList_le_iff.2 hd
    have p1 := LRealizes.sum_flatMap (H := H) (c := c) (Γ := Γ) l g hΓ (by omega)
    have p2 := LRealizes.sum_perm (H := H) (c := c) (Γ := Γ) hp hΓ (by omega)
    refine (LRealizes.eq_trans p1 p2).mono_cost ?_
    have hs := sizeList_map_sum l g
    simp only [Expr.size]
    rw [hs, Lists.sizeList_perm hp, hp.length_eq]
    obtain ⟨M, hM⟩ : ∃ M, M = Expr.sizeList bs + l.length + Atom.sizeList Γ + 4 := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = bs.length + l.length + 1 := ⟨_, rfl⟩
    rw [← hM, ← hP]
    have h1 : P * M ≤ P ^ 2 * M := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) P)
    have h2 : (bs.length + 1) ^ 2 * (Expr.sizeList bs + Atom.sizeList Γ + 4) ≤ P ^ 2 * M :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
    have h3 : M ≤ P ^ 2 * M := Nat.le_mul_of_pos_left _ (by rw [hP]; positivity)
    nlinarith [h1, h2, h3]⟩

/-- The generator of `sum_flatMap_perm`. -/
def sumFlatMapPerm.gen {γ : Type*} (Γ : List (Atom X)) (l : List γ) (g : γ → List (Expr X))
    (bs : List (Expr X)) : List (FStep X) :=
  (sumFlatMapPerm.pack Γ l g bs).1

end L

@[blueprint "uni:rep-sum-flatmap-perm"
  (statement := /-- The rule \texttt{sum\_flatMap\_perm} of the representation algebra, with the
      list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.sum_flatMap_perm {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} {γ : Type*}
    (l : List γ) (g : γ → List (Expr X)) {bs : List (Expr X)} (hp : (l.flatMap g).Perm bs) {d : ℕ}
    (hd : ∀ e ∈ bs, e.opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    LRealizes (L.sumFlatMapPerm.gen Γ l g bs) H c
        (1400 * (bs.length + l.length + 1) ^ 2 *
        (Expr.sizeList bs + l.length + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (.sum (l.map fun k => .sum (g k))) (.sum bs)]) :=
  (L.sumFlatMapPerm.pack Γ l g bs).2 hp hd hΓ hc

namespace L

/-- `Certified.sum_enum_prod`. -/
def sumEnumProd.pack {α β : Type*} [Fintype α] [FinEnum α] [Fintype β] [FinEnum β]
    (Γ : List (Atom X)) (f : α × β → Expr X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ} {d : ℕ},
      (∀ p, (f p).opDepth ≤ d) → Atom.depthList Γ ≤ c → d + 3 ≤ c → LRealizes gπ H c
          (1400 * (Fintype.card (α × β) + Fintype.card α + 1) ^ 2 *
          (Expr.sizeList ((enum (α × β)).map f) + Fintype.card α + Atom.sizeList Γ + 4))
          (Γ ⟹ᶜ
          [.eq (.sum ((enum α).map fun a => .sum ((enum β).map fun b => f (a, b))))
          (.sum ((enum (α × β)).map f))])} :=
  ⟨_, fun {H c d} hd hΓ hc => by
    have hp : ((enum α).flatMap fun a => (enum β).map fun b => f (a, b)).Perm
        ((enum (α × β)).map f) := by
      have h := (enum_prod_perm α β).map f
      rw [List.map_flatMap] at h
      simp only [List.map_map] at h
      exact h
    have h := LRealizes.sum_flatMap_perm (H := H) (c := c) (Γ := Γ) (enum α)
      (fun a => (enum β).map fun b => f (a, b)) hp
      (fun e he => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
        exact hd p) hΓ hc
    rw [List.length_map, length_enum, length_enum] at h
    exact h⟩

/-- The generator of `sum_enum_prod`. -/
def sumEnumProd.gen {α β : Type*} [Fintype α] [FinEnum α] [Fintype β] [FinEnum β]
    (Γ : List (Atom X)) (f : α × β → Expr X) : List (FStep X) :=
  (sumEnumProd.pack Γ f).1

end L

@[blueprint "uni:rep-sum-enum-prod"
  (statement := /-- The rule \texttt{sum\_enum\_prod} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.sum_enum_prod {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} {α β : Type*}
    [Fintype α] [FinEnum α] [Fintype β] [FinEnum β] (f : α × β → Expr X) {d : ℕ}
    (hd : ∀ p, (f p).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    LRealizes (L.sumEnumProd.gen Γ f) H c
        (1400 * (Fintype.card (α × β) + Fintype.card α + 1) ^ 2 *
        (Expr.sizeList ((enum (α × β)).map f) + Fintype.card α + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ
        [.eq (.sum ((enum α).map fun a => .sum ((enum β).map fun b => f (a, b))))
        (.sum ((enum (α × β)).map f))]) :=
  (L.sumEnumProd.pack Γ f).2 hd hΓ hc

namespace L

/-- `Certified.sum_enum_sigma`. -/
def sumEnumSigma.pack {κ : Type*} {ι : κ → Type*} [Fintype κ] [FinEnum κ] [∀ k, Fintype (ι k)]
    [∀ k, FinEnum (ι k)] (Γ : List (Atom X)) (f : (Σ k, ι k) → Expr X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ} {d : ℕ},
      (∀ p, (f p).opDepth ≤ d) → Atom.depthList Γ ≤ c → d + 3 ≤ c → LRealizes gπ H c
          (1400 * (Fintype.card (Σ k, ι k) + Fintype.card κ + 1) ^ 2 *
          (Expr.sizeList ((enum (Σ k, ι k)).map f) + Fintype.card κ + Atom.sizeList Γ + 4))
          (Γ ⟹ᶜ
          [.eq (.sum ((enum κ).map fun k => .sum ((enum (ι k)).map fun i => f ⟨k, i⟩)))
          (.sum ((enum (Σ k, ι k)).map f))])} :=
  ⟨_, fun {H c d} hd hΓ hc => by
    have hp : ((enum κ).flatMap fun k => (enum (ι k)).map fun i => f ⟨k, i⟩).Perm
        ((enum (Σ k, ι k)).map f) := by
      have h := (enum_sigma_perm ι).map f
      rw [List.map_flatMap] at h
      simp only [List.map_map] at h
      exact h
    have h := LRealizes.sum_flatMap_perm (H := H) (c := c) (Γ := Γ) (enum κ)
      (fun k => (enum (ι k)).map fun i => f ⟨k, i⟩) hp
      (fun e he => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
        exact hd p) hΓ hc
    rw [List.length_map, length_enum, length_enum] at h
    exact h⟩

/-- The generator of `sum_enum_sigma`. -/
def sumEnumSigma.gen {κ : Type*} {ι : κ → Type*} [Fintype κ] [FinEnum κ] [∀ k, Fintype (ι k)]
    [∀ k, FinEnum (ι k)] (Γ : List (Atom X)) (f : (Σ k, ι k) → Expr X) : List (FStep X) :=
  (sumEnumSigma.pack Γ f).1

end L

@[blueprint "uni:rep-sum-enum-sigma"
  (statement := /-- The rule \texttt{sum\_enum\_sigma} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.sum_enum_sigma {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} {κ : Type*}
    {ι : κ → Type*} [Fintype κ] [FinEnum κ] [∀ k, Fintype (ι k)] [∀ k, FinEnum (ι k)]
    (f : (Σ k, ι k) → Expr X) {d : ℕ} (hd : ∀ p, (f p).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c)
    (hc : d + 3 ≤ c) :
    LRealizes (L.sumEnumSigma.gen Γ f) H c
        (1400 * (Fintype.card (Σ k, ι k) + Fintype.card κ + 1) ^ 2 *
        (Expr.sizeList ((enum (Σ k, ι k)).map f) + Fintype.card κ + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ
        [.eq (.sum ((enum κ).map fun k => .sum ((enum (ι k)).map fun i => f ⟨k, i⟩)))
        (.sum ((enum (Σ k, ι k)).map f))]) :=
  (L.sumEnumSigma.pack Γ f).2 hd hΓ hc

namespace L

/-- `Certified.mul_mul_mul_comm_cert`. -/
def mulMulMulComm.pack (Γ : List (Atom X)) (a b d e : Expr X) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → max (max a.opDepth b.opDepth) (max d.opDepth e.opDepth) + 3 ≤ c →
          LRealizes gπ H c (280 * (a.size + b.size + d.size + e.size + Atom.sizeList Γ + 4))
          (Γ ⟹ᶜ [.eq (.mul (.mul a b) (.mul d e)) (.mul (.mul a d) (.mul b e))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have s1 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc (.mul a b) d e) rfl rfl hΓ
      (by depth_tac)
    have s2 := Lists.LRealizes.op_right_comm (H := H) (c := c) (Γ := Γ) .times a b d hΓ (by omega)
    simp only [Lists.Kind.op] at s2
    have s3 := LRealizes.congr_mul s2 (LRealizes.eq_refl (H := H) (c := c) (Γ := Γ) e hΓ (by omega))
      (by depth_tac)
    have s4 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc (.mul a d) b e) rfl rfl hΓ
      (by depth_tac)
    refine (LRealizes.eq_trans (LRealizes.eq_symm s1) (LRealizes.eq_trans s3 s4)).mono_cost ?_
    size_simp
    omega⟩

/-- The generator of `mul_mul_mul_comm_cert`. -/
def mulMulMulComm.gen (Γ : List (Atom X)) (a b d e : Expr X) : List (FStep X) :=
  (mulMulMulComm.pack Γ a b d e).1

end L

@[blueprint "uni:rep-mul-mul-mul-comm-cert"
  (statement := /-- The rule \texttt{mul\_mul\_mul\_comm\_cert} of the representation algebra, with
      the list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.mul_mul_mul_comm_cert {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    (a b d e : Expr X) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (max a.opDepth b.opDepth) (max d.opDepth e.opDepth) + 3 ≤ c) :
    LRealizes (L.mulMulMulComm.gen Γ a b d e) H c
        (280 * (a.size + b.size + d.size + e.size + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (.mul (.mul a b) (.mul d e)) (.mul (.mul a d) (.mul b e))]) :=
  (L.mulMulMulComm.pack Γ a b d e).2 hΓ hc

end SumRules

/-! ### The library's statements, recovered -/

section Recovered

example : type_of% @Certified.sum_map_perm := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.sum_map_perm <;> assumption

example : type_of% @Certified.sum_enum_equiv := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.sum_enum_equiv <;> assumption

example : type_of% @Certified.sum_enum_sum := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.sum_enum_sum <;> assumption

example : type_of% @Certified.sum_flatMap_perm := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.sum_flatMap_perm <;> assumption

example : type_of% @Certified.sum_enum_prod := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.sum_enum_prod <;> assumption

example : type_of% @Certified.sum_enum_sigma := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.sum_enum_sigma <;> assumption

example : type_of% @Certified.mul_mul_mul_comm_cert := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.mul_mul_mul_comm_cert <;> assumption

end Recovered

end Certified

namespace BlockProduct

open Certified

universe u

variable {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι κ : Type*}

section Rules

namespace P

/-- `BlockProduct.termExpr_restrict`. -/
noncomputable def termExprRestrict.pack (Γ : List (Atom X)) (F : BlockProduct blk ι)
    (ρ : X → Option Bool) (i : ι) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 2 ≤ c → LRealizes gπ H c
          (25 * ((F.termExpr i).size + Atom.sizeList Γ) ^ 2)
          (Γ ⟹ᶜ [.eq ((F.termExpr i).restrict ρ) ((F.restrict ρ).termExpr i)])} :=
  ⟨_, fun {H c} hΓ hc => by
    have e1 : (F.termExpr i).restrict ρ = .mul (.const (F.coeff i))
        (.prod ((List.finRange L).map fun j => (F.tabExpr i j).restrict ρ)) := by
      simp only [termExpr, Expr.restrict, Expr.restrictList_eq_map, List.map_map]
      rfl
    have e2 : (F.restrict ρ).termExpr i = .mul (.const (F.coeff i))
        (.prod ((List.finRange L).map fun j => (F.restrict ρ).tabExpr i j)) := rfl
    rw [e1, e2]
    have hda : Expr.opDepthList ((List.finRange L).map fun j => (F.tabExpr i j).restrict ρ)
        = 0 := Nat.le_zero.1 (opDepthList_map_of_le _ _ fun _ _ => le_of_eq rfl)
    have hdb := (F.restrict ρ).opDepthList_tabExpr i (List.finRange L)
    have q1 := Example.LRealizes.prod_congr_tt (H := H) (c := c) (List.finRange L)
        (Layout.blockVars blk)
      (fun j => (F.tabExpr i j).restrict ρ) (fun j => (F.restrict ρ).tabExpr i j)
      (fun j _ => List.Subset.refl _) (fun j _ => List.Subset.refl _)
      (fun j _ σ => by
        rw [Expr.eval_restrict, eval_tabExpr, eval_tabExpr]
        rfl)
      (by rw [hda, hdb]; omega)
    have q2 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) (c := c) (Γ := [])
      (Expr.const (F.coeff i)) (Example.depthList_nil_le c) (Nat.zero_le c)) q1
      (by simp only [Expr.opDepth, hda, hdb]; omega)
    refine (Lists.LRealizes.weaken q2 hΓ).mono_cost ?_
    have hT := F.size_termExpr i
    have hL := Expr.length_le_sizeList ((List.finRange L).map fun j => F.tabExpr i j)
    rw [List.length_map] at hL
    have hA := sizeList_map_mono (List.finRange L) (fun j => (F.tabExpr i j).restrict ρ)
      (fun j => F.tabExpr i j) fun j _ => Literals.size_restrict_le ρ _
    have hB := sizeList_map_mono (List.finRange L) (fun j => (F.restrict ρ).tabExpr i j)
      (fun j => F.tabExpr i j) fun j _ => size_tabExpr_restrict_le F ρ i j
    have hS := sum_tt_cost_le (List.finRange L) (fun j => (Layout.blockVars blk j).length)
      (fun j => ((F.tabExpr i j).restrict ρ).size + ((F.restrict ρ).tabExpr i j).size + 2)
      (fun j => F.tabExpr i j)
      (2 * Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) + 2)
      (fun j _ => by have := F.two_pow_le_size_tabExpr i j; omega)
      (fun j hj => by
        have h1 := Literals.size_restrict_le ρ (F.tabExpr i j)
        have h2 := size_tabExpr_restrict_le F ρ i j
        have h3 := Expr.size_le_sizeList (List.mem_map_of_mem (f := fun j => F.tabExpr i j) hj)
        omega)
    size_simp
    generalize Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) = T at *
    generalize Expr.sizeList ((List.finRange L).map fun j => (F.tabExpr i j).restrict ρ) = A at *
    generalize Expr.sizeList ((List.finRange L).map fun j => (F.restrict ρ).tabExpr i j) = B at *
    generalize (List.map (fun j => 2 ^ (Layout.blockVars blk j).length *
      (((F.tabExpr i j).restrict ρ).size + ((F.restrict ρ).tabExpr i j).size + 2))
      (List.finRange L)).sum = S at *
    generalize (F.coeff i).natAbs.size = u at *
    generalize Atom.sizeList Γ = g at *
    generalize (List.finRange L).length = n at *
    rw [hT]
    have h2 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * T + 2 by omega)
      (show 2 * (A + B) + n + 4 ≤ 5 * T + 4 by omega)
    nlinarith [h2, hS, Nat.zero_le (u * T), Nat.zero_le (T * g), Nat.zero_le (u * g),
      Nat.zero_le (u * u), Nat.zero_le (g * g)]⟩

/-- The generator of `termExpr_restrict`. -/
noncomputable def termExprRestrict.gen (Γ : List (Atom X)) (F : BlockProduct blk ι)
    (ρ : X → Option Bool) (i : ι) : List (FStep X) :=
  (termExprRestrict.pack Γ F ρ i).1

end P

@[blueprint "uni:rep-termexpr-restrict"
  (statement := /-- The rule \texttt{termExpr\_restrict} of the representation algebra, with the
      list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.termExpr_restrict {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    (F : BlockProduct blk ι) (ρ : X → Option Bool) (i : ι) (hΓ : Atom.depthList Γ ≤ c) (hc : 2 ≤ c)
    :
    LRealizes (P.termExprRestrict.gen Γ F ρ i) H c
        (25 * ((F.termExpr i).size + Atom.sizeList Γ) ^ 2)
        (Γ ⟹ᶜ [.eq ((F.termExpr i).restrict ρ) ((F.restrict ρ).termExpr i)]) :=
  (P.termExprRestrict.pack Γ F ρ i).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_restrict`. -/
noncomputable def toExprRestrict.pack [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (ρ : X → Option Bool) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 3 ≤ c → LRealizes gπ H c (40 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
          (Γ ⟹ᶜ [.eq (F.toExpr.restrict ρ) (F.restrict ρ).toExpr])} :=
  ⟨_, fun {H c} hΓ hc => by
    have e1 : F.toExpr.restrict ρ = .sum ((enum ι).map fun i => (F.termExpr i).restrict ρ) := by
      simp only [toExpr, Expr.restrict, Expr.restrictList_eq_map, List.map_map]
      rfl
    rw [e1]
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    have hda : Expr.opDepthList ((enum ι).map fun i => (F.termExpr i).restrict ρ) ≤ 2 :=
      opDepthList_map_of_le _ _ fun i _ => by rw [Literals.opDepth_restrict, opDepth_termExpr]
    have hdb := (F.restrict ρ).opDepthList_termExpr_le (enum ι)
    have h := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum ι)
      (fun i => (F.termExpr i).restrict ρ) (F.restrict ρ).termExpr _ (fun _ => 25 * W ^ 2)
      (fun i _ => (LRealizes.termExpr_restrict F ρ i hΓ (by omega)).mono_cost (by
        have := F.size_termExpr_lt_toExpr i
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
      hΓ (by omega)
    refine h.mono_cost ?_
    have hn := F.card_lt_size_toExpr
    have hN := F.size_toExpr
    have hA := sizeList_map_mono (enum ι) (fun i => (F.termExpr i).restrict ρ) F.termExpr
      fun i _ => Literals.size_restrict_le ρ _
    have hB := sizeList_map_mono (enum ι) (F.restrict ρ).termExpr F.termExpr
      fun i _ => size_termExpr_restrict_le F ρ i
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum]
    generalize Expr.sizeList ((enum ι).map F.termExpr) = N at *
    generalize Expr.sizeList ((enum ι).map fun i => (F.termExpr i).restrict ρ) = A at *
    generalize Expr.sizeList ((enum ι).map (F.restrict ρ).termExpr) = B at *
    generalize Fintype.card ι = n at *
    generalize Atom.sizeList Γ = g at *
    have h1 : n * (25 * W ^ 2) ≤ W * (25 * W ^ 2) := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
      (show 2 * (A + B) + g + n + 4 ≤ 5 * W by omega)
    have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    nlinarith [h1, h2, h3]⟩

/-- The generator of `toExpr_restrict`. -/
noncomputable def toExprRestrict.gen [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (ρ : X → Option Bool) : List (FStep X) :=
  (toExprRestrict.pack Γ F ρ).1

end P

@[blueprint "uni:rep-toexpr-restrict"
  (statement := /-- The rule \texttt{toExpr\_restrict} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.toExpr_restrict {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} [Fintype ι]
    [FinEnum ι] (F : BlockProduct blk ι) (ρ : X → Option Bool) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 3 ≤ c) :
    LRealizes (P.toExprRestrict.gen Γ F ρ) H c (40 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq (F.toExpr.restrict ρ) (F.restrict ρ).toExpr]) :=
  (P.toExprRestrict.pack Γ F ρ).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_restrict_lits`. -/
noncomputable def toExprRestrictLits.pack [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (ρ : X → Option Bool) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      (∀ v b, ρ v = some b → Atom.lit v b ∈ Γ) → Atom.depthList Γ ≤ c → 3 ≤ c → LRealizes gπ H c
          (200 * (F.toExpr.size + Atom.sizeList Γ) ^ 3) (Γ ⟹ᶜ [.eq F.toExpr (F.restrict ρ).toExpr])}
          :=
  ⟨_, fun {H c} hρ hΓ hc => by
    have h1 := LRealizes.restrict_eq (H := H) (c := c) (Γ := Γ) F.toExpr ρ
      (fun v _ b hb => hρ v b hb) hΓ (le_trans F.opDepth_toExpr_le hc)
    have h2 := LRealizes.toExpr_restrict F (H := H) (c := c) (Γ := Γ) ρ hΓ hc
    refine (LRealizes.eq_trans h1 h2).mono_cost ?_
    have hr := Literals.size_restrict_le ρ F.toExpr
    have hr' := F.size_toExpr_restrict_le ρ
    have hpos := Expr.size_pos F.toExpr
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    generalize (F.toExpr.restrict ρ).size = a at *
    generalize (F.restrict ρ).toExpr.size = b at *
    generalize F.toExpr.size = e at *
    generalize Atom.sizeList Γ = g at *
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (show e ≤ W by omega))
      (show e + g + 1 ≤ 2 * W by omega)
    have h4 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
    have h6 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith [h3, h4, h5, h6]⟩

/-- The generator of `toExpr_restrict_lits`. -/
noncomputable def toExprRestrictLits.gen [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (ρ : X → Option Bool) : List (FStep X) :=
  (toExprRestrictLits.pack Γ F ρ).1

end P

@[blueprint "uni:rep-toexpr-restrict-lits"
  (statement := /-- The rule \texttt{toExpr\_restrict\_lits} of the representation algebra, with the
      list named: under the hypotheses and with the cost of the library's rule, the generator
      realizes its judgement. -/)]
theorem LRealizes.toExpr_restrict_lits {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (ρ : X → Option Bool)
    (hρ : ∀ v b, ρ v = some b → Atom.lit v b ∈ Γ) (hΓ : Atom.depthList Γ ≤ c) (hc : 3 ≤ c) :
    LRealizes (P.toExprRestrictLits.gen Γ F ρ) H c (200 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq F.toExpr (F.restrict ρ).toExpr]) :=
  (P.toExprRestrictLits.pack Γ F ρ).2 hρ hΓ hc

namespace P

/-- `BlockProduct.toExpr_add`. -/
noncomputable def toExprAdd.pack [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (G : BlockProduct blk κ) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 5 ≤ c → LRealizes gπ H c
          (2200 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 3)
          (Γ ⟹ᶜ [.eq (F.add G).toExpr (.add F.toExpr G.toExpr)])} :=
  ⟨_, fun {H c} hΓ hc => by
    have h := LRealizes.sum_enum_sum (H := H) (c := c) (Γ := Γ) (F.add G).termExpr (d := 2)
      (fun x => le_of_eq (opDepth_termExpr _ x)) hΓ (by omega)
    refine LRealizes.mono_cost h ?_
    have hs := size_toExpr_add F G
    have hn := F.card_lt_size_toExpr
    have hm := G.card_lt_size_toExpr
    rw [size_toExpr (F.add G)] at hs
    rw [Fintype.card_sum]
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    generalize Expr.sizeList ((enum (ι ⊕ κ)).map (F.add G).termExpr) = N at *
    have h1 : (Fintype.card ι + Fintype.card κ + 1) ^ 2 ≤ W ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 := Nat.mul_le_mul h1 (show N + Atom.sizeList Γ + 4 ≤ 2 * W by omega)
    nlinarith [h2]⟩

/-- The generator of `toExpr_add`. -/
noncomputable def toExprAdd.gen [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (G : BlockProduct blk κ) : List (FStep X) :=
  (toExprAdd.pack Γ F G).1

end P

@[blueprint "uni:rep-toexpr-add"
  (statement := /-- The rule \texttt{toExpr\_add} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.toExpr_add {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} [Fintype ι]
    [FinEnum ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk κ)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    LRealizes (P.toExprAdd.gen Γ F G) H c
        (2200 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq (F.add G).toExpr (.add F.toExpr G.toExpr)]) :=
  (P.toExprAdd.pack Γ F G).2 hΓ hc

namespace P

/-- `BlockProduct.termExpr_smul`. -/
noncomputable def termExprSmul.pack (Γ : List (Atom X)) (k : ℤ) (F : BlockProduct blk ι) (i : ι) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 3 ≤ c → LRealizes gπ H c
          (130 * ((F.termExpr i).size + k.natAbs.size + Atom.sizeList Γ))
          (Γ ⟹ᶜ [.eq ((smul k F).termExpr i) (.mul (.const k) (F.termExpr i))])} :=
  ⟨_, fun {H c} hΓ hc => by
    let P : Expr X := .prod ((List.finRange L).map fun j => F.tabExpr i j)
    have hP : P = .prod ((List.finRange L).map fun j => F.tabExpr i j) := rfl
    have hdP : P.opDepth = 1 := by
      rw [hP]
      simp only [Expr.opDepth, opDepthList_tabExpr]
    have hsP : P.size = Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) + 1 := by
      rw [hP]
      rfl
    have e1 := LRealizes.closed_eq (H := H) (c := c) (Γ := Γ) (Expr.const (k * F.coeff i))
      (.mul (.const k) (.const (F.coeff i))) rfl rfl (fun _ => rfl) hΓ
      (by simp only [Expr.opDepth]; omega)
    have e2 := LRealizes.congr_mul e1 (LRealizes.eq_refl (H := H) (c := c) (Γ := Γ) P hΓ (by omega))
      (by simp only [Expr.opDepth, hdP]; omega)
    have e3 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ)
      (.mulAssoc (.const k) (.const (F.coeff i)) P) rfl rfl hΓ
      (by simp only [Atom.depthList, Atom.depth, Expr.opDepth, hdP]; omega)
    have h := LRealizes.eq_trans e2 e3
    have e : (smul k F).termExpr i = .mul (.const (k * F.coeff i)) P := by
      rw [hP]
      rfl
    have e' : F.termExpr i = .mul (.const (F.coeff i)) P := by
      rw [hP]
      rfl
    rw [e, e']
    refine h.mono_cost ?_
    have hku := natAbs_size_mul_le k (F.coeff i)
    size_simp
    omega⟩

/-- The generator of `termExpr_smul`. -/
noncomputable def termExprSmul.gen (Γ : List (Atom X)) (k : ℤ) (F : BlockProduct blk ι) (i : ι) :
    List (FStep X) :=
  (termExprSmul.pack Γ k F i).1

end P

@[blueprint "uni:rep-termexpr-smul"
  (statement := /-- The rule \texttt{termExpr\_smul} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.termExpr_smul {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} (k : ℤ)
    (F : BlockProduct blk ι) (i : ι) (hΓ : Atom.depthList Γ ≤ c) (hc : 3 ≤ c) :
    LRealizes (P.termExprSmul.gen Γ k F i) H c
        (130 * ((F.termExpr i).size + k.natAbs.size + Atom.sizeList Γ))
        (Γ ⟹ᶜ [.eq ((smul k F).termExpr i) (.mul (.const k) (F.termExpr i))]) :=
  (P.termExprSmul.pack Γ k F i).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_smul`. -/
noncomputable def toExprSmul.pack [Fintype ι] [FinEnum ι] (Γ : List (Atom X)) (k : ℤ)
    (F : BlockProduct blk ι) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 6 ≤ c → LRealizes gπ H c
          (50000 * (F.toExpr.size + k.natAbs.size + Atom.sizeList Γ) ^ 3)
          (Γ ⟹ᶜ [.eq (smul k F).toExpr (.mul (.const k) F.toExpr)])} :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + k.natAbs.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    have hda := (smul k F).opDepthList_termExpr_le (enum ι)
    have hdb : Expr.opDepthList ((enum ι).map fun i => Expr.mul (.const k) (F.termExpr i)) ≤ 3 :=
      opDepthList_map_of_le _ _ fun i _ => by
        simp only [Expr.opDepth, opDepth_termExpr]
        omega
    have hdc := F.opDepthList_termExpr_le (enum ι)
    have h1 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum ι) (smul k F).termExpr
      (fun i => Expr.mul (.const k) (F.termExpr i)) _ (fun _ => 130 * W)
      (fun i _ => (LRealizes.termExpr_smul k F i hΓ (by omega)).mono_cost (by
        have := F.size_termExpr_lt_toExpr i
        exact Nat.mul_le_mul_left _ (by omega)))
      hΓ (by omega)
    have h2 := LRealizes.sum_const_mul (H := H) (c := c) (Γ := Γ) (enum ι) (.const k) F.termExpr hΓ
      (by simp only [Expr.opDepth]; omega)
    refine (LRealizes.eq_trans h1 h2).mono_cost ?_
    have hn := F.card_lt_size_toExpr
    have hN := F.size_toExpr
    have hA := Certified.sizeList_map_le (enum ι) (smul k F).termExpr W fun i _ => by
      have h1 := size_termExpr_smul_le k F i
      have h2 := F.size_termExpr_lt_toExpr i
      omega
    have hB := Certified.sizeList_map_le (enum ι) (fun i => Expr.mul (.const k) (F.termExpr i))
      (W + 2) fun i _ => by
      have h2 := F.size_termExpr_lt_toExpr i
      simp only [Expr.size]
      omega
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, Expr.size] at hA hB ⊢
    generalize Expr.sizeList ((enum ι).map F.termExpr) = N at *
    generalize Expr.sizeList ((enum ι).map (smul k F).termExpr) = A at *
    generalize Expr.sizeList ((enum ι).map fun i => Expr.mul (.const k) (F.termExpr i)) = B at *
    generalize Fintype.card ι = n at *
    generalize Atom.sizeList Γ = g at *
    generalize k.natAbs.size = pk at *
    have hnW : n ≤ W := by omega
    have hA' : A ≤ W * W := hA.trans (Nat.mul_le_mul_right _ hnW)
    have hB' : B ≤ W * (W + 2) := hB.trans (Nat.mul_le_mul_right _ hnW)
    have b1 : n * (130 * W) ≤ W * (130 * W) := Nat.mul_le_mul_right _ hnW
    have b2 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
      (show 2 * (A + B) + g + n + 4 ≤ 4 * (W * W) + 9 * W by nlinarith)
    have b3 : n * (pk + 2 + 1) ≤ W * (3 * W) := Nat.mul_le_mul hnW (by omega)
    have b4 := Nat.mul_le_mul (Nat.mul_le_mul_left 5100 (show n + 1 ≤ W by omega))
      (show N + n * (pk + 2 + 1) + (pk + 2) + g + 4 ≤ 3 * (W * W) + 6 * W by nlinarith)
    have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
    have h5 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith [b1, b2, b4, h3, h4, h5, hA', hB']⟩

/-- The generator of `toExpr_smul`. -/
noncomputable def toExprSmul.gen [Fintype ι] [FinEnum ι] (Γ : List (Atom X)) (k : ℤ)
    (F : BlockProduct blk ι) : List (FStep X) :=
  (toExprSmul.pack Γ k F).1

end P

@[blueprint "uni:rep-toexpr-smul"
  (statement := /-- The rule \texttt{toExpr\_smul} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.toExpr_smul {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} [Fintype ι]
    [FinEnum ι] (k : ℤ) (F : BlockProduct blk ι) (hΓ : Atom.depthList Γ ≤ c) (hc : 6 ≤ c) :
    LRealizes (P.toExprSmul.gen Γ k F) H c
        (50000 * (F.toExpr.size + k.natAbs.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq (smul k F).toExpr (.mul (.const k) F.toExpr)]) :=
  (P.toExprSmul.pack Γ k F).2 hΓ hc

namespace P

/-- `BlockProduct.termExpr_neg`. -/
noncomputable def termExprNeg.pack (Γ : List (Atom X)) (F : BlockProduct blk ι) (i : ι) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 5 ≤ c → LRealizes gπ H c
          (8500 * ((F.termExpr i).size + Atom.sizeList Γ))
          (Γ ⟹ᶜ [.eq (F.neg.termExpr i) (.neg (F.termExpr i))])} :=
  ⟨_, fun {H c} hΓ hc => by
    let P : Expr X := .prod ((List.finRange L).map fun j => F.tabExpr i j)
    have hP : P = .prod ((List.finRange L).map fun j => F.tabExpr i j) := rfl
    have hdP : P.opDepth = 1 := by
      rw [hP]
      simp only [Expr.opDepth, opDepthList_tabExpr]
    have hsP : P.size = Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) + 1 := by
      rw [hP]
      rfl
    have e1 := LRealizes.closed_eq (H := H) (c := c) (Γ := Γ) (Expr.const (-1 * F.coeff i))
      (.neg (.const (F.coeff i))) rfl rfl (fun _ => by simp [Expr.eval]) hΓ
      (by simp only [Expr.opDepth]; omega)
    have e2 := LRealizes.congr_mul e1 (LRealizes.eq_refl (H := H) (c := c) (Γ := Γ) P hΓ (by omega))
      (by simp only [Expr.opDepth, hdP]; omega)
    have e3 := LRealizes.neg_mul (H := H) (c := c) (Γ := Γ) (.const (F.coeff i)) P hΓ
      (by simp only [Expr.opDepth, hdP]; omega)
    have h := LRealizes.eq_trans e2 e3
    have e : F.neg.termExpr i = .mul (.const (-1 * F.coeff i)) P := by
      rw [hP]
      rfl
    have e' : F.termExpr i = .mul (.const (F.coeff i)) P := by
      rw [hP]
      rfl
    rw [e, e']
    refine h.mono_cost ?_
    have hku : (-1 * F.coeff i).natAbs = (F.coeff i).natAbs := by simp
    size_simp
    rw [hku]
    omega⟩

/-- The generator of `termExpr_neg`. -/
noncomputable def termExprNeg.gen (Γ : List (Atom X)) (F : BlockProduct blk ι) (i : ι) : List
    (FStep X) :=
  (termExprNeg.pack Γ F i).1

end P

@[blueprint "uni:rep-termexpr-neg"
  (statement := /-- The rule \texttt{termExpr\_neg} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.termExpr_neg {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}
    (F : BlockProduct blk ι) (i : ι) (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    LRealizes (P.termExprNeg.gen Γ F i) H c (8500 * ((F.termExpr i).size + Atom.sizeList Γ))
        (Γ ⟹ᶜ [.eq (F.neg.termExpr i) (.neg (F.termExpr i))]) :=
  (P.termExprNeg.pack Γ F i).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_neg`. -/
noncomputable def toExprNeg.pack [Fintype ι] [FinEnum ι] (Γ : List (Atom X))
    (F : BlockProduct blk ι) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 6 ≤ c → LRealizes gπ H c
          (50000 * (F.toExpr.size + Atom.sizeList Γ) ^ 3) (Γ ⟹ᶜ [.eq F.neg.toExpr (.neg F.toExpr)])}
          :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    have hda := F.neg.opDepthList_termExpr_le (enum ι)
    have hdb : Expr.opDepthList ((enum ι).map fun i => Expr.neg (F.termExpr i)) ≤ 3 :=
      opDepthList_map_of_le _ _ fun i _ => by
        simp only [Expr.opDepth, opDepth_termExpr]
        omega
    have hdc := F.opDepthList_termExpr_le (enum ι)
    have h1 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum ι) F.neg.termExpr
      (fun i => Expr.neg (F.termExpr i)) _ (fun _ => 8500 * W)
      (fun i _ => (LRealizes.termExpr_neg F i hΓ (by omega)).mono_cost (by
        have := F.size_termExpr_lt_toExpr i
        exact Nat.mul_le_mul_left _ (by omega)))
      hΓ (by omega)
    have h2 := LRealizes.sum_neg (H := H) (c := c) (Γ := Γ) (enum ι) F.termExpr hΓ (by omega)
    refine (LRealizes.eq_trans h1 h2).mono_cost ?_
    have hn := F.card_lt_size_toExpr
    have hN := F.size_toExpr
    have hA := sizeList_map_mono (enum ι) F.neg.termExpr F.termExpr
      fun i _ => le_of_eq (size_termExpr_neg F i)
    have hB := Lists.sizeList_map_neg (enum ι) F.termExpr
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, Expr.size] at hB ⊢
    generalize Expr.sizeList ((enum ι).map F.termExpr) = N at *
    generalize Expr.sizeList ((enum ι).map F.neg.termExpr) = A at *
    generalize Expr.sizeList ((enum ι).map fun i => Expr.neg (F.termExpr i)) = B at *
    generalize Fintype.card ι = n at *
    generalize Atom.sizeList Γ = g at *
    have b1 : n * (8500 * W) ≤ W * (8500 * W) := Nat.mul_le_mul_right _ (by omega)
    have b2 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
      (show 2 * (A + B) + g + n + 4 ≤ 7 * W by omega)
    have b3 := Nat.mul_le_mul (Nat.mul_le_mul_left 10000
      (Nat.pow_le_pow_left (show n + 1 ≤ W by omega) 2)) (show 3 * N + g + 4 ≤ 4 * W by omega)
    have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
    have h5 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith [b1, b2, b3, h3, h4, h5]⟩

/-- The generator of `toExpr_neg`. -/
noncomputable def toExprNeg.gen [Fintype ι] [FinEnum ι] (Γ : List (Atom X)) (F : BlockProduct blk ι)
    : List (FStep X) :=
  (toExprNeg.pack Γ F).1

end P

@[blueprint "uni:rep-toexpr-neg"
  (statement := /-- The rule \texttt{toExpr\_neg} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.toExpr_neg {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} [Fintype ι]
    [FinEnum ι] (F : BlockProduct blk ι) (hΓ : Atom.depthList Γ ≤ c) (hc : 6 ≤ c) :
    LRealizes (P.toExprNeg.gen Γ F) H c (50000 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq F.neg.toExpr (.neg F.toExpr)]) :=
  (P.toExprNeg.pack Γ F).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_sub`. -/
noncomputable def toExprSub.pack [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (G : BlockProduct blk κ) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 6 ≤ c → LRealizes gπ H c
          (53000 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 3)
          (Γ ⟹ᶜ [.eq (F.sub G).toExpr (.add F.toExpr (.neg G.toExpr))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have hdF := F.opDepth_toExpr_le
    have hdG := G.opDepth_toExpr_le
    have hdG' := G.neg.opDepth_toExpr_le
    have a1 := LRealizes.toExpr_add (H := H) (c := c) (Γ := Γ) F G.neg hΓ (by omega)
    have a2 := LRealizes.toExpr_neg (H := H) (c := c) (Γ := Γ) G hΓ hc
    have a3 := LRealizes.congr_add (LRealizes.eq_refl (H := H) (c := c) (Γ := Γ) F.toExpr hΓ
      (by omega)) a2 (by simp only [Expr.opDepth]; omega)
    refine (LRealizes.eq_trans a1 a3).mono_cost ?_
    have hs := size_toExpr_add F G.neg
    have hneg := size_toExpr_neg G
    have hF := Expr.size_pos F.toExpr
    have hG := Expr.size_pos G.toExpr
    simp only [Expr.size]
    rw [hneg] at hs ⊢
    obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
    rw [← hW]
    generalize (F.add G.neg).toExpr.size = a at *
    generalize F.toExpr.size = f at *
    generalize G.toExpr.size = g' at *
    generalize Atom.sizeList Γ = g at *
    have b1 : 50000 * (g' + g) ^ 3 ≤ 50000 * W ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have h4 : 4 * W ≤ W ^ 3 := by
      have : 4 ≤ W ^ 2 := by nlinarith
      calc 4 * W ≤ W ^ 2 * W := Nat.mul_le_mul_right _ this
        _ = W ^ 3 := by ring
    have h5 : 8 ≤ W ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ W ^ 3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith [b1, h4, h5]⟩

/-- The generator of `toExpr_sub`. -/
noncomputable def toExprSub.gen [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (Γ : List (Atom X))
    (F : BlockProduct blk ι) (G : BlockProduct blk κ) : List (FStep X) :=
  (toExprSub.pack Γ F G).1

end P

@[blueprint "uni:rep-toexpr-sub"
  (statement := /-- The rule \texttt{toExpr\_sub} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.toExpr_sub {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} [Fintype ι]
    [FinEnum ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk κ)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 6 ≤ c) :
    LRealizes (P.toExprSub.gen Γ F G) H c
        (53000 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq (F.sub G).toExpr (.add F.toExpr (.neg G.toExpr))]) :=
  (P.toExprSub.pack Γ F G).2 hΓ hc

namespace P

/-- `BlockProduct.toExpr_sigma`. -/
noncomputable def toExprSigma.pack {κ : Type*} {ι : κ → Type*} [Fintype κ] [FinEnum κ]
    [∀ k, Fintype (ι k)] [∀ k, FinEnum (ι k)] (Γ : List (Atom X))
    (F : (k : κ) → BlockProduct blk (ι k)) :
    {gπ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      Atom.depthList Γ ≤ c → 5 ≤ c → LRealizes gπ H c
          (5700 * ((sigma F).toExpr.size + Fintype.card κ + Atom.sizeList Γ) ^ 3)
          (Γ ⟹ᶜ [.eq (sigma F).toExpr (.sum ((enum κ).map fun k => (F k).toExpr))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have h := LRealizes.sum_enum_sigma (H := H) (c := c) (Γ := Γ) (sigma F).termExpr (d := 2)
      (fun p => le_of_eq (opDepth_termExpr _ p)) hΓ (by omega)
    refine LRealizes.mono_cost (LRealizes.eq_symm h) ?_
    have hs := size_toExpr_sigma F
    have hn := (sigma F).card_lt_size_toExpr
    have hN := (sigma F).size_toExpr
    simp only [Expr.size]
    obtain ⟨W, hW⟩ : ∃ W, W = (sigma F).toExpr.size + Fintype.card κ + Atom.sizeList Γ :=
      ⟨_, rfl⟩
    rw [← hW]
    generalize Expr.sizeList ((enum κ).map fun k => (F k).toExpr) = A at *
    generalize Expr.sizeList ((enum (Σ k, ι k)).map (sigma F).termExpr) = N at *
    generalize (sigma F).toExpr.size = s at *
    generalize Fintype.card (Σ k, ι k) = n at *
    generalize Fintype.card κ = m at *
    generalize Atom.sizeList Γ = g at *
    have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left 1400
      (Nat.pow_le_pow_left (show n + m + 1 ≤ W by omega) 2))
      (show N + m + g + 4 ≤ 4 * W by omega)
    have h4 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
    have h5 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith [b1, h4, h5]⟩

/-- The generator of `toExpr_sigma`. -/
noncomputable def toExprSigma.gen {κ : Type*} {ι : κ → Type*} [Fintype κ] [FinEnum κ]
    [∀ k, Fintype (ι k)] [∀ k, FinEnum (ι k)] (Γ : List (Atom X))
    (F : (k : κ) → BlockProduct blk (ι k)) : List (FStep X) :=
  (toExprSigma.pack Γ F).1

end P

@[blueprint "uni:rep-toexpr-sigma"
  (statement := /-- The rule \texttt{toExpr\_sigma} of the representation algebra, with the list
      named: under the hypotheses and with the cost of the library's rule, the generator realizes
      its judgement. -/)]
theorem LRealizes.toExpr_sigma {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)} {κ : Type*}
    {ι : κ → Type*} [Fintype κ] [FinEnum κ] [∀ k, Fintype (ι k)] [∀ k, FinEnum (ι k)]
    (F : (k : κ) → BlockProduct blk (ι k)) (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    LRealizes (P.toExprSigma.gen Γ F) H c
        (5700 * ((sigma F).toExpr.size + Fintype.card κ + Atom.sizeList Γ) ^ 3)
        (Γ ⟹ᶜ [.eq (sigma F).toExpr (.sum ((enum κ).map fun k => (F k).toExpr))]) :=
  (P.toExprSigma.pack Γ F).2 hΓ hc

end Rules

/-! ### The library's statements, recovered -/

section Recovered

example : type_of% @BlockProduct.termExpr_restrict := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.termExpr_restrict <;> assumption

example : type_of% @BlockProduct.toExpr_restrict := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_restrict <;> assumption

example : type_of% @BlockProduct.toExpr_restrict_lits := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_restrict_lits <;> assumption

example : type_of% @BlockProduct.toExpr_add := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_add <;> assumption

example : type_of% @BlockProduct.termExpr_smul := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.termExpr_smul <;> assumption

example : type_of% @BlockProduct.toExpr_smul := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_smul <;> assumption

example : type_of% @BlockProduct.termExpr_neg := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.termExpr_neg <;> assumption

example : type_of% @BlockProduct.toExpr_neg := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_neg <;> assumption

example : type_of% @BlockProduct.toExpr_sub := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_sub <;> assumption

example : type_of% @BlockProduct.toExpr_sigma := by
  intros
  classical
  apply LRealizes.derives
  apply LRealizes.toExpr_sigma <;> assumption

end Recovered

end BlockProduct

end TC0SubExp
