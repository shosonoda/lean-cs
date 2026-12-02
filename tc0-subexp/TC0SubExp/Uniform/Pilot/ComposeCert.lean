import TC0SubExp.Uniform.Pilot.Compose
import TC0SubExp.Uniform.Pilot.Interface

/-!
# Certificates of the generators of `Compose.lean` (pilot U0, part P1)

For every generator `X.gen` of `TC0SubExp/Uniform/Pilot/Compose.lean`: the function
`x ↦ X.gen (a₁ x) … (aₙ x)` is polynomial-time in every `PolyTimeModel`, if the data
`a₁, …, aₙ` are polynomial-time functions of `x`. The statement has this compositional form so
that it is a `fun_prop` lemma: the certificate of a generator uses the certificates of the
generators it calls, and never unfolds them (local certificates).

Every certificate in this file is proved by the standard tactic `gen_cert [X.gen, X.pack]`.
-/

namespace TC0SubExp

open Formula

namespace PTK

variable [PolyTimeModel] {α W : Type} [HasCode α] [HasCode W]
  {A B C : α → Formula W} {Γ Δ Γ' Δ' Γ₁ Γ₂ Δ₁ Δ₂ : α → List (Formula W)}
  {π π₁ π₂ : α → Derivation W}

/-! ### The primitives -/

/-- Certificate of the generator of a hypothesis. -/
@[fun_prop] theorem genHyp_polyTime {S : α → Sequent W} (hS : PolyTime S) :
    PolyTime (fun x => genHyp (S x)) := by
  simp only [genHyp]
  fun_prop

/-- Certificate of the generator of `Realizes.chain` (concatenation). -/
example (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) : PolyTime (fun x => π₁ x ++ π₂ x) := by
  fun_prop

/-! ### Weakening and cut -/

@[fun_prop] theorem weaken.gen_polyTime
    (hΓ' : PolyTime Γ') (hΔ' : PolyTime Δ') (hπ : PolyTime π) :
    PolyTime (fun x => weaken.gen (Γ x) (Δ x) (Γ' x) (Δ' x) (π x)) := by
  gen_cert [weaken.gen, weaken.pack]

@[fun_prop] theorem weakenOfDepthLe.gen_polyTime
    (hΓ' : PolyTime Γ') (hΔ' : PolyTime Δ') (hπ : PolyTime π) :
    PolyTime (fun x => weakenOfDepthLe.gen (Γ x) (Δ x) (Γ' x) (Δ' x) (π x)) := by
  gen_cert [weakenOfDepthLe.gen, weakenOfDepthLe.pack]

@[fun_prop] theorem cut.gen_polyTime (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => cut.gen (A x) (Γ x) (Δ x) (π₁ x) (π₂ x)) := by
  gen_cert [cut.gen, cut.pack]

@[fun_prop] theorem cutOfSubset.gen_polyTime (hA : PolyTime A)
    (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x =>
      cutOfSubset.gen (A x) (Γ₁ x) (Γ₂ x) (Δ₁ x) (Δ₂ x) (Γ x) (Δ x) (π₁ x) (π₂ x)) := by
  gen_cert [cutOfSubset.gen, cutOfSubset.pack]

@[fun_prop] theorem cutAppend.gen_polyTime (hA : PolyTime A) (hΓ₁ : PolyTime Γ₁)
    (hΓ₂ : PolyTime Γ₂) (hΔ₁ : PolyTime Δ₁) (hΔ₂ : PolyTime Δ₂) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => cutAppend.gen (A x) (Γ₁ x) (Γ₂ x) (Δ₁ x) (Δ₂ x) (π₁ x) (π₂ x)) := by
  gen_cert [cutAppend.gen, cutAppend.pack]

@[fun_prop] theorem cutAppendLe.gen_polyTime (hA : PolyTime A) (hΓ₁ : PolyTime Γ₁)
    (hΓ₂ : PolyTime Γ₂) (hΔ₁ : PolyTime Δ₁) (hΔ₂ : PolyTime Δ₂) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => cutAppendLe.gen (A x) (Γ₁ x) (Γ₂ x) (Δ₁ x) (Δ₂ x) (π₁ x) (π₂ x)) := by
  gen_cert [cutAppendLe.gen, cutAppendLe.pack]

/-! ### Negation rules and identities -/

@[fun_prop] theorem negL.gen_polyTime (hA : PolyTime A) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hπ : PolyTime π) : PolyTime (fun x => negL.gen (A x) (Γ x) (Δ x) (π x)) := by
  gen_cert [negL.gen, negL.pack]

@[fun_prop] theorem negR.gen_polyTime (hA : PolyTime A) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hπ : PolyTime π) : PolyTime (fun x => negR.gen (A x) (Γ x) (Δ x) (π x)) := by
  gen_cert [negR.gen, negR.pack]

@[fun_prop] theorem ax.gen_polyTime (hA : PolyTime A) : PolyTime (fun x => ax.gen (A x)) := by
  gen_cert [ax.gen, ax.pack]

@[fun_prop] theorem negAxLeft.gen_polyTime (hA : PolyTime A) :
    PolyTime (fun x => negAxLeft.gen (A x)) := by
  gen_cert [negAxLeft.gen, negAxLeft.pack]

@[fun_prop] theorem negAxRight.gen_polyTime (hA : PolyTime A) :
    PolyTime (fun x => negAxRight.gen (A x)) := by
  gen_cert [negAxRight.gen, negAxRight.pack]

@[fun_prop] theorem negNegLeft.gen_polyTime (hA : PolyTime A) :
    PolyTime (fun x => negNegLeft.gen (A x)) := by
  gen_cert [negNegLeft.gen, negNegLeft.pack]

@[fun_prop] theorem negNegRight.gen_polyTime (hA : PolyTime A) :
    PolyTime (fun x => negNegRight.gen (A x)) := by
  gen_cert [negNegRight.gen, negNegRight.pack]

@[fun_prop] theorem negLInv.gen_polyTime (hA : PolyTime A) (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) (hπ : PolyTime π) :
    PolyTime (fun x => negLInv.gen (A x) (Γ x) (Δ x) (π x)) := by
  gen_cert [negLInv.gen, negLInv.pack]

@[fun_prop] theorem negRInv.gen_polyTime (hA : PolyTime A) (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) (hπ : PolyTime π) :
    PolyTime (fun x => negRInv.gen (A x) (Γ x) (Δ x) (π x)) := by
  gen_cert [negRInv.gen, negRInv.pack]

/-! ### Modus ponens and transitivity -/

@[fun_prop] theorem mp.gen_polyTime (hA : PolyTime A) (hB : PolyTime B) (hΓ : PolyTime Γ)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => mp.gen (A x) (B x) (Γ x) (π₁ x) (π₂ x)) := by
  gen_cert [mp.gen, mp.pack]

@[fun_prop] theorem mpAppend.gen_polyTime (hA : PolyTime A) (hB : PolyTime B)
    (hΓ₁ : PolyTime Γ₁) (hΓ₂ : PolyTime Γ₂) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => mpAppend.gen (A x) (B x) (Γ₁ x) (Γ₂ x) (π₁ x) (π₂ x)) := by
  gen_cert [mpAppend.gen, mpAppend.pack]

@[fun_prop] theorem trans.gen_polyTime (hA : PolyTime A) (hB : PolyTime B) (hC : PolyTime C)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => trans.gen (A x) (B x) (C x) (π₁ x) (π₂ x)) := by
  gen_cert [trans.gen, trans.pack]

/-! ### The same certificate by unfolding everything (the tactic of the design note) -/

/-- The certificate of the generator of `negL_inv` as a function of one tuple of data, proved by
unfolding all the packs below it; no certificate of another generator is used. The unfolded
term is the tree of calls, so this form does not scale; the local form above does. -/
example : PolyTime (fun p : Formula W × List (Formula W) × List (Formula W) × Derivation W =>
    negLInv.gen p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [negLInv.gen, negLInv.pack, cutOfSubset.gen, cutOfSubset.pack, cut.gen, cut.pack,
    weaken.gen, weaken.pack, negAxRight.gen, negAxRight.pack, negR.gen, negR.pack, ax.gen,
    ax.pack, genRule₀, genRule₁, genRule₂, Rule.conclusion]
  fun_prop

/-- The local form gives the same statement at once. -/
example : PolyTime (fun p : Formula W × List (Formula W) × List (Formula W) × Derivation W =>
    negLInv.gen p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  fun_prop

end PTK

/-! ### The family form of chaining needs the list model -/

namespace PTK

variable [PolyTimeListModel] {α ι W : Type} [HasCode α] [HasCode ι] [HasCode W]

/-- Certificate of the generator of `Realizes.chain_list`: the family of derivations is a
polynomial-time function of the input and the index. -/
example {l : α → List ι} {σ : α → ι → Derivation W} {π₂ : α → Derivation W} (hl : PolyTime l)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => (l x).flatMap (σ x) ++ π₂ x) := by
  fun_prop

end PTK

end TC0SubExp
