import TC0SubExp.Uniform.Cert.TerminalSum2

/-!
# `lem:terminal`, certified, with its list named (stage U5, part MT2)

`Certified.terminal_cert` (`Certified/Terminal.lean`) with the list of flat first-order steps
named: the generator of the terminal expansion (`Uniform/Cert/TerminalSum2.lean`) at the budget
of the library, on explicit enumerations; the library's statement recovered at the instances.
(`orb_cert`, the other statement of `Certified/Terminal.lean`, is in
`Uniform/Cert/TerminalOrb.lean`.)
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift
open _root_.TC0SubExp.Cert.Expr

universe u₁ u₂ u₃

/-- **`lem:terminal`, certified, with its list named** (`terminal_cert`). -/
@[blueprint "uni:mt2-terminal-cert"
  (statement := /-- \textbf{Certified terminal expansion, with its list named.} There is an
    absolute constant $K$ such that for every Boolean incidence network with an atlas, family of
    adapted permutations, cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$, choice of directions,
    bound $S_{\max}$ and explicit enumerations of the orbits, of the index set, of the records
    of every orbit and every index, of the tuples of length one and of their records, the
    generator realizes the judgement of Lemma \texttt{lem:terminal} (the flat expression over
    the given enumerations) at depth $c_\ast$ with cost $K\,\bigl(2^{2^{d+1}}\,(|\Lambda|+1)\,
    (S_{\max}+2)\,(N_{\mathrm{cells}}+1)\,(|[\![P]\!]|+2)\bigr)^K$. -/)]
theorem LRealizes.terminal_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃)
    [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq U]
    [DecidableEq V] [DecidableEq E] (N : Network U V E) (d ℓ : ℕ)
    (A : Atlas.Atlas N.toBigraph d ℓ) (os : List A.Orbit), Uniform.Side.IsEnum os →
    ∀ (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (lams : List ↥(A.globalIndex w)), Uniform.Side.IsEnum lams →
    ∀ (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
    (rlF : ∀ (_ : ↥(A.globalIndex w)) (ω : A.Orbit), List (OrbitRec (A.orbitDim ω))),
    (∀ lam ω, Uniform.Side.IsEnumOf
      (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)) (rlF lam ω)) →
    ∀ (rhosF : ∀ lam : ↥(A.globalIndex w), List ↥(A.records (dir (Tuple.single lam)) lam.1)),
    (∀ lam, Uniform.Side.IsEnum (rhosF lam)) →
    ∀ (trlF : ∀ lam : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length,
      List ↥(A.tupleRecords (dir lam) fun p => (lam p).1)),
    (∀ lam, Uniform.Side.IsEnum (trlF lam)) →
    ∀ (tus : List (Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)),
    Uniform.Side.IsEnum tus → ∀ Smax : ℕ,
    IsAdaptedFamily π → (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) →
    (∀ lam, (N.tupleRep A π (dir lam) [] (fun p => (lam p).1)).size ≤ Smax) →
    LRealizes (L.term.genR id N A π w os lams dir rlF rhosF trlF tus)
      (∅ : Set (Judgement (E ⊕ E))) certDepth
      (K * (2 ^ 2 ^ (d + 1) * (Fintype.card (Tuple (A.globalIndex w) 0) + 1) * (Smax + 2)
        * (A.numCells + 1) * (N.targetExpr.size + 2)) ^ K)
      ([] ⟹ᶜ [.eq N.targetExpr (flatExprL N A π w dir trlF tus)]) := by
  obtain ⟨p, hp, h⟩ := LRealizes.terminal_core.{u₁, u₂, u₃}
  obtain ⟨K, hK⟩ := hp
  refine ⟨K, fun U V E _ _ _ _ _ _ _ _ _ N d ℓ A os hos π w lams hlams dir rlF hrl rhosF hrhos
    trlF htrl tus htus Smax hπ hw hS => ?_⟩
  have hcard : Fintype.card (Tuple (A.globalIndex w) 0) = Fintype.card ↥(A.globalIndex w) := by
    rw [Tuple.card]
    simp
  have hT : 1 ≤ 2 ^ 2 ^ (d + 1) := Nat.one_le_two_pow
  obtain ⟨h1, h2, h3, h4, h5⟩ := le_mul5 hT
    (Nat.le_add_left 1 (Fintype.card (Tuple (A.globalIndex w) 0)))
    (show 1 ≤ Smax + 2 by omega) (Nat.le_add_left 1 A.numCells)
    (show 1 ≤ N.targetExpr.size + 2 by omega)
  have hX : 1 ≤ 2 ^ 2 ^ (d + 1) * (Fintype.card (Tuple (A.globalIndex w) 0) + 1) * (Smax + 2)
      * (A.numCells + 1) * (N.targetExpr.size + 2) := le_trans hT h1
  exact (h U V E N d ℓ A os hos π w lams hlams dir rlF hrl rhosF hrhos trlF htrl tus htus Smax
    certDepth _ ∅ hπ hw hS (by unfold certDepth; omega) h1 (by rw [← hcard]; exact h2) h3 h4
    h5).mono_cost (hK _ hX)

example : type_of% @terminal_cert.{u₁, u₂, u₃} := by
  obtain ⟨K, h⟩ := LRealizes.terminal_cert.{u₁, u₂, u₃}
  refine ⟨K, fun U V E _ _ _ _ _ _ _ _ _ N d L A _ π w _ _ dir iR iRec Smax hπ hw hS => ?_⟩
  have h' := h U V E N d L A (enum A.Orbit) (isEnum_enum _) π w (enum _) (isEnum_enum _) dir
    (fun lam ω => (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)).toList)
    (fun lam ω => isEnumOf_toList _) (fun lam => enum _) (fun lam => isEnum_enum _)
    (fun lam => enum _) (fun lam => isEnum_enum _) (enum _) (isEnum_enum _) Smax hπ hw hS
  rw [flatExprL_enum] at h'
  exact h'.derives

end Certified

end TC0SubExp
