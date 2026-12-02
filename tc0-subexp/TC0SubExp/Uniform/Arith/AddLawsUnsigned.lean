import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.AddLawsUnsigned

/-!
# The derivations of `ArithImpl/AddLawsUnsigned.lean` named

The twin of `TC0SubExp/ArithImpl/AddLawsUnsigned.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the
statement with the generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming
(completed by hand where needed).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `borrowRecLaw_derivable` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def borrowRecLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X Y : BitSeq V) (i M e : ℕ),
        BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
          (carryRecLaw (bnot X) Y i).Realized (ρ V X Y i) (e + 13) (c * ((i + 1) * (M + 2)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨c, hc⟩ := carryRecLaw_realized hτ
    exact ⟨c, fun X Y i M e hX hY =>
      hc (bnot X) Y i (M + 1) (e + 1) (bounded_bnot hX) (hY.mono le_rfl (Nat.le_succ M)
        (Nat.le_succ e))⟩⟩

/-- The generator of `borrowRecLaw.pack`. -/
def borrowRecLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X Y : BitSeq V) (i : ℕ) :
    List (Derivation V) :=
  (borrowRecLaw.pack τ).1 V X Y i

/-- `borrowRecLaw_derivable` with the generator named. -/
@[blueprint "uni:borrowreclaw-realized"
  (statement := /-- The statement `borrowRecLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem borrowRecLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X Y : BitSeq V) (i M e : ℕ),
      BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
        (carryRecLaw (bnot X) Y i).Realized (borrowRecLaw.gen τ V X Y i) (e + 13)
          (c * ((i + 1) * (M + 2)) ^ c) :=
  (borrowRecLaw.pack τ).2 hτ

/-- The statement of the library, `borrowRecLaw_derivable`, from the pack. -/
theorem borrowRecLaw' : type_of% @TC0SubExp.ArithImpl.borrowRecLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := borrowRecLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V X Y i M e h1 h2
  exact (hc X Y i M e h1 h2).derivable

end ArithImpl

end TC0SubExp
