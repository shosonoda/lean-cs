import TC0SubExp.Uniform.Pilot.CarryRec
import TC0SubExp.Uniform.Pilot.ThresholdCert

/-!
# Certificates for the tools of the carry recurrence (stage U1a, part B)

The tool generators of `CarryRec.lean` are polynomial-time functions of their data in every
`PolyTimeListModel`: `orIntroLe.gen`, `andElimLe.gen`, `andLAndOfSubset.gen` by the standard
tactic `gen_cert`, and `andOfSubset.gen` (a `flatMap` over an input list) by `PolyTime.flatMap`
with the family written out.

**Not certified here**: `carryRecGen τ` as a function of `(x, i)` for input-dependent bit
sequences (the hypothesis `hκ` of `uaddCongrLaw.gen_polyTime`). Its generator is a composition
of these tools, of `stepOfAbstract.gen` (certified in `LawToolsCert.lean`, nothing assumed
about `τ`), `cutAppendLe.gen`, `weakenLe.gen` and two `flatMap`s over `List.range i`; what is
missing is the list of reindexed hypotheses on the bit sequences, as for the law of the pilot.
-/

namespace TC0SubExp

open Formula

namespace PTK

variable [PolyTimeListModel] {α W : Type} [HasCode α] [HasCode W]
  {A : α → Formula W} {As Bs Γ : α → List (Formula W)}

@[fun_prop] theorem orIntroLe.gen_polyTime (hA : PolyTime A) (hAs : PolyTime As) :
    PolyTime (fun x => orIntroLe.gen (A x) (As x)) := by
  gen_cert [orIntroLe.gen, orIntroLe.pack]

@[fun_prop] theorem andElimLe.gen_polyTime (hA : PolyTime A) (hAs : PolyTime As) :
    PolyTime (fun x => andElimLe.gen (A x) (As x)) := by
  gen_cert [andElimLe.gen, andElimLe.pack]

@[fun_prop] theorem andOfSubset.gen_polyTime (hBs : PolyTime Bs) (hΓ : PolyTime Γ) :
    PolyTime (fun x => andOfSubset.gen (Bs x) (Γ x)) := by
  simp only [andOfSubset.gen]
  have h : PolyTime (fun p : α × Formula W =>
      weakenLe.gen [p.2] [p.2] (Γ p.1) [p.2] (rule₀Le.gen ([p.2] ⟹ [p.2]))) := by fun_prop
  have h2 : PolyTime (fun x => (Bs x).flatMap fun A =>
      weakenLe.gen [A] [A] (Γ x) [A] (rule₀Le.gen ([A] ⟹ [A]))) :=
    PolyTime.flatMap (f := fun x A => weakenLe.gen [A] [A] (Γ x) [A] (rule₀Le.gen ([A] ⟹ [A])))
      h hBs
  fun_prop

@[fun_prop] theorem andLAndOfSubset.gen_polyTime (hAs : PolyTime As) (hBs : PolyTime Bs)
    (hΓ : PolyTime Γ) : PolyTime (fun x => andLAndOfSubset.gen (As x) (Bs x) (Γ x)) := by
  gen_cert [andLAndOfSubset.gen, andLAndOfSubset.pack]

end PTK

end TC0SubExp
