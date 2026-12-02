import Mathlib
import Architect

/-!
# `FinEnum`: the Booleans, and an opt-in classical enumeration

General-purpose material (no project imports) for the enumerations of `TC0SubExp.Certified`
(`Certified.enum α := FinEnum.toList α`, given by an instance `[FinEnum α]` written next to
`[Fintype α]`).

* `instFinEnumBool`: Mathlib has no `FinEnum Bool`; this is the computable one (`false` first).
* `TC0SubExp.Certified.ClassicalEnum.ofFintype`: a `FinEnum` structure on any `Fintype`, by
  choice (`Finset.univ.toList` of a classical `DecidableEq`). It is a `noncomputable def`, and the
  instance `ClassicalEnum.instOfFintype` is **scoped** with low priority: it is available only
  after `open scoped TC0SubExp.Certified.ClassicalEnum`, so that no definition or statement picks
  it silently where a computable enumeration is meant.
-/

/-- The Booleans, `false` first (Mathlib has no `FinEnum Bool`). -/
@[blueprint "aux:bp-finenum-bool"
  (statement := /-- The type of Booleans has the computable enumeration $(0,1)$ (Mathlib has no
    \texttt{FinEnum Bool}). -/)]
instance instFinEnumBool : FinEnum Bool := FinEnum.ofList [false, true] (by decide)

namespace TC0SubExp.Certified.ClassicalEnum

/-- An enumeration of any finite type, by choice: the elements of `Finset.univ`, in the order
of `Finset.toList` of a classical `DecidableEq`. Not computable. -/
@[instance_reducible, blueprint "aux:bp-classical-enum"
  (statement := /-- Every finite type has an enumeration (by choice, not computable). It is an
    instance only after \texttt{open scoped TC0SubExp.Certified.ClassicalEnum}. -/)]
noncomputable def ofFintype (α : Type*) [Fintype α] : FinEnum α := by
  classical
  exact FinEnum.ofNodupList (Finset.univ : Finset α).toList (by simp) (Finset.nodup_toList _)

/-- The scoped low-priority instance of `ofFintype`. -/
noncomputable scoped instance (priority := 10) instOfFintype (α : Type*) [Fintype α] :
    FinEnum α := ofFintype α

end TC0SubExp.Certified.ClassicalEnum
