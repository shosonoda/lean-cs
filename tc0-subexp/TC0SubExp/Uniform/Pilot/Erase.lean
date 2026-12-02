import TC0SubExp.Uniform.Pilot.Copy

/-!
# Erasure of variable types (stage U1a of the uniformity theorem, part C)

Point E7 of the pilot: several generators of
the reduction layer produce derivations over a variable type that depends on the input
(`Derivation (Fin G.numLits)` in the copy reduction, `Derivation (Fin n)` for a CNF on `n`
variables). The interface "computed in polynomial time" speaks about functions between fixed
types, and the output word of the machine writes a variable as a number. This file provides the
passage to the fixed type `ℕ`.

## Contents

* Renaming of variables along a map `f : V → W`: `Formula.ren f`, `Sequent.ren f`,
  `PTK.Derivation.ren f` (the substitution `v ↦ var (f v)`; `PTK.rename.gen f` of the pilot is
  `PTK.Derivation.ren f` by `rfl`). Composition (`Formula.subst_subst`, `ren_ren`), identity,
  invariance of size and depth, and **injectivity** for an injective `f` (`ren_injective`).
* **Erasure** is the renaming along `Fin.val`: `PTK.Derivation.erase`, `Sequent.erase`.
* The two forms of a specification over an erased derivation `ρ : Derivation W`:
  * `PTK.RealizesVia e ρ hyps d s S`: `ρ` is the image under `e` of a realizer over `V` (the
    typed form: the library statement is read off directly);
  * `PTK.Realizes ρ (Sequent.ren e '' hyps) d s (S.ren e)`: `ρ` is a derivation over `W` from
    the renamed hypotheses (the untyped form: every pack that is polymorphic in the variable
    type applies to it without any further lemma).
  `RealizesVia.realizes` passes from the first to the second; `Realizes.realizesVia_of_leftInverse`
  passes back after one renaming along `e ∘ g`, for a left inverse `g` of `e` (for `Fin.val`:
  `Fin.clampVal`, the clamp to `n - 1`, when `0 < n`).
* **Naturality** of generators under an injective renaming, for the generators that the copy
  reduction calls: the rule generators, `negAxRight.gen`, `rename.gen`, `Derivation.upTo` and
  `dischargeList.gen` (the last two test equality of sequents: this is where injectivity is
  used), and the reindexing of the index list of `dischargeList.gen`.
-/

namespace TC0SubExp

universe u v w

open Formula

/-! ### A list lemma -/

/-- A map that is injective at the elements of the first list is injective on that list. -/
theorem List.map_eq_map_of_forall_inj {α β : Type*} {g : α → β} :
    ∀ {As Bs : List α}, (∀ A ∈ As, ∀ B, g A = g B → A = B) → As.map g = Bs.map g → As = Bs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | A :: As, B :: Bs, hg, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [hg A List.mem_cons_self B h.1,
      List.map_eq_map_of_forall_inj (fun C hC => hg C (List.mem_cons_of_mem _ hC)) h.2]

/-! ### Renaming in formulas -/

namespace Formula

variable {U : Type u} {V : Type v} {W : Type w}

/-- Substitutions compose. -/
@[blueprint "uni:formula-subst-subst"
  (statement := /-- For substitutions $\theta\colon U\to\mathrm{Formula}(V)$ and
    $\eta\colon V\to\mathrm{Formula}(W)$ and a formula $A$ over $U$:
    $(A\theta)\eta=A(\theta\eta)$, where $(\theta\eta)(u)=\theta(u)\eta$. -/)]
theorem subst_subst (θ : U → Formula V) (η : V → Formula W) (A : Formula U) :
    (A.subst θ).subst η = A.subst fun u => (θ u).subst η := by
  induction A with
  | var v => simp
  | neg A ih => simp [ih]
  | thr j As ih =>
    rw [subst_thr, subst_thr, subst_thr, List.map_map]
    exact congrArg (thr j) (List.map_congr_left fun B hB => ih B hB)

/-- Renaming of the variables of a formula along `f`: the substitution `v ↦ var (f v)`. -/
@[blueprint "uni:formula-ren"
  (statement := /-- For a map $f\colon V\to W$ of variables, the \emph{renaming} $A[f]$ of a
    formula $A$ over $V$ is $A$ with every variable $v$ replaced by $f(v)$ (the substitution
    $v\mapsto x_{f(v)}$). -/)]
def ren (f : V → W) (A : Formula V) : Formula W := A.subst fun v => var (f v)

theorem ren_eq_subst (f : V → W) (A : Formula V) : A.ren f = A.subst fun v => var (f v) := rfl

@[simp] theorem ren_var (f : V → W) (v : V) : (var v).ren f = var (f v) := by simp [ren]

@[simp] theorem ren_neg (f : V → W) (A : Formula V) : (neg A).ren f = neg (A.ren f) := by
  simp [ren]

@[simp] theorem ren_thr (f : V → W) (j : ℕ) (As : List (Formula V)) :
    (thr j As).ren f = thr j (As.map (ren f)) := by
  simp only [ren, subst_thr]
  rfl

/-- Renamings compose. -/
theorem ren_ren (f : U → V) (g : V → W) (A : Formula U) :
    (A.ren f).ren g = A.ren fun u => g (f u) := by
  simp [ren, subst_subst]

/-- A renaming followed by a substitution is a substitution. -/
theorem subst_ren (f : U → V) (η : V → Formula W) (A : Formula U) :
    (A.ren f).subst η = A.subst fun u => η (f u) := by
  simp [ren, subst_subst]

/-- Renaming along the identity. -/
@[simp] theorem ren_id (A : Formula V) : A.ren (fun v => v) = A := by
  induction A with
  | var v => simp
  | neg A ih => simp [ih]
  | thr j As ih =>
    rw [ren_thr]
    exact congrArg (thr j) ((List.map_congr_left fun B hB => ih B hB).trans (List.map_id _))

/-- A renaming with a left inverse is undone by the renaming along the left inverse. -/
theorem ren_ren_of_leftInverse {f : V → W} {g : W → V} (h : ∀ v, g (f v) = v) (A : Formula V) :
    (A.ren f).ren g = A := by
  rw [ren_ren]
  simp [h]

@[simp] theorem size_ren (f : V → W) (A : Formula V) : (A.ren f).size = A.size :=
  size_subst_var f A

@[simp] theorem depth_ren (f : V → W) (A : Formula V) : (A.ren f).depth = A.depth :=
  depth_subst_var f A

/-- Renaming along an injective map is injective on formulas. -/
@[blueprint "uni:formula-ren-injective"
  (statement := /-- If $f\colon V\to W$ is injective, then $A\mapsto A[f]$ is injective on
    formulas. -/)]
theorem ren_injective {f : V → W} (hf : Function.Injective f) :
    Function.Injective (ren f : Formula V → Formula W) := by
  intro A
  induction A with
  | var v =>
    intro B h
    cases B with
    | var w => simpa using hf (by simpa using h)
    | neg B => simp at h
    | thr k Bs => simp at h
  | neg A ih =>
    intro B h
    cases B with
    | var w => simp at h
    | neg B => simpa using ih (by simpa using h)
    | thr k Bs => simp at h
  | thr j As ih =>
    intro B h
    cases B with
    | var w => simp at h
    | neg B => simp at h
    | thr k Bs =>
      rw [ren_thr, ren_thr, thr.injEq] at h
      rw [h.1, List.map_eq_map_of_forall_inj (fun A hA B hAB => ih A hA hAB) h.2]

@[simp] theorem sizeList_map_ren (f : V → W) (As : List (Formula V)) :
    sizeList (As.map (ren f)) = sizeList As := by
  rw [sizeList_eq_sum, sizeList_eq_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun B _ => size_ren f B)

@[simp] theorem depthList_map_ren (f : V → W) (As : List (Formula V)) :
    depthList (As.map (ren f)) = depthList As := by
  induction As with
  | nil => rfl
  | cons B Bs ih => simp [ih]

/-- The formula of a literal, renamed. -/
@[simp] theorem ren_ofLit (f : V → W) (l : V × Bool) : (ofLit l).ren f = ofLit (f l.1, l.2) := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [ofLit]

/-- The formulas of a clause, renamed. -/
@[simp] theorem map_ren_ofClause (f : V → W) (C : List (V × Bool)) :
    (ofClause C).map (ren f) = ofClause (C.map fun l => (f l.1, l.2)) := by
  simp [ofClause, List.map_map, Function.comp_def]

end Formula

/-! ### Renaming in sequents -/

namespace Sequent

variable {U : Type u} {V : Type v} {W : Type w}

/-- Renaming of the variables of a sequent along `f`. -/
@[blueprint "uni:sequent-ren"
  (statement := /-- The renaming $S[f]$ of a sequent $S$ over $V$ along $f\colon V\to W$: every
    formula of $S$ is renamed. -/)]
def ren (f : V → W) (S : Sequent V) : Sequent W := S.subst fun v => var (f v)

theorem ren_eq_subst (f : V → W) (S : Sequent V) : S.ren f = S.subst fun v => var (f v) := rfl

@[simp] theorem ren_mk (f : V → W) (Γ Δ : List (Formula V)) :
    (Γ ⟹ Δ).ren f = (Γ.map (Formula.ren f) ⟹ Δ.map (Formula.ren f)) := rfl

/-- Substitutions compose, in sequents. -/
theorem subst_subst (θ : U → Formula V) (η : V → Formula W) (S : Sequent U) :
    (S.subst θ).subst η = S.subst fun u => (θ u).subst η := by
  simp [Sequent.subst, List.map_map, Function.comp_def, Formula.subst_subst]

/-- Renamings compose. -/
theorem ren_ren (f : U → V) (g : V → W) (S : Sequent U) :
    (S.ren f).ren g = S.ren fun u => g (f u) := by
  simp [ren, subst_subst]

/-- A renaming with a left inverse is undone by the renaming along the left inverse. -/
theorem ren_ren_of_leftInverse {f : V → W} {g : W → V} (h : ∀ v, g (f v) = v) (S : Sequent V) :
    (S.ren f).ren g = S := by
  obtain ⟨Γ, Δ⟩ := S
  simp [List.map_map, Function.comp_def, Formula.ren_ren_of_leftInverse h]

@[simp] theorem size_ren (f : V → W) (S : Sequent V) : (S.ren f).size = S.size := by
  obtain ⟨Γ, Δ⟩ := S
  simp

@[simp] theorem depth_ren (f : V → W) (S : Sequent V) : (S.ren f).depth = S.depth := by
  obtain ⟨Γ, Δ⟩ := S
  simp

/-- Renaming along an injective map is injective on sequents. -/
@[blueprint "uni:sequent-ren-injective"
  (statement := /-- If $f\colon V\to W$ is injective, then $S\mapsto S[f]$ is injective on
    sequents. -/)]
theorem ren_injective {f : V → W} (hf : Function.Injective f) :
    Function.Injective (ren f : Sequent V → Sequent W) := by
  rintro ⟨Γ, Δ⟩ ⟨Γ', Δ'⟩ h
  rw [ren_mk, ren_mk, Sequent.mk.injEq] at h
  rw [List.map_injective_iff.2 (Formula.ren_injective hf) h.1,
    List.map_injective_iff.2 (Formula.ren_injective hf) h.2]

/-- The erasure of a sequent over `Fin n`: its variables as numbers. -/
abbrev erase {n : ℕ} (S : Sequent (Fin n)) : Sequent ℕ := S.ren Fin.val

end Sequent

namespace PTK

variable {U : Type u} {V : Type v} {W : Type w}

/-! ### Renaming in lists of lines -/

/-- Renaming of the variables of a list of lines along `f`. It is the generator
`PTK.rename.gen` of the pilot. -/
@[blueprint "uni:derivation-ren"
  (statement := /-- The renaming $\pi[f]$ of a list of lines $\pi$ over $V$ along
    $f\colon V\to W$: every line is renamed. For $f$ the inclusion
    $\{0,\dots,n-1\}\to\mathbb N$ this is the \emph{erasure} of $\pi$: the same lines with
    numbers as variables. -/)]
def Derivation.ren (f : V → W) (π : Derivation V) : Derivation W := π.map (Sequent.ren f)

theorem Derivation.ren_eq_map (f : V → W) (π : Derivation V) :
    Derivation.ren f π = π.map (Sequent.ren f) := rfl

theorem rename.gen_eq_ren (f : V → W) (π : Derivation V) :
    rename.gen f π = Derivation.ren f π := rfl

@[simp] theorem Derivation.ren_nil (f : V → W) : Derivation.ren f ([] : Derivation V) = [] := rfl

@[simp] theorem Derivation.ren_cons (f : V → W) (S : Sequent V) (π : Derivation V) :
    Derivation.ren f (S :: π) = S.ren f :: Derivation.ren f π := rfl

@[simp] theorem Derivation.ren_append (f : V → W) (π₁ π₂ : Derivation V) :
    Derivation.ren f (π₁ ++ π₂) = Derivation.ren f π₁ ++ Derivation.ren f π₂ :=
  List.map_append

theorem Derivation.ren_flatMap {ι : Type*} (f : V → W) (l : List ι) (σ : ι → Derivation V) :
    Derivation.ren f (l.flatMap σ) = l.flatMap fun i => Derivation.ren f (σ i) :=
  List.map_flatMap

/-- Renamings compose. -/
theorem Derivation.ren_ren (f : U → V) (g : V → W) (π : Derivation U) :
    Derivation.ren g (Derivation.ren f π) = Derivation.ren (fun u => g (f u)) π := by
  simp [Derivation.ren, List.map_map, Function.comp_def, Sequent.ren_ren]

/-- A renaming with a left inverse is undone by the renaming along the left inverse. -/
theorem Derivation.ren_ren_of_leftInverse {f : V → W} {g : W → V} (h : ∀ v, g (f v) = v)
    (π : Derivation V) : Derivation.ren g (Derivation.ren f π) = π := by
  simp [Derivation.ren, List.map_map, Function.comp_def, Sequent.ren_ren_of_leftInverse h]

theorem Derivation.ren_injective {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Derivation.ren f : Derivation V → Derivation W) :=
  List.map_injective_iff.2 (Sequent.ren_injective hf)

/-- A renamed sequent is a line of the renamed list iff the sequent is a line of the list
(injective renaming). -/
theorem Derivation.ren_mem_ren_iff {f : V → W} (hf : Function.Injective f) {S : Sequent V}
    {π : Derivation V} : S.ren f ∈ Derivation.ren f π ↔ S ∈ π :=
  List.mem_map_of_injective (Sequent.ren_injective hf)

@[simp] theorem Derivation.size_ren (f : V → W) (π : Derivation V) :
    Derivation.size (Derivation.ren f π) = Derivation.size π := by
  simp [Derivation.size, Derivation.ren, List.map_map, Function.comp_def]

@[simp] theorem Derivation.depth_ren (f : V → W) (π : Derivation V) :
    Derivation.depth (Derivation.ren f π) = Derivation.depth π := by
  simp [Derivation.depth, Derivation.ren, List.map_map, Function.comp_def]

/-- The erasure of a list of lines over `Fin n`: the same lines with numbers as variables. This
is what the output word of the machine writes. -/
abbrev Derivation.erase {n : ℕ} (π : Derivation (Fin n)) : Derivation ℕ :=
  Derivation.ren Fin.val π

theorem Derivation.erase_injective {n : ℕ} :
    Function.Injective (Derivation.erase : Derivation (Fin n) → Derivation ℕ) :=
  Derivation.ren_injective Fin.val_injective

/-! ### Specifications over a renamed derivation -/

section Spec

variable {hyps : Set (Sequent V)} {π : Derivation V} {S : Sequent V} {d s : ℕ}

/-- A realizer, renamed: a derivation from the renamed hypotheses, with the same bounds
(`Realizes.rename` of the pilot in the notation of this file). -/
theorem Realizes.ren (f : V → W) (h : Realizes π hyps d s S) :
    Realizes (Derivation.ren f π) (Sequent.ren f '' hyps) d s (S.ren f) :=
  h.rename f

/-- The renaming of a set of renamed hypotheses along a left inverse gives the set back. -/
theorem image_ren_image_ren {f : V → W} {g : W → V} (h : ∀ v, g (f v) = v)
    (hyps : Set (Sequent V)) : Sequent.ren g '' (Sequent.ren f '' hyps) = hyps := by
  rw [Set.image_image]
  simp [Sequent.ren_ren_of_leftInverse h]

/-- A derivation over `W` from renamed hypotheses is pulled back along a left inverse of the
renaming, with the same bounds. -/
@[blueprint "uni:realizes-of-ren"
  (statement := /-- Let $f\colon V\to W$ have a left inverse $g$. If $\rho$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H[f]}S[f]$ (a derivation over $W$), then $\rho[g]$
    realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$. -/)]
theorem Realizes.of_ren {f : V → W} {g : W → V} (hgf : ∀ v, g (f v) = v) {ρ : Derivation W}
    (h : Realizes ρ (Sequent.ren f '' hyps) d s (S.ren f)) :
    Realizes (Derivation.ren g ρ) hyps d s S := by
  have h' := h.ren g
  rwa [image_ren_image_ren hgf, Sequent.ren_ren_of_leftInverse hgf] at h'

/-- The typed specification of an erased derivation: `ρ` is the image under the renaming `e` of
a realizer over `V`. -/
@[blueprint "uni:realizes-via"
  (statement := /-- For a map $e\colon V\to W$ of variables, a list of lines $\rho$ over $W$
    \emph{realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ through $e$} if $\rho=\pi[e]$ for a
    list of lines $\pi$ over $V$ that realizes it. For $e$ the inclusion
    $\{0,\dots,n-1\}\to\mathbb N$: $\rho$ is the erasure of a realizer. -/)]
def RealizesVia (e : V → W) (ρ : Derivation W) (hyps : Set (Sequent V)) (d s : ℕ)
    (S : Sequent V) : Prop :=
  ∃ π : Derivation V, Derivation.ren e π = ρ ∧ Realizes π hyps d s S

/-- A realizer, renamed, realizes through the renaming. -/
theorem Realizes.realizesVia (e : V → W) (h : Realizes π hyps d s S) :
    RealizesVia e (Derivation.ren e π) hyps d s S := ⟨π, rfl, h⟩

/-- The typed specification implies the untyped one. -/
theorem RealizesVia.realizes {e : V → W} {ρ : Derivation W} (h : RealizesVia e ρ hyps d s S) :
    Realizes ρ (Sequent.ren e '' hyps) d s (S.ren e) := by
  obtain ⟨π, rfl, hπ⟩ := h
  exact hπ.ren e

/-- The typed specification gives the judgement of the library. -/
theorem RealizesVia.derives {e : V → W} {ρ : Derivation W} (h : RealizesVia e ρ hyps d s S) :
    Derives hyps d s S := by
  obtain ⟨π, -, hπ⟩ := h
  exact hπ.derives

/-- The untyped specification implies the typed one after one renaming along `e ∘ g`, for a
left inverse `g` of `e`. -/
@[blueprint "uni:realizes-via-of-left-inverse"
  (statement := /-- Let $e\colon V\to W$ have a left inverse $g$. If $\rho$ (over $W$) realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H[e]}S[e]$, then $\rho[e\circ g]$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ through $e$. -/)]
theorem Realizes.realizesVia_of_leftInverse {e : V → W} {g : W → V} (hge : ∀ v, g (e v) = v)
    {ρ : Derivation W} (h : Realizes ρ (Sequent.ren e '' hyps) d s (S.ren e)) :
    RealizesVia e (Derivation.ren (fun w => e (g w)) ρ) hyps d s S :=
  ⟨Derivation.ren g ρ, Derivation.ren_ren g e ρ, h.of_ren hge⟩

end Spec

/-! ### The left inverse of `Fin.val` -/

/-- The clamp of a number to `{0, …, n - 1}`, for `0 < n`: a left inverse of `Fin.val`. -/
def clampFin {n : ℕ} (hn : 0 < n) (v : ℕ) : Fin n := ⟨min v (n - 1), by omega⟩

theorem clampFin_val {n : ℕ} (hn : 0 < n) (v : Fin n) : clampFin hn v.val = v := by
  apply Fin.ext
  simp only [clampFin]
  omega

/-- The clamp as a function on numbers; `Derivation.ren (clampNat n)` is one pass over the
lines. -/
def clampNat (n v : ℕ) : ℕ := min v (n - 1)

theorem val_clampFin {n : ℕ} (hn : 0 < n) (v : ℕ) : (clampFin hn v).val = clampNat n v := rfl

/-- **The untyped specification gives a typed realizer whose erasure is the clamped
derivation** (for `0 < n`). -/
@[blueprint "uni:realizes-via-clamp"
  (statement := /-- Let $n\ge1$, $\mathcal H$ a set of sequents and $S$ a sequent over the
    variables $x_0,\dots,x_{n-1}$. If a list of lines $\rho$ with numbers as variables realizes
    $\mathsf{PTK}[d,s]$ of the erasure of $S$ from the erasure of $\mathcal H$, then the list
    $\rho$ with every variable $x_v$ replaced by $x_{\min(v,n-1)}$ is the erasure of a list of
    lines over $x_0,\dots,x_{n-1}$ that realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$. -/)]
theorem Realizes.realizesVia_clamp {n : ℕ} (hn : 0 < n) {hyps : Set (Sequent (Fin n))}
    {S : Sequent (Fin n)} {d s : ℕ} {ρ : Derivation ℕ}
    (h : Realizes ρ (Sequent.erase '' hyps) d s S.erase) :
    RealizesVia Fin.val (Derivation.ren (clampNat n) ρ) hyps d s S :=
  h.realizesVia_of_leftInverse (g := clampFin hn) (clampFin_val hn)

/-! ### Naturality of generators -/

section Naturality

variable (f : V → W)

@[simp] theorem Derivation.ren_genHyp (S : Sequent V) :
    Derivation.ren f (genHyp S) = genHyp (S.ren f) := rfl

/-- The generator of `neg_ax_right` commutes with every renaming. -/
theorem negAxRight.gen_ren (A : Formula V) :
    Derivation.ren f (negAxRight.gen A) = negAxRight.gen (A.ren f) := by
  simp [negAxRight.gen, negAxRight.pack, negR.gen, negR.pack, ax.gen, ax.pack, genRule₀,
    genRule₁, Rule.conclusion, Derivation.ren]

/-- The generator of a renaming commutes with renamings: both sides rename along the
composition. -/
theorem rename.gen_ren (g : U → V) (π : Derivation U) :
    Derivation.ren f (rename.gen g π) = Derivation.ren (fun u => f (g u)) π :=
  Derivation.ren_ren g f π

/-- The truncation after the first occurrence of a sequent commutes with an injective
renaming. -/
theorem Derivation.upTo_ren [DecidableEq (Sequent V)] [DecidableEq (Sequent W)]
    (hf : Function.Injective f) (P : Sequent V) (π : Derivation V) :
    Derivation.ren f (Derivation.upTo P π) = Derivation.upTo (P.ren f) (Derivation.ren f π) := by
  induction π with
  | nil => rfl
  | cons S π ih =>
    by_cases hS : S = P
    · simp [Derivation.upTo, hS]
    · have hS' : ¬ S.ren f = P.ren f := fun h => hS (Sequent.ren_injective hf h)
      simp [Derivation.upTo, hS, hS', ih]

/-- The generator of `discharge_list` commutes with an injective renaming. -/
@[blueprint "uni:discharge-list-gen-ren"
  (statement := /-- \emph{Naturality of a generator that tests equality.} For an injective
    $f\colon V\to W$, the generator of the discharge of hypotheses commutes with the renaming
    along $f$: renaming its value is its value on the renamed sequents $f(i)$, the renamed
    derivations $\sigma(i)$ and the renamed lines $\pi$. (The generator tests whether a sequent
    is a line of $\pi$; injectivity is used there.) -/)]
theorem dischargeList.gen_ren [DecidableEq (Sequent V)] [DecidableEq (Sequent W)]
    (hf : Function.Injective f) {ι : Type*} (l : List ι) (g : ι → Sequent V)
    (σ : ι → Derivation V) (π : Derivation V) :
    Derivation.ren f (dischargeList.gen l g σ π) =
      dischargeList.gen l (fun i => (g i).ren f) (fun i => Derivation.ren f (σ i))
        (Derivation.ren f π) := by
  rw [dischargeList.gen_eq, dischargeList.gen_eq, Derivation.ren_append, Derivation.ren_flatMap]
  congr 2
  exact List.filter_congr fun i _ => by simp [Derivation.ren_mem_ren_iff hf]

/-- Reindexing the index list of the generator of `discharge_list`. -/
theorem dischargeList.gen_map [DecidableEq (Sequent V)] {ι κ : Type*} (h : ι → κ) (l : List ι)
    (g : κ → Sequent V) (σ : κ → Derivation V) (π : Derivation V) :
    dischargeList.gen (l.map h) g σ π =
      dischargeList.gen l (fun i => g (h i)) (fun i => σ (h i)) π := by
  rw [dischargeList.gen_eq, dischargeList.gen_eq, List.filter_map, List.flatMap_map]
  rfl

end Naturality

end PTK

end TC0SubExp
