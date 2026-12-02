import TC0SubExp.Uniform.Pilot.BridgeInstance
import TC0SubExp.Uniform.Pilot.CopyCert
import TC0SubExp.Uniform.Pilot.LawToolsCert

/-!
# The extension classes of the pilot on the bridge model: lists (stage U1a, part D)

The pilot proved its certificates against two extensions of `PolyTimeListModel`:
`PolyTimeLawModel` (part P2: `take`, `drop`) and `PolyTimeSubstModel` (part P4: substitution
into a sequent). Both are instantiated on the bridge model `Bridge.model` (`PolyT`,
certificates on fragments of Mathlib's machines), here; each field is a lemma about `PolyT`:

| class | field | lemma | how the machine computes it |
| --- | --- | --- | --- |
| `PolyTimeLawModel` | `drop` | `Bridge.list_drop` | a fold over the `n` units: `tail` each time |
| `PolyTimeLawModel` | `take` | `Bridge.list_take` | `zip` with the list of `n` units, then `map` |
| `PolyTimeSubstModel` | `seqSubst` | `Bridge.polyT_seqSubst` | one pass over the token word |

`Bridge.lawModel` and `Bridge.substModel` are definitions of class type, not global instances
(the classes extend the same class; a file that needs one of them writes
`letI := Bridge.lawModel`). The substitution class (`PolyTimeSubstModel`, `CopyCert.lean`) is
treated in the second half of this file (formerly `ModelsSubst.lean`, merged in stage U1b).

A third extension, for the pilot of the certified calculus (part P3: codes of expressions,
atoms and axioms), could not be instantiated with the codes of the bridge: the type
`Cert.Expr W` has the constructor `tab (xs : List W) (f : List Bool → ℤ)` with an arbitrary
function as table, so it is uncountable and has no decidable equality, while a code of the
bridge model is an injective map into words. That class and the files relative to it were
removed on 2026-12-02; the first-order calculus of `Uniform/CertFO/` (tables as lists)
replaces them. The lemma `Bridge.list_zipWith` below is what remains of it.
-/

namespace TC0SubExp

open Groundwork Formula

namespace Bridge

/-! ### `take` and `drop` at a unary index -/

section TakeDrop

variable {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]

omit [Enc β] in
theorem foldl_tail_eq_drop (n : ℕ) (l : List β) :
    (List.replicate n ()).foldl (fun c _ => c.tail) l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    cases l with
    | nil => simp
    | cons a l => rfl

/-- Field `drop` of `PolyTimeLawModel`: the list loses its first element once for each of the
`n` units. -/
theorem list_drop {n : α → ℕ} {l : α → List β} (hn : @PolyT α ℕ _ unaryEnc n) (hl : PolyT l) :
    PolyT (fun x => (l x).drop (n x)) := by
  have h : PolyT (fun x => (List.replicate (n x) ()).foldl (fun c _ => c.tail) (l x)) :=
    PolyT.foldl_add (g := fun _ c _ => c.tail) (unary_iff.1 hn) hl (by fun_prop)
      ⟨fun _ => 0, PB.const 0, fun x c e _ => by
        cases c with
        | nil => exact Nat.le_add_right _ _
        | cons u r => rw [List.tail_cons, len_cons]; omega⟩
  exact h.congr fun x => foldl_tail_eq_drop _ _

omit [Enc β] in
theorem map_fst_zip_replicate (l : List β) (n : ℕ) :
    (l.zip (List.replicate n ())).map Prod.fst = l.take n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n => simp [List.replicate_succ, ih]

/-- Field `take` of `PolyTimeLawModel`: pair the list with the `n` units and keep the first
components. -/
theorem list_take {n : α → ℕ} {l : α → List β} (hn : @PolyT α ℕ _ unaryEnc n) (hl : PolyT l) :
    PolyT (fun x => (l x).take (n x)) := by
  have h : PolyT (fun x => ((l x).zip (List.replicate (n x) ())).map Prod.fst) :=
    PolyT.map (f := fun _ (q : β × Unit) => q.1) (PolyT.fst (PolyT.snd PolyT.id'))
      (PolyT.zip hl (unary_iff.1 hn))
  exact h.congr fun x => map_fst_zip_replicate _ _

/-- `zipWith` on the bridge model: pair the two lists, then map. -/
theorem list_zipWith {f : α → β → γ → δ} {l₁ : α → List β} {l₂ : α → List γ}
    (hf : PolyT fun p : α × β × γ => f p.1 p.2.1 p.2.2) (h₁ : PolyT l₁) (h₂ : PolyT l₂) :
    PolyT (fun x => List.zipWith (f x) (l₁ x) (l₂ x)) := by
  have h : PolyT (fun x => ((l₁ x).zip (l₂ x)).map fun q => f x q.1 q.2) :=
    PolyT.map (f := fun x (q : β × γ) => f x q.1 q.2) hf (PolyT.zip h₁ h₂)
  exact h.congr fun x => by rw [List.zip_eq_zipWith, List.map_zipWith]

end TakeDrop

/-- **The bridge model is a model for the law tools** (`PolyTimeLawModel` of part P2). -/
@[instance_reducible, blueprint "uni:bridge-law-model"
  (statement := /-- The bridge model is closed under taking and removing the first $n$ elements
    of a list ($n$ in unary): it is a model of polynomial-time computation for the law
    tools. -/)]
def lawModel : PolyTimeLawModel where
  toPolyTimeListModel := model
  take := fun {_ _ a b _ _} hn hl => by let := a.enc; let := b.enc; exact list_take hn hl
  drop := fun {_ _ a b _ _} hn hl => by let := a.enc; let := b.enc; exact list_drop hn hl

/-! ### Substitution: one pass over the token word -/

section Subst

variable {V W : Type}

/-- What a substitution writes for one token: the token word of the image of a variable; every
other token itself. -/
def substTok (θ : V → Formula W) (t : Tok V) : List (Tok W) :=
  Sum.elim (fun v : V => toks (θ v)) (fun o : Unit ⊕ (List Unit ⊕ Unit) => [Sum.inr o]) t

mutual
/-- **Substitution is a map over tokens**: the token word of `A θ` is obtained from that of `A`
by replacing every variable by the token word of its image. -/
@[blueprint "uni:bridge-toks-subst"
  (statement := /-- For a substitution $\theta$ and a formula $A$, the token word of $A\theta$
    is the token word of $A$ in which every variable $v$ is replaced by the token word of
    $\theta(v)$; all other tokens are unchanged. -/)]
theorem toks_subst (θ : V → Formula W) : ∀ A : Formula V,
    toks (A.subst θ) = (toks A).flatMap (substTok θ)
  | .var v => by rw [Formula.subst, toks]; simp [substTok]
  | .neg A => by
    rw [Formula.subst, toks, toks, toks_subst θ A, List.flatMap_cons]
    rfl
  | .thr j As => by
    rw [Formula.subst, toks, toks, toksL_subst θ As, List.flatMap_cons, List.flatMap_append]
    rfl
theorem toksL_subst (θ : V → Formula W) : ∀ As : List (Formula V),
    toksL (Formula.substList θ As) = (toksL As).flatMap (substTok θ)
  | [] => by rw [Formula.substList, toksL, toksL]; rfl
  | A :: As => by
    rw [Formula.substList, toksL, toksL, toks_subst θ A, toksL_subst θ As,
      List.flatMap_append]
end

variable {α : Type} [Enc α] [Enc V] [Enc W]

/-- What a substitution writes for one token is polynomial-time, if the substitution is. -/
theorem polyT_substTok {θ : α → V → Formula W} (hθ : PolyT fun p : α × V => θ p.1 p.2) :
    PolyT (fun p : α × Tok V => substTok (θ p.1) p.2) := by
  have h1 : PolyT (fun q : (α × Tok V) × V => toks (θ q.1.1 q.2)) :=
    polyT_toks (PolyT.comp (g := fun q : (α × Tok V) × V => (q.1.1, q.2)) hθ
      (PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')))
  have h2 : PolyT (fun q : (α × Tok V) × (Unit ⊕ (List Unit ⊕ Unit)) =>
      [(Sum.inr q.2 : Tok W)]) :=
    PolyT.cons' (PolyT.inr' (PolyT.snd PolyT.id')) (PolyT.const [])
  have h := PolyT.sumElim (s := fun p : α × Tok V => p.2)
    (f := fun (p : α × Tok V) (v : V) => toks (θ p.1 v))
    (g := fun (_ : α × Tok V) (o : Unit ⊕ (List Unit ⊕ Unit)) => [(Sum.inr o : Tok W)])
    (PolyT.snd PolyT.id') h1 h2
  exact h

/-- Substitution into a formula is polynomial-time; the substitution may depend on the input. -/
theorem polyT_formulaSubst {θ : α → V → Formula W} {A : α → Formula V}
    (hθ : PolyT fun p : α × V => θ p.1 p.2) (hA : PolyT A) :
    PolyT (fun x => (A x).subst (θ x)) := by
  have h : PolyT (fun x => (toks (A x)).flatMap (substTok (θ x))) :=
    PolyT.flatMap (f := fun x t => substTok (θ x) t) (polyT_substTok hθ) (polyT_toks hA)
  exact PolyT.of_wd h id (fun _ => rfl) (fun x => by rw [wd_formula, toks_subst]; rfl)

/-- Substitution into a list of formulas. -/
theorem polyT_mapSubst {θ : α → V → Formula W} {Γ : α → List (Formula V)}
    (hθ : PolyT fun p : α × V => θ p.1 p.2) (hΓ : PolyT Γ) :
    PolyT (fun x => (Γ x).map (Formula.subst (θ x))) :=
  PolyT.map (f := fun x A => A.subst (θ x))
    (polyT_formulaSubst (θ := fun (p : α × Formula V) v => θ p.1 v)
      (PolyT.comp (g := fun q : (α × Formula V) × V => (q.1.1, q.2)) hθ
        (PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')))
      (PolyT.snd PolyT.id')) hΓ

/-- The two sides of a sequent. -/
theorem polyT_sides {S : α → Sequent V} (hS : PolyT S) :
    PolyT (fun x => ((S x).ante, (S x).succ)) :=
  PolyT.of_wd hS id (fun _ => rfl) (fun _ => rfl)

/-- **Field `seqSubst` of `PolyTimeSubstModel`**: substitution into a sequent, the substitution
depending on the input, is polynomial-time. -/
@[blueprint "uni:bridge-seq-subst"
  (statement := /-- In the bridge model: if $(x,v)\mapsto\theta_x(v)$ (a formula) and
    $x\mapsto S_x$ (a sequent) are polynomial-time, then so is $x\mapsto S_x\theta_x$. The
    machine makes one pass over the token words of the formulas of $S_x$ and replaces every
    variable $v$ by the token word of $\theta_x(v)$. -/)]
theorem polyT_seqSubst {θ : α → V → Formula W} {S : α → Sequent V}
    (hθ : PolyT fun p : α × V => θ p.1 p.2) (hS : PolyT S) :
    PolyT (fun x => (S x).subst (θ x)) :=
  polyT_seq (polyT_mapSubst hθ (PolyT.fst (polyT_sides hS)))
    (polyT_mapSubst hθ (PolyT.snd (polyT_sides hS)))

end Subst

/-- **The bridge model is a model with substitution** (`PolyTimeSubstModel` of part P4). -/
@[instance_reducible, blueprint "uni:bridge-subst-model"
  (statement := /-- The bridge model is closed under substitution into a sequent, the
    substitution depending on the input: it is a model of polynomial-time computation with
    substitution. -/)]
def substModel : PolyTimeSubstModel where
  toPolyTimeListModel := model
  seqSubst := fun {_ _ _ a v w _ _} hθ hS => by
    let := a.enc; let := v.enc; let := w.enc; exact polyT_seqSubst hθ hS

end Bridge

end TC0SubExp
