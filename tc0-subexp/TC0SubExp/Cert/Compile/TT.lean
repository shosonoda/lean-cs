import TC0SubExp.Cert.Compile.Size
import TC0SubExp.Cert.Compile.Val

/-!
# Compile: the truth-table axioms

`compile_tt`, by the small-tautology lemma.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.

## Contents

* Generic facts on the variables of formulas (independent of the calculus):
  `Formula.varsList_subset_iff`, `Formula.mem_varsList`, `Formula.varsList_append`, and the
  variables of a substituted formula, `Formula.vars_subst` (an equality of lists),
  `Formula.mem_vars_subst`, `Formula.vars_subst_subset`: substitution creates no variables.
* The variables of interfaces (`Interface.varsList_bits_subset_iff` and the lemmas on `const`,
  `pad`, `neg`, `subst`), of the instantiated templates (`ArithTemplates.varsList_bits_addOf_subset`
  and its companions), and of the encoding: `Cert.varsList_bits_enc_subset` (the variables of
  the bit formulas of `enc T e` are variables of `e`), `Cert.vars_encAtom_subset`,
  `Cert.varsList_map_encAtom_subset`.
* `Cert.valid_encJ`: the sequent of a valid judgement is valid.
* `Cert.compile_tt`.
-/

namespace TC0SubExp

universe u v

/-! ### The variables of a substituted formula -/

namespace Formula

variable {V : Type u} {W : Type v}

@[blueprint "aux:cert-tt-varslist-subset-iff"
  (statement := /-- All variables of a list of formulas lie in a list $X$ iff the variables
    of each entry lie in $X$. -/)]
theorem varsList_subset_iff {As : List (Formula V)} {xs : List V} :
    varsList As ⊆ xs ↔ ∀ A ∈ As, A.vars ⊆ xs := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

@[blueprint "aux:cert-tt-mem-varslist"
  (statement := /-- A variable occurs in a list of formulas iff it occurs in one of its
    entries. -/)]
theorem mem_varsList {As : List (Formula V)} {w : V} :
    w ∈ varsList As ↔ ∃ A ∈ As, w ∈ A.vars := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

@[simp, blueprint "aux:cert-tt-varslist-append"
  (statement := /-- The variable occurrences of a concatenation of two lists of formulas are
    those of the first list followed by those of the second. -/)]
theorem varsList_append (As Bs : List (Formula V)) :
    varsList (As ++ Bs) = varsList As ++ varsList Bs := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

@[blueprint "aux:cert-tt-varslist-map-subst"
  (statement := /-- If $\mathrm{vars}(A\theta)$ is the concatenation of the lists
    $\mathrm{vars}(\theta(v))$, $v\in\mathrm{vars}(A)$, for every entry $A$ of a list
    $\mathbf A$, then the same holds for the list $\mathbf A\theta$. -/)]
theorem varsList_map_subst_of_forall (θ : V → Formula W) (As : List (Formula V))
    (h : ∀ A ∈ As, (A.subst θ).vars = A.vars.flatMap fun v => (θ v).vars) :
    varsList (As.map (subst θ)) = (varsList As).flatMap fun v => (θ v).vars := by
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp [List.flatMap_append, h B (by simp), ih fun A hA => h A (by simp [hA])]

/-- The variable occurrences of a substituted formula: those of the substituted formulas, for
the variable occurrences of the formula. Substitution creates no variables. -/
@[blueprint "aux:cert-tt-vars-subst"
  (statement := /-- \emph{Variables of a substituted formula.} For
    $\theta\colon V\to\mathrm{Formula}(W)$ and a formula $A$ over $V$, the list
    $\mathrm{vars}(A\theta)$ is the concatenation of the lists $\mathrm{vars}(\theta(v))$ for
    the variable occurrences $v$ of $A$, in order. In particular
    $\mathrm{vars}(A\theta)\subseteq\bigcup_{v\in\mathrm{vars}(A)}\mathrm{vars}(\theta(v))$:
    substitution creates no variables. -/)]
theorem vars_subst (θ : V → Formula W) (A : Formula V) :
    (A.subst θ).vars = A.vars.flatMap fun v => (θ v).vars := by
  induction A with
  | var v => simp
  | neg A ih => simpa using ih
  | thr j As ih =>
    rw [subst_thr, vars_thr, vars_thr]
    exact varsList_map_subst_of_forall θ As ih

@[blueprint "aux:cert-tt-varslist-subst"
  (statement := /-- For a list $\mathbf A$ of formulas, $\mathrm{vars}(\mathbf A\theta)$ is the
    concatenation of the lists $\mathrm{vars}(\theta(v))$ for the variable occurrences $v$ of
    $\mathbf A$. -/)]
theorem varsList_map_subst (θ : V → Formula W) (As : List (Formula V)) :
    varsList (As.map (subst θ)) = (varsList As).flatMap fun v => (θ v).vars :=
  varsList_map_subst_of_forall θ As fun A _ => vars_subst θ A

@[blueprint "aux:cert-tt-mem-vars-subst"
  (statement := /-- A variable $w$ occurs in $A\theta$ iff it occurs in $\theta(v)$ for some
    variable $v$ of $A$. -/)]
theorem mem_vars_subst {θ : V → Formula W} {A : Formula V} {w : W} :
    w ∈ (A.subst θ).vars ↔ ∃ v ∈ A.vars, w ∈ (θ v).vars := by
  rw [vars_subst, List.mem_flatMap]

@[blueprint "aux:cert-tt-vars-subst-subset"
  (statement := /-- If $\mathrm{vars}(\theta(v))\subseteq X$ for every variable $v$ of $A$,
    then $\mathrm{vars}(A\theta)\subseteq X$. -/)]
theorem vars_subst_subset {θ : V → Formula W} {A : Formula V} {xs : List W}
    (h : ∀ v ∈ A.vars, (θ v).vars ⊆ xs) : (A.subst θ).vars ⊆ xs := by
  intro w hw
  obtain ⟨v, hv, hwv⟩ := mem_vars_subst.1 hw
  exact h v hv hwv

@[blueprint "aux:cert-tt-varslist-subst-subset"
  (statement := /-- If $\mathrm{vars}(\theta(v))\subseteq X$ for every variable $v$ of a list
    $\mathbf A$ of formulas, then $\mathrm{vars}(\mathbf A\theta)\subseteq X$. -/)]
theorem varsList_map_subst_subset {θ : V → Formula W} {As : List (Formula V)} {xs : List W}
    (h : ∀ v ∈ varsList As, (θ v).vars ⊆ xs) : varsList (As.map (subst θ)) ⊆ xs := by
  intro w hw
  rw [varsList_map_subst, List.mem_flatMap] at hw
  obtain ⟨v, hv, hwv⟩ := hw
  exact h v hv hwv

@[simp, blueprint "aux:cert-tt-vars-oflit"
  (statement := /-- The only variable of the literal $(v,b)$ is $v$. -/)]
theorem vars_ofLit (l : V × Bool) : (ofLit l).vars = [l.1] := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [ofLit]

end Formula

/-! ### The variables of interfaces -/

namespace Interface

open Formula

variable {V : Type u} {W : Type v} {B B' : ℕ}

@[blueprint "aux:cert-tt-bits-subset-iff"
  (statement := /-- All variables of the bit formulas of a $B$-interface $x$ lie in a list $X$
    iff the variables of the sign bit and of each magnitude bit lie in $X$. -/)]
theorem varsList_bits_subset_iff (x : Interface V B) (xs : List V) :
    varsList x.bits ⊆ xs ↔ x.sign.vars ⊆ xs ∧ ∀ i : Fin B, (x.mag i).vars ⊆ xs := by
  rw [varsList_subset_iff]
  simp [bits, mags, List.mem_ofFn]

@[blueprint "aux:cert-tt-bits-const"
  (statement := /-- The constant interface $\underline c$ has no variables. -/)]
theorem varsList_bits_const_subset (B : ℕ) (c : ℤ) (xs : List V) :
    varsList (const B c : Interface V B).bits ⊆ xs := by
  rw [varsList_bits_subset_iff]
  refine ⟨?_, fun i => ?_⟩
  · simp only [const]
    split_ifs <;> simp
  · simp only [const]
    split_ifs <;> simp

@[blueprint "aux:cert-tt-bits-pad"
  (statement := /-- Padding creates no variables: the variables of $\mathrm{pad}_{B'}(x)$ are
    variables of $x$. -/)]
theorem varsList_bits_pad_subset {x : Interface V B} {xs : List V}
    (h : varsList x.bits ⊆ xs) (hB : B ≤ B') : varsList (x.pad hB).bits ⊆ xs := by
  rw [varsList_bits_subset_iff] at h ⊢
  refine ⟨h.1, fun i => ?_⟩
  simp only [pad]
  split_ifs
  · exact h.2 _
  · simp

@[blueprint "aux:cert-tt-bits-neg"
  (statement := /-- The variables of $\mathsf{Neg}(x)$ are variables of $x$. -/)]
theorem varsList_bits_neg_subset {x : Interface V B} {xs : List V}
    (h : varsList x.bits ⊆ xs) : varsList x.neg.bits ⊆ xs := by
  have h' := h
  rw [varsList_bits_subset_iff] at h ⊢
  refine ⟨?_, h.2⟩
  have hm : varsList x.mags ⊆ xs := by
    rw [varsList_subset_iff]
    intro A hA
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact h.2 i
  simpa [neg] using ⟨h.1, hm⟩

@[blueprint "aux:cert-tt-bits-subst"
  (statement := /-- If $\mathrm{vars}(\theta(v))\subseteq X$ for every variable $v$, then all
    variables of the substituted interface $x\theta$ lie in $X$. -/)]
theorem varsList_bits_subst_subset {θ : V → Formula W} {xs : List W}
    (h : ∀ v, (θ v).vars ⊆ xs) (x : Interface V B) : varsList (x.subst θ).bits ⊆ xs := by
  rw [varsList_bits_subset_iff]
  exact ⟨vars_subst_subset fun v _ => h v, fun i => vars_subst_subset fun v _ => h v⟩

end Interface

namespace ArithVar

open Formula

variable {V : Type u} {m B : ℕ}

@[blueprint "aux:cert-tt-vars-assign"
  (statement := /-- If all variables of the interfaces $X_0,\dots,X_{m-1}$ lie in a list $X$,
    then the substitution of their bits for the formal input bits sends every formal input bit
    to a formula with variables in $X$. -/)]
theorem vars_assign_subset {xs : Fin m → Interface V B} {ys : List V}
    (h : ∀ t, varsList (xs t).bits ⊆ ys) (v : ArithVar m B) : (assign xs v).vars ⊆ ys := by
  cases v with
  | sign t => exact (((xs t).varsList_bits_subset_iff ys).1 (h t)).1
  | bit t i => exact (((xs t).varsList_bits_subset_iff ys).1 (h t)).2 i

end ArithVar

namespace ArithTemplates

open Formula

variable {V : Type u} {B B' : ℕ} (T : ArithTemplates)

@[blueprint "aux:cert-tt-bits-sumof"
  (statement := /-- The variables of $\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ are variables of the
    operands: the template is instantiated by substitution. -/)]
theorem varsList_bits_sumOf_subset {m : ℕ} {xs : Fin m → Interface V B} {ys : List V}
    (h : ∀ t, varsList (xs t).bits ⊆ ys) : varsList (T.sumOf xs).bits ⊆ ys :=
  Interface.varsList_bits_subst_subset (ArithVar.vars_assign_subset h) _

@[blueprint "aux:cert-tt-bits-prodof"
  (statement := /-- The variables of $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ are variables of the
    operands. -/)]
theorem varsList_bits_prodOf_subset {m : ℕ} {xs : Fin m → Interface V B} {ys : List V}
    (h : ∀ t, varsList (xs t).bits ⊆ ys) : varsList (T.prodOf xs).bits ⊆ ys :=
  Interface.varsList_bits_subst_subset (ArithVar.vars_assign_subset h) _

@[blueprint "aux:cert-tt-bits-addof"
  (statement := /-- The variables of $\mathsf{Add}(x,y)$ (operands of one width) are variables
    of $x$ or of $y$. -/)]
theorem varsList_bits_addOf_subset {x y : Interface V B} {ys : List V}
    (hx : varsList x.bits ⊆ ys) (hy : varsList y.bits ⊆ ys) :
    varsList (T.addOf x y).bits ⊆ ys :=
  Interface.varsList_bits_subst_subset
    (ArithVar.vars_assign_subset fun t => by fin_cases t <;> simpa) _

@[blueprint "aux:cert-tt-bits-mulof"
  (statement := /-- The variables of $\mathsf{Mul}(x,y)$ (operands of one width) are variables
    of $x$ or of $y$. -/)]
theorem varsList_bits_mulOf_subset {x y : Interface V B} {ys : List V}
    (hx : varsList x.bits ⊆ ys) (hy : varsList y.bits ⊆ ys) :
    varsList (T.mulOf x y).bits ⊆ ys :=
  Interface.varsList_bits_subst_subset
    (ArithVar.vars_assign_subset fun t => by fin_cases t <;> simpa) _

@[blueprint "aux:cert-tt-bits-addpad"
  (statement := /-- The variables of $\mathsf{Add}(x,y)$ (operands of two widths, padded) are
    variables of $x$ or of $y$. -/)]
theorem varsList_bits_addPad_subset {x : Interface V B} {y : Interface V B'} {ys : List V}
    (hx : varsList x.bits ⊆ ys) (hy : varsList y.bits ⊆ ys) :
    varsList (T.addPad x y).bits ⊆ ys :=
  T.varsList_bits_addOf_subset (Interface.varsList_bits_pad_subset hx _)
    (Interface.varsList_bits_pad_subset hy _)

@[blueprint "aux:cert-tt-bits-mulpad"
  (statement := /-- The variables of $\mathsf{Mul}(x,y)$ (operands of two widths, padded) are
    variables of $x$ or of $y$. -/)]
theorem varsList_bits_mulPad_subset {x : Interface V B} {y : Interface V B'} {ys : List V}
    (hx : varsList x.bits ⊆ ys) (hy : varsList y.bits ⊆ ys) :
    varsList (T.mulPad x y).bits ⊆ ys :=
  T.varsList_bits_mulOf_subset (Interface.varsList_bits_pad_subset hx _)
    (Interface.varsList_bits_pad_subset hy _)

end ArithTemplates

namespace Cert

open _root_.TC0SubExp.Cert.Expr

open Formula (varsList varsList_subset_iff)

variable {V : Type u}

/-! ### The variables of the encoding -/

@[blueprint "aux:cert-tt-expr-vars-subset"
  (statement := /-- The variables of an entry of a list of expressions are variables of the
    list. -/)]
theorem Expr.vars_subset_varsList {e : Expr V} {es : List (Expr V)} (h : e ∈ es) :
    e.vars ⊆ Expr.varsList es := by
  induction es with
  | nil => simp at h
  | cons e' es ih =>
    rw [Expr.varsList]
    rcases List.mem_cons.1 h with rfl | h'
    · exact List.subset_append_left _ _
    · exact List.Subset.trans (ih h') (List.subset_append_right _ _)

@[blueprint "aux:cert-tt-bits-resize"
  (statement := /-- Resizing creates no variables: the variables of an interface at another
    width are variables of the interface. -/)]
theorem varsList_bits_resize_subset {B : ℕ} {x : Interface V B} {xs : List V}
    (h : varsList x.bits ⊆ xs) (B' : ℕ) : varsList (resize x B').bits ⊆ xs := by
  rw [Interface.varsList_bits_subset_iff] at h ⊢
  refine ⟨h.1, fun i => ?_⟩
  simp only [resize]
  split_ifs
  · exact h.2 _
  · simp

@[blueprint "aux:cert-tt-vars-minterm"
  (statement := /-- The variables of the assignment indicator of $a$ on $\mathbf x$ are
    among $\mathbf x$. -/)]
theorem vars_minterm_subset (xs : List V) (a : List Bool) : (minterm xs a).vars ⊆ xs := by
  rw [minterm, Formula.vars_thr, varsList_subset_iff]
  intro A hA
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hA
  rw [Formula.vars_ofLit]
  exact List.cons_subset.2 ⟨(List.of_mem_zip hl).1, List.nil_subset _⟩

@[blueprint "aux:cert-tt-vars-tabbit"
  (statement := /-- The variables of the formula of a Boolean truth table on $\mathbf x$ are
    among $\mathbf x$. -/)]
theorem vars_tabBit_subset (xs : List V) (p : List Bool → Bool) : (tabBit xs p).vars ⊆ xs := by
  rw [tabBit, Formula.vars_thr, varsList_subset_iff]
  intro A hA
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hA
  exact vars_minterm_subset xs a

@[blueprint "aux:cert-tt-bits-enctab"
  (statement := /-- The variables of the interface of a table term
    $\mathrm{Tab}_f(\mathbf x)$ are among $\mathbf x$. -/)]
theorem varsList_bits_encTab_subset (xs : List V) (f : List Bool → ℤ) (B : ℕ) :
    varsList (encTab xs f B).bits ⊆ xs := by
  rw [Interface.varsList_bits_subset_iff]
  exact ⟨vars_tabBit_subset xs _, fun i => vars_tabBit_subset xs _⟩

@[blueprint "aux:cert-tt-bits-mem-enclist"
  (statement := /-- If the variables of the encoding of every entry of a list of expressions
    lie in a list $X$, then the variables of every entry of the list of the encodings lie in
    $X$. -/)]
theorem varsList_bits_subset_of_mem_encList (T : ArithTemplates) {es : List (Expr V)}
    {xs : List V} (h : ∀ e ∈ es, varsList (enc T e).2.bits ⊆ xs)
    {x : Σ B : ℕ, Interface V B} (hx : x ∈ encList T es) : varsList x.2.bits ⊆ xs := by
  induction es with
  | nil => simp [encList] at hx
  | cons e es ih =>
    rw [encList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h e (by simp)
    · exact ih (fun e' he' => h e' (by simp [he'])) hx

/-- The variables of the bit formulas of the encoding of an expression are variables of the
expression (of its table terms). -/
@[blueprint "aux:cert-tt-bits-enc"
  (statement := /-- \emph{Variables of the encoding.} For arbitrary arithmetic templates (no
    property is needed) and every expression $e$, every variable of a bit formula of
    $[\![e]\!]$ is a variable of $e$, i.e. a variable of one of its table terms: constants
    and padding bits have no variables, and the templates are instantiated by substitution,
    which creates no variables. -/)]
theorem varsList_bits_enc_subset (T : ArithTemplates) (e : Expr V) :
    varsList (enc T e).2.bits ⊆ e.vars := by
  induction e with
  | const c =>
    rw [enc]
    exact Interface.varsList_bits_const_subset _ c _
  | tab xs f =>
    rw [enc]
    exact varsList_bits_encTab_subset xs f _
  | neg a ih =>
    rw [enc, Expr.vars]
    exact Interface.varsList_bits_neg_subset ih
  | add a b iha ihb =>
    rw [enc, Expr.vars]
    exact T.varsList_bits_addPad_subset
      (List.Subset.trans iha (List.subset_append_left _ _))
      (List.Subset.trans ihb (List.subset_append_right _ _))
  | mul a b iha ihb =>
    rw [enc, Expr.vars]
    exact T.varsList_bits_mulPad_subset
      (List.Subset.trans iha (List.subset_append_left _ _))
      (List.Subset.trans ihb (List.subset_append_right _ _))
  | sum es ih =>
    rw [enc, Expr.vars]
    exact T.varsList_bits_sumOf_subset fun t =>
      varsList_bits_resize_subset
        (varsList_bits_subset_of_mem_encList T
          (fun e he => List.Subset.trans (ih e he) (Expr.vars_subset_varsList he))
          (List.get_mem _ t)) _
  | prod es ih =>
    rw [enc, Expr.vars]
    exact T.varsList_bits_prodOf_subset fun t =>
      varsList_bits_resize_subset
        (varsList_bits_subset_of_mem_encList T
          (fun e he => List.Subset.trans (ih e he) (Expr.vars_subset_varsList he))
          (List.get_mem _ t)) _

@[blueprint "aux:cert-tt-vars-sign-enc"
  (statement := /-- The variables of the sign bit of $[\![e]\!]$ are variables of $e$. -/)]
theorem vars_sign_enc_subset (T : ArithTemplates) (e : Expr V) :
    (enc T e).2.sign.vars ⊆ e.vars :=
  ((Interface.varsList_bits_subset_iff _ _).1 (varsList_bits_enc_subset T e)).1

@[blueprint "aux:cert-tt-vars-mag-enc"
  (statement := /-- The variables of each magnitude bit of $[\![e]\!]$ are variables of
    $e$. -/)]
theorem vars_mag_enc_subset (T : ArithTemplates) (e : Expr V) (i : Fin (enc T e).1) :
    ((enc T e).2.mag i).vars ⊆ e.vars :=
  ((Interface.varsList_bits_subset_iff _ _).1 (varsList_bits_enc_subset T e)).2 i

@[blueprint "aux:cert-tt-vars-iff"
  (statement := /-- The variables of $F\leftrightarrow G$ are those of $F$ and of $G$. -/)]
theorem vars_iffFormula_subset {F G : Formula V} {xs : List V} (hF : F.vars ⊆ xs)
    (hG : G.vars ⊆ xs) : (iffFormula F G).vars ⊆ xs := by
  simp [iffFormula, hF, hG]

@[blueprint "aux:cert-tt-vars-eq"
  (statement := /-- The variables of the equality formula $\mathrm{Eq}(x,y)$ are variables of
    $x$ or of $y$. -/)]
theorem vars_eqFormula_subset {B B' : ℕ} {x : Interface V B} {y : Interface V B'}
    {xs : List V} (hx : varsList x.bits ⊆ xs) (hy : varsList y.bits ⊆ xs) :
    (eqFormula x y).vars ⊆ xs := by
  have hx' := (Interface.varsList_bits_subset_iff _ _).1
    (varsList_bits_resize_subset hx (max B B'))
  have hy' := (Interface.varsList_bits_subset_iff _ _).1
    (varsList_bits_resize_subset hy (max B B'))
  rw [eqFormula, Formula.vars_thr, varsList_subset_iff]
  intro A hA
  rcases List.mem_cons.1 hA with rfl | hA
  · exact vars_iffFormula_subset hx'.1 hy'.1
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hA
    exact vars_iffFormula_subset (hx'.2 i) (hy'.2 i)

@[blueprint "aux:cert-tt-vars-encatom"
  (statement := /-- The variables of the PTK formula of an atom are variables of the atom
    (for arbitrary templates). -/)]
theorem vars_encAtom_subset (T : ArithTemplates) (P : Atom V) :
    (encAtom T P).vars ⊆ P.vars := by
  cases P with
  | lit v b => simp [encAtom, Atom.vars]
  | eq a b =>
    rw [encAtom, Atom.vars]
    exact vars_eqFormula_subset
      (List.Subset.trans (varsList_bits_enc_subset T a) (List.subset_append_left _ _))
      (List.Subset.trans (varsList_bits_enc_subset T b) (List.subset_append_right _ _))
  | nonneg a =>
    rw [encAtom, Atom.vars, Formula.vars_neg]
    exact vars_sign_enc_subset T a

@[blueprint "aux:cert-tt-varslist-encatom"
  (statement := /-- If the variables of every atom of a list lie in a list $X$, then all
    variables of the PTK formulas of the atoms lie in $X$. -/)]
theorem varsList_map_encAtom_subset (T : ArithTemplates) {Γ : List (Atom V)} {X : List V}
    (h : ∀ P ∈ Γ, P.vars ⊆ X) : varsList (Γ.map (encAtom T)) ⊆ X := by
  rw [varsList_subset_iff]
  intro F hF
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hF
  exact List.Subset.trans (vars_encAtom_subset T P) (h P hP)

/-! ### Validity and the size estimate -/

variable (A : ArithPackage)

@[blueprint "aux:cert-tt-valid-encj"
  (statement := /-- The PTK sequent of a valid judgement is a valid sequent (for an arithmetic
    package; by the semantic correctness of the encoding). -/)]
theorem valid_encJ {J : Judgement V} (h : J.Valid) :
    (encJ A.toArithTemplates J).Valid :=
  fun σ => (holds_iff_eval_encJ A σ J).2 (h σ)

@[blueprint "aux:cert-tt-weight-pos"
  (statement := /-- The weight of a judgement is at least $1$. -/)]
theorem Judgement.one_le_weight (J : Judgement V) : 1 ≤ J.weight :=
  Nat.succ_pos _

@[blueprint "aux:cert-tt-size-le"
  (statement := /-- If $w\ge1$ and $N\le K_0w^{K_0}$ then, with $K=89K_0^5+5K_0+2$,
    \[ 2^q\cdot89\,N^5(q+1)\le K\,(2^qw)^K. \]
    (Use $q+1\le2^q$, $(2^q)^2\le(2^q)^K$ and $w^{5K_0}\le w^K$.) -/)]
theorem tt_size_le {w N K₀ : ℕ} (q : ℕ) (hw : 1 ≤ w) (hN : N ≤ K₀ * w ^ K₀) :
    2 ^ q * (89 * N ^ 5 * (q + 1)) ≤
      (89 * K₀ ^ 5 + 5 * K₀ + 2) * (2 ^ q * w) ^ (89 * K₀ ^ 5 + 5 * K₀ + 2) := by
  set K := 89 * K₀ ^ 5 + 5 * K₀ + 2 with hK
  have h2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hq : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have hN5 : N ^ 5 ≤ K₀ ^ 5 * w ^ (5 * K₀) := by
    calc N ^ 5 ≤ (K₀ * w ^ K₀) ^ 5 := Nat.pow_le_pow_left hN 5
      _ = K₀ ^ 5 * w ^ (5 * K₀) := by rw [mul_pow, ← pow_mul, mul_comm K₀ 5]
  have hwK : w ^ (5 * K₀) ≤ w ^ K := Nat.pow_le_pow_right hw (by omega)
  have h2K : 2 ^ q * 2 ^ q ≤ (2 ^ q) ^ K := by
    calc 2 ^ q * 2 ^ q = (2 ^ q) ^ 2 := (pow_two _).symm
      _ ≤ (2 ^ q) ^ K := Nat.pow_le_pow_right h2 (by omega)
  calc 2 ^ q * (89 * N ^ 5 * (q + 1))
      ≤ 2 ^ q * (89 * (K₀ ^ 5 * w ^ K) * 2 ^ q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
          (hN5.trans (Nat.mul_le_mul_left _ hwK))) hq)
    _ = 89 * K₀ ^ 5 * ((2 ^ q * 2 ^ q) * w ^ K) := by ring
    _ ≤ K * ((2 ^ q) ^ K * w ^ K) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ h2K)
    _ = K * (2 ^ q * w) ^ K := by rw [mul_pow]

/-- Truth-table axioms compile: the small-tautology lemma. -/
@[blueprint "lem:cert-compile-tt"
  (statement := /-- \emph{(TT) compiles.} For every arithmetic package and every $c$ there is
    $K$ such that every truth-table axiom compiles with constant $K$: a valid judgement on $q$
    variables has a PTK derivation of size $K(2^q\,\mathrm{wt})^K$. (Paper: ``under each
    complete assignment prove the truth-table equality of the local expressions by gate
    evaluation on constant inputs \dots\ cost $2^q\mathrm{poly}(s)$''.) -/)]
theorem compile_tt (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (X : List V) (Γ Δ : List (Atom V))
    (hΓ : ∀ P ∈ Γ, P.vars ⊆ X) (hΔ : ∀ P ∈ Δ, P.vars ⊆ X) (hvalid : (Γ ⟹ᶜ Δ).Valid),
    AxiomCompiles A c K (.tt X Γ Δ hΓ hΔ hvalid) := by
  /-- Step 1. Let $K_0$ be the constant of the size bound of the sequents of judgements of
  operation depth $\le c$ (`size\_encJ\_le`), and $K:=89K_0^5+5K_0+2$. -/
  obtain ⟨K₀, hK₀⟩ := size_encJ_le A c
  refine ⟨89 * K₀ ^ 5 + 5 * K₀ + 2, fun V X Γ Δ hΓ hΔ hvalid hc => ?_⟩
  have hc' : (Γ ⟹ᶜ Δ).depth ≤ c := hc
  /-- Step 2. The sequent $[\![\Gamma\Rightarrow\Delta]\!]$ is valid (semantic correctness of
  the encoding, I1) and all its variables lie in $X$: the variables of the encoding of an
  expression are variables of its table terms, since the templates are instantiated by
  substitution, which creates no variables. The small-tautology lemma on the list $X$ gives a
  derivation of depth $\mathrm{dp}[\![\Gamma\Rightarrow\Delta]\!]$ and of size
  $2^q\cdot89N^5(q+1)$, with $q=|X|$ and $N$ the size of the sequent. -/
  have hder : PTK.Derives (∅ : Set (Sequent V))
      (Sequent.depth (encJ A.toArithTemplates (Γ ⟹ᶜ Δ)))
      (2 ^ X.length * (89 * Sequent.size (encJ A.toArithTemplates (Γ ⟹ᶜ Δ)) ^ 5 *
        (X.length + 1))) (encJ A.toArithTemplates (Γ ⟹ᶜ Δ)) :=
    PTK.Derives.of_valid X (varsList_map_encAtom_subset A.toArithTemplates hΓ)
      (varsList_map_encAtom_subset A.toArithTemplates hΔ) (valid_encJ A hvalid)
  /-- Step 3. The depth is at most $D(d_0,c)$ (`depth\_encJ\_le`, I0), and since
  $N\le K_0\,\mathrm{wt}^{K_0}$ and $q+1\le2^q$ the size is at most
  $K(2^q\,\mathrm{wt})^K$, the cost of the axiom being $2^q\,\mathrm{wt}$. -/
  exact hder.mono_bounds (depth_encJ_le A hc')
    (tt_size_le X.length (Γ ⟹ᶜ Δ).one_le_weight (hK₀ V (Γ ⟹ᶜ Δ) hc'))

end Cert

end TC0SubExp
