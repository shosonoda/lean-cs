import TC0SubExp.Cert.Compile.Basic

/-!
# Compile: the encoding is semantically correct (I1)

`val_enc`: the encoding has the value of the expression and is canonical;
`holds_iff_eval_encJ`: the sequent of a judgement is true iff the judgement holds.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

variable {V : Type u}

/-! ### Table terms -/

/-- The list `assignments q` consists of the lists of `q` truth values. -/
@[blueprint "aux:cert-val-mem-assignments"
  (statement := /-- A list $a$ of truth values occurs in the list of the assignments of $q$
    variables iff it has length $q$. -/)]
theorem mem_assignments {q : ℕ} {a : List Bool} : a ∈ assignments q ↔ a.length = q := by
  induction q generalizing a with
  | zero => simp [assignments]
  | succ q ih =>
    cases a with
    | nil => simp [assignments]
    | cons b a => cases b <;> simp [assignments, ih]

/-- The assignment indicator of `a` on `xs` is true under `σ` iff `σ` has the values `a` on
`xs` (also when a variable is repeated in `xs`, and for the empty list). -/
@[blueprint "aux:cert-val-eval-minterm"
  (statement := /-- For a list $\mathbf x$ of $q$ variables (repetitions allowed) and
    $a\in\{0,1\}^q$: the assignment indicator of $a$ on $\mathbf x$ is true under $\sigma$ iff
    $\sigma(\mathbf x)=a$. -/)]
theorem eval_minterm (σ : V → Bool) (xs : List V) (a : List Bool) (h : a.length = xs.length) :
    (minterm xs a).eval σ = true ↔ xs.map σ = a := by
  rw [minterm, Formula.eval_and]
  induction xs generalizing a with
  | nil =>
    cases a with
    | nil => simp [Formula.ofClause]
    | cons b a => simp at h
  | cons x xs ih =>
    cases a with
    | nil => simp at h
    | cons b a =>
      have h' : a.length = xs.length := by simpa using h
      have := ih a h'
      simp only [Formula.ofClause] at this
      simp only [Formula.ofClause, List.zip_cons_cons, List.map_cons, List.all_cons,
        Formula.eval_ofLit, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, this]

/-- The formula of a Boolean truth table `p` on `xs` has the truth value `p (xs.map σ)`. -/
@[blueprint "aux:cert-val-eval-tabbit"
  (statement := /-- The formula of a Boolean truth table $p$ on the variables $\mathbf x$ has
    the truth value $p(\sigma\mathbf x)$ under $\sigma$: exactly one assignment indicator is
    true under $\sigma$, the one of $\sigma\mathbf x$. -/)]
theorem eval_tabBit (σ : V → Bool) (xs : List V) (p : List Bool → Bool) :
    (tabBit xs p).eval σ = p (xs.map σ) := by
  rw [Bool.eq_iff_iff, tabBit, Formula.eval_or]
  simp only [List.any_eq_true, List.mem_map, List.mem_filter, mem_assignments]
  constructor
  · rintro ⟨A, ⟨a, ⟨ha, hp⟩, rfl⟩, hA⟩
    rw [eval_minterm σ xs a ha] at hA
    rw [hA]
    exact hp
  · intro h
    exact ⟨_, ⟨xs.map σ, ⟨by simp, h⟩, rfl⟩, (eval_minterm σ xs _ (by simp)).2 rfl⟩

/-- The interface of a table term at a width that suffices for the entry `f (xs.map σ)` has
this entry as value and is canonical. -/
@[blueprint "aux:cert-val-enctab"
  (statement := /-- If $|f(\sigma\mathbf x)|<2^B$ then the interface of the table term
    $\mathrm{Tab}_f(\mathbf x)$ at width $B$ has the value $f(\sigma\mathbf x)$ and is
    canonical under $\sigma$ (the sign bit is the table of $f<0$, so a zero entry has a false
    sign bit). -/)]
theorem val_encTab (σ : V → Bool) (xs : List V) (f : List Bool → ℤ) {B : ℕ}
    (h : (f (xs.map σ)).natAbs < 2 ^ B) :
    (encTab xs f B).val σ = f (xs.map σ) ∧ (encTab xs f B).IsCan σ := by
  have hm : (encTab xs f B).magVal σ = (f (xs.map σ)).natAbs := by
    rw [Interface.magVal_eq_ofBits, ← Nat.mod_eq_of_lt h, ← Nat.ofBits_testBit]
    congr 1
    funext i
    simp [encTab, eval_tabBit]
  have hs : (encTab xs f B).sign.eval σ = decide (f (xs.map σ) < 0) := by
    simp [encTab, eval_tabBit]
  constructor
  · unfold Interface.val
    rw [hm, hs]
    by_cases hc : f (xs.map σ) < 0
    · have habs : ((f (xs.map σ)).natAbs : ℤ) = -f (xs.map σ) := by omega
      simp [hc, habs]
    · have habs : ((f (xs.map σ)).natAbs : ℤ) = f (xs.map σ) := by omega
      simp [hc, habs]
  · rw [Interface.isCan_iff, hm, hs]
    intro h0
    have hc : ¬ f (xs.map σ) < 0 := by omega
    simp [hc]

/-! ### Resizing, and the operands of iterated sums and products -/

/-- Resizing to a larger width is padding. -/
@[blueprint "aux:cert-val-resize-eq-pad"
  (statement := /-- For $B\le B'$ the resized interface at width $B'$ is the padding
    $\mathrm{pad}_{B'}(x)$ (the two definitions agree literally). -/)]
theorem resize_eq_pad {B B' : ℕ} (x : Interface V B) (h : B ≤ B') : resize x B' = x.pad h := rfl

/-- Resizing to a larger width preserves the value. -/
@[blueprint "aux:cert-val-val-resize"
  (statement := /-- For $B\le B'$, resizing a $B$-interface to the width $B'$ preserves the
    value under every assignment. -/)]
theorem val_resize (σ : V → Bool) {B B' : ℕ} (x : Interface V B) (h : B ≤ B') :
    (resize x B').val σ = x.val σ := by
  rw [resize_eq_pad x h, Interface.val_pad]

/-- Resizing to a larger width preserves canonicality. -/
@[blueprint "aux:cert-val-iscan-resize"
  (statement := /-- For $B\le B'$, the resizing of a $B$-interface to the width $B'$ is
    canonical under $\sigma$ iff the interface is. -/)]
theorem isCan_resize_iff (σ : V → Bool) {B B' : ℕ} (x : Interface V B) (h : B ≤ B') :
    (resize x B').IsCan σ ↔ x.IsCan σ := by
  rw [resize_eq_pad x h, Interface.isCan_pad_iff]

/-- The common width of a list of interfaces is at least `1`. -/
@[blueprint "aux:cert-val-one-le-maxwidth"
  (statement := /-- The common width of a list of interfaces is at least $1$ (also for the
    empty list). -/)]
theorem one_le_maxWidth (l : List (Σ B : ℕ, Interface V B)) : 1 ≤ maxWidth l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact le_max_of_le_right ih

/-- Every entry of a list of interfaces has at most the common width of the list. -/
@[blueprint "aux:cert-val-le-maxwidth"
  (statement := /-- The width of an entry of a list of interfaces is at most the common width
    of the list: the operands of an iterated sum or product are padded, never truncated. -/)]
theorem le_maxWidth_of_mem {l : List (Σ B : ℕ, Interface V B)} {x : Σ B : ℕ, Interface V B}
    (h : x ∈ l) : x.1 ≤ maxWidth l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

/-- The list of the encodings is the list of the expressions mapped by the encoding. -/
@[blueprint "aux:cert-val-enclist-map"
  (statement := /-- The list of the encodings of a list of expressions is the image of the
    list under $e\mapsto[\![e]\!]$ (the companion function of the recursion is a map). -/)]
theorem encList_eq_map (T : ArithTemplates) (es : List (Expr V)) :
    encList T es = es.map (enc T) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [encList, ih]

/-- The encoding of an expression has width at least `1`. -/
@[blueprint "aux:cert-val-one-le-enc"
  (statement := /-- The encoding of an expression has width at least $1$: the laws of the
    arithmetic package, which are stated for $B\ge1$, apply to every encoding. -/)]
theorem one_le_enc_fst (T : ArithTemplates) (e : Expr V) : 1 ≤ (enc T e).1 := by
  rw [enc_width]
  exact Expr.one_le_width e

/-- The value of the sum template on a list of interfaces resized to their common width. -/
@[blueprint "aux:cert-val-sumof-resize"
  (statement := /-- For correct templates and a list $x_1,\dots,x_m$ of interfaces of
    arbitrary widths with common width $B$:
    $\mathrm{val}_\sigma\mathsf{Sum}_m(\mathrm{pad}_Bx_1,\dots,\mathrm{pad}_Bx_m)
    =\sum_t\mathrm{val}_\sigma(x_t)$ (for $m=0$ the value is $0$). -/)]
theorem val_sumOf_resize {T : ArithTemplates} (hT : T.Correct) (σ : V → Bool)
    (l : List (Σ B : ℕ, Interface V B)) :
    (T.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)).val σ =
      (l.map fun x => x.2.val σ).sum := by
  rw [hT.val_sumOf (one_le_maxWidth l), ← Fin.sum_univ_fun_getElem l fun x => x.2.val σ]
  exact Finset.sum_congr rfl fun t _ => val_resize σ _ (le_maxWidth_of_mem (List.get_mem l t))

/-- The value of the product template on a list of interfaces resized to their common
width. -/
@[blueprint "aux:cert-val-prodof-resize"
  (statement := /-- For correct templates and a list $x_1,\dots,x_m$ of interfaces of
    arbitrary widths with common width $B$:
    $\mathrm{val}_\sigma\mathsf{Prod}_m(\mathrm{pad}_Bx_1,\dots,\mathrm{pad}_Bx_m)
    =\prod_t\mathrm{val}_\sigma(x_t)$ (for $m=0$ the value is $1$). -/)]
theorem val_prodOf_resize {T : ArithTemplates} (hT : T.Correct) (σ : V → Bool)
    (l : List (Σ B : ℕ, Interface V B)) :
    (T.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)).val σ =
      (l.map fun x => x.2.val σ).prod := by
  rw [hT.val_prodOf (one_le_maxWidth l), ← Fin.prod_univ_fun_getElem l fun x => x.2.val σ]
  exact Finset.prod_congr rfl fun t _ => val_resize σ _ (le_maxWidth_of_mem (List.get_mem l t))

/-- If every encoding of a list has the value of its expression, the list of the values of
the encodings is the list of the values of the expressions. -/
@[blueprint "aux:cert-val-map-val-enclist"
  (statement := /-- If $\mathrm{val}_\sigma([\![e]\!])=\mathrm{eval}_\sigma(e)$ for every
    entry $e$ of a list of expressions, then the list of the values of the encodings of the
    list is the list of the values of its entries. -/)]
theorem map_val_encList (T : ArithTemplates) (σ : V → Bool) (es : List (Expr V))
    (h : ∀ e ∈ es, (enc T e).2.val σ = e.eval σ) :
    ((encList T es).map fun x => x.2.val σ) = evalList σ es := by
  rw [encList_eq_map, Expr.evalList_eq_map, List.map_map]
  exact List.map_congr_left fun e he => h e he

/-! ### The value of the encoding -/

variable (A : ArithPackage)

/-- I1 for encodings: the encoding has the value of the expression and is canonical. -/
@[blueprint "lem:cert-enc-val"
  (statement := /-- \emph{Semantic correctness of the encoding.} For every arithmetic package,
    every expression $e$ and every assignment $\sigma$:
    $\mathrm{val}_\sigma([\![e]\!])=\mathrm{eval}_\sigma(e)$, and $[\![e]\!]$ is canonical
    under $\sigma$. -/)]
theorem val_enc (σ : V → Bool) (e : Expr V) :
    (enc A.toArithTemplates e).2.val σ = e.eval σ ∧ (enc A.toArithTemplates e).2.IsCan σ := by
  have hT := A.correct
  induction e with
  | const c =>
    /-- Step 1 (constants). $|c|<2^{\beta(|c|)}\le2^{w}$, so the constant interface has the
    value $c$ and is canonical. -/
    have h : c.natAbs < 2 ^ max 1 c.natAbs.size :=
      lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    exact ⟨Interface.val_const σ h, Interface.isCan_const σ h⟩
  | tab xs f =>
    /-- Step 2 (table terms). Exactly one assignment indicator is true under $\sigma$, the
    one of $\sigma\mathbf x$, so the bits are the sign and the binary digits of
    $f(\sigma\mathbf x)$, and $|f(\sigma\mathbf x)|<2^{w(f)}$. -/
    have h : (f (xs.map σ)).natAbs < 2 ^ max 1 (Expr.tabWidth xs.length f) :=
      lt_of_lt_of_le (Expr.natAbs_tab_lt xs f σ)
        (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    exact val_encTab σ xs f h
  | neg a ih =>
    /-- Step 3 (negation). $\mathsf{Neg}$ negates the value and is canonical for every
    argument. -/
    exact ⟨by rw [enc, Interface.val_neg, ih.1, eval], Interface.isCan_neg σ _⟩
  | add a b iha ihb =>
    /-- Step 4 (binary sum and product). The encodings have width $\ge1$, so I1 applies to
    the templates $\mathsf{Add}$ and $\mathsf{Mul}$ at the larger width, and padding preserves
    the values. -/
    have h := hT.val_addPad (le_max_of_le_left (one_le_enc_fst A.toArithTemplates a)) σ
      (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2
    exact ⟨by rw [enc, h.1, iha.1, ihb.1, eval], h.2⟩
  | mul a b iha ihb =>
    have h := hT.val_mulPad (le_max_of_le_left (one_le_enc_fst A.toArithTemplates a)) σ
      (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2
    exact ⟨by rw [enc, h.1, iha.1, ihb.1, eval], h.2⟩
  | sum es ih =>
    /-- Step 5 (iterated sum and product). The common width is $\ge1$ and at least the width
    of every operand, so the operands are padded and I1 applies to $\mathsf{Sum}_m$ and
    $\mathsf{Prod}_m$; the values of the operands are those of the expressions by the
    induction hypothesis (the empty sum is $0$, the empty product $1$). -/
    refine ⟨?_, hT.isCan_sumOf (one_le_maxWidth _) σ _⟩
    rw [enc, val_sumOf_resize hT, map_val_encList _ σ es fun e he => (ih e he).1, eval]
  | prod es ih =>
    refine ⟨?_, hT.isCan_prodOf (one_le_maxWidth _) σ _⟩
    rw [enc, val_prodOf_resize hT, map_val_encList _ σ es fun e he => (ih e he).1, eval]

/-- The sign bit of the encoding is true iff the value of the expression is negative. -/
@[blueprint "aux:cert-val-sign-enc"
  (statement := /-- The sign bit of $[\![e]\!]$ is true under $\sigma$ iff
    $\mathrm{eval}_\sigma(e)<0$. -/)]
theorem eval_sign_enc (σ : V → Bool) (e : Expr V) :
    (enc A.toArithTemplates e).2.sign.eval σ = decide (e.eval σ < 0) := by
  rw [Interface.sign_eq_decide_of_isCan (val_enc A σ e).2, (val_enc A σ e).1]

/-! ### Atoms and judgements -/

/-- The equivalence formula is true iff the two formulas have the same truth value. -/
@[blueprint "aux:cert-val-eval-iff-formula"
  (statement := /-- The formula $F\leftrightarrow G$ is true under $\sigma$ iff
    $\sigma(F)=\sigma(G)$. -/)]
theorem eval_iffFormula (σ : V → Bool) (F G : Formula V) :
    (iffFormula F G).eval σ = true ↔ F.eval σ = G.eval σ := by
  simp only [iffFormula, Formula.eval_and, Formula.eval_or, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Formula.eval_neg, Bool.or_false, Bool.and_true]
  cases F.eval σ <;> cases G.eval σ <;> simp

/-- The equality formula of two interfaces is true iff all sequents of the equality
judgement are. -/
@[blueprint "aux:cert-val-eval-eq-formula"
  (statement := /-- The formula $\mathrm{Eq}(x,y)$ is true under $\sigma$ iff all sequents of
    the equality judgement $x\doteq y$ are true under $\sigma$ (iff the sign bits agree and
    the padded magnitude bits agree bit by bit). -/)]
theorem eval_eqFormula_iff (σ : V → Bool) {B B' : ℕ} (x : Interface V B) (y : Interface V B') :
    (eqFormula x y).eval σ = true ↔ ∀ S ∈ x ≐ y, S.eval σ = true := by
  rw [Interface.forall_eqSeqs_eval_iff, eqFormula, Formula.eval_and]
  simp only [List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    Function.comp_apply, eval_iffFormula, true_implies]
  rfl

/-- For canonical interfaces the equality formula is true iff the values are equal. -/
@[blueprint "aux:cert-val-eval-eq-formula-val"
  (statement := /-- For interfaces $x,y$ that are canonical under $\sigma$: the formula
    $\mathrm{Eq}(x,y)$ is true under $\sigma$ iff
    $\mathrm{val}_\sigma(x)=\mathrm{val}_\sigma(y)$. -/)]
theorem eval_eqFormula_iff_val_eq {σ : V → Bool} {B B' : ℕ} {x : Interface V B}
    {y : Interface V B'} (hx : x.IsCan σ) (hy : y.IsCan σ) :
    (eqFormula x y).eval σ = true ↔ x.val σ = y.val σ := by
  rw [eval_eqFormula_iff, Interface.forall_eqSeqs_eval_iff_val_eq hx hy]

/-- The formula of an atom is true under `σ` iff the atom holds under `σ`. -/
@[blueprint "aux:cert-val-eval-encatom"
  (statement := /-- For every arithmetic package, every atom $P$ and every assignment
    $\sigma$: the PTK formula of $P$ is true under $\sigma$ iff $P$ holds under $\sigma$. -/)]
theorem eval_encAtom (σ : V → Bool) (P : Atom V) :
    (encAtom A.toArithTemplates P).eval σ = true ↔ P.Holds σ := by
  cases P with
  | lit v b => simp [encAtom, Atom.Holds]
  | eq a b =>
    rw [encAtom, eval_eqFormula_iff_val_eq (val_enc A σ a).2 (val_enc A σ b).2,
      (val_enc A σ a).1, (val_enc A σ b).1, Atom.Holds]
  | nonneg a =>
    rw [encAtom, Formula.eval_neg, eval_sign_enc, Atom.Holds]
    simp

/-- The sequent of a judgement is true under `σ` iff the judgement holds under `σ`. -/
@[blueprint "lem:cert-enc-holds"
  (statement := /-- For every arithmetic package, every judgement $J$ and every assignment
    $\sigma$: the PTK sequent of $J$ is true under $\sigma$ iff $J$ holds under $\sigma$. So
    the encoding is faithful: what a compiled derivation proves is the judgement. -/)]
theorem holds_iff_eval_encJ (σ : V → Bool) (J : Judgement V) :
    (encJ A.toArithTemplates J).eval σ = true ↔ J.Holds σ := by
  /-- Step 1. A sequent is true iff: if all its antecedent formulas are true then some
  succedent formula is; a judgement holds iff: if all its antecedent atoms hold then some
  succedent atom does. -/
  rw [Sequent.eval_eq_true_iff, encJ, Judgement.Holds]
  /-- Step 2. The formula of an atom is true iff the atom holds: a literal by definition; an
  equality because the encodings are canonical and have the values of the expressions, so
  bitwise agreement is equality of the values; nonnegativity because the sign bit of a
  canonical interface is true iff the value is negative. -/
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    exists_exists_and_eq_and, eval_encAtom]

end Cert

end TC0SubExp
