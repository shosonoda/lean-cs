import TC0SubExp.Uniform.CertFO.Defs
import TC0SubExp.Cert.Compile
import TC0SubExp.Certified.Basic

/-!
# The first-order form of the certified calculus: the translation preserves everything

For the twins of `TC0SubExp.Uniform.CertFO.Defs`:

* tables: `tabFun_tabulate` (a function is recovered from its list of values on the lists of
  the right length), `tabWidth_tabFun` (the width of a table is the width of its list);
* expressions: `FExpr.eval_toExpr`, `size_toExpr`, `width_toExpr`, `opDepth_toExpr`,
  `vars_toExpr` (**equalities**: the computable twins compute the value, size, width, operation
  depth and variables of the translated expression) and `FExpr.toExpr_restrict` (restriction
  commutes with the translation, as an equality of expressions);
* `FExpr.len_le`: a trimmed expression is a word of length at most twice its size, so the
  cost of the calculus bounds the length of what a machine has to read;
* atoms and judgements: `FAtom.holds_toAtom`, `size_toAtom`, `depth_toAtom`, `vars_toAtom`,
  `FJudgement.holds_toJ`, `weight_toJ`, `depth_toJ`;
* axioms: an admissible raw axiom is an axiom of the calculus (`FAxiom.toAxiom`) with the
  translated judgement (`judgement_toAxiom`) and the same cost (`cost_toAxiom`). For a
  truth-table axiom this is the soundness of the truth-table check (`FAxiom.ttOK_valid`).
-/

namespace TC0SubExp

namespace CertFO

open Cert

universe u

/-! ### The enumeration of the assignments and tables -/

/-- The enumeration of the assignments of `q` variables has no repetition. -/
theorem assignments_nodup (q : ℕ) : (Cert.assignments q).Nodup := by
  induction q with
  | zero => simp [Cert.assignments]
  | succ q ih =>
    simp only [Cert.assignments]
    refine List.Nodup.append (List.Nodup.map (fun a b h => by simpa using h) ih)
      (List.Nodup.map (fun a b h => by simpa using h) ih) ?_
    intro a ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, _, h⟩ := List.mem_map.1 hb
    simp at h

theorem tabFun_take (q : ℕ) (vals : List ℤ) (a : List Bool) :
    tabFun q vals (a.take q) = tabFun q vals a := by
  simp [tabFun, List.take_take]

theorem tabFun_of_length {q : ℕ} {vals : List ℤ} {a : List Bool} (ha : a.length = q) :
    tabFun q vals a = (vals.take (2 ^ q)).getD ((Cert.assignments q).idxOf a) 0 := by
  simp [tabFun, List.take_of_length_le ha.le]

/-- On a list that is too short the table function is `0`. -/
theorem tabFun_of_length_lt {q : ℕ} {vals : List ℤ} {a : List Bool} (ha : a.length < q) :
    tabFun q vals a = 0 := by
  have hmem : a ∉ Cert.assignments q := fun h => by
    have := Cert.mem_assignments.1 h
    omega
  have hidx : (Cert.assignments q).idxOf a = 2 ^ q := by
    rw [List.idxOf_eq_length_iff.2 hmem, Cert.EncSize.length_assignments]
  rw [tabFun, List.take_of_length_le ha.le, hidx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by simp)]
  rfl

/-- The value of the table function at the `i`-th assignment is the `i`-th entry. -/
theorem tabFun_getElem {q : ℕ} {vals : List ℤ} {i : ℕ} (hi : i < (Cert.assignments q).length) :
    tabFun q vals ((Cert.assignments q)[i]) = (vals.take (2 ^ q)).getD i 0 := by
  have hl : ((Cert.assignments q)[i]).length = q := Cert.mem_assignments.1 (List.getElem_mem hi)
  rw [tabFun_of_length hl, (assignments_nodup q).idxOf_getElem i hi]

/-- A function is recovered from its list of values on the lists of the right length. -/
@[blueprint "uni:certfo-tabfun-tabulate"
  (statement := /-- The table function of the tabulation of $f\colon\{0,1\}^q\to\mathbb Z$ is
    $f$ on $\{0,1\}^q$. -/)]
theorem tabFun_tabulate {q : ℕ} {f : List Bool → ℤ} {a : List Bool} (ha : a.length = q) :
    tabFun q (tabulate q f) a = f a := by
  have hi : (Cert.assignments q).idxOf a < (Cert.assignments q).length :=
    List.idxOf_lt_length_iff.2 (Cert.mem_assignments.2 ha)
  rw [tabFun_of_length ha, tabulate,
    List.take_of_length_le (by simp [Cert.EncSize.length_assignments])]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]

/-- The table function of a tabulation, on all lists. -/
theorem tabFun_tabulate_eq (q : ℕ) (f : List Bool → ℤ) (a : List Bool) :
    tabFun q (tabulate q f) a = if q ≤ a.length then f (a.take q) else 0 := by
  split_ifs with h
  · rw [← tabFun_take, tabFun_tabulate (by simp [h])]
  · exact tabFun_of_length_lt (by omega)

theorem le_listMax {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem listMax_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : listMax l ≤ B := by
  induction l with
  | nil => simp [listMax]
  | cons y l ih =>
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem exists_ofFn_eq {q : ℕ} {l : List Bool} (hl : l.length = q) :
    ∃ a : Fin q → Bool, List.ofFn a = l := by
  subst hl
  exact ⟨fun j => l.get j, List.ofFn_get l⟩

/-- The width of the table function of a list of values is the width of the list. -/
@[blueprint "uni:certfo-tabwidth-tabfun"
  (statement := /-- The width of the table function of a list of values on $q$ variables is
    the largest number of binary digits of one of its first $2^q$ entries. -/)]
theorem tabWidth_tabFun (q : ℕ) (vals : List ℤ) :
    Expr.tabWidth q (tabFun q vals) = tabWidthL q vals := by
  unfold Expr.tabWidth tabWidthL
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    rw [tabFun_of_length (List.length_ofFn (f := a)), List.getD_eq_getElem?_getD]
    cases hget : (vals.take (2 ^ q))[(Cert.assignments q).idxOf (List.ofFn a)]? with
    | none => simp
    | some z =>
      simp only [Option.getD_some]
      exact le_listMax (List.mem_map.2 ⟨z, List.mem_of_getElem? hget, rfl⟩)
  · refine listMax_le fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hi' : i < (Cert.assignments q).length := by
      rw [Cert.EncSize.length_assignments]
      exact lt_of_lt_of_le hi (by simp)
    have hl : ((Cert.assignments q)[i]).length = q := Cert.mem_assignments.1 (List.getElem_mem hi')
    obtain ⟨a, ha⟩ := exists_ofFn_eq hl
    have h := Finset.le_sup (f := fun a : Fin q → Bool => (tabFun q vals (List.ofFn a)).natAbs.size)
      (Finset.mem_univ a)
    simpa only [ha, tabFun_getElem hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using h

/-! ### Expressions -/

namespace FExpr

variable {V : Type u}

theorem toExprList_eq_map (es : List (FExpr V)) : toExprList es = es.map toExpr := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [toExprList, ih]

theorem length_toExprList (es : List (FExpr V)) : (toExprList es).length = es.length := by
  simp [toExprList_eq_map]

theorem evalList_eq_map (σ : V → Bool) (es : List (FExpr V)) :
    evalList σ es = es.map (eval σ) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [evalList, ih]

theorem restrictList_eq_map (ρ : V → Option Bool) (es : List (FExpr V)) :
    restrictList ρ es = es.map (restrict ρ) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [restrictList, ih]

theorem evalList_toExprList {σ : V → Bool} {es : List (FExpr V)}
    (h : ∀ e ∈ es, e.toExpr.eval σ = e.eval σ) :
    Expr.evalList σ (toExprList es) = evalList σ es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [toExprList, Expr.evalList, evalList, h e List.mem_cons_self,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- The computable value is the value of the translated expression. -/
@[blueprint "uni:certfo-eval-toexpr"
  (statement := /-- \emph{The translation preserves the semantics}: the value of the
    translation of a first-order expression under $\sigma$ is its computed value. -/)]
theorem eval_toExpr (σ : V → Bool) (e : FExpr V) : e.toExpr.eval σ = e.eval σ := by
  induction e with
  | const c => rfl
  | tab xs vals => rfl
  | neg a ih => simp only [toExpr, Expr.eval, eval, ih]
  | add a b iha ihb => simp only [toExpr, Expr.eval, eval, iha, ihb]
  | mul a b iha ihb => simp only [toExpr, Expr.eval, eval, iha, ihb]
  | sum es ih => simp only [toExpr, Expr.eval, eval, evalList_toExprList ih]
  | prod es ih => simp only [toExpr, Expr.eval, eval, evalList_toExprList ih]

theorem sizeList_toExprList {es : List (FExpr V)} (h : ∀ e ∈ es, e.toExpr.size = e.size) :
    Expr.sizeList (toExprList es) = sizeList es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [toExprList, Expr.sizeList, sizeList, h e List.mem_cons_self,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- The computable size is the size of the translated expression. -/
@[blueprint "uni:certfo-size-toexpr"
  (statement := /-- The size of the translation of a first-order expression is its computed
    size. -/)]
theorem size_toExpr (e : FExpr V) : e.toExpr.size = e.size := by
  induction e with
  | const c => rfl
  | tab xs vals => simp only [toExpr, Expr.size, size, tabWidth_tabFun]
  | neg a ih => simp only [toExpr, Expr.size, size, ih]
  | add a b iha ihb => simp only [toExpr, Expr.size, size, iha, ihb]
  | mul a b iha ihb => simp only [toExpr, Expr.size, size, iha, ihb]
  | sum es ih => simp only [toExpr, Expr.size, size, sizeList_toExprList ih]
  | prod es ih => simp only [toExpr, Expr.size, size, sizeList_toExprList ih]

theorem widthList_toExprList {es : List (FExpr V)} (h : ∀ e ∈ es, e.toExpr.width = e.width) :
    Expr.widthList (toExprList es) = widthList es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [toExprList, Expr.widthList, widthList, h e List.mem_cons_self,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- The computable width is the width of the translated expression. -/
@[blueprint "uni:certfo-width-toexpr"
  (statement := /-- The width of the translation of a first-order expression is its computed
    width. -/)]
theorem width_toExpr (e : FExpr V) : e.toExpr.width = e.width := by
  induction e with
  | const c => rfl
  | tab xs vals => simp only [toExpr, Expr.width, width, tabWidth_tabFun]
  | neg a ih => simp only [toExpr, Expr.width, width, ih]
  | add a b iha ihb => simp only [toExpr, Expr.width, width, iha, ihb]
  | mul a b iha ihb => simp only [toExpr, Expr.width, width, iha, ihb]
  | sum es ih =>
    simp only [toExpr, Expr.width, width, widthList_toExprList ih, length_toExprList]
  | prod es ih =>
    simp only [toExpr, Expr.width, width, widthList_toExprList ih, length_toExprList]

theorem opDepthList_toExprList {es : List (FExpr V)}
    (h : ∀ e ∈ es, e.toExpr.opDepth = e.opDepth) :
    Expr.opDepthList (toExprList es) = opDepthList es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [toExprList, Expr.opDepthList, opDepthList, h e List.mem_cons_self,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- The computable operation depth is the operation depth of the translated expression. -/
@[blueprint "uni:certfo-opdepth-toexpr"
  (statement := /-- The operation depth of the translation of a first-order expression is its
    computed operation depth. -/)]
theorem opDepth_toExpr (e : FExpr V) : e.toExpr.opDepth = e.opDepth := by
  induction e with
  | const c => rfl
  | tab xs vals => rfl
  | neg a ih => simp only [toExpr, Expr.opDepth, opDepth, ih]
  | add a b iha ihb => simp only [toExpr, Expr.opDepth, opDepth, iha, ihb]
  | mul a b iha ihb => simp only [toExpr, Expr.opDepth, opDepth, iha, ihb]
  | sum es ih => simp only [toExpr, Expr.opDepth, opDepth, opDepthList_toExprList ih]
  | prod es ih => simp only [toExpr, Expr.opDepth, opDepth, opDepthList_toExprList ih]

theorem varsList_toExprList {es : List (FExpr V)} (h : ∀ e ∈ es, e.toExpr.vars = e.vars) :
    Expr.varsList (toExprList es) = varsList es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [toExprList, Expr.varsList, varsList, h e List.mem_cons_self,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- The translation does not change the variable occurrences. -/
@[blueprint "uni:certfo-vars-toexpr"
  (statement := /-- The variable occurrences of the translation of a first-order expression
    are its variable occurrences. -/)]
theorem vars_toExpr (e : FExpr V) : e.toExpr.vars = e.vars := by
  induction e with
  | const c => rfl
  | tab xs vals => rfl
  | neg a ih => simp only [toExpr, Expr.vars, vars, ih]
  | add a b iha ihb => simp only [toExpr, Expr.vars, vars, iha, ihb]
  | mul a b iha ihb => simp only [toExpr, Expr.vars, vars, iha, ihb]
  | sum es ih => simp only [toExpr, Expr.vars, vars, varsList_toExprList ih]
  | prod es ih => simp only [toExpr, Expr.vars, vars, varsList_toExprList ih]

/-! #### Restriction -/

theorem overrideList_take (ρ : V → Option Bool) (xs : List V) (a : List Bool) :
    Expr.overrideList ρ xs (a.take xs.length) = Expr.overrideList ρ xs a := by
  induction xs generalizing a with
  | nil => simp [Expr.overrideList]
  | cons x xs ih =>
    cases a with
    | nil => simp [Expr.overrideList]
    | cons b a =>
      have h := ih a
      simp only [Expr.overrideList] at h
      simp [Expr.overrideList, h]

theorem restrictList_toExprList {ρ : V → Option Bool} {es : List (FExpr V)}
    (h : ∀ e ∈ es, (e.restrict ρ).toExpr = e.toExpr.restrict ρ) :
    toExprList (restrictList ρ es) = Expr.restrictList ρ (toExprList es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [toExprList, Expr.restrictList, restrictList, h e List.mem_cons_self,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- Restriction commutes with the translation, as an equality of expressions. -/
@[blueprint "uni:certfo-toexpr-restrict"
  (statement := /-- \emph{Restriction commutes with the translation}: for every partial
    assignment $\rho$ and every first-order expression $e$, the translation of $e^\rho$ is the
    restriction of the translation of $e$ (an equality of expressions of the certified
    calculus, tables included). -/)]
theorem toExpr_restrict (ρ : V → Option Bool) (e : FExpr V) :
    (e.restrict ρ).toExpr = e.toExpr.restrict ρ := by
  induction e with
  | const c => rfl
  | tab xs vals =>
    simp only [restrict, toExpr, Expr.restrict]
    congr 1
    funext a
    rw [tabFun_tabulate_eq]
    split_ifs with h
    · rw [overrideList_take]
    · refine (tabFun_of_length_lt ?_).symm
      simp only [Expr.overrideList, List.length_zipWith]
      omega
  | neg a ih => simp only [restrict, toExpr, Expr.restrict, ih]
  | add a b iha ihb => simp only [restrict, toExpr, Expr.restrict, iha, ihb]
  | mul a b iha ihb => simp only [restrict, toExpr, Expr.restrict, iha, ihb]
  | sum es ih => simp only [restrict, toExpr, Expr.restrict, restrictList_toExprList ih]
  | prod es ih => simp only [restrict, toExpr, Expr.restrict, restrictList_toExprList ih]

/-! #### The value depends on the variables only -/

theorem evalList_congr {σ τ : V → Bool} {es : List (FExpr V)}
    (ih : ∀ e ∈ es, (∀ v ∈ e.vars, σ v = τ v) → e.eval σ = e.eval τ)
    (h : ∀ v ∈ varsList es, σ v = τ v) : evalList σ es = evalList τ es := by
  induction es with
  | nil => rfl
  | cons e es ihes =>
    simp only [varsList, List.mem_append] at h
    simp only [evalList, ih e List.mem_cons_self fun v hv => h v (Or.inl hv),
      ihes (fun e he => ih e (List.mem_cons_of_mem _ he)) fun v hv => h v (Or.inr hv)]

/-- Two assignments that agree on the variables of an expression give it the same value. -/
theorem eval_congr {σ τ : V → Bool} (e : FExpr V) (h : ∀ v ∈ e.vars, σ v = τ v) :
    e.eval σ = e.eval τ := by
  induction e with
  | const c => rfl
  | tab xs vals =>
    simp only [vars] at h
    simp only [eval, List.map_congr_left h]
  | neg a ih =>
    simp only [vars] at h
    simp only [eval, ih h]
  | add a b iha ihb =>
    simp only [vars, List.mem_append] at h
    simp only [eval, iha fun v hv => h v (Or.inl hv), ihb fun v hv => h v (Or.inr hv)]
  | mul a b iha ihb =>
    simp only [vars, List.mem_append] at h
    simp only [eval, iha fun v hv => h v (Or.inl hv), ihb fun v hv => h v (Or.inr hv)]
  | sum es ih =>
    simp only [vars] at h
    simp only [eval, evalList_congr ih h]
  | prod es ih =>
    simp only [vars] at h
    simp only [eval, evalList_congr ih h]

/-! #### The length of the word -/

theorem sum_digits_le {l : List ℤ} {w : ℕ} (h : ∀ z ∈ l, z.natAbs.size ≤ w) :
    (l.map fun z => z.natAbs.size + 2).sum ≤ l.length * (w + 2) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have h1 := h z List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem lenList_le {es : List (FExpr V)}
    (ih : ∀ e ∈ es, e.trimmed = true → e.len ≤ 2 * e.size) (h : trimmedList es = true) :
    lenList es ≤ 2 * sizeList es := by
  induction es with
  | nil => simp [lenList]
  | cons e es ihes =>
    simp only [trimmedList, Bool.and_eq_true] at h
    have h1 := ih e List.mem_cons_self h.1
    have h2 := ihes (fun e he => ih e (List.mem_cons_of_mem _ he)) h.2
    simp only [lenList, sizeList]
    omega

/-- A trimmed expression is a word of length at most twice its size. -/
@[blueprint "uni:certfo-len-le"
  (statement := /-- \emph{The word of an expression is not longer than its size.} For a
    trimmed first-order expression $e$: $\mathrm{len}(e)\le2\,|e|$, with $|e|$ the size of
    the certified calculus (which charges $2^q(w+2)$ for a table term on $q$ variables). So
    the cost of a certified derivation bounds the length of the first-order expressions that
    are written in it: lists of values are never exponentially larger than the
    certificate. -/)]
theorem len_le (e : FExpr V) (h : e.trimmed = true) : e.len ≤ 2 * e.size := by
  induction e with
  | const c => simp only [len, size]; omega
  | tab xs vals =>
    simp only [trimmed, decide_eq_true_eq] at h
    have hw : ∀ z ∈ vals, z.natAbs.size ≤ tabWidthL xs.length vals := fun z hz =>
      le_listMax (List.mem_map.2 ⟨z, by rwa [List.take_of_length_le h], rfl⟩)
    have h1 := sum_digits_le hw
    have h2 : xs.length < 2 ^ xs.length := Nat.lt_two_pow_self
    have h3 : vals.length * (tabWidthL xs.length vals + 2)
        ≤ 2 ^ xs.length * (tabWidthL xs.length vals + 2) := Nat.mul_le_mul_right _ h
    simp only [len, size]
    nlinarith
  | neg a ih =>
    have := ih h
    simp only [len, size]
    omega
  | add a b iha ihb =>
    simp only [trimmed, Bool.and_eq_true] at h
    have := iha h.1
    have := ihb h.2
    simp only [len, size]
    omega
  | mul a b iha ihb =>
    simp only [trimmed, Bool.and_eq_true] at h
    have := iha h.1
    have := ihb h.2
    simp only [len, size]
    omega
  | sum es ih =>
    have := lenList_le ih h
    simp only [len, size]
    omega
  | prod es ih =>
    have := lenList_le ih h
    simp only [len, size]
    omega

end FExpr

/-! ### Atoms and judgements -/

namespace FAtom

variable {V : Type u}

/-- The computed truth value of an atom is the truth of its translation. -/
theorem holds_toAtom (σ : V → Bool) (P : FAtom V) : P.toAtom.Holds σ ↔ P.holds σ = true := by
  cases P <;> simp [toAtom, Atom.Holds, holds, FExpr.eval_toExpr]

theorem size_toAtom (P : FAtom V) : P.toAtom.size = P.size := by
  cases P <;> simp [toAtom, Atom.size, size, FExpr.size_toExpr]

theorem depth_toAtom (P : FAtom V) : P.toAtom.depth = P.depth := by
  cases P <;> simp [toAtom, Atom.depth, depth, FExpr.opDepth_toExpr]

theorem vars_toAtom (P : FAtom V) : P.toAtom.vars = P.vars := by
  cases P <;> simp [toAtom, Atom.vars, vars, FExpr.vars_toExpr]

theorem sizeList_map_toAtom (Ps : List (FAtom V)) :
    Atom.sizeList (Ps.map toAtom) = sizeList Ps := by
  simp [Atom.sizeList, sizeList, List.map_map, Function.comp_def, size_toAtom]

theorem depthList_map_toAtom (Ps : List (FAtom V)) :
    Atom.depthList (Ps.map toAtom) = depthList Ps := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp [Atom.depthList, depthList, depth_toAtom, ih]

/-- Two assignments that agree on the variables of an atom give it the same truth value. -/
theorem holds_congr {σ τ : V → Bool} (P : FAtom V) (h : ∀ v ∈ P.vars, σ v = τ v) :
    P.holds σ = P.holds τ := by
  cases P with
  | lit v b => simp [holds, h v (by simp [vars])]
  | eq a b =>
    simp only [vars, List.mem_append] at h
    simp only [holds, a.eval_congr fun v hv => h v (Or.inl hv),
      b.eval_congr fun v hv => h v (Or.inr hv)]
  | nonneg a => simp only [holds, a.eval_congr h]

theorem all_holds_congr {σ τ : V → Bool} {Ps : List (FAtom V)}
    (h : ∀ P ∈ Ps, P.holds σ = P.holds τ) :
    (Ps.all fun P => P.holds σ) = Ps.all fun P => P.holds τ := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    simp only [List.all_cons, h P List.mem_cons_self,
      ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)]

theorem any_holds_congr {σ τ : V → Bool} {Ps : List (FAtom V)}
    (h : ∀ P ∈ Ps, P.holds σ = P.holds τ) :
    (Ps.any fun P => P.holds σ) = Ps.any fun P => P.holds τ := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    simp only [List.any_cons, h P List.mem_cons_self,
      ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)]

end FAtom

namespace FJudgement

variable {V : Type u}

/-- The translation does not change the weight (the cost of a line). -/
@[blueprint "uni:certfo-weight-toj"
  (statement := /-- The weight of the translation of a first-order judgement is its computed
    weight. -/)]
theorem weight_toJ (J : FJudgement V) : J.toJ.weight = J.weight := by
  simp [toJ, Judgement.weight, weight, FAtom.sizeList_map_toAtom]

/-- The translation does not change the operation depth. -/
@[blueprint "uni:certfo-depth-toj"
  (statement := /-- The operation depth of the translation of a first-order judgement is its
    computed operation depth. -/)]
theorem depth_toJ (J : FJudgement V) : J.toJ.depth = J.depth := by
  simp [toJ, Judgement.depth, depth, FAtom.depthList_map_toAtom]

/-- The computed truth value of a judgement is the truth of its translation. -/
@[blueprint "uni:certfo-holds-toj"
  (statement := /-- A first-order judgement holds under $\sigma$ (as a computed truth value)
    iff its translation holds under $\sigma$. -/)]
theorem holds_toJ (σ : V → Bool) (J : FJudgement V) : J.toJ.Holds σ ↔ J.holds σ = true := by
  simp only [toJ, Judgement.Holds, holds, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, FAtom.holds_toAtom, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true]
  rw [← Bool.not_eq_true, List.all_eq_true]
  tauto

theorem holds_congr {σ τ : V → Bool} (J : FJudgement V)
    (ha : ∀ P ∈ J.ante, ∀ v ∈ P.vars, σ v = τ v) (hs : ∀ P ∈ J.succ, ∀ v ∈ P.vars, σ v = τ v) :
    J.holds σ = J.holds τ := by
  simp only [holds, FAtom.all_holds_congr fun P hP => P.holds_congr (ha P hP),
    FAtom.any_holds_congr fun P hP => P.holds_congr (hs P hP)]

end FJudgement

/-! ### Axioms -/

namespace FAxiom

variable {V : Type u} [DecidableEq V]

open FExpr FAtom FJudgement

theorem ttOK_iff {X : List V} {Γ Δ : List (FAtom V)} : ttOK X Γ Δ = true ↔
    (∀ P ∈ Γ, ∀ v ∈ P.vars, v ∈ X) ∧ (∀ P ∈ Δ, ∀ v ∈ P.vars, v ∈ X) ∧
      ∀ a ∈ Cert.assignments X.length,
        (⟨Γ, Δ⟩ : FJudgement V).holds (Certified.assignOf X a) = true := by
  simp only [ttOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

theorem ttOK_ante {X : List V} {Γ Δ : List (FAtom V)} (h : ttOK X Γ Δ = true) :
    ∀ P ∈ Γ.map toAtom, P.vars ⊆ X := by
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  rw [vars_toAtom]
  exact fun v hv => (ttOK_iff.1 h).1 Q hQ v hv

theorem ttOK_succ {X : List V} {Γ Δ : List (FAtom V)} (h : ttOK X Γ Δ = true) :
    ∀ P ∈ Δ.map toAtom, P.vars ⊆ X := by
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  rw [vars_toAtom]
  exact fun v hv => (ttOK_iff.1 h).2.1 Q hQ v hv

/-- Soundness of the truth-table check: a judgement that passes it is valid. -/
@[blueprint "uni:certfo-ttok-valid"
  (statement := /-- \emph{Soundness of the truth-table check.} If the first-order judgement
    $\Gamma\Rightarrow\Delta$ passes the truth-table check for the list $X$, then its
    translation is valid (it holds under every assignment of $V$): the value of an expression
    depends only on its variables, which lie in $X$. -/)]
theorem ttOK_valid {X : List V} {Γ Δ : List (FAtom V)} (h : ttOK X Γ Δ = true) :
    (Γ.map toAtom ⟹ᶜ Δ.map toAtom).Valid := by
  intro σ
  obtain ⟨hΓ, hΔ, hall⟩ := ttOK_iff.1 h
  have h1 := hall (X.map σ) (Cert.mem_assignments.2 (by simp))
  have h2 : (⟨Γ, Δ⟩ : FJudgement V).holds (Certified.assignOf X (X.map σ))
      = (⟨Γ, Δ⟩ : FJudgement V).holds σ :=
    FJudgement.holds_congr _
      (fun P hP v hv => Certified.assignOf_map X σ (hΓ P hP v hv))
      (fun P hP v hv => Certified.assignOf_map X σ (hΔ P hP v hv))
  exact (holds_toJ σ ⟨Γ, Δ⟩).2 (h2 ▸ h1)

/-- An admissible raw axiom as an axiom of the certified calculus. -/
@[blueprint "uni:certfo-toaxiom"
  (statement := /-- The \emph{translation of an admissible raw axiom} is the axiom of the
    certified calculus of the same kind on the translated parameters; the proofs that a
    truth-table axiom needs come from the soundness of the truth-table check. -/)]
def toAxiom : (a : FAxiom V) → a.ok = true → Axiom V
  | tt X Γ Δ, h => .tt X (Γ.map toAtom) (Δ.map toAtom) (ttOK_ante h) (ttOK_succ h) (ttOK_valid h)
  | refl a, _ => .refl a.toExpr
  | symm a b, _ => .symm a.toExpr b.toExpr
  | trans a b c, _ => .trans a.toExpr b.toExpr c.toExpr
  | congrNeg a a', _ => .congrNeg a.toExpr a'.toExpr
  | congrAdd a a' b b', _ => .congrAdd a.toExpr a'.toExpr b.toExpr b'.toExpr
  | congrMul a a' b b', _ => .congrMul a.toExpr a'.toExpr b.toExpr b'.toExpr
  | congrSum es es', h => .congrSum (toExprList es) (toExprList es')
      (by simpa [ok, length_toExprList] using h)
  | congrProd es es', h => .congrProd (toExprList es) (toExprList es')
      (by simpa [ok, length_toExprList] using h)
  | congrNonneg a b, _ => .congrNonneg a.toExpr b.toExpr
  | addComm a b, _ => .addComm a.toExpr b.toExpr
  | addAssoc a b c, _ => .addAssoc a.toExpr b.toExpr c.toExpr
  | addZero a, _ => .addZero a.toExpr
  | addNeg a, _ => .addNeg a.toExpr
  | mulComm a b, _ => .mulComm a.toExpr b.toExpr
  | mulAssoc a b c, _ => .mulAssoc a.toExpr b.toExpr c.toExpr
  | mulOne a, _ => .mulOne a.toExpr
  | mulAdd a b c, _ => .mulAdd a.toExpr b.toExpr c.toExpr
  | sumSnoc es e, _ => .sumSnoc (toExprList es) e.toExpr
  | prodSnoc es e, _ => .prodSnoc (toExprList es) e.toExpr
  | sqNonneg a, _ => .sqNonneg a.toExpr
  | addNonneg a b, _ => .addNonneg a.toExpr b.toExpr
  | addEqZero a b, _ => .addEqZero a.toExpr b.toExpr
  | mulEqZero a b, _ => .mulEqZero a.toExpr b.toExpr

/-- The judgement of the translated axiom is the translation of the judgement. -/
@[blueprint "uni:certfo-judgement-toaxiom"
  (statement := /-- The judgement of the translation of an admissible raw axiom is the
    translation of its first-order judgement. -/)]
theorem judgement_toAxiom (a : FAxiom V) (h : a.ok = true) :
    (a.toAxiom h).judgement = a.judgement.toJ := by
  cases a <;>
    simp [toAxiom, Axiom.judgement, judgement, toJ, toAtom, toExpr, toExprList_eq_map,
      List.map_zipWith, List.zipWith_map]

/-- The translated axiom has the same cost. -/
@[blueprint "uni:certfo-cost-toaxiom"
  (statement := /-- The cost of the translation of an admissible raw axiom is its computed
    cost. -/)]
theorem cost_toAxiom (a : FAxiom V) (h : a.ok = true) : (a.toAxiom h).cost = a.cost := by
  cases a with
  | tt X Γ Δ =>
    simp only [toAxiom, Axiom.cost, cost]
    rw [← weight_toJ]
    rfl
  | _ => exact (congrArg Judgement.weight (judgement_toAxiom _ h)).trans (weight_toJ _)

end FAxiom

end CertFO

end TC0SubExp
