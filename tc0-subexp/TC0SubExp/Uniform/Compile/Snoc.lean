import TC0SubExp.Cert.Compile.Snoc
import TC0SubExp.Uniform.Compile.CongrD

/-!
# The recurrences as packs (stage U4, part Q4, `Snoc`)

The twin of `TC0SubExp/Cert/Compile/Snoc.lean`: every producing statement with a named
generator, the realized statement and the library statement recovered, and the realized form of
`Cert.compile_snoc` for first-order axioms with full tables.

Forms:
* operands carry realizers of their canonicality (`Congr.ROperand`); the operands of a list are
  realized by a family on the positions (`τ i`), as in `CongrC.lean`; the list `l ++ [x]` of
  the recurrence is realized by one family (`τ l.length` realizes `x`);
* the instance of the recurrence law is the erased chain of part P2a, decoded at a family on
  numbers `XN` (`famR` of the list), and the two sides of the law are the erased templates
  `Congr.sumE`, `Congr.prodE` decoded at `XN` (equal to `sumOf`, `prodOf` by `sumE_eq`);
* the long sum (product) is indexed by `Fin (l ++ [x]).length` in the generators: the cast of
  the library (`derives_sumOf_cast`) is applied to the realization of the law before the
  transitivity, so no reindexing enters a generator;
* **bounds**: the congruence of `Add` (`Mul`) across widths has three times the library's
  size (`Congr.Realizes.eqFormula_addPad_congr`), so the recurrences at lists have the bound
  `boundR c₀ T` (the library's `bound c₀ T` with the factor `3` on the congruence term);
  `compile_snoc_realized` absorbs it in its constant. Every other statement keeps the library's
  bound.
-/

namespace TC0SubExp

universe u

open Formula CertFO

namespace Cert

namespace Snoc

open _root_.TC0SubExp.Cert.Order (PolyBdd)
open _root_.TC0SubExp.Cert.Congr (ROperand)

variable {V : Type u} {hyps : Set (Sequent V)}

/-! ### The bound with the factor of the flat congruence -/

/-- The size bound of the realized recurrences. -/
@[blueprint "uni:snoc-bound-r"
  (statement := /-- $\beta_I^{\mathrm r}(c_0,T):=\lambda'(c_0,T)+3\beta'(c_0,\tau(c_0,T))
    +201\,(2\nu+1)^3+438\,(3\nu+1)^3$: the library's bound $\beta_I$ with the factor $3$ of the
    flat congruence generator on the congruence term. -/)]
def boundR (c₀ T : ℕ) : ℕ :=
  lawSize c₀ T + (3 * Congr.bound c₀ (congrT c₀ T) + 201 * (2 * ifSize c₀ T + 1) ^ 3) +
    438 * (3 * ifSize c₀ T + 1) ^ 3

@[blueprint "uni:snoc-polybdd-bound-r"
  (statement := /-- For every $c_0$ the function $T\mapsto\beta_I^{\mathrm r}(c_0,T)$ is
    polynomially bounded. -/)]
theorem polyBdd_boundR (c₀ : ℕ) : PolyBdd fun T => boundR c₀ T :=
  ((polyBdd_lawSize c₀).add (((PolyBdd.const 3).mul (polyBdd_congrBound c₀ (polyBdd_congrT c₀))).add
    ((PolyBdd.const 201).mul
      ((((PolyBdd.const 2).mul (polyBdd_ifSize c₀)).add (PolyBdd.const 1)).pow 3)))).add
    ((PolyBdd.const 438).mul
      ((((PolyBdd.const 3).mul (polyBdd_ifSize c₀)).add (PolyBdd.const 1)).pow 3))

@[blueprint "uni:snoc-bound-le-bound-r"
  (statement := /-- $\beta_I(c_0,T)\le\beta_I^{\mathrm r}(c_0,T)\le3\beta_I(c_0,T)$. -/)]
theorem bound_le_boundR (c₀ T : ℕ) : bound c₀ T ≤ boundR c₀ T ∧ boundR c₀ T ≤ 3 * bound c₀ T := by
  unfold bound boundR
  omega

/-! ### Lists of operands -/

@[blueprint "uni:snoc-maxwidth-le-snoc"
  (statement := /-- The common width of a list is at most the common width of the list with one
    more entry. -/)]
theorem maxWidth_le_snoc (l : List (Σ B : ℕ, Interface V B)) (x : Σ B : ℕ, Interface V B) :
    maxWidth l ≤ maxWidth (l ++ [x]) := by
  obtain ⟨hU1, hUle, -⟩ := Can.maxWidth_bounds (l ++ [x])
  obtain ⟨-, -, hWT⟩ := Can.maxWidth_bounds l
  exact hWT _ hU1 fun y hy => hUle y (List.mem_append_left _ hy)

@[blueprint "uni:snoc-roperand-snoc"
  (statement := /-- The operands of $l\mathbin{+\!+}[x]$ realized on the positions are those of
    $l$ at the positions $<|l|$ and $x$ at the position $|l|$. -/)]
theorem roperand_snoc {l : List (Σ B : ℕ, Interface V B)} {x : Σ B : ℕ, Interface V B}
    {T e D : ℕ} {τ : ℕ → PTK.Derivation V}
    (h : ∀ (i : ℕ) (hi : i < (l ++ [x]).length),
      ROperand hyps T e D ((l ++ [x]).get ⟨i, hi⟩).2 (τ i)) :
    (∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i)) ∧
      ROperand hyps T e D x.2 (τ l.length) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi' : i < (l ++ [x]).length := by simp; omega
    have e : (l ++ [x]).get ⟨i, hi'⟩ = l.get ⟨i, hi⟩ := by
      simp only [List.get_eq_getElem]
      exact List.getElem_append_left hi
    have h' := h i hi'
    rw [e] at h'
    exact h'
  · have hi' : l.length < (l ++ [x]).length := by simp
    have e : (l ++ [x]).get ⟨l.length, hi'⟩ = x := by simp
    have h' := h l.length hi'
    rw [e] at h'
    exact h'

@[blueprint "uni:snoc-operand-snoc"
  (statement := /-- The entries of $l\mathbin{+\!+}[x]$ are operands if those of $l$ and $x$
    are. -/)]
theorem operand_snoc {l : List (Σ B : ℕ, Interface V B)} {x : Σ B : ℕ, Interface V B}
    {T e D : ℕ} (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2) (hx : Congr.Operand hyps T e D x.2) :
    ∀ y ∈ l ++ [x], Congr.Operand hyps T e D y.2 := by
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · exact hl y h
  · obtain rfl := List.mem_singleton.1 h
    exact hx

@[blueprint "uni:snoc-exists-roperand-fam"
  (statement := /-- A list of operands has a family of realizers of the canonicality of its
    entries on the positions. -/)]
theorem exists_roperand_fam (l : List (Σ B : ℕ, Interface V B)) {T e D : ℕ}
    (h : ∀ y ∈ l, Congr.Operand hyps T e D y.2) :
    ∃ τ : ℕ → PTK.Derivation V,
      ∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i) := by
  classical
  have hr : ∀ (i : ℕ) (hi : i < l.length), ∃ π : PTK.Derivation V,
      PTK.Realizes π hyps D T (l.get ⟨i, hi⟩).2.canSeq := fun i hi =>
    (h _ (List.get_mem l _)).2.2.exists_realizes
  refine ⟨fun i => if hi : i < l.length then Classical.choose (hr i hi) else [],
    fun i hi => ?_⟩
  have h' := h _ (List.get_mem l ⟨i, hi⟩)
  refine ⟨h'.1, h'.2.1, ?_⟩
  simp only [hi, dite_true]
  exact Classical.choose_spec (hr i hi)

/-! ### Operands -/

@[blueprint "uni:snoc-operand-resize"
  (statement := /-- \emph{Padding of an operand, as a generator.} If the $B$-interface $x$ is
    an operand with the bounds $(T,e,D)$ and the realizer $\pi$, $B\le U\le T$ and $e,D\ge1$,
    then $\mathrm{pad}_U(x)$ is an operand with the bounds $(4T,e,D)$ and the realizer of the
    padding of the canonicality. -/)]
theorem Realizes.operand_resize {B : ℕ} {x : Interface V B} {T e D U : ℕ} {π : PTK.Derivation V}
    (h : ROperand hyps T e D x π) (hBU : B ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : 1 ≤ D) :
    ROperand hyps (4 * T) e D (resize x U) (PTK.canSeqPad.gen x U π) :=
  (h.resize hBU he1 hD).mono (by have := h.width_le; omega) le_rfl le_rfl

example : type_of% @operand_resize.{u} := fun h hBU hUT he1 hD => by
  classical
  obtain ⟨_, hπ⟩ := h.2.2.exists_realizes
  exact (Realizes.operand_resize ⟨h.1, h.2.1, hπ⟩ hBU hUT he1 hD).operand

section Ops

variable (A : ArithPackageGen)

/-- The realizers of the canonicality of the entries of a list, padded to the width `U`, on the
positions. -/
@[blueprint "uni:snoc-pad-fam"
  (statement := /-- The family on the positions of the paddings to the width $U$ of the
    realizers $\tau(i)$ of the canonicality of the entries of a list. -/)]
def padFam (l : List (Σ B : ℕ, Interface V B)) (U : ℕ) (τ : ℕ → PTK.Derivation V) :
    ℕ → PTK.Derivation V :=
  fun n => PTK.canSeqPad.gen (famN (fun t : Fin l.length => (l.get t).2) n).2 U (famApp τ n)

@[blueprint "uni:snoc-realizes-pad-fam"
  (statement := /-- The paddings to $U\le T$ of operands with the bounds $(T,e,D)$ and the
    realizers $\tau(i)$ are operands with the bounds $(4T,e,D)$ and the realizers of the
    padding family. -/)]
theorem realizes_padFam (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    {τ : ℕ → PTK.Derivation V}
    (hl : ∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i))
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : 1 ≤ D) (t : Fin l.length) :
    ROperand hyps (4 * T) e D (resize (l.get t).2 U) (padFam l U τ t) := by
  obtain ⟨-, hWle, -⟩ := Can.maxWidth_bounds l
  rw [padFam, famN_val]
  exact Realizes.operand_resize (hl t.1 t.2) ((hWle _ (List.get_mem l t)).trans hWU) hUT he1 hD

/-- The generator of `operand_sumOf`: the canonicality law of `Sum` after the padded realizers
of the operands. -/
@[blueprint "uni:snoc-operand-sumof-gen"
  (statement := /-- The generator of $\mathrm{Can}(\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x))$:
    the erased canonicality law of $\mathsf{Sum}$ after the paddings of the realizers of the
    canonicality of the operands. -/)]
def operandSumOf.gen (l : List (Σ B : ℕ, Interface V B)) (U : ℕ) (τ : ℕ → PTK.Derivation V) :
    PTK.Derivation V :=
  ArithPackageGen.sumOfCan.gen A (fun t : Fin l.length => resize (l.get t).2 U) (padFam l U τ)

/-- The generator of `operand_prodOf`. -/
@[blueprint "uni:snoc-operand-prodof-gen"
  (statement := /-- The generator of $\mathrm{Can}(\mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x))$
    (as for $\mathsf{Sum}$). -/)]
def operandProdOf.gen (l : List (Σ B : ℕ, Interface V B)) (U : ℕ) (τ : ℕ → PTK.Derivation V) :
    PTK.Derivation V :=
  ArithPackageGen.prodOfCan.gen A (fun t : Fin l.length => resize (l.get t).2 U) (padFam l U τ)

@[blueprint "uni:snoc-operand-sumof"
  (statement := /-- \emph{$\mathsf{Sum}$ at padded operands is an operand, as a generator.}
    Under the hypotheses of the library statement, with the realizers $\tau(i)$ of the
    canonicality of the operands on the positions,
    $\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x)$ is an operand with the bounds
    $(\omega(c_0,T),\ d_0+e,\ D)$ and the realizer of this file. -/)]
theorem Realizes.operand_sumOf (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    {τ : ℕ → PTK.Derivation V}
    (hl : ∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i))
    (hT1 : 1 ≤ T) (hm : l.length ≤ T) (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) :
    ROperand hyps (opSize A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 U)
      (operandSumOf.gen A l U τ) := by
  obtain ⟨hW1, -, -⟩ := Can.maxWidth_bounds l
  have hU1 : 1 ≤ U := hW1.trans hWU
  have hop := realizes_padFam l hl hWU hUT he1 (by omega)
  have hS := tmpl_le (c₀ := A.c₀) (show l.length + U ≤ 2 * T by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine (EncSize.size_sumOf_le A.toArithPackage hU1 _ (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hop t).1).trans ?_
    rw [opSize]
    exact le_trans (Nat.mul_le_mul_right _ hS) (Nat.le_add_left _ _)
  · exact EncSize.depth_sumOf_le A.toArithPackage hU1 _ e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hop t).2.1
  · refine (ArithPackageGen.Realizes.canSeq_sumOf A hU1 _ (t := fun _ => 4 * T)
      (fun t => (hop t).1) (by omega) (fun t => (hop t).2.1) (fun _ => he1) hD
      fun t => (hop t).2.2).mono_bounds le_rfl ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, opSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hS)

example (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2) (hT1 : 1 ≤ T) (hm : l.length ≤ T)
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.Operand hyps (opSize A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 U) := by
  obtain ⟨τ, hτ⟩ := exists_roperand_fam l hl
  exact (Realizes.operand_sumOf A l hτ hT1 hm hWU hUT he1 hD).operand

@[blueprint "uni:snoc-operand-prodof"
  (statement := /-- \emph{$\mathsf{Prod}$ at padded operands is an operand, as a generator}
    (as for $\mathsf{Sum}$). -/)]
theorem Realizes.operand_prodOf (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    {τ : ℕ → PTK.Derivation V}
    (hl : ∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i))
    (hT1 : 1 ≤ T) (hm : l.length ≤ T) (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) :
    ROperand hyps (opSize A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 U)
      (operandProdOf.gen A l U τ) := by
  obtain ⟨hW1, -, -⟩ := Can.maxWidth_bounds l
  have hU1 : 1 ≤ U := hW1.trans hWU
  have hop := realizes_padFam l hl hWU hUT he1 (by omega)
  have hS := tmpl_le (c₀ := A.c₀) (show l.length + U ≤ 2 * T by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine (EncSize.size_prodOf_le A.toArithPackage hU1 _ (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hop t).1).trans ?_
    rw [opSize]
    exact le_trans (Nat.mul_le_mul_right _ hS) (Nat.le_add_left _ _)
  · exact EncSize.depth_prodOf_le A.toArithPackage hU1 _ e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hop t).2.1
  · refine (ArithPackageGen.Realizes.canSeq_prodOf A hU1 _ (t := fun _ => 4 * T)
      (fun t => (hop t).1) (by omega) (fun t => (hop t).2.1) (fun _ => he1) hD
      fun t => (hop t).2.2).mono_bounds le_rfl ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, opSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hS)

example (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2) (hT1 : 1 ≤ T) (hm : l.length ≤ T)
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.Operand hyps (opSize A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 U) := by
  obtain ⟨τ, hτ⟩ := exists_roperand_fam l hl
  exact (Realizes.operand_prodOf A l hτ hT1 hm hWU hUT he1 hD).operand

end Ops

/-! ### The recurrences as equality formulas -/

section Succ

variable [DecidableEq V] (A : ArithPackageGen)

/-- The generator of `eqFormula_sumOf_succ`: the erased recurrence law of `Sum`, decoded at a
family on numbers, after the realizers of the canonicality of the operands, then the
introduction of the equality formula. -/
@[blueprint "uni:snoc-sum-succ-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Sum}_{m+1}(\vec x),
    \mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m))$: the erased law I4 of $\mathsf{Sum}$
    decoded at the family $\vec X$ on numbers after the realizers $\sigma_i$ of the
    canonicality of the operands, then the introduction of the equality formula. -/)]
def sumSucc.gen (m U : ℕ) (XN : ℕ → Interface V U) (σ : ℕ → PTK.Derivation V) :
    PTK.Derivation V :=
  Congr.eqOfEqSeqsNil.gen (Congr.sumE A.toArithPackage (m + 1) U XN)
    (A.toArithTemplates.addPad (Congr.sumE A.toArithPackage m U XN) (XN m))
    (ArithImpl.eraseChain.gen (m + 1) U XN (XN 0).sign σ (A.sumSuccGen m U))

/-- The generator of `eqFormula_prodOf_succ`. -/
@[blueprint "uni:snoc-prod-succ-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Prod}_{m+1}(\vec x),
    \mathsf{Mul}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}),x_m))$ (as for $\mathsf{Sum}$). -/)]
def prodSucc.gen (m U : ℕ) (XN : ℕ → Interface V U) (σ : ℕ → PTK.Derivation V) :
    PTK.Derivation V :=
  Congr.eqOfEqSeqsNil.gen (Congr.prodE A.toArithPackage (m + 1) U XN)
    (A.toArithTemplates.mulPad (Congr.prodE A.toArithPackage m U XN) (XN m))
    (ArithImpl.eraseChain.gen (m + 1) U XN (XN 0).sign σ (A.prodSuccGen m U))

omit [DecidableEq V] in
@[blueprint "uni:snoc-default-bounds"
  (statement := /-- The default formula of the decoding, the sign bit of $X_0=x_0$, has the
    bounds of the operands. -/)]
theorem default_bounds {m U M e : ℕ} (xs : Fin (m + 1) → Interface V U) (XN : ℕ → Interface V U)
    (hX : ∀ t : Fin (m + 1), XN t = xs t) (hM : (xs 0).size ≤ M) (he : (xs 0).depth ≤ e) :
    (XN 0).sign.size ≤ M ∧ (XN 0).sign.depth ≤ e := by
  have h0 := hX 0
  simp only [Fin.val_zero] at h0
  rw [h0]
  exact ⟨(xs 0).size_bit_le.1.trans hM, (((xs 0).depth_le_iff e).1 he).1⟩

@[blueprint "uni:snoc-sumof-succ"
  (statement := /-- \emph{The recurrence of $\mathsf{Sum}$ as an equality formula, as a
    generator.} Under the hypotheses of the library statement, with a family $\vec X$ on
    numbers that agrees with $x_0,\dots,x_m$ and the realizers $\sigma_i$ of the canonicality
    of the operands, the generator realizes
    $\mathsf{PTK}[D,\ \lambda'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Sum}_{m+1}(x_0,\dots,x_m),\mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)
    \bigr)$, with the library's bounds on the two interfaces. -/)]
theorem Realizes.eqFormula_sumOf_succ {m U T e D : ℕ} (hU : 1 ≤ U)
    (xs : Fin (m + 1) → Interface V U) (XN : ℕ → Interface V U)
    (hX : ∀ t : Fin (m + 1), XN t = xs t) {σ : ℕ → PTK.Derivation V}
    (hxs : ∀ i : Fin (m + 1), ROperand hyps (4 * T) e D (xs i) (σ i)) (hm : m + 1 ≤ T)
    (hUT : U + Nat.clog 2 (m + 1) ≤ T) (he1 : 1 ≤ e) (hD : 2 * A.d₀ + e + 4 ≤ D) :
    ((A.toArithTemplates.sumOf xs).size ≤ ifSize A.c₀ T ∧
      (A.toArithTemplates.sumOf xs).depth ≤ A.d₀ + e) ∧
    ((A.toArithTemplates.addPad (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc)
        (xs (Fin.last m))).size ≤ ifSize A.c₀ T ∧
      (A.toArithTemplates.addPad (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc)
        (xs (Fin.last m))).depth ≤ A.d₀ + (A.d₀ + e)) ∧
    PTK.Realizes (sumSucc.gen A m U XN σ) hyps D (lawSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.sumOf xs)
        (A.toArithTemplates.addPad (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc)
          (xs (Fin.last m)))]) := by
  have hT1 : 1 ≤ T := by omega
  have h4 := four_mul_le_opSize A.c₀ hT1
  /-- The instance of the erased law at the operands. -/
  have hz := default_bounds xs XN hX (hxs 0).1 (hxs 0).2.1
  have key := (A.sumSuccLaw_realized m U hU).assign_chain_erase rfl xs XN hX (XN 0).sign
    (t := fun _ => 4 * T) (fun i => (hxs i).1) (by omega) (fun i => (hxs i).2.1) hz.1 hz.2
    (by omega) (fun i => (hxs i).2.2)
  have hsum : ∑ _i : Fin (m + 1), 4 * T + A.c₀ * (m + 1 + U) ^ A.c₀ * (4 * T) ≤
      opSize A.c₀ T := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, opSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm)
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have key₂ := key.mono_bounds le_rfl hsum
  have hc : ((A.sumSuccLaw m U).subst (ArithVar.assign xs)).concl =
      (A.toArithTemplates.sumOf xs ≐ A.toArithTemplates.addPad
        (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc) (xs (Fin.last m))) := by
    simp [Law.subst, ArithTemplates.sumSuccLaw, ArithVar.input_subst_assign]
  rw [hc] at key₂
  /-- The sizes and the depths of the two sides (the library's computation). -/
  have hX' : (A.toArithTemplates.sumOf xs).size ≤ ifSize A.c₀ T :=
    (EncSize.size_sumOf_le A.toArithPackage hU xs (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hxs t).1).trans
      (Nat.mul_le_mul (tmpl_le (by omega)) h4)
  have hXd : (A.toArithTemplates.sumOf xs).depth ≤ A.d₀ + e :=
    EncSize.depth_sumOf_le A.toArithPackage hU xs e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hxs t).2.1
  have hY₁ : (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc).size ≤ opSize A.c₀ T :=
    (EncSize.size_sumOf_le A.toArithPackage hU _ (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hxs _).1).trans
      ((Nat.mul_le_mul_right _ (tmpl_le (by omega))).trans (Nat.le_add_left _ _))
  have hY₁d : (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc).depth ≤ A.d₀ + e :=
    EncSize.depth_sumOf_le A.toArithPackage hU _ e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hxs _).2.1
  have hW : 1 ≤ max (U + Nat.clog 2 (m + 1)) U := le_max_of_le_right hU
  have hY : (A.toArithTemplates.addPad (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc)
      (xs (Fin.last m))).size ≤ ifSize A.c₀ T :=
    (EncSize.size_addPad_le A.toArithPackage hW _ _ (opSize A.c₀ T) hY₁
      ((hxs _).1.trans h4)).trans (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have hYd : (A.toArithTemplates.addPad
      (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc) (xs (Fin.last m))).depth ≤
      A.d₀ + (A.d₀ + e) :=
    EncSize.depth_addPad_le A.toArithPackage hW _ _ (A.d₀ + e) (by omega) hY₁d
      ((hxs _).2.1.trans (Nat.le_add_left _ _))
  /-- The two sides of the generator are those of the law (`sumE_eq`), then the equality
  formula from the sequents of the equality judgement. -/
  have e1 : Congr.sumE A.toArithPackage (m + 1) U XN = A.toArithTemplates.sumOf xs :=
    Congr.sumE_eq _ xs XN hX
  have e2 : Congr.sumE A.toArithPackage m U XN =
      A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc :=
    Congr.sumE_eq _ _ XN fun t => hX t.castSucc
  have e3 : XN m = xs (Fin.last m) := hX (Fin.last m)
  refine ⟨⟨hX', hXd⟩, ⟨hY, hYd⟩, ?_⟩
  rw [sumSucc.gen, e1, e2, e3]
  exact Congr.Realizes.eqFormula_of_eqSeqs_nil key₂ hX' hY (e := A.d₀ + (A.d₀ + e)) (by omega)
    hYd (by omega) (by omega)

example : type_of% (@eqFormula_sumOf_succ.{u} V hyps A.toArithPackage) :=
  fun hU xs hxs hm hUT he1 hD => by
    obtain ⟨σ, hσ⟩ := PTK.exists_fam_of_derives fun i => (hxs i).2.2.exists_realizes
    obtain ⟨h1, h2, h3⟩ := Realizes.eqFormula_sumOf_succ A hU xs (finExt _ xs (ifaceBot _))
      (finExt_val _ _) (fun i => ⟨(hxs i).1, (hxs i).2.1, hσ i⟩) hm hUT he1 hD
    exact ⟨h1, h2, h3.derives⟩

@[blueprint "uni:snoc-prodof-succ"
  (statement := /-- \emph{The recurrence of $\mathsf{Prod}$ as an equality formula, as a
    generator} (as for $\mathsf{Sum}$), with the library's bounds. -/)]
theorem Realizes.eqFormula_prodOf_succ {m U T e D : ℕ} (hU : 1 ≤ U)
    (xs : Fin (m + 1) → Interface V U) (XN : ℕ → Interface V U)
    (hX : ∀ t : Fin (m + 1), XN t = xs t) {σ : ℕ → PTK.Derivation V}
    (hxs : ∀ i : Fin (m + 1), ROperand hyps (4 * T) e D (xs i) (σ i)) (hm : m + 1 ≤ T)
    (hUT : m * U + 1 ≤ T) (hU' : U ≤ T) (he1 : 1 ≤ e) (hD : 2 * A.d₀ + e + 4 ≤ D) :
    ((A.toArithTemplates.prodOf xs).size ≤ ifSize A.c₀ T ∧
      (A.toArithTemplates.prodOf xs).depth ≤ A.d₀ + e) ∧
    ((A.toArithTemplates.mulPad (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc)
        (xs (Fin.last m))).size ≤ ifSize A.c₀ T ∧
      (A.toArithTemplates.mulPad (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc)
        (xs (Fin.last m))).depth ≤ A.d₀ + (A.d₀ + e)) ∧
    PTK.Realizes (prodSucc.gen A m U XN σ) hyps D (lawSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.prodOf xs)
        (A.toArithTemplates.mulPad (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc)
          (xs (Fin.last m)))]) := by
  have hT1 : 1 ≤ T := by omega
  have h4 := four_mul_le_opSize A.c₀ hT1
  /-- The instance of the erased law at the operands. -/
  have hz := default_bounds xs XN hX (hxs 0).1 (hxs 0).2.1
  have key := (A.prodSuccLaw_realized m U hU).assign_chain_erase rfl xs XN hX (XN 0).sign
    (t := fun _ => 4 * T) (fun i => (hxs i).1) (by omega) (fun i => (hxs i).2.1) hz.1 hz.2
    (by omega) (fun i => (hxs i).2.2)
  have hsum : ∑ _i : Fin (m + 1), 4 * T + A.c₀ * (m + 1 + U) ^ A.c₀ * (4 * T) ≤
      opSize A.c₀ T := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, opSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm)
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have key₂ := key.mono_bounds le_rfl hsum
  have hc : ((A.prodSuccLaw m U).subst (ArithVar.assign xs)).concl =
      (A.toArithTemplates.prodOf xs ≐ A.toArithTemplates.mulPad
        (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc) (xs (Fin.last m))) := by
    simp [Law.subst, ArithTemplates.prodSuccLaw, ArithVar.input_subst_assign]
  rw [hc] at key₂
  /-- The sizes and the depths of the two sides (the library's computation). -/
  have hX' : (A.toArithTemplates.prodOf xs).size ≤ ifSize A.c₀ T :=
    (EncSize.size_prodOf_le A.toArithPackage hU xs (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hxs t).1).trans
      (Nat.mul_le_mul (tmpl_le (by omega)) h4)
  have hXd : (A.toArithTemplates.prodOf xs).depth ≤ A.d₀ + e :=
    EncSize.depth_prodOf_le A.toArithPackage hU xs e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hxs t).2.1
  have hY₁ : (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc).size ≤
      opSize A.c₀ T :=
    (EncSize.size_prodOf_le A.toArithPackage hU _ (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hxs _).1).trans
      ((Nat.mul_le_mul_right _ (tmpl_le (by omega))).trans (Nat.le_add_left _ _))
  have hY₁d : (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc).depth ≤ A.d₀ + e :=
    EncSize.depth_prodOf_le A.toArithPackage hU _ e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hxs _).2.1
  have hW : 1 ≤ max (m * U + 1) U := le_max_of_le_right hU
  have hY : (A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc)
      (xs (Fin.last m))).size ≤ ifSize A.c₀ T :=
    (EncSize.size_mulPad_le A.toArithPackage hW _ _ (opSize A.c₀ T) hY₁
      ((hxs _).1.trans h4)).trans (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have hYd : (A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc) (xs (Fin.last m))).depth ≤
      A.d₀ + (A.d₀ + e) :=
    EncSize.depth_mulPad_le A.toArithPackage hW _ _ (A.d₀ + e) (by omega) hY₁d
      ((hxs _).2.1.trans (Nat.le_add_left _ _))
  /-- The two sides of the generator are those of the law, then the equality formula. -/
  have e1 : Congr.prodE A.toArithPackage (m + 1) U XN = A.toArithTemplates.prodOf xs :=
    Congr.prodE_eq _ xs XN hX
  have e2 : Congr.prodE A.toArithPackage m U XN =
      A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc :=
    Congr.prodE_eq _ _ XN fun t => hX t.castSucc
  have e3 : XN m = xs (Fin.last m) := hX (Fin.last m)
  refine ⟨⟨hX', hXd⟩, ⟨hY, hYd⟩, ?_⟩
  rw [prodSucc.gen, e1, e2, e3]
  exact Congr.Realizes.eqFormula_of_eqSeqs_nil key₂ hX' hY (e := A.d₀ + (A.d₀ + e)) (by omega)
    hYd (by omega) (by omega)

example : type_of% (@eqFormula_prodOf_succ.{u} V hyps A.toArithPackage) :=
  fun hU xs hxs hm hUT hU' he1 hD => by
    obtain ⟨σ, hσ⟩ := PTK.exists_fam_of_derives fun i => (hxs i).2.2.exists_realizes
    obtain ⟨h1, h2, h3⟩ := Realizes.eqFormula_prodOf_succ A hU xs (finExt _ xs (ifaceBot _))
      (finExt_val _ _) (fun i => ⟨(hxs i).1, (hxs i).2.1, hσ i⟩) hm hUT hU' he1 hD
    exact ⟨h1, h2, h3.derives⟩

end Succ

/-! ### The recurrences for lists of operands -/

section Lists

variable [DecidableEq V] (A : ArithPackageGen)

omit [DecidableEq V] in
@[blueprint "uni:snoc-sumof-cast-size"
  (statement := /-- Reindexing the family along $m=m'$ does not change the size and the depth
    of $\mathsf{Sum}_m$, $\mathsf{Prod}_m$. -/)]
theorem size_depth_cast (T : ArithTemplates) {m m' U : ℕ} (h : m = m')
    (xs : Fin m' → Interface V U) :
    ((T.sumOf fun t : Fin m => xs (Fin.cast h t)).size = (T.sumOf xs).size ∧
      (T.sumOf fun t : Fin m => xs (Fin.cast h t)).depth = (T.sumOf xs).depth) ∧
    ((T.prodOf fun t : Fin m => xs (Fin.cast h t)).size = (T.prodOf xs).size ∧
      (T.prodOf fun t : Fin m => xs (Fin.cast h t)).depth = (T.prodOf xs).depth) := by
  subst h
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

omit [DecidableEq V] in
@[blueprint "uni:snoc-sumof-cast"
  (statement := /-- \emph{Reindexing, with the same generator.} A realizer of
    $\Rightarrow\mathrm{Eq}(\mathsf{Sum}_{m'}(\vec x),Y)$ realizes the same formula with the
    family reindexed along $m=m'$ (the generator is unchanged). -/)]
theorem Realizes.sumOf_cast (T : ArithTemplates) {m m' U B D s : ℕ} (h : m = m')
    (xs : Fin m' → Interface V U) (Y : Interface V B) {π : PTK.Derivation V}
    (key : PTK.Realizes π hyps D s ([] ⟹ [eqFormula (T.sumOf xs) Y])) :
    PTK.Realizes π hyps D s
      ([] ⟹ [eqFormula (T.sumOf fun t : Fin m => xs (Fin.cast h t)) Y]) := by
  subst h
  exact key

example : type_of% @derives_sumOf_cast.{u} := fun {_ _} T {_ _ _ _ _ _} h xs Y key => by
  classical
  obtain ⟨_, hπ⟩ := key.exists_realizes
  exact (Realizes.sumOf_cast T h xs Y hπ).derives

omit [DecidableEq V] in
@[blueprint "uni:snoc-prodof-cast"
  (statement := /-- The same for $\mathsf{Prod}$. -/)]
theorem Realizes.prodOf_cast (T : ArithTemplates) {m m' U B D s : ℕ} (h : m = m')
    (xs : Fin m' → Interface V U) (Y : Interface V B) {π : PTK.Derivation V}
    (key : PTK.Realizes π hyps D s ([] ⟹ [eqFormula (T.prodOf xs) Y])) :
    PTK.Realizes π hyps D s
      ([] ⟹ [eqFormula (T.prodOf fun t : Fin m => xs (Fin.cast h t)) Y]) := by
  subst h
  exact key

example : type_of% @derives_prodOf_cast.{u} := fun {_ _} T {_ _ _ _ _ _} h xs Y key => by
  classical
  obtain ⟨_, hπ⟩ := key.exists_realizes
  exact (Realizes.prodOf_cast T h xs Y hπ).derives

/-- The generator of `derives_sum_snoc`: the law at the common width (`sumSucc.gen` at the
padded family of `l ++ [x]`), then the transitivity against the symmetric congruence of `Add`
across widths. -/
@[blueprint "uni:snoc-sum-snoc-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Sum}_{m+1,U}(\mathrm{pad}_U
    \vec x,\mathrm{pad}_Ux),\mathsf{Add}(\mathsf{Sum}_{m,W}(\mathrm{pad}_W\vec x),x))$: the
    generator of the law at the width $U$, the generator of the congruence of $\mathsf{Add}$
    across widths (with the generators of the canonicality of $\mathsf{Sum}$ at padded
    operands, of the change of width of $\mathsf{Sum}$ and of $x\doteq\mathrm{pad}_U x$),
    symmetry and transitivity. -/)]
def sumSnoc.gen (l : List (Σ B : ℕ, Interface V B)) (x : Σ B : ℕ, Interface V B)
    (τ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  Congr.transOf.gen
    (A.toArithTemplates.sumOf fun t : Fin (l ++ [x]).length =>
      resize ((l ++ [x]).get t).2 (maxWidth (l ++ [x])))
    (A.toArithTemplates.addPad
      (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth (l ++ [x])))
      (resize x.2 (maxWidth (l ++ [x]))))
    (A.toArithTemplates.addPad
      (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) x.2) []
    (sumSucc.gen A l.length (maxWidth (l ++ [x]))
      (famR (fun t : Fin (l ++ [x]).length => ((l ++ [x]).get t).2) (maxWidth (l ++ [x])))
      (padFam (l ++ [x]) (maxWidth (l ++ [x])) τ))
    (Congr.symmOf.gen
      (A.toArithTemplates.addPad
        (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) x.2)
      (A.toArithTemplates.addPad
        (A.toArithTemplates.sumOf fun t : Fin l.length =>
          resize (l.get t).2 (maxWidth (l ++ [x])))
        (resize x.2 (maxWidth (l ++ [x])))) []
      (Congr.addPadCongr.gen A
        (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) x.2
        (A.toArithTemplates.sumOf fun t : Fin l.length =>
          resize (l.get t).2 (maxWidth (l ++ [x])))
        (resize x.2 (maxWidth (l ++ [x]))) []
        (operandSumOf.gen A l (maxWidth l) τ) (τ l.length)
        (operandSumOf.gen A l (maxWidth (l ++ [x])) τ)
        (PTK.canSeqPad.gen x.2 (maxWidth (l ++ [x])) (τ l.length))
        (Congr.sumListResize.gen A l (maxWidth_le_snoc l x) τ)
        (Congr.resizeSelf.gen x.2 (maxWidth (l ++ [x])))))

@[blueprint "uni:snoc-sum-snoc"
  (statement := /-- \emph{The recurrence of $\sum$ for lists of operands, as a generator.}
    Under the hypotheses of the library statement, with the realizers $\tau(i)$ of the
    canonicality of the entries of $l\mathbin{+\!+}[x]$ on the positions, the generator
    realizes $\mathsf{PTK}[D,\ \beta_I^{\mathrm r}(c_0,T)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}\bigl(\mathsf{Sum}_{m+1,U}(\mathrm{pad}_U\vec x,\mathrm{pad}_Ux),
    \mathsf{Add}(\mathsf{Sum}_{m,W}(\mathrm{pad}_W\vec x),x)\bigr)$ (the library's bound with
    the factor $3$ on the congruence term). -/)]
theorem Realizes.derives_sum_snoc (l : List (Σ B : ℕ, Interface V B))
    (x : Σ B : ℕ, Interface V B) {T e D : ℕ} {τ : ℕ → PTK.Derivation V}
    (hL : ∀ (i : ℕ) (hi : i < (l ++ [x]).length),
      ROperand hyps T e D ((l ++ [x]).get ⟨i, hi⟩).2 (τ i)) (hm : l.length + 1 ≤ T)
    (hUT : maxWidth (l ++ [x]) + Nat.clog 2 ((l ++ [x]).length + 1) ≤ T) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (sumSnoc.gen A l x τ) hyps D (boundR A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin (l ++ [x]).length =>
          resize ((l ++ [x]).get t).2 (maxWidth (l ++ [x])))
        (A.toArithTemplates.addPad
          (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
          x.2)]) := by
  obtain ⟨hl, hx⟩ := roperand_snoc hL
  have hLlen : (l ++ [x]).length = l.length + 1 := by simp
  obtain ⟨hU1, hUle, -⟩ := Can.maxWidth_bounds (l ++ [x])
  obtain ⟨hW1, -, -⟩ := Can.maxWidth_bounds l
  have hWU : maxWidth l ≤ maxWidth (l ++ [x]) := maxWidth_le_snoc l x
  have hxU : x.1 ≤ maxWidth (l ++ [x]) := hUle x (by simp)
  have hclog : Nat.clog 2 (l.length + 1) ≤ Nat.clog 2 ((l ++ [x]).length + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hT1 : 1 ≤ T := by omega
  have h4 := four_mul_le_opSize A.c₀ hT1
  set U := maxWidth (l ++ [x]) with hUdef
  have hUT' : U ≤ T := by omega
  /-- Step 1: the law at the $m+1$ operands padded to the width $U$, read through the family
  on numbers `famR` of `l ++ [x]`. -/
  obtain ⟨hZ₀, hZ₁, E₁⟩ := Realizes.eqFormula_sumOf_succ A hU1
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U)
    (famR (fun t : Fin (l ++ [x]).length => ((l ++ [x]).get t).2) U)
    (fun t => famR_val _ U (Fin.cast hLlen.symm t))
    (fun t => realizes_padFam (l ++ [x]) hL le_rfl hUT' he1 (by omega) (Fin.cast hLlen.symm t))
    hm (by omega) he1 hD
  have hget₁ : ∀ t : Fin l.length,
      (l ++ [x]).get (Fin.cast hLlen.symm t.castSucc) = l.get t := fun t => by
    simp [List.getElem_append_left]
  have hget₂ : (l ++ [x]).get (Fin.cast hLlen.symm (Fin.last l.length)) = x := by simp
  have hfun : (fun t : Fin l.length =>
      resize ((l ++ [x]).get (Fin.cast hLlen.symm t.castSucc)).2 U) =
      fun t => resize (l.get t).2 U := funext fun t => by rw [hget₁ t]
  rw [hfun, hget₂] at E₁ hZ₁
  have E₁' := Realizes.sumOf_cast A.toArithTemplates hLlen
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U) _ E₁
  have hc := (size_depth_cast A.toArithTemplates hLlen
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U)).1
  rw [← hc.1, ← hc.2] at hZ₀
  /-- Step 2: the four operands of the two additions, with their realizers, and the two
  equalities of the operands. -/
  have hm' : l.length ≤ T := by omega
  have oU := Realizes.operand_sumOf A l hl hT1 hm' hWU hUT' he1 (show A.d₀ + e ≤ D by omega)
  have oW := Realizes.operand_sumOf A l hl hT1 hm' le_rfl (hWU.trans hUT') he1
    (show A.d₀ + e ≤ D by omega)
  have oxU := Realizes.operand_resize hx hxU hUT' he1 (show 1 ≤ D by omega)
  have h₁ := Congr.Realizes.eqFormula_sumOf_list_resize A l hT1 hm' hl hWU hUT' he1
    (show A.d₀ + e + 4 ≤ D by omega)
  have h₂ := Congr.Realizes.eqFormula_resize_self (hyps := hyps) x.2 hxU
  have hxs := hx.1
  have hxd := hx.2.1
  have hs₂ : 39 * (2 * x.2.size + U) ^ 2 ≤ 39 * (3 * T) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hcT : congrT A.c₀ T = Congr.bound A.c₀ T + 39 * (3 * T) ^ 2 + opSize A.c₀ T := rfl
  /-- Step 3: congruence of $\mathsf{Add}$ across widths, at the operand bound
  $\tau(c_0,T)$ (three times the library's size). -/
  have E₂ := Congr.Realizes.eqFormula_addPad_congr A
    (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) x.2
    (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 U) (resize x.2 U) []
    (T := congrT A.c₀ T) (e := A.d₀ + e) (s := Congr.bound A.c₀ T + 39 * (3 * T) ^ 2)
    (le_max_of_le_left (hW1.trans (Nat.le_add_right _ _))) (le_max_of_le_right hU1)
    (oW.mono (by omega) le_rfl le_rfl) (hx.mono (by omega) (by omega) le_rfl)
    (oU.mono (by omega) le_rfl le_rfl) (oxU.mono (by omega) (by omega) le_rfl)
    (h₁.mono_bounds le_rfl (by omega)) (h₂.mono_bounds (by omega) (by omega))
    ((show Congr.bound A.c₀ T + 39 * (3 * T) ^ 2 ≤ congrT A.c₀ T by omega).trans
      ((Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))
    (by rw [Formula.sizeList_nil]; exact Nat.zero_le _) (by omega) (by omega)
  have hW₃ : 1 ≤ max (maxWidth l + Nat.clog 2 (l.length + 1)) x.1 :=
    le_max_of_le_left (hW1.trans (Nat.le_add_right _ _))
  have hZ₃ : (A.toArithTemplates.addPad
      (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
      x.2).size ≤ ifSize A.c₀ T :=
    (EncSize.size_addPad_le A.toArithPackage hW₃ _ _ (opSize A.c₀ T) oW.1 (by omega)).trans
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have hZ₃d : (A.toArithTemplates.addPad
      (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
      x.2).depth ≤ A.d₀ + (A.d₀ + e) :=
    EncSize.depth_addPad_le A.toArithPackage hW₃ _ _ (A.d₀ + e) (by omega) oW.2.1 (by omega)
  /-- Step 4: symmetry and transitivity. -/
  have E₂' := Congr.Realizes.eqFormula_symm_of E₂ (by omega)
  have E₃ := Congr.Realizes.eqFormula_trans_of E₁' E₂' (by omega)
  refine E₃.mono_bounds le_rfl ?_
  have k₁ := Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.add_le_add hZ₃ hZ₁.1) 1).trans
    (show ifSize A.c₀ T + ifSize A.c₀ T + 1 ≤ 2 * ifSize A.c₀ T + 1 by omega)) 3
  have k₂ := Nat.pow_le_pow_left
    ((Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hZ₀.1 hZ₁.1) hZ₃) 1).trans
      (show ifSize A.c₀ T + ifSize A.c₀ T + ifSize A.c₀ T + 1 ≤ 3 * ifSize A.c₀ T + 1 by
        omega)) 3
  rw [Formula.sizeList_nil, boundR]
  generalize Congr.bound A.c₀ (congrT A.c₀ T) = b₂ at *
  omega

example (l : List (Σ B : ℕ, Interface V B)) (x : Σ B : ℕ, Interface V B) {T e D : ℕ}
    (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2) (hx : Congr.Operand hyps T e D x.2)
    (hm : l.length + 1 ≤ T)
    (hUT : maxWidth (l ++ [x]) + Nat.clog 2 ((l ++ [x]).length + 1) ≤ T) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (boundR A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin (l ++ [x]).length =>
          resize ((l ++ [x]).get t).2 (maxWidth (l ++ [x])))
        (A.toArithTemplates.addPad
          (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
          x.2)]) := by
  obtain ⟨τ, hτ⟩ := exists_roperand_fam (l ++ [x]) (operand_snoc hl hx)
  exact (Realizes.derives_sum_snoc A l x hτ hm hUT he1 hD).derives

/-- The generator of `derives_prod_snoc`: the law at the common width (`prodSucc.gen` at the
padded family of `l ++ [x]`), then the transitivity against the symmetric congruence of `Add`
across widths. -/
@[blueprint "uni:snoc-prod-snoc-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Prod}_{m+1,U}(\mathrm{pad}_U
    \vec x,\mathrm{pad}_Ux),\mathsf{Mul}(\mathsf{Prod}_{m,W}(\mathrm{pad}_W\vec x),x))$: the
    generator of the law at the width $U$, the generator of the congruence of $\mathsf{Mul}$
    across widths (with the generators of the canonicality of $\mathsf{Prod}$ at padded
    operands, of the change of width of $\mathsf{Prod}$ and of $x\doteq\mathrm{pad}_U x$),
    symmetry and transitivity. -/)]
def prodSnoc.gen (l : List (Σ B : ℕ, Interface V B)) (x : Σ B : ℕ, Interface V B)
    (τ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  Congr.transOf.gen
    (A.toArithTemplates.prodOf fun t : Fin (l ++ [x]).length =>
      resize ((l ++ [x]).get t).2 (maxWidth (l ++ [x])))
    (A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth (l ++ [x])))
      (resize x.2 (maxWidth (l ++ [x]))))
    (A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) x.2) []
    (prodSucc.gen A l.length (maxWidth (l ++ [x]))
      (famR (fun t : Fin (l ++ [x]).length => ((l ++ [x]).get t).2) (maxWidth (l ++ [x])))
      (padFam (l ++ [x]) (maxWidth (l ++ [x])) τ))
    (Congr.symmOf.gen
      (A.toArithTemplates.mulPad
        (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) x.2)
      (A.toArithTemplates.mulPad
        (A.toArithTemplates.prodOf fun t : Fin l.length =>
          resize (l.get t).2 (maxWidth (l ++ [x])))
        (resize x.2 (maxWidth (l ++ [x])))) []
      (Congr.mulPadCongr.gen A
        (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) x.2
        (A.toArithTemplates.prodOf fun t : Fin l.length =>
          resize (l.get t).2 (maxWidth (l ++ [x])))
        (resize x.2 (maxWidth (l ++ [x]))) []
        (operandProdOf.gen A l (maxWidth l) τ) (τ l.length)
        (operandProdOf.gen A l (maxWidth (l ++ [x])) τ)
        (PTK.canSeqPad.gen x.2 (maxWidth (l ++ [x])) (τ l.length))
        (Congr.prodListResize.gen A l (maxWidth_le_snoc l x) τ)
        (Congr.resizeSelf.gen x.2 (maxWidth (l ++ [x])))))

@[blueprint "uni:snoc-prod-snoc"
  (statement := /-- \emph{The recurrence of $\prod$ for lists of operands, as a generator.}
    Under the hypotheses of the library statement, with the realizers $\tau(i)$ of the
    canonicality of the entries of $l\mathbin{+\!+}[x]$ on the positions, the generator
    realizes $\mathsf{PTK}[D,\ \beta_I^{\mathrm r}(c_0,T)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}\bigl(\mathsf{Prod}_{m+1,U}(\mathrm{pad}_U\vec x,\mathrm{pad}_Ux),
    \mathsf{Mul}(\mathsf{Prod}_{m,W}(\mathrm{pad}_W\vec x),x)\bigr)$ (the library's bound with
    the factor $3$ on the congruence term). -/)]
theorem Realizes.derives_prod_snoc (l : List (Σ B : ℕ, Interface V B))
    (x : Σ B : ℕ, Interface V B) {T e D : ℕ} {τ : ℕ → PTK.Derivation V}
    (hL : ∀ (i : ℕ) (hi : i < (l ++ [x]).length),
      ROperand hyps T e D ((l ++ [x]).get ⟨i, hi⟩).2 (τ i)) (hm : l.length + 1 ≤ T)
    (hUT : (l ++ [x]).length * maxWidth (l ++ [x]) + 1 ≤ T) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (prodSnoc.gen A l x τ) hyps D (boundR A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin (l ++ [x]).length =>
          resize ((l ++ [x]).get t).2 (maxWidth (l ++ [x])))
        (A.toArithTemplates.mulPad
          (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
          x.2)]) := by
  obtain ⟨hl, hx⟩ := roperand_snoc hL
  have hLlen : (l ++ [x]).length = l.length + 1 := by simp
  obtain ⟨hU1, hUle, -⟩ := Can.maxWidth_bounds (l ++ [x])
  obtain ⟨hW1, -, -⟩ := Can.maxWidth_bounds l
  have hWU : maxWidth l ≤ maxWidth (l ++ [x]) := maxWidth_le_snoc l x
  have hxU : x.1 ≤ maxWidth (l ++ [x]) := hUle x (by simp)
  have hT1 : 1 ≤ T := by omega
  have h4 := four_mul_le_opSize A.c₀ hT1
  set U := maxWidth (l ++ [x]) with hUdef
  rw [hLlen, Nat.add_mul, Nat.one_mul] at hUT
  have hmW := Nat.mul_le_mul_left l.length hWU
  have hUT' : U ≤ T := by omega
  /-- Step 1: the law at the $m+1$ operands padded to the width $U$, read through the family
  on numbers `famR` of `l ++ [x]`. -/
  obtain ⟨hZ₀, hZ₁, E₁⟩ := Realizes.eqFormula_prodOf_succ A hU1
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U)
    (famR (fun t : Fin (l ++ [x]).length => ((l ++ [x]).get t).2) U)
    (fun t => famR_val _ U (Fin.cast hLlen.symm t))
    (fun t => realizes_padFam (l ++ [x]) hL le_rfl hUT' he1 (by omega) (Fin.cast hLlen.symm t))
    hm (by omega) (by omega) he1 hD
  have hget₁ : ∀ t : Fin l.length,
      (l ++ [x]).get (Fin.cast hLlen.symm t.castSucc) = l.get t := fun t => by
    simp [List.getElem_append_left]
  have hget₂ : (l ++ [x]).get (Fin.cast hLlen.symm (Fin.last l.length)) = x := by simp
  have hfun : (fun t : Fin l.length =>
      resize ((l ++ [x]).get (Fin.cast hLlen.symm t.castSucc)).2 U) =
      fun t => resize (l.get t).2 U := funext fun t => by rw [hget₁ t]
  rw [hfun, hget₂] at E₁ hZ₁
  have E₁' := Realizes.prodOf_cast A.toArithTemplates hLlen
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U) _ E₁
  have hc := (size_depth_cast A.toArithTemplates hLlen
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U)).2
  rw [← hc.1, ← hc.2] at hZ₀
  /-- Step 2: the four operands of the two additions, with their realizers, and the two
  equalities of the operands. -/
  have hm' : l.length ≤ T := by omega
  have oU := Realizes.operand_prodOf A l hl hT1 hm' hWU hUT' he1 (show A.d₀ + e ≤ D by omega)
  have oW := Realizes.operand_prodOf A l hl hT1 hm' le_rfl (hWU.trans hUT') he1
    (show A.d₀ + e ≤ D by omega)
  have oxU := Realizes.operand_resize hx hxU hUT' he1 (show 1 ≤ D by omega)
  have h₁ := Congr.Realizes.eqFormula_prodOf_list_resize A l hT1 hm' hl hWU hUT' he1
    (show A.d₀ + e + 4 ≤ D by omega)
  have h₂ := Congr.Realizes.eqFormula_resize_self (hyps := hyps) x.2 hxU
  have hxs := hx.1
  have hxd := hx.2.1
  have hs₂ : 39 * (2 * x.2.size + U) ^ 2 ≤ 39 * (3 * T) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hcT : congrT A.c₀ T = Congr.bound A.c₀ T + 39 * (3 * T) ^ 2 + opSize A.c₀ T := rfl
  /-- Step 3: congruence of $\mathsf{Mul}$ across widths, at the operand bound
  $\tau(c_0,T)$ (three times the library's size). -/
  have E₂ := Congr.Realizes.eqFormula_mulPad_congr A
    (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) x.2
    (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 U) (resize x.2 U) []
    (T := congrT A.c₀ T) (e := A.d₀ + e) (s := Congr.bound A.c₀ T + 39 * (3 * T) ^ 2)
    (le_max_of_le_left (Nat.le_add_left _ _)) (le_max_of_le_right hU1)
    (oW.mono (by omega) le_rfl le_rfl) (hx.mono (by omega) (by omega) le_rfl)
    (oU.mono (by omega) le_rfl le_rfl) (oxU.mono (by omega) (by omega) le_rfl)
    (h₁.mono_bounds le_rfl (by omega)) (h₂.mono_bounds (by omega) (by omega))
    ((show Congr.bound A.c₀ T + 39 * (3 * T) ^ 2 ≤ congrT A.c₀ T by omega).trans
      ((Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))
    (by rw [Formula.sizeList_nil]; exact Nat.zero_le _) (by omega) (by omega)
  have hW₃ : 1 ≤ max (l.length * maxWidth l + 1) x.1 :=
    le_max_of_le_left (Nat.le_add_left _ _)
  have hZ₃ : (A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
      x.2).size ≤ ifSize A.c₀ T :=
    (EncSize.size_mulPad_le A.toArithPackage hW₃ _ _ (opSize A.c₀ T) oW.1 (by omega)).trans
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have hZ₃d : (A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
      x.2).depth ≤ A.d₀ + (A.d₀ + e) :=
    EncSize.depth_mulPad_le A.toArithPackage hW₃ _ _ (A.d₀ + e) (by omega) oW.2.1 (by omega)
  /-- Step 4: symmetry and transitivity. -/
  have E₂' := Congr.Realizes.eqFormula_symm_of E₂ (by omega)
  have E₃ := Congr.Realizes.eqFormula_trans_of E₁' E₂' (by omega)
  refine E₃.mono_bounds le_rfl ?_
  have k₁ := Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.add_le_add hZ₃ hZ₁.1) 1).trans
    (show ifSize A.c₀ T + ifSize A.c₀ T + 1 ≤ 2 * ifSize A.c₀ T + 1 by omega)) 3
  have k₂ := Nat.pow_le_pow_left
    ((Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hZ₀.1 hZ₁.1) hZ₃) 1).trans
      (show ifSize A.c₀ T + ifSize A.c₀ T + ifSize A.c₀ T + 1 ≤ 3 * ifSize A.c₀ T + 1 by
        omega)) 3
  rw [Formula.sizeList_nil, boundR]
  generalize Congr.bound A.c₀ (congrT A.c₀ T) = b₂ at *
  omega

example (l : List (Σ B : ℕ, Interface V B)) (x : Σ B : ℕ, Interface V B) {T e D : ℕ}
    (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2) (hx : Congr.Operand hyps T e D x.2)
    (hm : l.length + 1 ≤ T)
    (hUT : (l ++ [x]).length * maxWidth (l ++ [x]) + 1 ≤ T) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (boundR A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin (l ++ [x]).length =>
          resize ((l ++ [x]).get t).2 (maxWidth (l ++ [x])))
        (A.toArithTemplates.mulPad
          (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
          x.2)]) := by
  obtain ⟨τ, hτ⟩ := exists_roperand_fam (l ++ [x]) (operand_snoc hl hx)
  exact (Realizes.derives_prod_snoc A l x hτ hm hUT he1 hD).derives

end Lists

/-! ### The two axioms at encodings -/

@[blueprint "uni:snoc-roperand-enclist"
  (statement := /-- The operands of the list of the encodings of $(\mathbf e,e)$ at the
    positions, from realizers on the positions of $(\mathbf e,e)$. -/)]
theorem roperand_encList (T : ArithTemplates) (es : List (Expr V)) (e : Expr V)
    {M e₀ D : ℕ} {τ : ℕ → PTK.Derivation V}
    (hτ : ∀ i : ℕ, i < es.length + 1 →
      ROperand hyps M e₀ D (enc T ((es ++ [e]).getD i (.const 0))).2 (τ i)) :
    ∀ (i : ℕ) (hi : i < (encList T es ++ [enc T e]).length),
      ROperand hyps M e₀ D ((encList T es ++ [enc T e]).get ⟨i, hi⟩).2 (τ i) := by
  intro i hi
  have hi' : i < es.length + 1 := by simpa [length_encList] using hi
  have hg : (encList T es ++ [enc T e]).get ⟨i, hi⟩ = enc T ((es ++ [e]).getD i (.const 0)) := by
    have h := Congr.get_encList T (es ++ [e]) i (by simpa [length_encList] using hi')
    simpa [encList_snoc] using h
  have h' := hτ i hi'
  rw [← hg] at h'
  exact h'

/-- The generator of `derives_sumSnoc`: `sumSnoc.gen` at the encodings. -/
@[blueprint "uni:snoc-derives-sumsnoc"
  (statement := /-- \emph{The recurrence of $\sum$ at encodings, as a generator.} Under the
    hypotheses of the library statement, with the realizers $\tau(i)$ of the canonicality of
    the encodings of the entries of $(\mathbf e,e)$ on the positions, the generator of the
    recurrence for lists at the encodings realizes
    $\mathsf{PTK}[D,\ \beta_I^{\mathrm r}(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}\bigl([\![\sum(\mathbf e,e)]\!],[\![\sum(\mathbf e)+e]\!]\bigr)$. -/)]
theorem Realizes.derives_sumSnoc [DecidableEq V] (A : ArithPackageGen) (es : List (Expr V))
    (e : Expr V) {T e₀ D : ℕ} {τ : ℕ → PTK.Derivation V}
    (hτ : ∀ i : ℕ, i < es.length + 1 →
      ROperand hyps T e₀ D (enc A.toArithTemplates ((es ++ [e]).getD i (.const 0))).2 (τ i))
    (hm : es.length + 1 ≤ T) (hUT : (enc A.toArithTemplates (.sum (es ++ [e]))).1 ≤ T)
    (he1 : 1 ≤ e₀) (hD : 2 * A.d₀ + e₀ + 4 ≤ D) :
    PTK.Realizes (sumSnoc.gen A (encList A.toArithTemplates es) (enc A.toArithTemplates e) τ)
      hyps D (boundR A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.sum (es ++ [e]))).2
        (enc A.toArithTemplates (.add (.sum es) e)).2]) := by
  have hUT' : maxWidth (encList A.toArithTemplates (es ++ [e])) +
      Nat.clog 2 ((encList A.toArithTemplates (es ++ [e])).length + 1) ≤ T := hUT
  rw [encList_snoc] at hUT'
  have key := Realizes.derives_sum_snoc A (encList A.toArithTemplates es)
    (enc A.toArithTemplates e) (roperand_encList _ es e hτ)
    (by rw [length_encList]; exact hm) hUT' he1 hD
  rw [← encList_snoc] at key
  exact key

@[blueprint "uni:snoc-derives-prodsnoc"
  (statement := /-- \emph{The recurrence of $\prod$ at encodings, as a generator} (as for
    $\sum$). -/)]
theorem Realizes.derives_prodSnoc [DecidableEq V] (A : ArithPackageGen) (es : List (Expr V))
    (e : Expr V) {T e₀ D : ℕ} {τ : ℕ → PTK.Derivation V}
    (hτ : ∀ i : ℕ, i < es.length + 1 →
      ROperand hyps T e₀ D (enc A.toArithTemplates ((es ++ [e]).getD i (.const 0))).2 (τ i))
    (hm : es.length + 1 ≤ T) (hUT : (enc A.toArithTemplates (.prod (es ++ [e]))).1 ≤ T)
    (he1 : 1 ≤ e₀) (hD : 2 * A.d₀ + e₀ + 4 ≤ D) :
    PTK.Realizes (prodSnoc.gen A (encList A.toArithTemplates es) (enc A.toArithTemplates e) τ)
      hyps D (boundR A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.prod (es ++ [e]))).2
        (enc A.toArithTemplates (.mul (.prod es) e)).2]) := by
  have hUT' : (encList A.toArithTemplates (es ++ [e])).length *
      maxWidth (encList A.toArithTemplates (es ++ [e])) + 1 ≤ T := hUT
  rw [encList_snoc] at hUT'
  have key := Realizes.derives_prod_snoc A (encList A.toArithTemplates es)
    (enc A.toArithTemplates e) (roperand_encList _ es e hτ)
    (by rw [length_encList]; exact hm) hUT' he1 hD
  rw [← encList_snoc] at key
  exact key

@[blueprint "uni:snoc-exists-roperand-enc"
  (statement := /-- Realizers on the positions of $(\mathbf e,e)$ for encodings that are
    operands. -/)]
theorem exists_roperand_enc (T : ArithTemplates) (es : List (Expr V)) (e : Expr V)
    {M e₀ D : ℕ} (hl : ∀ a ∈ es, Congr.Operand hyps M e₀ D (enc T a).2)
    (he : Congr.Operand hyps M e₀ D (enc T e).2) :
    ∃ τ : ℕ → PTK.Derivation V, ∀ i : ℕ, i < es.length + 1 →
      ROperand hyps M e₀ D (enc T ((es ++ [e]).getD i (.const 0))).2 (τ i) := by
  obtain ⟨τ, hτ⟩ := exists_roperand_fam (encList T (es ++ [e]))
    (EncSize.forall_encList _ _ _ fun a ha => by
      rcases List.mem_append.1 ha with h | h
      · exact hl a h
      · obtain rfl := List.mem_singleton.1 h
        exact he)
  refine ⟨τ, fun i hi => ?_⟩
  have hi' : i < (encList T (es ++ [e])).length := by simpa [length_encList] using hi
  have h := hτ i hi'
  rw [List.get_eq_getElem, Congr.get_encList] at h
  exact h

example [DecidableEq V] (A : ArithPackageGen) (es : List (Expr V)) (e : Expr V) {T e₀ D : ℕ}
    (hl : ∀ a ∈ es, Congr.Operand hyps T e₀ D (enc A.toArithTemplates a).2)
    (he : Congr.Operand hyps T e₀ D (enc A.toArithTemplates e).2) (hm : es.length + 1 ≤ T)
    (hUT : (enc A.toArithTemplates (.sum (es ++ [e]))).1 ≤ T) (he1 : 1 ≤ e₀)
    (hD : 2 * A.d₀ + e₀ + 4 ≤ D) :
    PTK.Derives hyps D (boundR A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.sum (es ++ [e]))).2
        (enc A.toArithTemplates (.add (.sum es) e)).2]) := by
  obtain ⟨τ, hτ⟩ := exists_roperand_enc _ es e hl he
  exact (Realizes.derives_sumSnoc A es e hτ hm hUT he1 hD).derives

example [DecidableEq V] (A : ArithPackageGen) (es : List (Expr V)) (e : Expr V) {T e₀ D : ℕ}
    (hl : ∀ a ∈ es, Congr.Operand hyps T e₀ D (enc A.toArithTemplates a).2)
    (he : Congr.Operand hyps T e₀ D (enc A.toArithTemplates e).2) (hm : es.length + 1 ≤ T)
    (hUT : (enc A.toArithTemplates (.prod (es ++ [e]))).1 ≤ T) (he1 : 1 ≤ e₀)
    (hD : 2 * A.d₀ + e₀ + 4 ≤ D) :
    PTK.Derives hyps D (boundR A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.prod (es ++ [e]))).2
        (enc A.toArithTemplates (.mul (.prod es) e)).2]) := by
  obtain ⟨τ, hτ⟩ := exists_roperand_enc _ es e hl he
  exact (Realizes.derives_prodSnoc A es e hτ hm hUT he1 hD).derives

/-! ### The recurrences compile, with generators -/

section Gen

variable [DecidableEq V] (A : ArithPackageGen) (c : ℕ)

/-- The generator of the compiled axiom `∑(es, e) = ∑ es + e` (the realizers on the positions;
the default expression `const 0` is never read: the positions are below the length). -/
@[blueprint "uni:snoc-sum-gen"
  (statement := /-- The generator of the compiled axiom $\Rightarrow\sum(\mathbf e,e)=
    \sum\mathbf e+e$: the generator of the recurrence for lists at the encodings at depth $c$,
    with the generators of the canonicality of the encodings of the entries of
    $(\mathbf e,e)$. -/)]
def snocSum.gen (es : List (FExpr V)) (e : FExpr V) : PTK.Derivation V :=
  sumSnoc.gen A (es.map (encNT A.toArithTemplates c)) (encNT A.toArithTemplates c e)
    fun i => Can.canGen A c ((es ++ [e]).getD i (.const 0))

/-- The generator of the compiled axiom `∏(es, e) = ∏ es · e`. -/
@[blueprint "uni:snoc-prod-gen"
  (statement := /-- The generator of the compiled axiom $\Rightarrow\prod(\mathbf e,e)=
    \prod\mathbf e\cdot e$ (as for $\sum$). -/)]
def snocProd.gen (es : List (FExpr V)) (e : FExpr V) : PTK.Derivation V :=
  prodSnoc.gen A (es.map (encNT A.toArithTemplates c)) (encNT A.toArithTemplates c e)
    fun i => Can.canGen A c ((es ++ [e]).getD i (.const 0))

end Gen

@[blueprint "uni:snoc-fo-facts"
  (statement := /-- For an axiom $\sum(\mathbf e,e)=\sum(\mathbf e)+e$ or
    $\prod(\mathbf e,e)=\prod(\mathbf e)\cdot e$ on first-order data of operation depth
    $\le k+1$ and cost $\le n$: every entry of $(\mathbf e,e)$ has operation depth $\le k$ and
    size $\le n$, and the entries of $(\mathbf e,e)$ read at the positions are the
    translations of the first-order entries. -/)]
theorem fo_facts (es : List (FExpr V)) (e : FExpr V) {k n : ℕ}
    (hes : Expr.opDepthList (FExpr.toExprList es) + 2 ≤ k + 1) (he : e.toExpr.opDepth + 1 ≤ k + 1)
    (hsz : Expr.sizeList (FExpr.toExprList es) + e.toExpr.size ≤ n) :
    (∀ a ∈ es ++ [e], a.opDepth ≤ k ∧ a.size ≤ n) ∧
      FExpr.toExprList es ++ [e.toExpr] = FExpr.toExprList (es ++ [e]) := by
  refine ⟨fun a ha => ?_, by simp [FExpr.toExprList_eq_map]⟩
  rcases List.mem_append.1 ha with h | h
  · have hmem : a.toExpr ∈ FExpr.toExprList es := by
      rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem h
    have h1 := Expr.opDepthList_le_iff.1 le_rfl _ hmem
    have h2 := Expr.size_le_sizeList hmem
    rw [FExpr.opDepth_toExpr] at h1
    rw [FExpr.size_toExpr] at h2
    omega
  · obtain rfl := List.mem_singleton.1 h
    rw [FExpr.opDepth_toExpr] at he
    rw [FExpr.size_toExpr] at hsz
    omega

/-- **The recurrences compile, with generators** (the realized form of `Cert.compile_snoc` for
first-order axioms with full tables). -/
@[blueprint "uni:compile-snoc-realized"
  (statement := /-- \emph{(I) compiles, with generators.} For every arithmetic package with law
    generators and every $c$ there is $K$ such that for every recurrence
    $\sum(\mathbf e,e)=\sum(\mathbf e)+e$, $\prod(\mathbf e,e)=\prod(\mathbf e)\cdot e$ on
    first-order data with full tables, of depth $\le c$, the generator of this file realizes the
    compiled sequent $[\![J]\!]$ with depth $D(d_0,c)$ and size $K\cdot\mathrm{cost}^K$ (the
    constant absorbs the factor $3$ of the flat congruence generator). -/)]
theorem compile_snoc_realized (A : ArithPackageGen) (c : ℕ) : ∃ K : ℕ,
    ∀ (V : Type u) [DecidableEq V],
    (∀ (es : List (FExpr V)) (e : FExpr V), (FAxiom.sumSnoc es e).full = true →
      (FAxiom.sumSnoc es e).judgement.depth ≤ c →
      PTK.Realizes (snocSum.gen A c es e) ∅ (compileDepth A.d₀ c)
        (K * (FAxiom.sumSnoc es e).cost ^ K)
        (encJ A.toArithTemplates (FAxiom.sumSnoc es e).judgement.toJ)) ∧
    (∀ (es : List (FExpr V)) (e : FExpr V), (FAxiom.prodSnoc es e).full = true →
      (FAxiom.prodSnoc es e).judgement.depth ≤ c →
      PTK.Realizes (snocProd.gen A c es e) ∅ (compileDepth A.d₀ c)
        (K * (FAxiom.prodSnoc es e).cost ^ K)
        (encJ A.toArithTemplates (FAxiom.prodSnoc es e).judgement.toJ)) := by
  /-- Step 0 (constants), as in the library: $Q$ for the encodings with the realizers
  `Can.canGen A c` (`Congr.Realizes.exists\_operand`), $K_2$ for $\beta_I^{\mathrm r}$. -/
  obtain ⟨Q, hQ1, hQ⟩ := Congr.Realizes.exists_operand A c
  obtain ⟨K₂, hK₂⟩ := polyBdd_boundR A.c₀
  refine ⟨K₂ * Q ^ K₂ + Q * K₂, fun V _ => ⟨?_, ?_⟩⟩
  · /-- Step 1 ($\sum$): the library's proof, with the realizers of the operands. -/
    intro es e hf hc
    have hfull : ∀ a ∈ es ++ [e], a.full = true := by
      have hf' : (∀ x ∈ es, x.full = true) ∧ e.full = true := by
        simpa [FAxiom.full, FAxiom.judgement, FJudgement.full, FAtom.full, FExpr.full,
          FExpr.fullList_eq_all] using hf
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hf'.1 a h
      · obtain rfl := List.mem_singleton.1 h
        exact hf'.2
    have hJ : (FAxiom.sumSnoc es e).judgement.toJ =
        (Axiom.sumSnoc (FExpr.toExprList es) e.toExpr).judgement :=
      (FAxiom.judgement_toAxiom _ rfl).symm
    have hC : (FAxiom.sumSnoc es e).cost = (Axiom.sumSnoc (FExpr.toExprList es) e.toExpr).cost :=
      (FAxiom.cost_toAxiom _ rfl).symm
    rw [← FJudgement.depth_toJ, hJ] at hc
    rw [hJ, hC]
    obtain ⟨hes, he, hS⟩ := opDepth_of_sumSnoc hc
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost := size_le_cost_sumSnoc (FExpr.toExprList es) e.toExpr
    generalize (Axiom.sumSnoc (FExpr.toExprList es) e.toExpr).cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hnT : n ≤ Q * n ^ Q :=
      (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hQ1)
    obtain ⟨hd1, hd2, hd3⟩ := depth_arith A.d₀ k
    obtain ⟨hop, hL⟩ := fo_facts es e (n := n) hes he (by omega)
    have hSt : (FExpr.sum (es ++ [e])).toExpr = Expr.sum (FExpr.toExprList es ++ [e.toExpr]) := by
      rw [hL]; rfl
    have opS := hQ V (FExpr.sum (es ++ [e])) (k + 1) n (compileDepth A.d₀ (k + 1))
      (by
        simp only [FExpr.full, FExpr.fullList_eq_all, List.all_append, List.all_eq_true,
          List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨fun a ha => hfull a (List.mem_append_left _ ha), hfull e (by simp)⟩)
      (by rw [← FExpr.opDepth_toExpr, hSt]; exact hS) le_rfl
      (by rw [← FExpr.size_toExpr, hSt]; omega) hd2
    have hw := opS.width_le
    rw [hSt] at hw
    have hlen := Expr.length_le_sizeList (FExpr.toExprList es)
    have hτ : ∀ i : ℕ, i < (FExpr.toExprList es).length + 1 →
        ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
          (compileDepth A.d₀ (k + 1))
          (enc A.toArithTemplates ((FExpr.toExprList es ++ [e.toExpr]).getD i (.const 0))).2
          (Can.canGen A (k + 1) ((es ++ [e]).getD i (.const 0))) := fun i hi => by
      have hi' : i < (es ++ [e]).length := by simpa [FExpr.length_toExprList] using hi
      have ha : (es ++ [e]).getD i (.const 0) ∈ es ++ [e] := by
        rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
      rw [hL, Congr.getD_toExprList _ i hi']
      exact hQ V _ k n _ (hfull _ ha) (hop _ ha).1 (by omega) (hop _ ha).2 hd3
    rw [snocSum.gen, Congr.map_encNT_eq _ _ es fun a ha =>
        ((hop a (List.mem_append_left _ ha)).1).trans (Nat.le_succ k),
      encNT_eq _ _ e (((hop e (by simp)).1).trans (Nat.le_succ k))]
    have key := Realizes.derives_sumSnoc A (FExpr.toExprList es) e.toExpr hτ (by omega)
      (by omega) (by omega) hd1
    exact key.mono_bounds le_rfl (Order.le_of_polyBdd hn1 (hK₂ _ hT1))
  · /-- Step 2 ($\prod$): the same. -/
    intro es e hf hc
    have hfull : ∀ a ∈ es ++ [e], a.full = true := by
      have hf' : (∀ x ∈ es, x.full = true) ∧ e.full = true := by
        simpa [FAxiom.full, FAxiom.judgement, FJudgement.full, FAtom.full, FExpr.full,
          FExpr.fullList_eq_all] using hf
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hf'.1 a h
      · obtain rfl := List.mem_singleton.1 h
        exact hf'.2
    have hJ : (FAxiom.prodSnoc es e).judgement.toJ =
        (Axiom.prodSnoc (FExpr.toExprList es) e.toExpr).judgement :=
      (FAxiom.judgement_toAxiom _ rfl).symm
    have hC : (FAxiom.prodSnoc es e).cost = (Axiom.prodSnoc (FExpr.toExprList es) e.toExpr).cost :=
      (FAxiom.cost_toAxiom _ rfl).symm
    rw [← FJudgement.depth_toJ, hJ] at hc
    rw [hJ, hC]
    obtain ⟨hes, he, hS⟩ := opDepth_of_prodSnoc hc
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost := size_le_cost_prodSnoc (FExpr.toExprList es) e.toExpr
    generalize (Axiom.prodSnoc (FExpr.toExprList es) e.toExpr).cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hnT : n ≤ Q * n ^ Q :=
      (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hQ1)
    obtain ⟨hd1, hd2, hd3⟩ := depth_arith A.d₀ k
    obtain ⟨hop, hL⟩ := fo_facts es e (n := n) hes he (by omega)
    have hSt : (FExpr.prod (es ++ [e])).toExpr = Expr.prod (FExpr.toExprList es ++ [e.toExpr]) := by
      rw [hL]; rfl
    have opS := hQ V (FExpr.prod (es ++ [e])) (k + 1) n (compileDepth A.d₀ (k + 1))
      (by
        simp only [FExpr.full, FExpr.fullList_eq_all, List.all_append, List.all_eq_true,
          List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨fun a ha => hfull a (List.mem_append_left _ ha), hfull e (by simp)⟩)
      (by rw [← FExpr.opDepth_toExpr, hSt]; exact hS) le_rfl
      (by rw [← FExpr.size_toExpr, hSt]; omega) hd2
    have hw := opS.width_le
    rw [hSt] at hw
    have hlen := Expr.length_le_sizeList (FExpr.toExprList es)
    have hτ : ∀ i : ℕ, i < (FExpr.toExprList es).length + 1 →
        ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
          (compileDepth A.d₀ (k + 1))
          (enc A.toArithTemplates ((FExpr.toExprList es ++ [e.toExpr]).getD i (.const 0))).2
          (Can.canGen A (k + 1) ((es ++ [e]).getD i (.const 0))) := fun i hi => by
      have hi' : i < (es ++ [e]).length := by simpa [FExpr.length_toExprList] using hi
      have ha : (es ++ [e]).getD i (.const 0) ∈ es ++ [e] := by
        rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
      rw [hL, Congr.getD_toExprList _ i hi']
      exact hQ V _ k n _ (hfull _ ha) (hop _ ha).1 (by omega) (hop _ ha).2 hd3
    rw [snocProd.gen, Congr.map_encNT_eq _ _ es fun a ha =>
        ((hop a (List.mem_append_left _ ha)).1).trans (Nat.le_succ k),
      encNT_eq _ _ e (((hop e (by simp)).1).trans (Nat.le_succ k))]
    have key := Realizes.derives_prodSnoc A (FExpr.toExprList es) e.toExpr hτ (by omega)
      (by omega) (by omega) hd1
    exact key.mono_bounds le_rfl (Order.le_of_polyBdd hn1 (hK₂ _ hT1))

open ArithImpl in
/-- **The recurrences compile, with generators, for the constructed package**: the compiled
sequents are the first-order encodings `encJN c` of the judgements. -/
@[blueprint "uni:compile-snoc-fo"
  (statement := /-- \emph{(I) compiles uniformly.} For every $c$ there is $K$ such that for
    every recurrence $\sum(\mathbf e,e)=\sum(\mathbf e)+e$, $\prod(\mathbf e,e)=
    \prod(\mathbf e)\cdot e$ on first-order data with full tables, of depth $\le c$, the
    generator at the constructed package with law generators realizes the first-order encoding
    of its judgement with depth $D(d_0,c)$ and size $K\cdot\mathrm{cost}^K$. -/)]
theorem compile_snoc_fo (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V],
    (∀ (es : List (FExpr V)) (e : FExpr V), (FAxiom.sumSnoc es e).full = true →
      (FAxiom.sumSnoc es e).judgement.depth ≤ c →
      PTK.Realizes (snocSum.gen arithPackageGen c es e) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.sumSnoc es e).cost ^ K) (encJN c (FAxiom.sumSnoc es e).judgement)) ∧
    (∀ (es : List (FExpr V)) (e : FExpr V), (FAxiom.prodSnoc es e).full = true →
      (FAxiom.prodSnoc es e).judgement.depth ≤ c →
      PTK.Realizes (snocProd.gen arithPackageGen c es e) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.prodSnoc es e).cost ^ K) (encJN c (FAxiom.prodSnoc es e).judgement)) := by
  obtain ⟨K, hK⟩ := compile_snoc_realized arithPackageGen c
  have hT : Tpl = arithPackageGen.toArithTemplates := by
    rw [tpl_eq, arithPackageGen_templates]
  refine ⟨K, fun V _ => ⟨fun es e hf hc => ?_, fun es e hf hc => ?_⟩⟩
  · rw [encJN_eq hc, hT, ← arithPackageGen_d₀]
    exact (hK V).1 es e hf hc
  · rw [encJN_eq hc, hT, ← arithPackageGen_d₀]
    exact (hK V).2 es e hf hc

open ArithImpl in
/-- The library's form: the translated recurrences compile, for the constructed arithmetic
package; the derivations are the ones of the generators. -/
@[blueprint "uni:compile-snoc-fo-axiom"
  (statement := /-- For every $c$ there is $K$ such that the recurrences on first-order data
    with full tables, translated to the certified calculus, compile with constant $K$ for the
    constructed arithmetic package (the form of the library's Lemma). -/)]
theorem compile_snoc_fo_compiles (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V]
    (es : List (FExpr V)) (e : FExpr V),
    ((FAxiom.sumSnoc es e).full = true →
      AxiomCompiles arithPackage c K ((FAxiom.sumSnoc es e).toAxiom rfl)) ∧
    ((FAxiom.prodSnoc es e).full = true →
      AxiomCompiles arithPackage c K ((FAxiom.prodSnoc es e).toAxiom rfl)) := by
  obtain ⟨K, hK⟩ := compile_snoc_fo c
  refine ⟨K, fun V _ es e => ?_⟩
  have key : ∀ (f : FAxiom V) (hf : f.ok = true) {π : PTK.Derivation V},
      (f.judgement.depth ≤ c → PTK.Realizes π ∅ (compileDepth arithPackage.d₀ c)
        (K * f.cost ^ K) (encJN c f.judgement)) →
      AxiomCompiles arithPackage c K (f.toAxiom hf) := by
    intro f hf π h hc
    rw [FAxiom.judgement_toAxiom] at hc ⊢
    rw [FJudgement.depth_toJ] at hc
    rw [FAxiom.cost_toAxiom, ← tpl_eq, ← encJN_eq (k := c) hc]
    exact (h hc).derives
  exact ⟨fun hf => key _ rfl ((hK V).1 es e hf), fun hf => key _ rfl ((hK V).2 es e hf)⟩

@[blueprint "uni:snoc-toexprlist-ofexprlist"
  (statement := /-- The translation of the first-order form of a list of expressions has the
    same encodings, the same total size and the same operation depth as the list. -/)]
theorem toExprList_ofExprList_facts (T : ArithTemplates) (es : List (Expr V)) :
    (FExpr.toExprList (ofExprList es)).map (enc T) = es.map (enc T) ∧
    Expr.sizeList (FExpr.toExprList (ofExprList es)) = Expr.sizeList es ∧
    Expr.opDepthList (FExpr.toExprList (ofExprList es)) = Expr.opDepthList es := by
  induction es with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a es ih =>
    simp only [ofExprList, FExpr.toExprList, List.map_cons, Expr.sizeList, Expr.opDepthList,
      enc_toExpr_ofExpr, FExpr.size_toExpr, size_ofExpr, FExpr.opDepth_toExpr, opDepth_ofExpr,
      ih.1, ih.2.1, ih.2.2]
    exact ⟨trivial, trivial, trivial⟩

/-- `Cert.compile_snoc` recovered, for the package of a package with law generators, through the
first-order form `ofExpr` (full by construction; the same encodings, sizes and operation
depths). -/
example (A : ArithPackageGen) : type_of% (@compile_snoc.{u} A.toArithPackage) := by
  intro c
  obtain ⟨K, hK⟩ := compile_snoc_realized A c
  refine ⟨K, fun V es e => ?_⟩
  classical
  obtain ⟨h₁, h₂⟩ := hK V
  have hL : FExpr.toExprList (ofExprList es) ++ [(ofExpr e).toExpr] =
      FExpr.toExprList (ofExprList (es ++ [e])) := by
    simp [ofExprList_eq_map, FExpr.toExprList_eq_map]
  obtain ⟨hm, hs, hd⟩ := toExprList_ofExprList_facts A.toArithTemplates es
  obtain ⟨hm', hs', hd'⟩ := toExprList_ofExprList_facts A.toArithTemplates (es ++ [e])
  have he := enc_toExpr_ofExpr A.toArithTemplates e
  have hes : (ofExpr e).toExpr.size = e.size := by rw [FExpr.size_toExpr, size_ofExpr]
  have hed : (ofExpr e).toExpr.opDepth = e.opDepth := by
    rw [FExpr.opDepth_toExpr, opDepth_ofExpr]
  have hfull : ∀ a ∈ ofExprList es, a.full = true := fun a ha => by
    obtain ⟨x, -, rfl⟩ := Can.mem_ofExprList ha
    exact FExpr.full_ofExpr x
  have hf₁ : (FAxiom.sumSnoc (ofExprList es) (ofExpr e)).full = true := by
    simpa [FAxiom.full, FAxiom.judgement, FJudgement.full, FAtom.full, FExpr.full,
      FExpr.fullList_eq_all] using ⟨hfull, FExpr.full_ofExpr e⟩
  have hf₂ : (FAxiom.prodSnoc (ofExprList es) (ofExpr e)).full = true := by
    simpa [FAxiom.full, FAxiom.judgement, FJudgement.full, FAtom.full, FExpr.full,
      FExpr.fullList_eq_all] using ⟨hfull, FExpr.full_ofExpr e⟩
  have hadd : ∀ a b : Expr V, enc A.toArithTemplates (.add a b) =
      ⟨_, A.toArithTemplates.addPad (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2⟩ :=
    fun _ _ => rfl
  have hmul : ∀ a b : Expr V, enc A.toArithTemplates (.mul a b) =
      ⟨_, A.toArithTemplates.mulPad (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2⟩ :=
    fun _ _ => rfl
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have h := h₁ _ _ hf₁ (by
      rw [← FJudgement.depth_toJ, ← FAxiom.judgement_toAxiom _ rfl]
      simp only [FAxiom.toAxiom, Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth, hL, hd, hd', hed] at hc ⊢
      exact hc)
    rw [← FAxiom.judgement_toAxiom _ rfl, ← FAxiom.cost_toAxiom _ rfl] at h
    simp only [FAxiom.toAxiom, Axiom.cost, Axiom.judgement, Judgement.weight_mk,
      Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size, hL, hs, hs', hes, encJ,
      List.map_cons, List.map_nil, encAtom] at h ⊢
    have k1 : enc A.toArithTemplates (.sum (FExpr.toExprList (ofExprList (es ++ [e])))) =
        enc A.toArithTemplates (.sum (es ++ [e])) := by rw [enc_sum_eq, enc_sum_eq, hm']
    have k2 : enc A.toArithTemplates (.add (.sum (FExpr.toExprList (ofExprList es)))
        (ofExpr e).toExpr) = enc A.toArithTemplates (.add (.sum es) e) := by
      rw [hadd, hadd, enc_sum_eq, enc_sum_eq, hm, he]
    rw [k1, k2] at h
    exact h.derives
  · have h := h₂ _ _ hf₂ (by
      rw [← FJudgement.depth_toJ, ← FAxiom.judgement_toAxiom _ rfl]
      simp only [FAxiom.toAxiom, Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth, hL, hd, hd', hed] at hc ⊢
      exact hc)
    rw [← FAxiom.judgement_toAxiom _ rfl, ← FAxiom.cost_toAxiom _ rfl] at h
    simp only [FAxiom.toAxiom, Axiom.cost, Axiom.judgement, Judgement.weight_mk,
      Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size, hL, hs, hs', hes, encJ,
      List.map_cons, List.map_nil, encAtom] at h ⊢
    have k1 : enc A.toArithTemplates (.prod (FExpr.toExprList (ofExprList (es ++ [e])))) =
        enc A.toArithTemplates (.prod (es ++ [e])) := by rw [enc_prod_eq, enc_prod_eq, hm']
    have k2 : enc A.toArithTemplates (.mul (.prod (FExpr.toExprList (ofExprList es)))
        (ofExpr e).toExpr) = enc A.toArithTemplates (.mul (.prod es) e) := by
      rw [hmul, hmul, enc_prod_eq, enc_prod_eq, hm, he]
    rw [k1, k2] at h
    exact h.derives

end Snoc

end Cert

end TC0SubExp
