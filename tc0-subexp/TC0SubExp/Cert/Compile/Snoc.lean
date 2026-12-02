import TC0SubExp.Cert.Compile.Congr
import TC0SubExp.Cert.Compile.Order

/-!
# Compile: the recurrences (I4)

`compile_snoc`.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.

## The proof

Let `l` be the list of the encodings of `es`, `x` the encoding of `e`, `m` the length of `l`,
`W` the common width of `l` and `U ≥ W` the common width of `l ++ [x]`.

1. *The law* (`Snoc.eqFormula_sumOf_succ`): the recurrence `sumSuccLaw m U` of the package,
   instantiated at the `m + 1` operands padded to the width `U` (they are provably canonical),
   gives `⟹ Eq(Sum_{m+1,U}(pad_U l, pad_U x), Add(Sum_{m,U}(pad_U l), pad_U x))`. The left
   side is the encoding of `∑(es, e)` by definition, up to the index type
   `Fin (l ++ [x]).length` instead of `Fin (m + 1)` (`Snoc.derives_sumOf_cast`); the law
   indexes the new operand last (`Fin.last m`) and the old ones by `Fin.castSucc`, as the
   axiom appends `e` at the end.
2. *Congruence across widths* (`Congr.eqFormula_addPad_congr`): the encoding of
   `∑(es) + e` is `Add(Sum_{m,W}(pad_W l), x)`, and
   `⟹ Eq(Sum_{m,W}(pad_W l), Sum_{m,U}(pad_U l))` (`Congr.eqFormula_sumOf_list_resize`),
   `⟹ Eq(x, pad_U x)` (`Congr.eqFormula_resize_self`). The four operands of the two additions
   are provably canonical (`Snoc.operand_sumOf`: the canonicality law of `Sum`).
3. Symmetry and transitivity of the equality formula.

No base case is needed for `es = []`: the law for `m = 0` reads
`Sum_{1,U}(x) ≐ Add(Sum_{0,U}(), x)`, and `Sum_{0,U}() = Sum_{0,1}()` is the padding law.

The same for products with `prodSuccLaw`, `Mul` and `Prod`. The sizes of the two templates
obey the same bounds, so that one size bound `Snoc.bound A.c₀ T` serves both; it is
polynomially bounded (`Snoc.polyBdd_bound`).

The helpers of the corollary `Cert.compile_eqSeqs` (`Snoc.weight_le_cost`,
`Snoc.eqSeqs_of_eqFormula_nil`) are in `TC0SubExp.Cert.Compile`, next to the corollary.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

namespace Snoc

open _root_.TC0SubExp.Cert.Order (PolyBdd)

variable {V : Type u} {hyps : Set (Sequent V)}

/-! ### Sizes -/

/-- A bound for the size of `Sum_{m,U}` and `Prod_{m,U}` at padded operands, and for the size
of the derivation of an instance of a law at padded operands. -/
@[blueprint "def:cert-snoc-opsize"
  (statement := /-- $\omega(c_0,T):=4T^2+c_0(2T)^{c_0}\cdot4T$: if $m\le T$ operands of size
    $\le T$ with derivations of size $\le T$ of their canonicality sequents are padded to a
    width $U\le T$ (size $\le4T$ each), then $\mathsf{Sum}_{m,U}$ and $\mathsf{Prod}_{m,U}$ at
    these operands have size $\le\omega$, their canonicality sequents have derivations of size
    $\le\omega$, and so has every sequent of an instance of a recurrence law. -/)]
def opSize (c₀ T : ℕ) : ℕ := T * (4 * T) + c₀ * (2 * T) ^ c₀ * (4 * T)

/-- A bound for the sizes of the interfaces of the two sides of the recurrences. -/
@[blueprint "def:cert-snoc-ifsize"
  (statement := /-- $\nu(c_0,T):=c_0(2T)^{c_0}\,\omega(c_0,T)$: a bound for the sizes of
    $\mathsf{Sum}_{m+1,U}(\vec x)$, of $\mathsf{Add}(\mathsf{Sum}_{m,U}(\vec x),x_m)$ and of
    the encoding of $\sum(\mathbf e)+e$ (and the same for products). -/)]
def ifSize (c₀ T : ℕ) : ℕ := c₀ * (2 * T) ^ c₀ * opSize c₀ T

/-- The size of the derivation of the instance of a recurrence law as an equality formula. -/
@[blueprint "def:cert-snoc-lawsize"
  (statement := /-- $\lambda'(c_0,T):=2\nu\,(2\omega+16\nu+23)$ with $\nu=\nu(c_0,T)$,
    $\omega=\omega(c_0,T)$: the size of the derivation of the equality formula of an instance
    of a recurrence law. -/)]
def lawSize (c₀ T : ℕ) : ℕ := 2 * ifSize c₀ T * (2 * opSize c₀ T + 16 * ifSize c₀ T + 23)

/-- The operand bound at which the congruence of `Add` and `Mul` is applied. -/
@[blueprint "def:cert-snoc-congrt"
  (statement := /-- $\tau(c_0,T):=\beta'(c_0,T)+39(3T)^2+\omega(c_0,T)$: a common bound for
    the sizes of the four operands of the two outer additions (multiplications), for the
    derivations of their canonicality sequents and for the derivations of their equalities
    ($\beta'$ is the bound of the congruence lemmas). -/)]
def congrT (c₀ T : ℕ) : ℕ := Congr.bound c₀ T + 39 * (3 * T) ^ 2 + opSize c₀ T

/-- The size bound of the compiled recurrences: `T` bounds the sizes of the encodings of the
operands, their number, the width of the encoding of the long sum (product) and the sizes of
the derivations of the canonicality sequents. -/
@[blueprint "def:cert-snoc-bound"
  (statement := /-- $\beta_I(c_0,T):=\lambda'(c_0,T)+\beta'(c_0,\tau(c_0,T))
    +201\,(2\nu+1)^3+438\,(3\nu+1)^3$ with $\nu=\nu(c_0,T)$: the instance of the law, the
    congruence of the outer operation, one symmetry and one transitivity. -/)]
def bound (c₀ T : ℕ) : ℕ :=
  lawSize c₀ T + (Congr.bound c₀ (congrT c₀ T) + 201 * (2 * ifSize c₀ T + 1) ^ 3) +
    438 * (3 * ifSize c₀ T + 1) ^ 3

@[blueprint "aux:cert-snoc-polybdd-tmpl"
  (statement := /-- $T\mapsto c_0(2T)^{c_0}$ is polynomially bounded. -/)]
theorem polyBdd_tmpl (c₀ : ℕ) : PolyBdd fun T => c₀ * (2 * T) ^ c₀ :=
  (PolyBdd.const c₀).mul (((PolyBdd.const 2).mul PolyBdd.id).pow c₀)

@[blueprint "aux:cert-snoc-polybdd-opsize"
  (statement := /-- $T\mapsto\omega(c_0,T)$ is polynomially bounded. -/)]
theorem polyBdd_opSize (c₀ : ℕ) : PolyBdd fun T => opSize c₀ T :=
  (PolyBdd.id.mul ((PolyBdd.const 4).mul PolyBdd.id)).add
    ((polyBdd_tmpl c₀).mul ((PolyBdd.const 4).mul PolyBdd.id))

@[blueprint "aux:cert-snoc-polybdd-ifsize"
  (statement := /-- $T\mapsto\nu(c_0,T)$ is polynomially bounded. -/)]
theorem polyBdd_ifSize (c₀ : ℕ) : PolyBdd fun T => ifSize c₀ T :=
  (polyBdd_tmpl c₀).mul (polyBdd_opSize c₀)

@[blueprint "aux:cert-snoc-polybdd-lawsize"
  (statement := /-- $T\mapsto\lambda'(c_0,T)$ is polynomially bounded. -/)]
theorem polyBdd_lawSize (c₀ : ℕ) : PolyBdd fun T => lawSize c₀ T :=
  ((PolyBdd.const 2).mul (polyBdd_ifSize c₀)).mul
    ((((PolyBdd.const 2).mul (polyBdd_opSize c₀)).add
      ((PolyBdd.const 16).mul (polyBdd_ifSize c₀))).add (PolyBdd.const 23))

@[blueprint "aux:cert-snoc-polybdd-congr-bound"
  (statement := /-- If $f$ is polynomially bounded then so is $R\mapsto\beta'(c_0,f(R))$,
    where $\beta'(c_0,T)=5\cdot10^{14}(c_0(2T)^{c_0}T)^{27}$ is the bound of the congruence
    lemmas. -/)]
theorem polyBdd_congrBound (c₀ : ℕ) {f : ℕ → ℕ} (hf : PolyBdd f) :
    PolyBdd fun R => Congr.bound c₀ (f R) :=
  (PolyBdd.const (5 * 10 ^ 14)).mul
    ((((PolyBdd.const c₀).mul (((PolyBdd.const 2).mul hf).pow c₀)).mul hf).pow 27)

@[blueprint "aux:cert-snoc-polybdd-congrt"
  (statement := /-- $T\mapsto\tau(c_0,T)$ is polynomially bounded. -/)]
theorem polyBdd_congrT (c₀ : ℕ) : PolyBdd fun T => congrT c₀ T :=
  ((polyBdd_congrBound c₀ PolyBdd.id).add
    ((PolyBdd.const 39).mul (((PolyBdd.const 3).mul PolyBdd.id).pow 2))).add (polyBdd_opSize c₀)

@[blueprint "aux:cert-snoc-polybdd-bound"
  (statement := /-- For every $c_0$ the function $T\mapsto\beta_I(c_0,T)$ is polynomially
    bounded (it is built from $T$ and constants by sums, products and powers). -/)]
theorem polyBdd_bound (c₀ : ℕ) : PolyBdd fun T => bound c₀ T :=
  ((polyBdd_lawSize c₀).add ((polyBdd_congrBound c₀ (polyBdd_congrT c₀)).add
    ((PolyBdd.const 201).mul
      ((((PolyBdd.const 2).mul (polyBdd_ifSize c₀)).add (PolyBdd.const 1)).pow 3)))).add
    ((PolyBdd.const 438).mul
      ((((PolyBdd.const 3).mul (polyBdd_ifSize c₀)).add (PolyBdd.const 1)).pow 3))

@[blueprint "aux:cert-snoc-tmpl-le"
  (statement := /-- For $a\le2T$: $c_0a^{c_0}\le c_0(2T)^{c_0}$. -/)]
theorem tmpl_le {c₀ a T : ℕ} (h : a ≤ 2 * T) : c₀ * a ^ c₀ ≤ c₀ * (2 * T) ^ c₀ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

@[blueprint "aux:cert-snoc-four-le-opsize"
  (statement := /-- For $T\ge1$: $4T\le\omega(c_0,T)$. -/)]
theorem four_mul_le_opSize (c₀ : ℕ) {T : ℕ} (hT : 1 ≤ T) : 4 * T ≤ opSize c₀ T :=
  (Nat.le_mul_of_pos_left _ hT).trans (Nat.le_add_right _ _)

/-! ### Operands -/

@[blueprint "aux:cert-snoc-operand-resize"
  (statement := /-- If the $B$-interface $x$ is an operand with the bounds $(T,e,D)$,
    $B\le U\le T$ and $e,D\ge1$, then $\mathrm{pad}_U(x)$ is an operand with the bounds
    $(4T,e,D)$. -/)]
theorem operand_resize {B : ℕ} {x : Interface V B} {T e D U : ℕ}
    (h : Congr.Operand hyps T e D x) (hBU : B ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : 1 ≤ D) :
    Congr.Operand hyps (4 * T) e D (resize x U) :=
  (h.resize hBU he1 hD).mono (by have := h.width_le; omega) le_rfl le_rfl

variable (A : ArithPackage)

@[blueprint "aux:cert-snoc-operand-sumof"
  (statement := /-- \emph{$\mathsf{Sum}$ at padded operands is an operand.} Let $l$ be a list
    of $m\le T$ operands with the bounds $(T,e,D)$ ($T,e\ge1$, $D\ge d_0+e$) of common width
    $W\le U\le T$. Then $\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x)$ is an operand with the
    bounds $(\omega(c_0,T),\ d_0+e,\ D)$ (the canonicality law of $\mathsf{Sum}$). -/)]
theorem operand_sumOf (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2) (hT1 : 1 ≤ T) (hm : l.length ≤ T)
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.Operand hyps (opSize A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 U) := by
  obtain ⟨hW1, hWle, -⟩ := Can.maxWidth_bounds l
  have hU1 : 1 ≤ U := hW1.trans hWU
  have hop : ∀ t : Fin l.length, Congr.Operand hyps (4 * T) e D (resize (l.get t).2 U) :=
    fun t => operand_resize (hl _ (List.get_mem l t))
      ((hWle _ (List.get_mem l t)).trans hWU) hUT he1 (by omega)
  have hS := tmpl_le (c₀ := A.c₀) (show l.length + U ≤ 2 * T by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine (EncSize.size_sumOf_le A hU1 _ (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hop t).1).trans ?_
    rw [opSize]
    exact le_trans (Nat.mul_le_mul_right _ hS) (Nat.le_add_left _ _)
  · exact EncSize.depth_sumOf_le A hU1 _ e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hop t).2.1
  · refine (A.derives_canSeq_sumOf hU1 _ (t := fun _ => 4 * T) (fun t => (hop t).1) (by omega)
      (fun t => (hop t).2.1) hD fun t => (hop t).2.2).mono_bounds le_rfl ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, opSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hS)

@[blueprint "aux:cert-snoc-operand-prodof"
  (statement := /-- \emph{$\mathsf{Prod}$ at padded operands is an operand.} Let $l$ be a list
    of $m\le T$ operands with the bounds $(T,e,D)$ ($T,e\ge1$, $D\ge d_0+e$) of common width
    $W\le U\le T$. Then $\mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x)$ is an operand with the
    bounds $(\omega(c_0,T),\ d_0+e,\ D)$ (the canonicality law of $\mathsf{Prod}$). -/)]
theorem operand_prodOf (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2) (hT1 : 1 ≤ T) (hm : l.length ≤ T)
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.Operand hyps (opSize A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 U) := by
  obtain ⟨hW1, hWle, -⟩ := Can.maxWidth_bounds l
  have hU1 : 1 ≤ U := hW1.trans hWU
  have hop : ∀ t : Fin l.length, Congr.Operand hyps (4 * T) e D (resize (l.get t).2 U) :=
    fun t => operand_resize (hl _ (List.get_mem l t))
      ((hWle _ (List.get_mem l t)).trans hWU) hUT he1 (by omega)
  have hS := tmpl_le (c₀ := A.c₀) (show l.length + U ≤ 2 * T by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine (EncSize.size_prodOf_le A hU1 _ (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hop t).1).trans ?_
    rw [opSize]
    exact le_trans (Nat.mul_le_mul_right _ hS) (Nat.le_add_left _ _)
  · exact EncSize.depth_prodOf_le A hU1 _ e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hop t).2.1
  · refine (A.derives_canSeq_prodOf hU1 _ (t := fun _ => 4 * T) (fun t => (hop t).1) (by omega)
      (fun t => (hop t).2.1) hD fun t => (hop t).2.2).mono_bounds le_rfl ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, opSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hS)

/-! ### The recurrence of `Sum` -/

@[blueprint "aux:cert-snoc-sumof-cast"
  (statement := /-- A derivation of $\Rightarrow\mathrm{Eq}(\mathsf{Sum}_{m'}(\vec x),Y)$ is
    a derivation of the same formula with the family reindexed along an equality $m=m'$
    (the encodings of sums are indexed by the length of the list of the encodings). -/)]
theorem derives_sumOf_cast (T : ArithTemplates) {m m' U B D s : ℕ} (h : m = m')
    (xs : Fin m' → Interface V U) (Y : Interface V B)
    (key : PTK.Derives hyps D s ([] ⟹ [eqFormula (T.sumOf xs) Y])) :
    PTK.Derives hyps D s
      ([] ⟹ [eqFormula (T.sumOf fun t : Fin m => xs (Fin.cast h t)) Y]) := by
  subst h
  exact key

@[blueprint "aux:cert-snoc-sumof-succ"
  (statement := /-- \emph{The recurrence of $\mathsf{Sum}$ as an equality formula.} Let
    $U\ge1$ and let $x_0,\dots,x_m$ be $U$-interfaces that are operands with the bounds
    $(4T,e,D)$, where $m+1\le T$, $U+\lceil\log_2(m+1)\rceil\le T$, $e\ge1$ and
    $D\ge2d_0+e+4$. Then
    $\mathsf{PTK}[D,\ \lambda'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Sum}_{m+1}(x_0,\dots,x_m),\mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)
    \bigr)$ (the law I4 of the package, instantiated); the two interfaces have size
    $\le\nu(c_0,T)$ and depth $\le d_0+e$, respectively $\le2d_0+e$. -/)]
theorem eqFormula_sumOf_succ {m U T e D : ℕ} (hU : 1 ≤ U) (xs : Fin (m + 1) → Interface V U)
    (hxs : ∀ i, Congr.Operand hyps (4 * T) e D (xs i)) (hm : m + 1 ≤ T)
    (hUT : U + Nat.clog 2 (m + 1) ≤ T) (he1 : 1 ≤ e) (hD : 2 * A.d₀ + e + 4 ≤ D) :
    ((A.toArithTemplates.sumOf xs).size ≤ ifSize A.c₀ T ∧
      (A.toArithTemplates.sumOf xs).depth ≤ A.d₀ + e) ∧
    ((A.toArithTemplates.addPad (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc)
        (xs (Fin.last m))).size ≤ ifSize A.c₀ T ∧
      (A.toArithTemplates.addPad (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc)
        (xs (Fin.last m))).depth ≤ A.d₀ + (A.d₀ + e)) ∧
    PTK.Derives hyps D (lawSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.sumOf xs)
        (A.toArithTemplates.addPad (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc)
          (xs (Fin.last m)))]) := by
  have hT1 : 1 ≤ T := by omega
  have h4 := four_mul_le_opSize A.c₀ hT1
  /-- The instance of the law at the operands. -/
  have key := (A.sumSuccLaw_derivable m U hU).assign_chain rfl xs (t := fun _ => 4 * T)
    (fun i => (hxs i).1) (by omega) (fun i => (hxs i).2.1) (by omega) (fun i => (hxs i).2.2)
  have hsum : ∑ _i : Fin (m + 1), 4 * T + A.c₀ * (m + 1 + U) ^ A.c₀ * (4 * T) ≤
      opSize A.c₀ T := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, opSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm)
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have key₂ : ∀ S ∈ ((A.toArithTemplates.sumSuccLaw m U).subst (ArithVar.assign xs)).concl,
      PTK.Derives hyps D (opSize A.c₀ T) S := fun S hS => (key S hS).mono_bounds le_rfl hsum
  have key' : ∀ S ∈ (A.toArithTemplates.sumOf xs ≐ A.toArithTemplates.addPad
      (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc) (xs (Fin.last m))),
      PTK.Derives hyps D (opSize A.c₀ T) S := by
    simpa [Law.subst, ArithTemplates.sumSuccLaw, ArithVar.input_subst_assign] using key₂
  /-- The sizes and the depths of the two sides. -/
  have hX : (A.toArithTemplates.sumOf xs).size ≤ ifSize A.c₀ T :=
    (EncSize.size_sumOf_le A hU xs (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hxs t).1).trans
      (Nat.mul_le_mul (tmpl_le (by omega)) h4)
  have hXd : (A.toArithTemplates.sumOf xs).depth ≤ A.d₀ + e :=
    EncSize.depth_sumOf_le A hU xs e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hxs t).2.1
  have hY₁ : (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc).size ≤ opSize A.c₀ T :=
    (EncSize.size_sumOf_le A hU _ (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hxs _).1).trans
      ((Nat.mul_le_mul_right _ (tmpl_le (by omega))).trans (Nat.le_add_left _ _))
  have hY₁d : (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc).depth ≤ A.d₀ + e :=
    EncSize.depth_sumOf_le A hU _ e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hxs _).2.1
  have hW : 1 ≤ max (U + Nat.clog 2 (m + 1)) U := le_max_of_le_right hU
  have hY : (A.toArithTemplates.addPad (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc)
      (xs (Fin.last m))).size ≤ ifSize A.c₀ T :=
    (EncSize.size_addPad_le A hW _ _ (opSize A.c₀ T) hY₁ ((hxs _).1.trans h4)).trans
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have hYd : (A.toArithTemplates.addPad
      (A.toArithTemplates.sumOf fun t : Fin m => xs t.castSucc) (xs (Fin.last m))).depth ≤
      A.d₀ + (A.d₀ + e) :=
    EncSize.depth_addPad_le A hW _ _ (A.d₀ + e) (by omega) hY₁d
      ((hxs _).2.1.trans (Nat.le_add_left _ _))
  /-- From the sequents of the equality judgement to the equality formula. -/
  exact ⟨⟨hX, hXd⟩, ⟨hY, hYd⟩, Congr.eqFormula_of_eqSeqs_nil key' hX hY
    (e := A.d₀ + (A.d₀ + e)) (by omega) hYd (by omega) (by omega)⟩

@[blueprint "aux:cert-snoc-sum-snoc"
  (statement := /-- \emph{The recurrence of $\sum$ for lists of operands.} Let
    $l=(x_0,\dots,x_{m-1})$ be a list of operands and $x$ an operand, all with the bounds
    $(T,e,D)$, $e\ge1$, $D\ge2d_0+e+4$, with $m+1\le T$ and
    $U+\lceil\log_2(m+2)\rceil\le T$ for the common width $U$ of $l,x$; let $W$ be the common
    width of $l$. Then
    $\mathsf{PTK}[D,\ \beta_I(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Sum}_{m+1,U}(\mathrm{pad}_U\vec x,\mathrm{pad}_Ux),
    \mathsf{Add}(\mathsf{Sum}_{m,W}(\mathrm{pad}_W\vec x),x)\bigr)$: the two sides are the
    encodings of $\sum(\mathbf e,e)$ and of $\sum(\mathbf e)+e$. -/)]
theorem derives_sum_snoc (l : List (Σ B : ℕ, Interface V B)) (x : Σ B : ℕ, Interface V B)
    {T e D : ℕ} (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2)
    (hx : Congr.Operand hyps T e D x.2) (hm : l.length + 1 ≤ T)
    (hUT : maxWidth (l ++ [x]) + Nat.clog 2 ((l ++ [x]).length + 1) ≤ T) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin (l ++ [x]).length =>
          resize ((l ++ [x]).get t).2 (maxWidth (l ++ [x])))
        (A.toArithTemplates.addPad
          (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
          x.2)]) := by
  have hLlen : (l ++ [x]).length = l.length + 1 := by simp
  obtain ⟨hU1, hUle, -⟩ := Can.maxWidth_bounds (l ++ [x])
  obtain ⟨hW1, hWle, hWT⟩ := Can.maxWidth_bounds l
  have hWU : maxWidth l ≤ maxWidth (l ++ [x]) :=
    hWT _ hU1 fun y hy => hUle y (List.mem_append_left _ hy)
  have hxU : x.1 ≤ maxWidth (l ++ [x]) := hUle x (by simp)
  have hclog : Nat.clog 2 (l.length + 1) ≤ Nat.clog 2 ((l ++ [x]).length + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hT1 : 1 ≤ T := by omega
  have h4 := four_mul_le_opSize A.c₀ hT1
  have hLop : ∀ y ∈ l ++ [x], Congr.Operand hyps T e D y.2 := by
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact hl y h
    · obtain rfl := List.mem_singleton.1 h
      exact hx
  generalize maxWidth (l ++ [x]) = U at *
  /-- Step 1: the law at the $m+1$ operands padded to the width $U$. -/
  obtain ⟨hZ₀, hZ₁, E₁⟩ := eqFormula_sumOf_succ A hU1
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U)
    (fun t => operand_resize (hLop _ (List.get_mem _ _)) (hUle _ (List.get_mem _ _))
      (by omega) he1 (by omega)) hm (by omega) he1 hD
  have hget₁ : ∀ t : Fin l.length,
      (l ++ [x]).get (Fin.cast hLlen.symm t.castSucc) = l.get t := fun t => by
    simp [List.getElem_append_left]
  have hget₂ : (l ++ [x]).get (Fin.cast hLlen.symm (Fin.last l.length)) = x := by simp
  have hfun : (fun t : Fin l.length =>
      resize ((l ++ [x]).get (Fin.cast hLlen.symm t.castSucc)).2 U) =
      fun t => resize (l.get t).2 U := funext fun t => by rw [hget₁ t]
  rw [hfun, hget₂] at E₁ hZ₁
  /-- Step 2: the four operands of the two additions are provably canonical, and
  $\mathsf{Sum}_{m,W}(\mathrm{pad}_W\vec x)$, $x$ are provably equal to
  $\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x)$, $\mathrm{pad}_U(x)$. -/
  have hm' : l.length ≤ T := by omega
  have hUT' : U ≤ T := by omega
  have oU := operand_sumOf A l hl hT1 hm' hWU hUT' he1 (show A.d₀ + e ≤ D by omega)
  have oW := operand_sumOf A l hl hT1 hm' le_rfl (hWU.trans hUT') he1
    (show A.d₀ + e ≤ D by omega)
  have oxU := operand_resize hx hxU hUT' he1 (show 1 ≤ D by omega)
  have h₁ := Congr.eqFormula_sumOf_list_resize A l hT1 hm' hl hWU hUT' he1
    (show A.d₀ + e + 4 ≤ D by omega)
  have h₂ := Congr.eqFormula_resize_self (hyps := hyps) x.2 hxU
  have hxs := hx.1
  have hxd := hx.2.1
  have hs₂ : 39 * (2 * x.2.size + U) ^ 2 ≤ 39 * (3 * T) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hcT : congrT A.c₀ T = Congr.bound A.c₀ T + 39 * (3 * T) ^ 2 + opSize A.c₀ T := rfl
  /-- Step 3: congruence of $\mathsf{Add}$ across widths, at the operand bound
  $\tau(c_0,T)$. -/
  have E₂ := Congr.eqFormula_addPad_congr A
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
    (EncSize.size_addPad_le A hW₃ _ _ (opSize A.c₀ T) oW.1 (by omega)).trans
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have hZ₃d : (A.toArithTemplates.addPad
      (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
      x.2).depth ≤ A.d₀ + (A.d₀ + e) :=
    EncSize.depth_addPad_le A hW₃ _ _ (A.d₀ + e) (by omega) oW.2.1 (by omega)
  /-- Step 4: symmetry and transitivity. -/
  have E₂' := Congr.eqFormula_symm_of E₂ (by omega)
  have E₃ := Congr.eqFormula_trans_of E₁ E₂' (by omega)
  refine derives_sumOf_cast A.toArithTemplates hLlen
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U) _
    (E₃.mono_bounds le_rfl ?_)
  have k₁ := Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.add_le_add hZ₃ hZ₁.1) 1).trans
    (show ifSize A.c₀ T + ifSize A.c₀ T + 1 ≤ 2 * ifSize A.c₀ T + 1 by omega)) 3
  have k₂ := Nat.pow_le_pow_left
    ((Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hZ₀.1 hZ₁.1) hZ₃) 1).trans
      (show ifSize A.c₀ T + ifSize A.c₀ T + ifSize A.c₀ T + 1 ≤ 3 * ifSize A.c₀ T + 1 by
        omega)) 3
  rw [Formula.sizeList_nil, bound]
  generalize Congr.bound A.c₀ (congrT A.c₀ T) = b₂ at *
  omega

/-! ### The recurrence of `Prod` -/

@[blueprint "aux:cert-snoc-prodof-cast"
  (statement := /-- A derivation of $\Rightarrow\mathrm{Eq}(\mathsf{Prod}_{m'}(\vec x),Y)$ is
    a derivation of the same formula with the family reindexed along an equality $m=m'$
    (the encodings of products are indexed by the length of the list of the encodings). -/)]
theorem derives_prodOf_cast (T : ArithTemplates) {m m' U B D s : ℕ} (h : m = m')
    (xs : Fin m' → Interface V U) (Y : Interface V B)
    (key : PTK.Derives hyps D s ([] ⟹ [eqFormula (T.prodOf xs) Y])) :
    PTK.Derives hyps D s
      ([] ⟹ [eqFormula (T.prodOf fun t : Fin m => xs (Fin.cast h t)) Y]) := by
  subst h
  exact key

@[blueprint "aux:cert-snoc-prodof-succ"
  (statement := /-- \emph{The recurrence of $\mathsf{Prod}$ as an equality formula.} Let
    $U\ge1$ and let $x_0,\dots,x_m$ be $U$-interfaces that are operands with the bounds
    $(4T,e,D)$, where $m+1\le T$, $mU+1\le T$, $U\le T$, $e\ge1$ and
    $D\ge2d_0+e+4$. Then
    $\mathsf{PTK}[D,\ \lambda'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Prod}_{m+1}(x_0,\dots,x_m),\mathsf{Mul}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}),x_m)
    \bigr)$ (the law I4 of the package, instantiated); the two interfaces have size
    $\le\nu(c_0,T)$ and depth $\le d_0+e$, respectively $\le2d_0+e$. -/)]
theorem eqFormula_prodOf_succ {m U T e D : ℕ} (hU : 1 ≤ U) (xs : Fin (m + 1) → Interface V U)
    (hxs : ∀ i, Congr.Operand hyps (4 * T) e D (xs i)) (hm : m + 1 ≤ T)
    (hUT : m * U + 1 ≤ T) (hU' : U ≤ T) (he1 : 1 ≤ e) (hD : 2 * A.d₀ + e + 4 ≤ D) :
    ((A.toArithTemplates.prodOf xs).size ≤ ifSize A.c₀ T ∧
      (A.toArithTemplates.prodOf xs).depth ≤ A.d₀ + e) ∧
    ((A.toArithTemplates.mulPad (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc)
        (xs (Fin.last m))).size ≤ ifSize A.c₀ T ∧
      (A.toArithTemplates.mulPad (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc)
        (xs (Fin.last m))).depth ≤ A.d₀ + (A.d₀ + e)) ∧
    PTK.Derives hyps D (lawSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.prodOf xs)
        (A.toArithTemplates.mulPad (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc)
          (xs (Fin.last m)))]) := by
  have hT1 : 1 ≤ T := by omega
  have h4 := four_mul_le_opSize A.c₀ hT1
  /-- The instance of the law at the operands. -/
  have key := (A.prodSuccLaw_derivable m U hU).assign_chain rfl xs (t := fun _ => 4 * T)
    (fun i => (hxs i).1) (by omega) (fun i => (hxs i).2.1) (by omega) (fun i => (hxs i).2.2)
  have hsum : ∑ _i : Fin (m + 1), 4 * T + A.c₀ * (m + 1 + U) ^ A.c₀ * (4 * T) ≤
      opSize A.c₀ T := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, opSize]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm)
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have key₂ : ∀ S ∈ ((A.toArithTemplates.prodSuccLaw m U).subst (ArithVar.assign xs)).concl,
      PTK.Derives hyps D (opSize A.c₀ T) S := fun S hS => (key S hS).mono_bounds le_rfl hsum
  have key' : ∀ S ∈ (A.toArithTemplates.prodOf xs ≐ A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc) (xs (Fin.last m))),
      PTK.Derives hyps D (opSize A.c₀ T) S := by
    simpa [Law.subst, ArithTemplates.prodSuccLaw, ArithVar.input_subst_assign] using key₂
  /-- The sizes and the depths of the two sides. -/
  have hX : (A.toArithTemplates.prodOf xs).size ≤ ifSize A.c₀ T :=
    (EncSize.size_prodOf_le A hU xs (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hxs t).1).trans
      (Nat.mul_le_mul (tmpl_le (by omega)) h4)
  have hXd : (A.toArithTemplates.prodOf xs).depth ≤ A.d₀ + e :=
    EncSize.depth_prodOf_le A hU xs e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hxs t).2.1
  have hY₁ : (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc).size ≤ opSize A.c₀ T :=
    (EncSize.size_prodOf_le A hU _ (4 * T) (by omega) fun t F hF =>
      (EncSize.size_le_of_mem_bits _ F hF).trans (hxs _).1).trans
      ((Nat.mul_le_mul_right _ (tmpl_le (by omega))).trans (Nat.le_add_left _ _))
  have hY₁d : (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc).depth ≤ A.d₀ + e :=
    EncSize.depth_prodOf_le A hU _ e fun t F hF =>
      (EncSize.depth_le_of_mem_bits _ F hF).trans (hxs _).2.1
  have hW : 1 ≤ max (m * U + 1) U := le_max_of_le_right hU
  have hY : (A.toArithTemplates.mulPad (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc)
      (xs (Fin.last m))).size ≤ ifSize A.c₀ T :=
    (EncSize.size_mulPad_le A hW _ _ (opSize A.c₀ T) hY₁ ((hxs _).1.trans h4)).trans
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have hYd : (A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin m => xs t.castSucc) (xs (Fin.last m))).depth ≤
      A.d₀ + (A.d₀ + e) :=
    EncSize.depth_mulPad_le A hW _ _ (A.d₀ + e) (by omega) hY₁d
      ((hxs _).2.1.trans (Nat.le_add_left _ _))
  /-- From the sequents of the equality judgement to the equality formula. -/
  exact ⟨⟨hX, hXd⟩, ⟨hY, hYd⟩, Congr.eqFormula_of_eqSeqs_nil key' hX hY
    (e := A.d₀ + (A.d₀ + e)) (by omega) hYd (by omega) (by omega)⟩

@[blueprint "aux:cert-snoc-prod-snoc"
  (statement := /-- \emph{The recurrence of $\prod$ for lists of operands.} Let
    $l=(x_0,\dots,x_{m-1})$ be a list of operands and $x$ an operand, all with the bounds
    $(T,e,D)$, $e\ge1$, $D\ge2d_0+e+4$, with $m+1\le T$ and
    $(m+1)U+1\le T$ for the common width $U$ of $l,x$; let $W$ be the common
    width of $l$. Then
    $\mathsf{PTK}[D,\ \beta_I(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Prod}_{m+1,U}(\mathrm{pad}_U\vec x,\mathrm{pad}_Ux),
    \mathsf{Mul}(\mathsf{Prod}_{m,W}(\mathrm{pad}_W\vec x),x)\bigr)$: the two sides are the
    encodings of $\prod(\mathbf e,e)$ and of $\prod(\mathbf e)\cdot e$. -/)]
theorem derives_prod_snoc (l : List (Σ B : ℕ, Interface V B)) (x : Σ B : ℕ, Interface V B)
    {T e D : ℕ} (hl : ∀ y ∈ l, Congr.Operand hyps T e D y.2)
    (hx : Congr.Operand hyps T e D x.2) (hm : l.length + 1 ≤ T)
    (hUT : (l ++ [x]).length * maxWidth (l ++ [x]) + 1 ≤ T) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin (l ++ [x]).length =>
          resize ((l ++ [x]).get t).2 (maxWidth (l ++ [x])))
        (A.toArithTemplates.mulPad
          (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
          x.2)]) := by
  have hLlen : (l ++ [x]).length = l.length + 1 := by simp
  obtain ⟨hU1, hUle, -⟩ := Can.maxWidth_bounds (l ++ [x])
  obtain ⟨hW1, hWle, hWT⟩ := Can.maxWidth_bounds l
  have hWU : maxWidth l ≤ maxWidth (l ++ [x]) :=
    hWT _ hU1 fun y hy => hUle y (List.mem_append_left _ hy)
  have hxU : x.1 ≤ maxWidth (l ++ [x]) := hUle x (by simp)
  have hT1 : 1 ≤ T := by omega
  have h4 := four_mul_le_opSize A.c₀ hT1
  have hLop : ∀ y ∈ l ++ [x], Congr.Operand hyps T e D y.2 := by
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact hl y h
    · obtain rfl := List.mem_singleton.1 h
      exact hx
  generalize maxWidth (l ++ [x]) = U at *
  rw [hLlen, Nat.add_mul, Nat.one_mul] at hUT
  have hmW := Nat.mul_le_mul_left l.length hWU
  /-- Step 1: the law at the $m+1$ operands padded to the width $U$. -/
  obtain ⟨hZ₀, hZ₁, E₁⟩ := eqFormula_prodOf_succ A hU1
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U)
    (fun t => operand_resize (hLop _ (List.get_mem _ _)) (hUle _ (List.get_mem _ _))
      (by omega) he1 (by omega)) hm (by omega) (by omega) he1 hD
  have hget₁ : ∀ t : Fin l.length,
      (l ++ [x]).get (Fin.cast hLlen.symm t.castSucc) = l.get t := fun t => by
    simp [List.getElem_append_left]
  have hget₂ : (l ++ [x]).get (Fin.cast hLlen.symm (Fin.last l.length)) = x := by simp
  have hfun : (fun t : Fin l.length =>
      resize ((l ++ [x]).get (Fin.cast hLlen.symm t.castSucc)).2 U) =
      fun t => resize (l.get t).2 U := funext fun t => by rw [hget₁ t]
  rw [hfun, hget₂] at E₁ hZ₁
  /-- Step 2: the four operands of the two multiplications are provably canonical, and
  $\mathsf{Prod}_{m,W}(\mathrm{pad}_W\vec x)$, $x$ are provably equal to
  $\mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x)$, $\mathrm{pad}_U(x)$. -/
  have hm' : l.length ≤ T := by omega
  have hUT' : U ≤ T := by omega
  have oU := operand_prodOf A l hl hT1 hm' hWU hUT' he1 (show A.d₀ + e ≤ D by omega)
  have oW := operand_prodOf A l hl hT1 hm' le_rfl (hWU.trans hUT') he1
    (show A.d₀ + e ≤ D by omega)
  have oxU := operand_resize hx hxU hUT' he1 (show 1 ≤ D by omega)
  have h₁ := Congr.eqFormula_prodOf_list_resize A l hT1 hm' hl hWU hUT' he1
    (show A.d₀ + e + 4 ≤ D by omega)
  have h₂ := Congr.eqFormula_resize_self (hyps := hyps) x.2 hxU
  have hxs := hx.1
  have hxd := hx.2.1
  have hs₂ : 39 * (2 * x.2.size + U) ^ 2 ≤ 39 * (3 * T) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hcT : congrT A.c₀ T = Congr.bound A.c₀ T + 39 * (3 * T) ^ 2 + opSize A.c₀ T := rfl
  /-- Step 3: congruence of $\mathsf{Mul}$ across widths, at the operand bound
  $\tau(c_0,T)$. -/
  have E₂ := Congr.eqFormula_mulPad_congr A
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
    (EncSize.size_mulPad_le A hW₃ _ _ (opSize A.c₀ T) oW.1 (by omega)).trans
      (Nat.mul_le_mul_right _ (tmpl_le (by omega)))
  have hZ₃d : (A.toArithTemplates.mulPad
      (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
      x.2).depth ≤ A.d₀ + (A.d₀ + e) :=
    EncSize.depth_mulPad_le A hW₃ _ _ (A.d₀ + e) (by omega) oW.2.1 (by omega)
  /-- Step 4: symmetry and transitivity. -/
  have E₂' := Congr.eqFormula_symm_of E₂ (by omega)
  have E₃ := Congr.eqFormula_trans_of E₁ E₂' (by omega)
  refine derives_prodOf_cast A.toArithTemplates hLlen
    (fun t : Fin (l.length + 1) => resize ((l ++ [x]).get (Fin.cast hLlen.symm t)).2 U) _
    (E₃.mono_bounds le_rfl ?_)
  have k₁ := Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.add_le_add hZ₃ hZ₁.1) 1).trans
    (show ifSize A.c₀ T + ifSize A.c₀ T + 1 ≤ 2 * ifSize A.c₀ T + 1 by omega)) 3
  have k₂ := Nat.pow_le_pow_left
    ((Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hZ₀.1 hZ₁.1) hZ₃) 1).trans
      (show ifSize A.c₀ T + ifSize A.c₀ T + ifSize A.c₀ T + 1 ≤ 3 * ifSize A.c₀ T + 1 by
        omega)) 3
  rw [Formula.sizeList_nil, bound]
  generalize Congr.bound A.c₀ (congrT A.c₀ T) = b₂ at *
  omega

/-! ### The two axioms at encodings -/

@[blueprint "aux:cert-snoc-enclist-snoc"
  (statement := /-- The list of the encodings of $(\mathbf e,e)$ is the list of the
    encodings of $\mathbf e$ followed by the encoding of $e$. -/)]
theorem encList_snoc (T : ArithTemplates) (es : List (Expr V)) (e : Expr V) :
    encList T (es ++ [e]) = encList T es ++ [enc T e] := by
  simp [encList_eq_map]

@[blueprint "aux:cert-snoc-derives-sumsnoc"
  (statement := /-- \emph{The recurrence of $\sum$ at encodings.} Let $e_1,\dots,e_m,e$ be
    expressions whose encodings are operands with the bounds $(T,e_0,D)$, $e_0\ge1$,
    $D\ge2d_0+e_0+4$, with $m+1\le T$ and $w(\sum(\mathbf e,e))\le T$. Then
    $\mathsf{PTK}[D,\ \beta_I(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    [\![\sum(\mathbf e,e)]\!],[\![\sum(\mathbf e)+e]\!]\bigr)$. -/)]
theorem derives_sumSnoc (es : List (Expr V)) (e : Expr V) {T e₀ D : ℕ}
    (hl : ∀ a ∈ es, Congr.Operand hyps T e₀ D (enc A.toArithTemplates a).2)
    (he : Congr.Operand hyps T e₀ D (enc A.toArithTemplates e).2) (hm : es.length + 1 ≤ T)
    (hUT : (enc A.toArithTemplates (.sum (es ++ [e]))).1 ≤ T) (he1 : 1 ≤ e₀)
    (hD : 2 * A.d₀ + e₀ + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.sum (es ++ [e]))).2
        (enc A.toArithTemplates (.add (.sum es) e)).2]) := by
  have hUT' : maxWidth (encList A.toArithTemplates (es ++ [e])) +
      Nat.clog 2 ((encList A.toArithTemplates (es ++ [e])).length + 1) ≤ T := hUT
  rw [encList_snoc] at hUT'
  have key := derives_sum_snoc A (encList A.toArithTemplates es) (enc A.toArithTemplates e)
    (EncSize.forall_encList _ es _ hl) he (by rw [length_encList]; exact hm) hUT' he1 hD
  rw [← encList_snoc] at key
  exact key

@[blueprint "aux:cert-snoc-derives-prodsnoc"
  (statement := /-- \emph{The recurrence of $\prod$ at encodings.} Under the hypotheses of
    the lemma on $\sum$, with $w(\prod(\mathbf e,e))\le T$:
    $\mathsf{PTK}[D,\ \beta_I(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    [\![\prod(\mathbf e,e)]\!],[\![\prod(\mathbf e)\cdot e]\!]\bigr)$. -/)]
theorem derives_prodSnoc (es : List (Expr V)) (e : Expr V) {T e₀ D : ℕ}
    (hl : ∀ a ∈ es, Congr.Operand hyps T e₀ D (enc A.toArithTemplates a).2)
    (he : Congr.Operand hyps T e₀ D (enc A.toArithTemplates e).2) (hm : es.length + 1 ≤ T)
    (hUT : (enc A.toArithTemplates (.prod (es ++ [e]))).1 ≤ T) (he1 : 1 ≤ e₀)
    (hD : 2 * A.d₀ + e₀ + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.prod (es ++ [e]))).2
        (enc A.toArithTemplates (.mul (.prod es) e)).2]) := by
  have hUT' : (encList A.toArithTemplates (es ++ [e])).length *
      maxWidth (encList A.toArithTemplates (es ++ [e])) + 1 ≤ T := hUT
  rw [encList_snoc] at hUT'
  have key := derives_prod_snoc A (encList A.toArithTemplates es) (enc A.toArithTemplates e)
    (EncSize.forall_encList _ es _ hl) he (by rw [length_encList]; exact hm) hUT' he1 hD
  rw [← encList_snoc] at key
  exact key

@[blueprint "aux:cert-snoc-opdepth-sumsnoc"
  (statement := /-- If the axiom $\sum(\mathbf e,e)=\sum(\mathbf e)+e$ has operation depth
    $\le c$, then every entry of $\mathbf e$ has operation depth $\le c-2$, $e$ has operation
    depth $\le c-1$ and $\sum(\mathbf e,e)$ has operation depth $\le c$. -/)]
theorem opDepth_of_sumSnoc {es : List (Expr V)} {e : Expr V} {c : ℕ}
    (h : (Axiom.sumSnoc es e).judgement.depth ≤ c) :
    opDepthList es + 2 ≤ c ∧ e.opDepth + 1 ≤ c ∧ (Expr.sum (es ++ [e])).opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at h ⊢
  omega

@[blueprint "aux:cert-snoc-opdepth-prodsnoc"
  (statement := /-- The same for the axiom
    $\prod(\mathbf e,e)=\prod(\mathbf e)\cdot e$. -/)]
theorem opDepth_of_prodSnoc {es : List (Expr V)} {e : Expr V} {c : ℕ}
    (h : (Axiom.prodSnoc es e).judgement.depth ≤ c) :
    opDepthList es + 2 ≤ c ∧ e.opDepth + 1 ≤ c ∧ (Expr.prod (es ++ [e])).opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at h ⊢
  omega

@[blueprint "aux:cert-snoc-size-le-cost-sumsnoc"
  (statement := /-- $|\sum(\mathbf e,e)|+\sum_i|e_i|+|e|+2\le
    \mathrm{cost}\bigl(\sum(\mathbf e,e)=\sum(\mathbf e)+e\bigr)$. -/)]
theorem size_le_cost_sumSnoc (es : List (Expr V)) (e : Expr V) :
    (Expr.sum (es ++ [e])).size + sizeList es + e.size + 2 ≤ (Axiom.sumSnoc es e).cost := by
  change _ ≤ (Axiom.sumSnoc es e).judgement.weight
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size, Expr.size]
  omega

@[blueprint "aux:cert-snoc-size-le-cost-prodsnoc"
  (statement := /-- $|\prod(\mathbf e,e)|+\sum_i|e_i|+|e|+2\le
    \mathrm{cost}\bigl(\prod(\mathbf e,e)=\prod(\mathbf e)\cdot e\bigr)$. -/)]
theorem size_le_cost_prodSnoc (es : List (Expr V)) (e : Expr V) :
    (Expr.prod (es ++ [e])).size + sizeList es + e.size + 2 ≤ (Axiom.prodSnoc es e).cost := by
  change _ ≤ (Axiom.prodSnoc es e).judgement.weight
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size, Expr.size]
  omega

@[blueprint "aux:cert-snoc-depth-arith"
  (statement := /-- With $e_0=3+k(d_0+2)$: $2d_0+e_0+4\le D(d_0,k+1)$ and
    $3+(k+1)(d_0+2)\le D(d_0,k+1)$. -/)]
theorem depth_arith (d₀ k : ℕ) :
    2 * d₀ + (3 + k * (d₀ + 2)) + 4 ≤ compileDepth d₀ (k + 1) ∧
      3 + (k + 1) * (d₀ + 2) ≤ compileDepth d₀ (k + 1) ∧
      3 + k * (d₀ + 2) ≤ compileDepth d₀ (k + 1) := by
  have h : compileDepth d₀ (k + 1) = k * (d₀ + 2) + 3 * (d₀ + 2) + 8 := by
    unfold compileDepth
    ring
  have h' : (k + 1) * (d₀ + 2) = k * (d₀ + 2) + (d₀ + 2) := by ring
  omega

end Snoc

variable {V : Type u}

variable (A : ArithPackage)

/-- The recurrences compile. -/
@[blueprint "lem:cert-compile-snoc"
  (statement := /-- \emph{(I) compiles.} For every arithmetic package and every $c$ there is
    $K$ such that the recurrences $\sum(\mathbf e,e)=\sum(\mathbf e)+e$ and
    $\prod(\mathbf e,e)=\prod(\mathbf e)\cdot e$ compile with constant $K$. -/)]
theorem compile_snoc (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (es : List (Expr V)) (e : Expr V),
    AxiomCompiles A c K (.sumSnoc es e) ∧ AxiomCompiles A c K (.prodSnoc es e) := by
  /-- Step 0 (constants). There is $Q\ge1$ such that the encoding of every expression of
  operation depth $\le k\le c$ and size $\le n$ is an operand with the bounds
  $(Q\,n^Q,\ 3+k(d_0+2),\ D)$; with $T=Q\,\mathrm{cost}^Q$ both derivations have size at most
  $\beta_I(c_0,T)\le K_2T^{K_2}$, and $K=K_2Q^{K_2}+QK_2$. -/
  obtain ⟨Q, hQ1, hQ⟩ := Congr.exists_operand A c
  obtain ⟨K₂, hK₂⟩ := Snoc.polyBdd_bound A.c₀
  refine ⟨K₂ * Q ^ K₂ + Q * K₂, fun V es e => ⟨?_, ?_⟩⟩
  · /-- Step 1 ($\sum$). Let $c=k+1$: the entries of $\mathbf e$ and $e$ have operation
    depth $\le k$, so that their encodings have depth $\le e_0=3+k(d_0+2)$, and the cost
    $n$ of the axiom bounds their sizes, their number and (through the encoding of
    $\sum(\mathbf e,e)$) the common width $U$. The law I4 at the width $U$ gives
    $\mathsf{Sum}_{m+1,U}\doteq\mathsf{Add}(\mathsf{Sum}_{m,U},\mathrm{pad}_Ux)$; its left
    side is $[\![\sum(\mathbf e,e)]\!]$, and its right side is provably equal to
    $[\![\sum(\mathbf e)+e]\!]$ by the congruence of $\mathsf{Add}$ across widths
    (\texttt{Snoc.derives\_sumSnoc}). All formulas have depth at most
    $2d_0+e_0+4\le D(d_0,c)$. -/
    intro hc
    obtain ⟨hes, he, hS⟩ := Snoc.opDepth_of_sumSnoc hc
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost := Snoc.size_le_cost_sumSnoc es e
    generalize (Axiom.sumSnoc es e).cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hnT : n ≤ Q * n ^ Q :=
      (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hQ1)
    obtain ⟨hd1, hd2, hd3⟩ := Snoc.depth_arith A.d₀ k
    have op : ∀ a ∈ es, Congr.Operand (∅ : Set (Sequent V)) (Q * n ^ Q)
        (3 + k * (A.d₀ + 2)) (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a).2 :=
      fun a ha => by
        have h1 := opDepthList_le_iff.1 le_rfl a ha
        have h2 := Expr.size_le_sizeList ha
        exact hQ V a k n _ (by omega) (by omega) (by omega) hd3
    have ope := hQ V e k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega) hd3
    have opS := hQ V (.sum (es ++ [e])) (k + 1) n (compileDepth A.d₀ (k + 1)) hS le_rfl
      (by omega) hd2
    have hw := opS.width_le
    have hlen := Expr.length_le_sizeList es
    have key := Snoc.derives_sumSnoc A es e op ope (by omega) (by omega) (by omega) hd1
    exact key.mono_bounds le_rfl (Order.le_of_polyBdd hn1 (hK₂ _ hT1))
  · /-- Step 2 ($\prod$). The same with the law
    $\mathsf{Prod}_{m+1,U}\doteq\mathsf{Mul}(\mathsf{Prod}_{m,U},\mathrm{pad}_Ux)$ and the
    congruence of $\mathsf{Mul}$ (\texttt{Snoc.derives\_prodSnoc}). -/
    intro hc
    obtain ⟨hes, he, hS⟩ := Snoc.opDepth_of_prodSnoc hc
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost := Snoc.size_le_cost_prodSnoc es e
    generalize (Axiom.prodSnoc es e).cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hnT : n ≤ Q * n ^ Q :=
      (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hQ1)
    obtain ⟨hd1, hd2, hd3⟩ := Snoc.depth_arith A.d₀ k
    have op : ∀ a ∈ es, Congr.Operand (∅ : Set (Sequent V)) (Q * n ^ Q)
        (3 + k * (A.d₀ + 2)) (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a).2 :=
      fun a ha => by
        have h1 := opDepthList_le_iff.1 le_rfl a ha
        have h2 := Expr.size_le_sizeList ha
        exact hQ V a k n _ (by omega) (by omega) (by omega) hd3
    have ope := hQ V e k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega) hd3
    have opS := hQ V (.prod (es ++ [e])) (k + 1) n (compileDepth A.d₀ (k + 1)) hS le_rfl
      (by omega) hd2
    have hw := opS.width_le
    have hlen := Expr.length_le_sizeList es
    have key := Snoc.derives_prodSnoc A es e op ope (by omega) (by omega) (by omega) hd1
    exact key.mono_bounds le_rfl (Order.le_of_polyBdd hn1 (hK₂ _ hT1))

end Cert

end TC0SubExp
