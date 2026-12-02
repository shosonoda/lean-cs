import TC0SubExp.Uniform.Compile.RingA

/-!
# The ring axioms as generators, part B (stage U4, part Q4, `Ring`)

The twin of `TC0SubExp/Cert/Compile/Ring.lean`, part B: distributivity, the two laws with a
constant, the negative, and the end statements (the compiled ring axioms at first-order
expressions with full tables, for any package with law generators and for the constructed one;
the library's `compile_ring` recovered through `ofExpr`). The conventions are those of
`RingA.lean`; the certificates are in `RingCert.lean`.
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace Cert

namespace Ring

variable {V : Type u} {hyps : Set (Sequent V)} {B₁ B₂ B₃ : ℕ}

variable (A : ArithPackageGen)

/-! ### Distributivity -/

-- The largest of three widths.
set_option hygiene false in
local notation "U₃" => max (max B₁ B₂) B₃

/-- Generator of `mulPad_addPad`, with `U` the largest of the three widths and `X, Y, Z` the
paddings: the congruence of the outer product across widths, the erased law at the width `U`,
and on the right the congruence of the outer sum across widths followed by the bridge of the
sum of the two products to the width `2U`. -/
@[blueprint "uni:ring-mulpad-addpad-gen"
  (statement := /-- The generator of the distributivity at three operands: with
    $U=\max(B_x,B_y,B_z)$ and $X,Y,Z$ the paddings, the congruence of $\mathsf{Mul}$ across
    widths from $\mathrm{Eq}(x,X)$ and $\mathrm{Eq}(\mathsf{Add}(y,z),\mathsf{Add}_U(Y,Z))$;
    the erased generator of the law at $(X,Y,Z)$; the congruence of $\mathsf{Add}$ across
    widths from the padding bridges of the two products, then the bridge of their sum to the
    width $2U$ by transitivity; two transitivities and one symmetry. -/)]
def mulPadAddPad.gen [DecidableEq V] (x : Interface V B₁) (y : Interface V B₂)
    (z : Interface V B₃) (πx πy πz : PTK.Derivation V) : PTK.Derivation V :=
  chainThree.gen (A.toArithTemplates.mulPad x (A.toArithTemplates.addPad y z))
    (A.toArithTemplates.mulPad (resize x U₃)
      (A.toArithTemplates.addOf (resize y U₃) (resize z U₃)))
    (A.toArithTemplates.addOf (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
      (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃)))
    (A.toArithTemplates.addPad (A.toArithTemplates.mulPad x y)
      (A.toArithTemplates.mulPad x z))
    (Congr.mulPadCongr.gen A x (A.toArithTemplates.addPad y z) (resize x U₃)
      (A.toArithTemplates.addOf (resize y U₃) (resize z U₃)) [] πx
      (canAddOf.gen A (max B₂ B₃) y z πy πz) (PTK.canSeqPad.gen x U₃ πx)
      (canAddOf.gen A U₃ y z πy πz) (Congr.resizeSelf.gen x U₃)
      (Congr.addPadResize.gen A (max_le ((le_max_right B₁ B₂).trans (le_max_left _ B₃))
        (le_max_right _ B₃)) y z πy πz))
    (eraseChain.gen 3 U₃ (tripleN (resize x U₃) (resize y U₃) (resize z U₃)) .bot
      (tripleN (PTK.canSeqPad.gen x U₃ πx) (PTK.canSeqPad.gen y U₃ πy)
        (PTK.canSeqPad.gen z U₃ πz))
      (A.mulAddGen U₃))
    (Congr.transOf.gen
      (A.toArithTemplates.addPad (A.toArithTemplates.mulPad x y)
        (A.toArithTemplates.mulPad x z))
      (A.toArithTemplates.addPad (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
        (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃)))
      (A.toArithTemplates.addOf (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
        (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃))) []
      (Congr.addPadCongr.gen A (A.toArithTemplates.mulPad x y) (A.toArithTemplates.mulPad x z)
        (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
        (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃)) []
        (canMulOf.gen A (max B₁ B₂) x y πx πy) (canMulOf.gen A (max B₁ B₃) x z πx πz)
        (canMulOf.gen A U₃ x y πx πy) (canMulOf.gen A U₃ x z πx πz)
        (Congr.mulPadResize.gen A (le_max_left (max B₁ B₂) B₃) x y πx πy)
        (Congr.mulPadResize.gen A (max_le ((le_max_left B₁ B₂).trans (le_max_left _ B₃))
          (le_max_right _ B₃)) x z πx πz))
      (Congr.addPadResize.gen A (max_self (2 * U₃)).le
        (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
        (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃))
        (canMulOf.gen A U₃ x y πx πy) (canMulOf.gen A U₃ x z πx πz)))

@[blueprint "uni:ring-mulpad-addpad"
  (statement := /-- \emph{Distributivity at three operands, as a generator.} Under the
    hypotheses of the library statement, with realizers of the canonicality of the operands,
    the generator realizes $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}\bigl(\mathsf{Mul}(x,\mathsf{Add}(y,z)),
    \mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))\bigr)$ (the library's bound). -/)]
theorem Realizes.mulPad_addPad [DecidableEq V] {T e D : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) (z : Interface V B₃) {πx πy πz : PTK.Derivation V} (hB₁ : 1 ≤ B₁)
    (hB₂ : 1 ≤ B₂) (hx : Congr.ROperand hyps T e D x πx) (hy : Congr.ROperand hyps T e D y πy)
    (hz : Congr.ROperand hyps T e D z πz) (he1 : 1 ≤ e) (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (mulPadAddPad.gen A x y z πx πy πz) hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.mulPad x (A.toArithTemplates.addPad y z))
        (A.toArithTemplates.addPad (A.toArithTemplates.mulPad x y)
          (A.toArithTemplates.mulPad x z))]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -⟩ := ringSize_facts A.c₀ T
  obtain ⟨-, -, -, f4⟩ := lvl_facts A.c₀ T
  have g9 := three_le_eqSize (lvl₂ A.c₀ T)
  have g10 := le_stepSize (eqSize (lvl₂ A.c₀ T))
  have wx := hx.width_le
  have wy := hy.width_le
  have wz := hz.width_le
  have hU₁ : B₁ ≤ U₃ := by omega
  have hU₂ : B₂ ≤ U₃ := by omega
  have hU₃ : B₃ ≤ U₃ := by omega
  have hUT : U₃ ≤ T := by omega
  have hU : 1 ≤ U₃ := hB₁.trans hU₁
  have hD₁ : A.d₀ + e ≤ D := by omega
  have hD₂ : A.d₀ + (A.d₀ + e) ≤ D := by omega
  have he₁ : 1 ≤ A.d₀ + e := by omega
  /-- The operands of the outer operations, with realizers. -/
  have oyz := Realizes.operand_addPad A y z (le_max_of_le_left hB₂) hy hz he1 hD₁
  have oYZ := Realizes.operand_addOf A y z hU hU₂ hU₃ hUT hy hz he1 hD₁
  have oxy := Realizes.operand_mulPad A x y (le_max_of_le_left hB₁) hx hy he1 hD₁
  have oxz := Realizes.operand_mulPad A x z (le_max_of_le_left hB₁) hx hz he1 hD₁
  have oXY := Realizes.operand_mulOf A x y hU hU₁ hU₂ hUT hx hy he1 hD₁
  have oXZ := Realizes.operand_mulOf A x z hU hU₁ hU₃ hUT hx hz he1 hD₁
  have oX := Realizes.operand_resize hx hU₁ hUT he1 (by omega)
  have oY := Realizes.operand_resize hy hU₂ hUT he1 (by omega)
  have oZ := Realizes.operand_resize hz hU₃ hUT he1 (by omega)
  have ox₁ := hx.mono g1 (by omega : e ≤ A.d₀ + e) le_rfl
  have oX₁ := oX.mono (by omega : 4 * T ≤ lvl A.c₀ T) (by omega : e ≤ A.d₀ + e) le_rfl
  have wXY := oXY.width_le
  /-- The inner operations are the templates at the width $U$. -/
  have p := (Congr.Realizes.eqFormula_addPad_resize A y z (le_max_of_le_left hB₂)
    (max_le ((le_max_right B₁ B₂).trans (le_max_left _ B₃)) (le_max_right _ B₃)) hUT hy hz he1
    (by omega)).mono_bounds le_rfl g2
  have q := Realizes.resize_self_le A.c₀ hx.operand hU₁ hUT he1 (by omega)
  have m₁ := (Congr.Realizes.eqFormula_mulPad_resize A x y (le_max_of_le_left hB₁)
    (le_max_left (max B₁ B₂) B₃) hUT hx hy he1 (by omega)).mono_bounds le_rfl g2
  have m₂ := (Congr.Realizes.eqFormula_mulPad_resize A x z (le_max_of_le_left hB₁)
    (max_le ((le_max_left B₁ B₂).trans (le_max_left _ B₃)) (le_max_right _ B₃)) hUT hx hz he1
    (by omega)).mono_bounds le_rfl g2
  /-- Congruence of the outer operations across widths (three times the library's size). -/
  have l₁ := Congr.Realizes.eqFormula_mulPad_congr A x (A.toArithTemplates.addPad y z)
    (resize x U₃) (A.toArithTemplates.addOf (resize y U₃) (resize z U₃)) [] (by omega)
    (by omega) ox₁ oyz oX₁ oYZ q p (le_cube _) (by simp) he₁ (by omega)
  have l₂ := Congr.Realizes.eqFormula_addPad_congr A (A.toArithTemplates.mulPad x y)
    (A.toArithTemplates.mulPad x z) (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
    (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃)) [] (by omega) (by omega)
    oxy oxz oXY oXZ m₁ m₂ (le_cube _) (by simp) he₁ (by omega)
  /-- The sum of the two products of width $2U$ is the template at the width $2U$. -/
  have l₃ := Congr.Realizes.eqFormula_addPad_resize A
    (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
    (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃)) (U := 2 * U₃) (by omega)
    (max_self (2 * U₃)).le (by omega) oXY oXZ he₁ (by omega)
  rw [resize_eq_self, resize_eq_self] at l₃
  /-- The interfaces of the chain. -/
  have oL := Ring.operand_mulPad A.toArithPackage x (A.toArithTemplates.addPad y z) (by omega)
    ox₁.operand oyz.operand he₁ hD₂
  have oL' := Ring.operand_mulPad A.toArithPackage (resize x U₃)
    (A.toArithTemplates.addOf (resize y U₃) (resize z U₃)) (by omega) oX₁.operand oYZ.operand
    he₁ hD₂
  have oR := Ring.operand_addPad A.toArithPackage (A.toArithTemplates.mulPad x y)
    (A.toArithTemplates.mulPad x z) (by omega) oxy.operand oxz.operand he₁ hD₂
  have oR'' := Ring.operand_addPad A.toArithPackage
    (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
    (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃)) (by omega) oXY.operand oXZ.operand
    he₁ hD₂
  have oR' : Congr.Operand hyps (lvl A.c₀ (lvl A.c₀ T)) (A.d₀ + (A.d₀ + e)) D
      (A.toArithTemplates.addOf (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
        (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃))) := by
    have h := Ring.operand_addOf A.toArithPackage
      (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
      (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃)) (U := 2 * U₃) (by omega) le_rfl
      le_rfl (by omega) oXY.operand oXZ.operand he₁ hD₂
    rwa [resize_eq_self, resize_eq_self] at h
  /-- The law at the width $U$, erased. -/
  have key := (A.mulAddLaw_realized _ hU).assign_chain_erase rfl
    ![resize x U₃, resize y U₃, resize z U₃] _ (tripleN_fin3 _ _ _) Formula.bot
    (t := ![4 * T, 4 * T, 4 * T])
    (σ := tripleN (PTK.canSeqPad.gen x U₃ πx) (PTK.canSeqPad.gen y U₃ πy)
      (PTK.canSeqPad.gen z U₃ πz))
    (forall_fin_three oX.1 oY.1 oZ.1) (by omega) (forall_fin_three oX.2.1 oY.2.1 oZ.2.1)
    (by rw [(Congr.size_depth_bot (V := V)).1]; omega)
    (by rw [(Congr.size_depth_bot (V := V)).2]; omega) hD₁
    (forall_fin_three oX.2.2 oY.2.2 oZ.2.2)
  have hc : ((A.toArithTemplates.mulAddLaw U₃).subst
      (ArithVar.assign ![resize x U₃, resize y U₃, resize z U₃])).concl =
      (A.toArithTemplates.mulPad (resize x U₃)
        (A.toArithTemplates.addOf (resize y U₃) (resize z U₃)) ≐
      A.toArithTemplates.addOf (A.toArithTemplates.mulOf (resize x U₃) (resize y U₃))
        (A.toArithTemplates.mulOf (resize x U₃) (resize z U₃))) := by
    simp [Law.subst, ArithTemplates.mulAddLaw, ArithVar.input_subst_assign]
  rw [hc, Fin.sum_univ_three] at key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T + 4 * T ≤ 12 * T)
  have h₃ := Realizes.trans_le l₂ l₃ (N := eqSize (lvl₂ A.c₀ T)) (by omega) (by omega)
    (by have := oR.1; omega) (by have := oR''.1; omega) (by have := oR'.1; omega) oR.2.1
    oR''.2.1 oR'.2.1 (by omega) (by omega)
  exact Realizes.chain_three l₁ key h₃ (by omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; omega)
    le_rfl (by have := oL.1; omega) (by have := oL'.1; omega) (by have := oR'.1; omega)
    (by have := oR.1; omega) oL.2.1 oL'.2.1 oR'.2.1 oR.2.1 (by omega) (by omega)

example : type_of% (@mulPad_addPad.{u} V hyps B₁ B₂ B₃ A.toArithPackage) :=
  fun x y z hB₁ hB₂ hx hy hz he1 hD => by
    classical
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    obtain ⟨_, hzπ⟩ := hz.2.2.exists_realizes
    exact (Realizes.mulPad_addPad A x y z hB₁ hB₂ ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩
      ⟨hz.1, hz.2.1, hzπ⟩ he1 hD).derives

/-! ### The constants and the negative -/

/-- Generator of `addPad_zero`: the erased law at the width `U = max(B, B_c)` after the padding of
the realizer of the operand, then the symmetric of `Eq(x, pad_U x)` by transitivity (the
padding of the constant is the constant of the law). -/
@[blueprint "uni:ring-addpad-zero-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Add}(x,\underline{0}),x)$: the
    erased generator of the law at the padding of $x$ to $U=\max(B_x,B_{0})$, the symmetric of
    $\mathrm{Eq}(x,\mathrm{pad}_Ux)$, and transitivity. -/)]
def addPadZero.gen [DecidableEq V] (Bz : ℕ) (x : Interface V B₁) (πx : PTK.Derivation V) :
    PTK.Derivation V :=
  chainTwo.gen (A.toArithTemplates.addPad x (Interface.const Bz 0 : Interface V Bz))
    (resize x (max B₁ Bz)) x
    (eraseChain.gen 1 (max B₁ Bz) (fun _ => resize x (max B₁ Bz)) .bot
      (fun _ => PTK.canSeqPad.gen x (max B₁ Bz) πx) (A.addZeroGen (max B₁ Bz)))
    (Congr.resizeSelf.gen x (max B₁ Bz))

@[blueprint "uni:ring-addpad-zero"
  (statement := /-- \emph{$\mathsf{Add}(x,\underline{0})=x$ at an operand, as a generator.} Under
    the hypotheses of the library statement, with a realizer of the canonicality of $x$, the
    generator realizes $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Add}(x,\underline{0}),x)$ (the library's bound). -/)]
theorem Realizes.addPad_zero [DecidableEq V] {T e D Bz : ℕ} (x : Interface V B₁)
    {πx : PTK.Derivation V} (hB₁ : 1 ≤ B₁) (hx : Congr.ROperand hyps T e D x πx)
    (hz : Congr.Operand hyps T e D (Interface.const Bz 0 : Interface V Bz)) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (addPadZero.gen A Bz x πx) hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.addPad x (Interface.const Bz 0 : Interface V Bz)) x]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have wz := hz.width_le
  have hU : 1 ≤ max B₁ Bz := le_max_of_le_left hB₁
  have hUT : max B₁ Bz ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := Ring.operand_addPad A.toArithPackage x (Interface.const Bz 0 : Interface V Bz) hU
    hx.operand hz he1 hD₁
  have oX := Realizes.operand_resize hx (le_max_left B₁ Bz) hUT he1 (by omega)
  have key := (A.addZeroLaw_realized _ hU).assign_chain_erase rfl ![resize x (max B₁ Bz)]
    (fun _ => resize x (max B₁ Bz)) (Fin.forall_fin_one.2 rfl) Formula.bot (t := ![4 * T])
    (σ := fun _ => PTK.canSeqPad.gen x (max B₁ Bz) πx) (Fin.forall_fin_one.2 oX.1) (by omega)
    (Fin.forall_fin_one.2 oX.2.1) (by rw [(Congr.size_depth_bot (V := V)).1]; omega)
    (by rw [(Congr.size_depth_bot (V := V)).2]; omega) hD₁ (Fin.forall_fin_one.2 oX.2.2)
  have hc : ((A.toArithTemplates.addZeroLaw (max B₁ Bz)).subst
      (ArithVar.assign ![resize x (max B₁ Bz)])).concl =
      (A.toArithTemplates.addOf (resize x (max B₁ Bz)) (Interface.const (max B₁ Bz) 0) ≐
        resize x (max B₁ Bz)) := by
    simp [Law.subst, ArithTemplates.addZeroLaw, ArithVar.input_subst_assign]
  /-- The left-hand side of the law is the operation of the judgement. -/
  have e₀ : A.toArithTemplates.addOf (resize x (max B₁ Bz)) (Interface.const (max B₁ Bz) 0) =
      A.toArithTemplates.addPad x (Interface.const Bz 0 : Interface V Bz) := by
    rw [← pad_const (V := V) (le_max_right B₁ Bz) 0
      (by rw [Int.natAbs_zero]; exact Nat.two_pow_pos _)]
    rfl
  rw [hc, e₀, Fin.sum_univ_one] at key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T ≤ 12 * T)
  have q := Realizes.resize_self_le A.c₀ hx.operand (le_max_left B₁ Bz) hUT he1 (by omega)
  exact Realizes.chain_two key q (by simp only [Matrix.cons_val_zero]; omega) (by omega)
    (by have := oL.1; omega) (by have := oX.1; omega) (by have := hx.1; omega) oL.2.1
    (by have := oX.2.1; omega) (by have := hx.2.1; omega) (by omega) (by omega)

example : type_of% (@addPad_zero.{u} V hyps B₁ A.toArithPackage) :=
  fun x hB₁  hx hz he1 hD => by
    classical
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    exact (Realizes.addPad_zero A x hB₁  ⟨hx.1, hx.2.1, hxπ⟩ hz he1 hD).derives

/-- Generator of `mulPad_one`: the erased law at the width `U = max(B, B_c)` after the padding of
the realizer of the operand, then the symmetric of `Eq(x, pad_U x)` by transitivity (the
padding of the constant is the constant of the law). -/
@[blueprint "uni:ring-mulpad-one-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Mul}(x,\underline{1}),x)$: the
    erased generator of the law at the padding of $x$ to $U=\max(B_x,B_{1})$, the symmetric of
    $\mathrm{Eq}(x,\mathrm{pad}_Ux)$, and transitivity. -/)]
def mulPadOne.gen [DecidableEq V] (Bz : ℕ) (x : Interface V B₁) (πx : PTK.Derivation V) :
    PTK.Derivation V :=
  chainTwo.gen (A.toArithTemplates.mulPad x (Interface.const Bz 1 : Interface V Bz))
    (resize x (max B₁ Bz)) x
    (eraseChain.gen 1 (max B₁ Bz) (fun _ => resize x (max B₁ Bz)) .bot
      (fun _ => PTK.canSeqPad.gen x (max B₁ Bz) πx) (A.mulOneGen (max B₁ Bz)))
    (Congr.resizeSelf.gen x (max B₁ Bz))

@[blueprint "uni:ring-mulpad-one"
  (statement := /-- \emph{$\mathsf{Mul}(x,\underline{1})=x$ at an operand, as a generator.} Under
    the hypotheses of the library statement, with a realizer of the canonicality of $x$, the
    generator realizes $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Mul}(x,\underline{1}),x)$ (the library's bound). -/)]
theorem Realizes.mulPad_one [DecidableEq V] {T e D Bz : ℕ} (x : Interface V B₁)
    {πx : PTK.Derivation V} (hB₁ : 1 ≤ B₁) (hBz : 1 ≤ Bz)
    (hx : Congr.ROperand hyps T e D x πx)
    (hz : Congr.Operand hyps T e D (Interface.const Bz 1 : Interface V Bz)) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (mulPadOne.gen A Bz x πx) hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.mulPad x (Interface.const Bz 1 : Interface V Bz)) x]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have wz := hz.width_le
  have hU : 1 ≤ max B₁ Bz := le_max_of_le_left hB₁
  have hUT : max B₁ Bz ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := Ring.operand_mulPad A.toArithPackage x (Interface.const Bz 1 : Interface V Bz) hU
    hx.operand hz he1 hD₁
  have oX := Realizes.operand_resize hx (le_max_left B₁ Bz) hUT he1 (by omega)
  have key := (A.mulOneLaw_realized _ hU).assign_chain_erase rfl ![resize x (max B₁ Bz)]
    (fun _ => resize x (max B₁ Bz)) (Fin.forall_fin_one.2 rfl) Formula.bot (t := ![4 * T])
    (σ := fun _ => PTK.canSeqPad.gen x (max B₁ Bz) πx) (Fin.forall_fin_one.2 oX.1) (by omega)
    (Fin.forall_fin_one.2 oX.2.1) (by rw [(Congr.size_depth_bot (V := V)).1]; omega)
    (by rw [(Congr.size_depth_bot (V := V)).2]; omega) hD₁ (Fin.forall_fin_one.2 oX.2.2)
  have hc : ((A.toArithTemplates.mulOneLaw (max B₁ Bz)).subst
      (ArithVar.assign ![resize x (max B₁ Bz)])).concl =
      (A.toArithTemplates.mulOf (resize x (max B₁ Bz)) (Interface.const (max B₁ Bz) 1) ≐
        resize x (max B₁ Bz)) := by
    simp [Law.subst, ArithTemplates.mulOneLaw, ArithVar.input_subst_assign]
  /-- The left-hand side of the law is the operation of the judgement. -/
  have e₀ : A.toArithTemplates.mulOf (resize x (max B₁ Bz)) (Interface.const (max B₁ Bz) 1) =
      A.toArithTemplates.mulPad x (Interface.const Bz 1 : Interface V Bz) := by
    rw [← pad_const (V := V) (le_max_right B₁ Bz) 1
      (by rw [Int.natAbs_one]; exact Nat.one_lt_two_pow (by omega))]
    rfl
  rw [hc, e₀, Fin.sum_univ_one] at key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T ≤ 12 * T)
  have q := Realizes.resize_self_le A.c₀ hx.operand (le_max_left B₁ Bz) hUT he1 (by omega)
  exact Realizes.chain_two key q (by simp only [Matrix.cons_val_zero]; omega) (by omega)
    (by have := oL.1; omega) (by have := oX.1; omega) (by have := hx.1; omega) oL.2.1
    (by have := oX.2.1; omega) (by have := hx.2.1; omega) (by omega) (by omega)

example : type_of% (@mulPad_one.{u} V hyps B₁ A.toArithPackage) :=
  fun x hB₁ hBz hx hz he1 hD => by
    classical
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    exact (Realizes.mulPad_one A x hB₁ hBz ⟨hx.1, hx.2.1, hxπ⟩ hz he1 hD).derives

/-- Generator of `addPad_neg`: the erased law `x + Neg x ≐ 0` at the width `U = max(B, B)` after
the padding of the realizer of the operand, then the symmetric of `Eq(0_{B_0}, 0_{U+1})` by
transitivity. -/
@[blueprint "uni:ring-addpad-neg-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Add}(x,\mathsf{Neg}\,x),
    \underline0)$: the erased generator of the law at the padding of $x$ to its own width, the
    symmetric of $\mathrm{Eq}(\underline0_{B_0},\mathrm{pad}_{U+1}\underline0_{B_0})$, and
    transitivity. -/)]
def addPadNeg.gen [DecidableEq V] (Bz : ℕ) (x : Interface V B₁) (πx : PTK.Derivation V) :
    PTK.Derivation V :=
  chainTwo.gen (A.toArithTemplates.addPad x x.neg)
    (Interface.const (max B₁ B₁ + 1) 0 : Interface V (max B₁ B₁ + 1))
    (Interface.const Bz 0 : Interface V Bz)
    (eraseChain.gen 1 (max B₁ B₁) (fun _ => resize x (max B₁ B₁)) .bot
      (fun _ => PTK.canSeqPad.gen x (max B₁ B₁) πx) (A.addNegGen (max B₁ B₁)))
    (Congr.resizeSelf.gen (Interface.const Bz 0 : Interface V Bz) (max B₁ B₁ + 1))

@[blueprint "uni:ring-addpad-neg"
  (statement := /-- \emph{$x+(-x)=0$ at an operand, as a generator.} Under the hypotheses of
    the library statement, with a realizer of the canonicality of $x$, the generator realizes
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Add}(x,\mathsf{Neg}(x)),\underline0)$ (the library's bound). -/)]
theorem Realizes.addPad_neg [DecidableEq V] {T e D Bz : ℕ} (x : Interface V B₁)
    {πx : PTK.Derivation V} (hB₁ : 1 ≤ B₁) (hBz : Bz ≤ B₁ + 1)
    (hx : Congr.ROperand hyps T e D x πx) (hxn : Congr.Operand hyps T e D x.neg)
    (hz : Congr.Operand hyps T e D (Interface.const Bz 0 : Interface V Bz)) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (addPadNeg.gen A Bz x πx) hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.addPad x x.neg)
        (Interface.const Bz 0 : Interface V Bz)]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have hU : 1 ≤ max B₁ B₁ := le_max_of_le_left hB₁
  have hUT : max B₁ B₁ ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := Ring.operand_addPad A.toArithPackage x x.neg hU hx.operand hxn he1 hD₁
  have oX := Realizes.operand_resize hx (le_max_left B₁ B₁) hUT he1 (by omega)
  have key := (A.addNegLaw_realized _ hU).assign_chain_erase rfl ![resize x (max B₁ B₁)]
    (fun _ => resize x (max B₁ B₁)) (Fin.forall_fin_one.2 rfl) Formula.bot (t := ![4 * T])
    (σ := fun _ => PTK.canSeqPad.gen x (max B₁ B₁) πx) (Fin.forall_fin_one.2 oX.1) (by omega)
    (Fin.forall_fin_one.2 oX.2.1) (by rw [(Congr.size_depth_bot (V := V)).1]; omega)
    (by rw [(Congr.size_depth_bot (V := V)).2]; omega) hD₁ (Fin.forall_fin_one.2 oX.2.2)
  have hc : ((A.toArithTemplates.addNegLaw (max B₁ B₁)).subst
      (ArithVar.assign ![resize x (max B₁ B₁)])).concl =
      (A.toArithTemplates.addOf (resize x (max B₁ B₁)) (resize x (max B₁ B₁)).neg ≐
        Interface.const (max B₁ B₁ + 1) 0) := by
    simp [Law.subst, ArithTemplates.addNegLaw, ArithVar.input_subst_assign]
  /-- The left-hand side of the law is the sum of the judgement. -/
  have e₀ : A.toArithTemplates.addOf (resize x (max B₁ B₁)) (resize x (max B₁ B₁)).neg =
      A.toArithTemplates.addPad x x.neg := by
    have h := neg_pad x (le_max_left B₁ B₁) (by omega)
    change A.toArithTemplates.addOf (x.pad (le_max_left B₁ B₁))
      (x.pad (le_max_left B₁ B₁)).neg = A.toArithTemplates.addOf (x.pad (le_max_left B₁ B₁))
      (x.neg.pad (le_max_left B₁ B₁))
    rw [h]
  rw [hc, e₀, Fin.sum_univ_one] at key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T ≤ 12 * T)
  /-- The constant of the law is the padding of the constant of the judgement. -/
  have e₁ : resize (Interface.const Bz 0 : Interface V Bz) (max B₁ B₁ + 1) =
      Interface.const (max B₁ B₁ + 1) 0 :=
    pad_const (by omega : Bz ≤ max B₁ B₁ + 1) 0
      (by rw [Int.natAbs_zero]; exact Nat.two_pow_pos _)
  have q := Realizes.resize_self_le A.c₀ hz (U := max B₁ B₁ + 1) (by omega) (by omega) he1
    (by omega)
  rw [e₁] at q
  have hzs := EncSize.size_const_le (V := V) (max B₁ B₁ + 1) 0
  have hzd := EncSize.depth_const_le (V := V) (max B₁ B₁ + 1) 0
  exact Realizes.chain_two key q (by simp only [Matrix.cons_val_zero]; omega) (by omega)
    (by have := oL.1; omega) (by omega) (by have := hz.1; omega) oL.2.1 (by omega)
    (by have := hz.2.1; omega) (by omega) (by omega)

example : type_of% (@addPad_neg.{u} V hyps B₁ A.toArithPackage) :=
  fun x hB₁ hBz hx hxn hz he1 hD => by
    classical
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    exact (Realizes.addPad_neg A x hB₁ hBz ⟨hx.1, hx.2.1, hxπ⟩ hxn hz he1 hD).derives

/-! ### The compiled ring axioms -/

section Compile

open CertFO

/-- The generator of `⟹ a + b = b + a` at first-order expressions: `addPadComm.gen` at the
encodings at depth `c` with the generators of their canonicality. -/
@[blueprint "uni:ring-add-comm-gen-fo"
  (statement := /-- The generator of the axiom $\Rightarrow a+b=b+a$ at first-order
    expressions and depth $c$: the generator of commutativity at $[\![a]\!]_c,[\![b]\!]_c$
    with the generators of their canonicality. -/)]
def ringAddComm.gen [DecidableEq V] (c : ℕ) (a b : FExpr V) : PTK.Derivation V :=
  addPadComm.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (Can.canGen A c a) (Can.canGen A c b)

/-- The generator of `⟹ a · b = b · a` at first-order expressions. -/
@[blueprint "uni:ring-mul-comm-gen-fo"
  (statement := /-- The generator of the axiom $\Rightarrow a\cdot b=b\cdot a$ at first-order
    expressions and depth $c$. -/)]
def ringMulComm.gen [DecidableEq V] (c : ℕ) (a b : FExpr V) : PTK.Derivation V :=
  mulPadComm.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (Can.canGen A c a) (Can.canGen A c b)

/-- The generator of `⟹ (a + b) + d = a + (b + d)` at first-order expressions. -/
@[blueprint "uni:ring-add-assoc-gen-fo"
  (statement := /-- The generator of the axiom $\Rightarrow(a+b)+d=a+(b+d)$ at first-order
    expressions and depth $c$. -/)]
def ringAddAssoc.gen [DecidableEq V] (c : ℕ) (a b d : FExpr V) : PTK.Derivation V :=
  addPadAssoc.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (encNT A.toArithTemplates c d).2 (Can.canGen A c a) (Can.canGen A c b) (Can.canGen A c d)

/-- The generator of `⟹ (a · b) · d = a · (b · d)` at first-order expressions. -/
@[blueprint "uni:ring-mul-assoc-gen-fo"
  (statement := /-- The generator of the axiom $\Rightarrow(a\cdot b)\cdot d=
    a\cdot(b\cdot d)$ at first-order expressions and depth $c$. -/)]
def ringMulAssoc.gen [DecidableEq V] (c : ℕ) (a b d : FExpr V) : PTK.Derivation V :=
  mulPadAssoc.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (encNT A.toArithTemplates c d).2 (Can.canGen A c a) (Can.canGen A c b) (Can.canGen A c d)

/-- The generator of `⟹ a · (b + d) = a · b + a · d` at first-order expressions. -/
@[blueprint "uni:ring-mul-add-gen-fo"
  (statement := /-- The generator of the axiom $\Rightarrow a\cdot(b+d)=a\cdot b+a\cdot d$ at
    first-order expressions and depth $c$. -/)]
def ringMulAdd.gen [DecidableEq V] (c : ℕ) (a b d : FExpr V) : PTK.Derivation V :=
  mulPadAddPad.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (encNT A.toArithTemplates c d).2 (Can.canGen A c a) (Can.canGen A c b) (Can.canGen A c d)

/-- The generator of `⟹ a + 0 = a` at a first-order expression (the width of `[[0]]` is a
constant). -/
@[blueprint "uni:ring-add-zero-gen-fo"
  (statement := /-- The generator of the axiom $\Rightarrow a+\underline0=a$ at a first-order
    expression and depth $c$, with the width of $[\![\underline0]\!]$. -/)]
def ringAddZero.gen [DecidableEq V] (c : ℕ) (a : FExpr V) : PTK.Derivation V :=
  addPadZero.gen A (enc A.toArithTemplates (Expr.const 0 : Expr V)).1
    (encNT A.toArithTemplates c a).2 (Can.canGen A c a)

/-- The generator of `⟹ a · 1 = a` at a first-order expression. -/
@[blueprint "uni:ring-mul-one-gen-fo"
  (statement := /-- The generator of the axiom $\Rightarrow a\cdot\underline1=a$ at a
    first-order expression and depth $c$, with the width of $[\![\underline1]\!]$. -/)]
def ringMulOne.gen [DecidableEq V] (c : ℕ) (a : FExpr V) : PTK.Derivation V :=
  mulPadOne.gen A (enc A.toArithTemplates (Expr.const 1 : Expr V)).1
    (encNT A.toArithTemplates c a).2 (Can.canGen A c a)

/-- The generator of `⟹ a + (-a) = 0` at a first-order expression. -/
@[blueprint "uni:ring-add-neg-gen-fo"
  (statement := /-- The generator of the axiom $\Rightarrow a+(-a)=\underline0$ at a
    first-order expression and depth $c$, with the width of $[\![\underline0]\!]$. -/)]
def ringAddNeg.gen [DecidableEq V] (c : ℕ) (a : FExpr V) : PTK.Derivation V :=
  addPadNeg.gen A (enc A.toArithTemplates (Expr.const 0 : Expr V)).1
    (encNT A.toArithTemplates c a).2 (Can.canGen A c a)

/-- **The ring axioms compile, with named generators** (`Cert.compile_ring` at first-order
expressions with full tables; the library's bound). -/
@[blueprint "uni:ring-compile-realized"
  (statement := /-- \emph{(R) compiles, with generators.} For every arithmetic package with
    law generators and every $c$ there is $K$ such that for all first-order expressions
    $a,b,d$ with full tables the generators of the eight ring axioms at depth $c$ realize
    their compilations with constant $K$ (depth $D(d_0,c)$, size $K\cdot\mathrm{cost}^K$, no
    hypotheses). -/)]
theorem compile_ring_realized (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V]
    (a b d : FExpr V), a.full = true → b.full = true → d.full = true →
    ((Axiom.addComm a.toExpr b.toExpr).judgement.depth ≤ c →
      PTK.Realizes (ringAddComm.gen A c a b) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.addComm a.toExpr b.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.addComm a.toExpr b.toExpr).judgement)) ∧
    ((Axiom.addAssoc a.toExpr b.toExpr d.toExpr).judgement.depth ≤ c →
      PTK.Realizes (ringAddAssoc.gen A c a b d) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.addAssoc a.toExpr b.toExpr d.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.addAssoc a.toExpr b.toExpr d.toExpr).judgement)) ∧
    ((Axiom.addZero a.toExpr).judgement.depth ≤ c →
      PTK.Realizes (ringAddZero.gen A c a) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.addZero a.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.addZero a.toExpr).judgement)) ∧
    ((Axiom.addNeg a.toExpr).judgement.depth ≤ c →
      PTK.Realizes (ringAddNeg.gen A c a) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.addNeg a.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.addNeg a.toExpr).judgement)) ∧
    ((Axiom.mulComm a.toExpr b.toExpr).judgement.depth ≤ c →
      PTK.Realizes (ringMulComm.gen A c a b) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.mulComm a.toExpr b.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.mulComm a.toExpr b.toExpr).judgement)) ∧
    ((Axiom.mulAssoc a.toExpr b.toExpr d.toExpr).judgement.depth ≤ c →
      PTK.Realizes (ringMulAssoc.gen A c a b d) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.mulAssoc a.toExpr b.toExpr d.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.mulAssoc a.toExpr b.toExpr d.toExpr).judgement)) ∧
    ((Axiom.mulOne a.toExpr).judgement.depth ≤ c →
      PTK.Realizes (ringMulOne.gen A c a) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.mulOne a.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.mulOne a.toExpr).judgement)) ∧
    ((Axiom.mulAdd a.toExpr b.toExpr d.toExpr).judgement.depth ≤ c →
      PTK.Realizes (ringMulAdd.gen A c a b d) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.mulAdd a.toExpr b.toExpr d.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.mulAdd a.toExpr b.toExpr d.toExpr).judgement)) := by
  /-- Step 0 (constants and operands), as in the library: the encodings of the first-order
  expressions with full tables are operands with the realizers of the generator of
  canonicality (`Congr.Realizes.exists_operand`), and $K=K_2Q^{K_2}+QK_2$. -/
  obtain ⟨Q, hQ1, hQ⟩ := Congr.Realizes.exists_operand A c
  obtain ⟨K₂, hK₂⟩ := polyBdd_ringSize A.c₀
  have hDk : compileDepth A.d₀ c = c * (A.d₀ + 2) + 2 * (A.d₀ + 2) + 8 := by
    unfold compileDepth
    ring
  have he1 : 1 ≤ 3 + c * (A.d₀ + 2) := by omega
  have hD : 2 * A.d₀ + (3 + c * (A.d₀ + 2)) + 4 ≤ compileDepth A.d₀ c := by omega
  have op : ∀ (V : Type u) [DecidableEq V] (e : FExpr V) (n : ℕ), e.full = true →
      e.toExpr.opDepth ≤ c → e.toExpr.size ≤ n →
      Congr.ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + c * (A.d₀ + 2))
        (compileDepth A.d₀ c) (enc A.toArithTemplates e.toExpr).2 (Can.canGen A c e) :=
    fun V _ e n hf he hn => hQ V e c n _ hf (by rwa [← FExpr.opDepth_toExpr]) le_rfl
      (by rwa [← FExpr.size_toExpr]) (by omega)
  have fin : ∀ n : ℕ, 1 ≤ n → ringSize A.c₀ (Q * n ^ Q) ≤
      (K₂ * Q ^ K₂ + Q * K₂) * n ^ (K₂ * Q ^ K₂ + Q * K₂) := fun n hn =>
    Order.le_of_polyBdd hn (hK₂ _ (Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn)))
  have eN : ∀ (V : Type u) (e : FExpr V), e.toExpr.opDepth ≤ c →
      encNT A.toArithTemplates c e = enc A.toArithTemplates e.toExpr := fun V e he =>
    encNT_eq _ c e (by rwa [← FExpr.opDepth_toExpr])
  refine ⟨K₂ * Q ^ K₂ + Q * K₂, fun V _ a b d hfa hfb hfd =>
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · /-- Step 1 ($a+b=b+a$). -/
    intro hc
    have hdep : a.toExpr.opDepth ≤ c ∧ b.toExpr.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth] at hc
      omega
    have hcost : a.toExpr.size + b.toExpr.size ≤ (Axiom.addComm a.toExpr b.toExpr).cost := by
      change _ ≤ (Axiom.addComm a.toExpr b.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.addComm a.toExpr b.toExpr).cost := by
      have := Expr.size_pos a.toExpr
      omega
    unfold ringAddComm.gen
    rw [eN V a hdep.1, eN V b hdep.2]
    exact (Realizes.addPad_comm A _ _ (one_le_enc_fst _ _) (op V a _ hfa hdep.1 (by omega))
      (op V b _ hfb hdep.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 2 ($(a+b)+d=a+(b+d)$). -/
    intro hc
    have hdep : a.toExpr.opDepth ≤ c ∧ b.toExpr.opDepth ≤ c ∧ d.toExpr.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth] at hc
      omega
    have hcost : a.toExpr.size + b.toExpr.size + d.toExpr.size ≤
        (Axiom.addAssoc a.toExpr b.toExpr d.toExpr).cost := by
      change _ ≤ (Axiom.addAssoc a.toExpr b.toExpr d.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.addAssoc a.toExpr b.toExpr d.toExpr).cost := by
      have := Expr.size_pos a.toExpr
      omega
    unfold ringAddAssoc.gen
    rw [eN V a hdep.1, eN V b hdep.2.1, eN V d hdep.2.2]
    exact (Realizes.addPad_assoc A _ _ _ (one_le_enc_fst _ _) (one_le_enc_fst _ _)
      (op V a _ hfa hdep.1 (by omega)) (op V b _ hfb hdep.2.1 (by omega))
      (op V d _ hfd hdep.2.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 3 ($a+\underline0=a$). -/
    intro hc
    have hdep : a.toExpr.opDepth ≤ c ∧ (Expr.const 0 : Expr V).opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth] at hc
      simp only [Expr.opDepth]
      omega
    have hcost : a.toExpr.size + (Expr.const 0 : Expr V).size ≤
        (Axiom.addZero a.toExpr).cost := by
      change _ ≤ (Axiom.addZero a.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.addZero a.toExpr).cost := by
      have := Expr.size_pos a.toExpr
      omega
    unfold ringAddZero.gen
    rw [eN V a hdep.1]
    exact (Realizes.addPad_zero A (Bz := (enc A.toArithTemplates (Expr.const 0 : Expr V)).1) _
      (one_le_enc_fst _ _) (op V a _ hfa hdep.1 (by omega))
      (op V (.const 0) _ rfl hdep.2
          (by change (Expr.const 0 : Expr V).size ≤ _; omega)).operand he1 hD).mono_bounds
      le_rfl (fin _ hn)
  · /-- Step 4 ($a+(-a)=\underline0$). -/
    intro hc
    have hdep : a.toExpr.opDepth ≤ c ∧ (Expr.neg a.toExpr).opDepth ≤ c ∧
        (Expr.const 0 : Expr V).opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth] at hc
      simp only [Expr.opDepth]
      omega
    have hcost : (Expr.neg a.toExpr).size + (Expr.const 0 : Expr V).size ≤
        (Axiom.addNeg a.toExpr).cost := by
      change _ ≤ (Axiom.addNeg a.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hsn : a.toExpr.size ≤ (Expr.neg a.toExpr).size := by
      simp only [Expr.size]
      omega
    have hn : 1 ≤ (Axiom.addNeg a.toExpr).cost := by
      have := Expr.size_pos a.toExpr
      omega
    unfold ringAddNeg.gen
    rw [eN V a hdep.1]
    exact (Realizes.addPad_neg A (Bz := (enc A.toArithTemplates (Expr.const 0 : Expr V)).1) _
      (one_le_enc_fst _ _)
      (by rw [Order.enc_zero_fst]; exact Nat.le_add_left 1 _)
      (op V a _ hfa hdep.1 (by omega)) (op V (.neg a) _ hfa hdep.2.1
        (by change (Expr.neg a.toExpr).size ≤ _; omega)).operand
      (op V (.const 0) _ rfl hdep.2.2
        (by change (Expr.const 0 : Expr V).size ≤ _; omega)).operand he1 hD).mono_bounds le_rfl
      (fin _ hn)
  · /-- Step 5 ($a\cdot b=b\cdot a$). -/
    intro hc
    have hdep : a.toExpr.opDepth ≤ c ∧ b.toExpr.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth] at hc
      omega
    have hcost : a.toExpr.size + b.toExpr.size ≤ (Axiom.mulComm a.toExpr b.toExpr).cost := by
      change _ ≤ (Axiom.mulComm a.toExpr b.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.mulComm a.toExpr b.toExpr).cost := by
      have := Expr.size_pos a.toExpr
      omega
    unfold ringMulComm.gen
    rw [eN V a hdep.1, eN V b hdep.2]
    exact (Realizes.mulPad_comm A _ _ (one_le_enc_fst _ _) (op V a _ hfa hdep.1 (by omega))
      (op V b _ hfb hdep.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 6 ($(a\cdot b)\cdot d=a\cdot(b\cdot d)$). -/
    intro hc
    have hdep : a.toExpr.opDepth ≤ c ∧ b.toExpr.opDepth ≤ c ∧ d.toExpr.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth] at hc
      omega
    have hcost : a.toExpr.size + b.toExpr.size + d.toExpr.size ≤
        (Axiom.mulAssoc a.toExpr b.toExpr d.toExpr).cost := by
      change _ ≤ (Axiom.mulAssoc a.toExpr b.toExpr d.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.mulAssoc a.toExpr b.toExpr d.toExpr).cost := by
      have := Expr.size_pos a.toExpr
      omega
    unfold ringMulAssoc.gen
    rw [eN V a hdep.1, eN V b hdep.2.1, eN V d hdep.2.2]
    exact (Realizes.mulPad_assoc A _ _ _ (one_le_enc_fst _ _) (one_le_enc_fst _ _)
      (op V a _ hfa hdep.1 (by omega)) (op V b _ hfb hdep.2.1 (by omega))
      (op V d _ hfd hdep.2.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 7 ($a\cdot\underline1=a$). -/
    intro hc
    have hdep : a.toExpr.opDepth ≤ c ∧ (Expr.const 1 : Expr V).opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth] at hc
      simp only [Expr.opDepth]
      omega
    have hcost : a.toExpr.size + (Expr.const 1 : Expr V).size ≤
        (Axiom.mulOne a.toExpr).cost := by
      change _ ≤ (Axiom.mulOne a.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.mulOne a.toExpr).cost := by
      have := Expr.size_pos a.toExpr
      omega
    unfold ringMulOne.gen
    rw [eN V a hdep.1]
    exact (Realizes.mulPad_one A (Bz := (enc A.toArithTemplates (Expr.const 1 : Expr V)).1) _
      (one_le_enc_fst _ _) (one_le_enc_fst _ _) (op V a _ hfa hdep.1 (by omega))
      (op V (.const 1) _ rfl hdep.2
        (by change (Expr.const 1 : Expr V).size ≤ _; omega)).operand he1 hD).mono_bounds
      le_rfl (fin _ hn)
  · /-- Step 8 ($a\cdot(b+d)=a\cdot b+a\cdot d$). -/
    intro hc
    have hdep : a.toExpr.opDepth ≤ c ∧ b.toExpr.opDepth ≤ c ∧ d.toExpr.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
        Expr.opDepth] at hc
      omega
    have hcost : a.toExpr.size + b.toExpr.size + d.toExpr.size ≤
        (Axiom.mulAdd a.toExpr b.toExpr d.toExpr).cost := by
      change _ ≤ (Axiom.mulAdd a.toExpr b.toExpr d.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.mulAdd a.toExpr b.toExpr d.toExpr).cost := by
      have := Expr.size_pos a.toExpr
      omega
    unfold ringMulAdd.gen
    rw [eN V a hdep.1, eN V b hdep.2.1, eN V d hdep.2.2]
    exact (Realizes.mulPad_addPad A _ _ _ (one_le_enc_fst _ _) (one_le_enc_fst _ _)
      (op V a _ hfa hdep.1 (by omega)) (op V b _ hfb hdep.2.1 (by omega))
      (op V d _ hfd hdep.2.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)

/-- **The ring axioms compile, uniformly**: the end statement for the constructed package, at
the raw first-order axioms (the form of `Order.compile_order_fo`). -/
@[blueprint "uni:ring-compile-fo"
  (statement := /-- \emph{(R) compiles, uniformly.} For every $c$ there is $K$ such that for
    all first-order expressions $a,b,d$ with full tables the generators of the eight ring
    axioms at depth $c$, for the constructed arithmetic package with law generators, realize
    the sequents $[\![J]\!]_c$ of the judgements $J$ of the raw axioms with depth $D(d_0,c)$
    and size $K\cdot\mathrm{cost}^K$, whenever $J$ has operation depth $\le c$. -/)]
theorem compile_ring_fo (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (a b d : FExpr V),
    a.full = true → b.full = true → d.full = true →
    ((FAxiom.addComm a b).judgement.depth ≤ c →
      PTK.Realizes (ringAddComm.gen arithPackageGen c a b) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.addComm a b).cost ^ K) (encJN c (FAxiom.addComm a b).judgement)) ∧
    ((FAxiom.addAssoc a b d).judgement.depth ≤ c →
      PTK.Realizes (ringAddAssoc.gen arithPackageGen c a b d) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.addAssoc a b d).cost ^ K) (encJN c (FAxiom.addAssoc a b d).judgement)) ∧
    ((FAxiom.addZero a).judgement.depth ≤ c →
      PTK.Realizes (ringAddZero.gen arithPackageGen c a) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.addZero a).cost ^ K) (encJN c (FAxiom.addZero a).judgement)) ∧
    ((FAxiom.addNeg a).judgement.depth ≤ c →
      PTK.Realizes (ringAddNeg.gen arithPackageGen c a) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.addNeg a).cost ^ K) (encJN c (FAxiom.addNeg a).judgement)) ∧
    ((FAxiom.mulComm a b).judgement.depth ≤ c →
      PTK.Realizes (ringMulComm.gen arithPackageGen c a b) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.mulComm a b).cost ^ K) (encJN c (FAxiom.mulComm a b).judgement)) ∧
    ((FAxiom.mulAssoc a b d).judgement.depth ≤ c →
      PTK.Realizes (ringMulAssoc.gen arithPackageGen c a b d) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.mulAssoc a b d).cost ^ K) (encJN c (FAxiom.mulAssoc a b d).judgement)) ∧
    ((FAxiom.mulOne a).judgement.depth ≤ c →
      PTK.Realizes (ringMulOne.gen arithPackageGen c a) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.mulOne a).cost ^ K) (encJN c (FAxiom.mulOne a).judgement)) ∧
    ((FAxiom.mulAdd a b d).judgement.depth ≤ c →
      PTK.Realizes (ringMulAdd.gen arithPackageGen c a b d) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.mulAdd a b d).cost ^ K) (encJN c (FAxiom.mulAdd a b d).judgement)) := by
  obtain ⟨K, hK⟩ := compile_ring_realized arithPackageGen c
  refine ⟨K, fun V _ a b d hfa hfb hfd => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hK V a b d hfa hfb hfd
  have hT : Tpl = arithPackageGen.toArithTemplates := tpl_eq.trans arithPackageGen_templates.symm
  /-- The translated judgement, cost and depth of a raw axiom. -/
  have key : ∀ (f : FAxiom V) (g : Axiom V) (hf : f.ok = true) {π : PTK.Derivation V},
      f.toAxiom hf = g → f.judgement.depth ≤ c →
      (g.judgement.depth ≤ c → PTK.Realizes π ∅ (compileDepth arithPackageGen.d₀ c)
        (K * g.cost ^ K) (encJ arithPackageGen.toArithTemplates g.judgement)) →
      PTK.Realizes π ∅ (compileDepth arithPackage.d₀ c) (K * f.cost ^ K)
        (encJN c f.judgement) := by
    intro f g hf π hg hc h
    have hJ : f.judgement.toJ = g.judgement := by rw [← hg, FAxiom.judgement_toAxiom]
    have hd : g.judgement.depth ≤ c := by rwa [← hJ, FJudgement.depth_toJ]
    rw [encJN_eq hc, hJ, hT, ← FAxiom.cost_toAxiom f hf, hg, ← arithPackageGen_d₀]
    exact h hd
  exact ⟨fun hc => key _ _ rfl rfl hc h₁, fun hc => key _ _ rfl rfl hc h₂,
    fun hc => key _ _ rfl rfl hc h₃, fun hc => key _ _ rfl rfl hc h₄,
    fun hc => key _ _ rfl rfl hc h₅, fun hc => key _ _ rfl rfl hc h₆,
    fun hc => key _ _ rfl rfl hc h₇, fun hc => key _ _ rfl rfl hc h₈⟩

/-- The library's form: the translated ring axioms compile, for the constructed arithmetic
package; the derivations are the ones of the generators. -/
@[blueprint "uni:ring-compile-fo-axiom"
  (statement := /-- For every $c$ there is $K$ such that the eight ring axioms at first-order
    expressions with full tables, translated to the certified calculus, compile with constant
    $K$ for the constructed arithmetic package (the form of the library's Lemma). -/)]
theorem compile_ring_fo_compiles (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V]
    (a b d : FExpr V), a.full = true → b.full = true → d.full = true →
    AxiomCompiles arithPackage c K ((FAxiom.addComm a b).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.addAssoc a b d).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.addZero a).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.addNeg a).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.mulComm a b).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.mulAssoc a b d).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.mulOne a).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.mulAdd a b d).toAxiom rfl) := by
  obtain ⟨K, hK⟩ := compile_ring_fo c
  refine ⟨K, fun V _ a b d hfa hfb hfd => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hK V a b d hfa hfb hfd
  have key : ∀ (f : FAxiom V) (hf : f.ok = true) {π : PTK.Derivation V},
      (f.judgement.depth ≤ c → PTK.Realizes π ∅ (compileDepth arithPackage.d₀ c)
        (K * f.cost ^ K) (encJN c f.judgement)) →
      AxiomCompiles arithPackage c K (f.toAxiom hf) := by
    intro f hf π h hc
    rw [FAxiom.judgement_toAxiom] at hc ⊢
    rw [FJudgement.depth_toJ] at hc
    rw [FAxiom.cost_toAxiom, ← tpl_eq, ← encJN_eq (k := c) hc]
    exact (h hc).derives
  exact ⟨key _ rfl h₁, key _ rfl h₂, key _ rfl h₃, key _ rfl h₄, key _ rfl h₅, key _ rfl h₆,
    key _ rfl h₇, key _ rfl h₈⟩

/-- `Cert.compile_ring` recovered, for the package of a package with law generators, through
the first-order form `ofExpr` (full by construction; the same operation depths, sizes and
encodings). -/
example (A : ArithPackageGen) : type_of% (@compile_ring.{u} A.toArithPackage) := by
  intro c
  obtain ⟨K, hK⟩ := compile_ring_realized A c
  refine ⟨K, fun V a b d => ?_⟩
  classical
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hK V (ofExpr a) (ofExpr b) (ofExpr d)
    (FExpr.full_ofExpr a) (FExpr.full_ofExpr b) (FExpr.full_ofExpr d)
  have ea := enc_toExpr_ofExpr A.toArithTemplates a
  have eb := enc_toExpr_ofExpr A.toArithTemplates b
  have ed := enc_toExpr_ofExpr A.toArithTemplates d
  have da : (ofExpr a).toExpr.opDepth = a.opDepth := by
    rw [FExpr.opDepth_toExpr, opDepth_ofExpr]
  have db : (ofExpr b).toExpr.opDepth = b.opDepth := by
    rw [FExpr.opDepth_toExpr, opDepth_ofExpr]
  have dd : (ofExpr d).toExpr.opDepth = d.opDepth := by
    rw [FExpr.opDepth_toExpr, opDepth_ofExpr]
  have sa : (ofExpr a).toExpr.size = a.size := by rw [FExpr.size_toExpr, size_ofExpr]
  have sb : (ofExpr b).toExpr.size = b.size := by rw [FExpr.size_toExpr, size_ofExpr]
  have sd : (ofExpr d).toExpr.size = d.size := by rw [FExpr.size_toExpr, size_ofExpr]
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_,
    fun hc => ?_, fun hc => ?_⟩
  · have h := h₁ (by
      simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        da, db] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, sb, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea, eb] at h
    exact h.derives
  · have h := h₂ (by
      simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        da, db, dd] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, sb, sd, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea, eb, ed] at h
    exact h.derives
  · have h := h₃ (by
      simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        da] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea] at h
    exact h.derives
  · have h := h₄ (by
      simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        da] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea] at h
    exact h.derives
  · have h := h₅ (by
      simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        da, db] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, sb, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea, eb] at h
    exact h.derives
  · have h := h₆ (by
      simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        da, db, dd] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, sb, sd, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea, eb, ed] at h
    exact h.derives
  · have h := h₇ (by
      simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        da] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea] at h
    exact h.derives
  · have h := h₈ (by
      simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        da, db, dd] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, sb, sd, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea, eb, ed] at h
    exact h.derives

end Compile

end Ring

end Cert

end TC0SubExp
