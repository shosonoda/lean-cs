import TC0SubExp.Uniform.Compile.CongrB

/-!
# The congruence of the operations as packs, part C (stage U4, part Q3, `Congr`)

The twin of `TC0SubExp/Cert/Compile/Congr.lean` from the congruence of the operations for
operands of different widths to the end: `eqFormula_{add,mul}Pad_{congr,resize}`,
`eqFormula_{sum,prod}Of_congr_cast`, `eqFormula_{sum,prod}Of_list_{congr,resize}`,
`enc_{add,mul,sum,prod}_eq`, `ctx_derives`, and the realized form of `compile_congr` (in
`CongrD.lean`). The conventions are those of `CongrA.lean` and `CongrB.lean`.

Forms:
* operands carry realizers of their canonicality (`ROperand`); the operands of a list and the
  equalities of two lists are realized by families on the positions;
* the congruence of the families of two lists of the same length reads the second family with
  its own index type (`sumOfCongr.gen` takes `x : Fin m → …` and `x' : Fin m' → …`): the
  statements with a cast of the index type (`_congr_cast`) need no reindexing lemma;
* **bounds**: the statements that use the congruence of a template have three times the
  library's size (`3 * bound A.c₀ T`, `3 * congrSize …`); the changes of width keep the
  library's bound.
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace Cert

namespace Congr

variable {V : Type u} {hyps : Set (Sequent V)} {Γ : List (Formula V)} {d s s₁ s₂ s₃ : ℕ}
  {B B' B'' : ℕ}

section Ops

variable (A : ArithPackageGen)

/-- Generator of `eqFormula_addPad_congr`: the two padding bridges and the congruence at the
common width `U`, joined by the bridge. -/
@[blueprint "uni:congr-addpad-congr-gen"
  (statement := /-- The generator of the congruence of $\mathsf{Add}$ for operands of different
    widths: the padding bridges of the two sums to the common width $U$ and the congruence at
    width $U$, joined by symmetry and two transitivities. -/)]
def addPadCongr.gen [DecidableEq V] {B₁ B₂ B₁' B₂' : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) (x' : Interface V B₁') (y' : Interface V B₂') (Γ : List (Formula V))
    (πx πy πx' πy' ρ₁ ρ₂ : PTK.Derivation V) : PTK.Derivation V :=
  bridge.gen (A.toArithTemplates.addPad x y)
    (A.toArithTemplates.addOf (resize x (max (max B₁ B₂) (max B₁' B₂')))
      (resize y (max (max B₁ B₂) (max B₁' B₂'))))
    (A.toArithTemplates.addOf (resize x' (max (max B₁ B₂) (max B₁' B₂')))
      (resize y' (max (max B₁ B₂) (max B₁' B₂'))))
    (A.toArithTemplates.addPad x' y') Γ
    (addOfResize.gen A (le_max_left (max B₁ B₂) (max B₁' B₂')) x y πx πy)
    (addOfCongr.gen A.toArithPackage (max (max B₁ B₂) (max B₁' B₂')) x y x' y' Γ ρ₁ ρ₂)
    (addOfResize.gen A (le_max_right (max B₁ B₂) (max B₁' B₂')) x' y' πx' πy')

/-- The realized form of `Cert.Congr.eqFormula_addPad_congr` (size `3 * bound A.c₀ T`). -/
@[blueprint "uni:congr-addpad-congr"
  (statement := /-- \emph{Congruence of $\mathsf{Add}$ for operands of different widths, as a
    generator.} Under the hypotheses of the library statement, the operands with realizers of
    their canonicality and the equalities with realizers $\rho_1,\rho_2$, the generator
    realizes $\mathsf{PTK}[D,\ 3\beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(\mathsf{Add}(x,y),\mathsf{Add}(x',y'))$ (three times the library's size). -/)]
theorem Realizes.eqFormula_addPad_congr [DecidableEq V] {B₁ B₂ B₁' B₂' : ℕ}
    (x : Interface V B₁) (y : Interface V B₂) (x' : Interface V B₁') (y' : Interface V B₂')
    (Γ : List (Formula V)) {T e D : ℕ} {πx πy πx' πy' ρ₁ ρ₂ : PTK.Derivation V}
    (hW : 1 ≤ max B₁ B₂) (hW' : 1 ≤ max B₁' B₂')
    (hx : ROperand hyps T e D x πx) (hy : ROperand hyps T e D y πy)
    (hx' : ROperand hyps T e D x' πx') (hy' : ROperand hyps T e D y' πy')
    (h₁ : PTK.Realizes ρ₁ hyps D s (Γ ⟹ [eqFormula x x']))
    (h₂ : PTK.Realizes ρ₂ hyps D s (Γ ⟹ [eqFormula y y']))
    (hs : s ≤ 137 * T ^ 3) (hg : Formula.sizeList Γ ≤ 54 * T ^ 3) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (addPadCongr.gen A x y x' y' Γ πx πy πx' πy' ρ₁ ρ₂) hyps D (3 * bound A.c₀ T)
      (Γ ⟹ [eqFormula (A.toArithTemplates.addPad x y) (A.toArithTemplates.addPad x' y')]) := by
  have wx := hx.width_le
  have wy := hy.width_le
  have wx' := hx'.width_le
  have wy' := hy'.width_le
  have hT1 : 1 ≤ T := by omega
  have hWU : max B₁ B₂ ≤ max (max B₁ B₂) (max B₁' B₂') := le_max_left _ _
  have hWU' : max B₁' B₂' ≤ max (max B₁ B₂) (max B₁' B₂') := le_max_right _ _
  have hUT : max (max B₁ B₂) (max B₁' B₂') ≤ T := by omega
  have hU1 : 1 ≤ max (max B₁ B₂) (max B₁' B₂') := hW.trans hWU
  have p₁ := Realizes.eqFormula_addOf_resize A x y hW hWU (le_max_left _ _) (le_max_right _ _)
    hx.1 hy.1 hx.2.1 hy.2.1 he1 hD hx.2.2 hy.2.2
  have p₂ := Realizes.eqFormula_addOf_resize A x' y' hW' hWU' (le_max_left _ _)
    (le_max_right _ _) hx'.1 hy'.1 hx'.2.1 hy'.2.1 he1 hD hx'.2.2 hy'.2.2
  have c := Realizes.eqFormula_addOf_congr A.toArithPackage x y x' y' hU1 (by omega) (by omega)
    (by omega) (by omega) Γ h₁ h₂ hx.1 hy.1 hx'.1 hy'.1 hx.2.1 hy.2.1 hx'.2.1 hy'.2.1 he1 le_rfl
    hD
  have hSU := A.size_add_le _ hU1
  have hdU := A.depth_add_le _ hU1
  have hZ := size_depth_subst_pair (A.add _) x y hW (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1
    ((A.size_add_le _ hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_add_le _ hW)
  have hZ' := size_depth_subst_pair (A.add _) x' y' hW' (le_max_left _ _) (le_max_right _ _)
    hx'.1 hy'.1 hx'.2.1 hy'.2.1 he1
    ((A.size_add_le _ hW').trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU' _)))
    (A.depth_add_le _ hW')
  have ht : T + T + 2 * (T + max (max B₁ B₂) (max B₁' B₂') + 1) ≤ 8 * T ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) T
    omega
  exact Realizes.congr_chain p₁ c p₂ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_pair (A.add _) x y hU1 (by omega) (by omega) hx.1 hy.1 hx.2.1 hy.2.1
      he1 hSU hdU)
    (size_depth_subst_pair (A.add _) x' y' hU1 (by omega) (by omega) hx'.1 hy'.1 hx'.2.1
      hy'.2.1 he1 hSU hdU)
    ⟨hZ'.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ'.2⟩ he1 hD
    (one_le_c₀ A.toArithPackage) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg hs ht ht

/-- Generator of `eqFormula_addPad_resize`: the symmetry of the padding bridge. -/
@[blueprint "uni:congr-addpad-resize-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Add}(x,y),
    \mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy))$: the symmetry of the padding bridge. -/)]
def addPadResize.gen [DecidableEq V] {B₁ B₂ U : ℕ} (hWU : max B₁ B₂ ≤ U) (x : Interface V B₁)
    (y : Interface V B₂) (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  symmOf.gen (A.toArithTemplates.addOf (resize x U) (resize y U))
    (A.toArithTemplates.addPad x y) [] (addOfResize.gen A hWU x y πx πy)

/-- The realized form of `Cert.Congr.eqFormula_addPad_resize` (the library's bound). -/
@[blueprint "uni:congr-addpad-resize"
  (statement := /-- \emph{$\mathsf{Add}$ at any larger width, as a generator}, with the
    library's bound $\beta'(c_0,T)$. -/)]
theorem Realizes.eqFormula_addPad_resize [DecidableEq V] {B₁ B₂ U : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) {T e D : ℕ} {πx πy : PTK.Derivation V} (hW : 1 ≤ max B₁ B₂)
    (hWU : max B₁ B₂ ≤ U) (hUT : U ≤ T) (hx : ROperand hyps T e D x πx)
    (hy : ROperand hyps T e D y πy) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (addPadResize.gen A hWU x y πx πy) hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.addPad x y)
        (A.toArithTemplates.addOf (resize x U) (resize y U))]) := by
  have hT1 : 1 ≤ T := by have := hx.width_le; omega
  have hU1 : 1 ≤ U := hW.trans hWU
  have p₁ := Realizes.eqFormula_addOf_resize A x y hW hWU (le_max_left _ _) (le_max_right _ _)
    hx.1 hy.1 hx.2.1 hy.2.1 he1 hD hx.2.2 hy.2.2
  have hZ := size_depth_subst_pair (A.add _) x y hW (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1
    ((A.size_add_le _ hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_add_le _ hW)
  have ht : T + T + 2 * (T + U + 1) ≤ 8 * T ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) T
    omega
  exact Realizes.resize_chain p₁ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_pair (A.add _) x y hU1 (by omega) (by omega) hx.1 hy.1 hx.2.1 hy.2.1
      he1 (A.size_add_le _ hU1) (A.depth_add_le _ hU1))
    he1 hD (one_le_c₀ A.toArithPackage) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ht

example [DecidableEq V] : type_of% (@eqFormula_addPad_resize.{u} V hyps A.toArithPackage) :=
  fun x y _ _ _ hW hWU hUT hx hy he1 hD => by
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    exact (Realizes.eqFormula_addPad_resize A x y hW hWU hUT ⟨hx.1, hx.2.1, hxπ⟩
      ⟨hy.1, hy.2.1, hyπ⟩ he1 hD).derives

/-- Generator of `eqFormula_mulPad_congr`: the two pmuling bridges and the congruence at the
common width `U`, joined by the bridge. -/
@[blueprint "uni:congr-mulpad-congr-gen"
  (statement := /-- The generator of the congruence of $\mathsf{Mul}$ for operands of different
    widths: the pmuling bridges of the two sums to the common width $U$ and the congruence at
    width $U$, joined by symmetry and two transitivities. -/)]
def mulPadCongr.gen [DecidableEq V] {B₁ B₂ B₁' B₂' : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) (x' : Interface V B₁') (y' : Interface V B₂') (Γ : List (Formula V))
    (πx πy πx' πy' ρ₁ ρ₂ : PTK.Derivation V) : PTK.Derivation V :=
  bridge.gen (A.toArithTemplates.mulPad x y)
    (A.toArithTemplates.mulOf (resize x (max (max B₁ B₂) (max B₁' B₂')))
      (resize y (max (max B₁ B₂) (max B₁' B₂'))))
    (A.toArithTemplates.mulOf (resize x' (max (max B₁ B₂) (max B₁' B₂')))
      (resize y' (max (max B₁ B₂) (max B₁' B₂'))))
    (A.toArithTemplates.mulPad x' y') Γ
    (mulOfResize.gen A (le_max_left (max B₁ B₂) (max B₁' B₂')) x y πx πy)
    (mulOfCongr.gen A.toArithPackage (max (max B₁ B₂) (max B₁' B₂')) x y x' y' Γ ρ₁ ρ₂)
    (mulOfResize.gen A (le_max_right (max B₁ B₂) (max B₁' B₂')) x' y' πx' πy')

/-- The realized form of `Cert.Congr.eqFormula_mulPad_congr` (size `3 * bound A.c₀ T`). -/
@[blueprint "uni:congr-mulpad-congr"
  (statement := /-- \emph{Congruence of $\mathsf{Mul}$ for operands of different widths, as a
    generator.} Under the hypotheses of the library statement, the operands with realizers of
    their canonicality and the equalities with realizers $\rho_1,\rho_2$, the generator
    realizes $\mathsf{PTK}[D,\ 3\beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(\mathsf{Mul}(x,y),\mathsf{Mul}(x',y'))$ (three times the library's size). -/)]
theorem Realizes.eqFormula_mulPad_congr [DecidableEq V] {B₁ B₂ B₁' B₂' : ℕ}
    (x : Interface V B₁) (y : Interface V B₂) (x' : Interface V B₁') (y' : Interface V B₂')
    (Γ : List (Formula V)) {T e D : ℕ} {πx πy πx' πy' ρ₁ ρ₂ : PTK.Derivation V}
    (hW : 1 ≤ max B₁ B₂) (hW' : 1 ≤ max B₁' B₂')
    (hx : ROperand hyps T e D x πx) (hy : ROperand hyps T e D y πy)
    (hx' : ROperand hyps T e D x' πx') (hy' : ROperand hyps T e D y' πy')
    (h₁ : PTK.Realizes ρ₁ hyps D s (Γ ⟹ [eqFormula x x']))
    (h₂ : PTK.Realizes ρ₂ hyps D s (Γ ⟹ [eqFormula y y']))
    (hs : s ≤ 137 * T ^ 3) (hg : Formula.sizeList Γ ≤ 54 * T ^ 3) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (mulPadCongr.gen A x y x' y' Γ πx πy πx' πy' ρ₁ ρ₂) hyps D (3 * bound A.c₀ T)
      (Γ ⟹ [eqFormula (A.toArithTemplates.mulPad x y) (A.toArithTemplates.mulPad x' y')]) := by
  have wx := hx.width_le
  have wy := hy.width_le
  have wx' := hx'.width_le
  have wy' := hy'.width_le
  have hT1 : 1 ≤ T := by omega
  have hWU : max B₁ B₂ ≤ max (max B₁ B₂) (max B₁' B₂') := le_max_left _ _
  have hWU' : max B₁' B₂' ≤ max (max B₁ B₂) (max B₁' B₂') := le_max_right _ _
  have hUT : max (max B₁ B₂) (max B₁' B₂') ≤ T := by omega
  have hU1 : 1 ≤ max (max B₁ B₂) (max B₁' B₂') := hW.trans hWU
  have p₁ := Realizes.eqFormula_mulOf_resize A x y hW hWU (le_max_left _ _) (le_max_right _ _)
    hx.1 hy.1 hx.2.1 hy.2.1 he1 hD hx.2.2 hy.2.2
  have p₂ := Realizes.eqFormula_mulOf_resize A x' y' hW' hWU' (le_max_left _ _)
    (le_max_right _ _) hx'.1 hy'.1 hx'.2.1 hy'.2.1 he1 hD hx'.2.2 hy'.2.2
  have c := Realizes.eqFormula_mulOf_congr A.toArithPackage x y x' y' hU1 (by omega) (by omega)
    (by omega) (by omega) Γ h₁ h₂ hx.1 hy.1 hx'.1 hy'.1 hx.2.1 hy.2.1 hx'.2.1 hy'.2.1 he1 le_rfl
    hD
  have hSU := A.size_mul_le _ hU1
  have hdU := A.depth_mul_le _ hU1
  have hZ := size_depth_subst_pair (A.mul _) x y hW (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1
    ((A.size_mul_le _ hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_mul_le _ hW)
  have hZ' := size_depth_subst_pair (A.mul _) x' y' hW' (le_max_left _ _) (le_max_right _ _)
    hx'.1 hy'.1 hx'.2.1 hy'.2.1 he1
    ((A.size_mul_le _ hW').trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU' _)))
    (A.depth_mul_le _ hW')
  have ht : T + T + 2 * (T + max (max B₁ B₂) (max B₁' B₂') + 1) ≤ 8 * T ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) T
    omega
  exact Realizes.congr_chain p₁ c p₂ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_pair (A.mul _) x y hU1 (by omega) (by omega) hx.1 hy.1 hx.2.1 hy.2.1
      he1 hSU hdU)
    (size_depth_subst_pair (A.mul _) x' y' hU1 (by omega) (by omega) hx'.1 hy'.1 hx'.2.1
      hy'.2.1 he1 hSU hdU)
    ⟨hZ'.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ'.2⟩ he1 hD
    (one_le_c₀ A.toArithPackage) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg hs ht ht

/-- Generator of `eqFormula_mulPad_resize`: the symmetry of the pmuling bridge. -/
@[blueprint "uni:congr-mulpad-resize-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Mul}(x,y),
    \mathsf{Mul}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy))$: the symmetry of the pmuling bridge. -/)]
def mulPadResize.gen [DecidableEq V] {B₁ B₂ U : ℕ} (hWU : max B₁ B₂ ≤ U) (x : Interface V B₁)
    (y : Interface V B₂) (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  symmOf.gen (A.toArithTemplates.mulOf (resize x U) (resize y U))
    (A.toArithTemplates.mulPad x y) [] (mulOfResize.gen A hWU x y πx πy)

/-- The realized form of `Cert.Congr.eqFormula_mulPad_resize` (the library's bound). -/
@[blueprint "uni:congr-mulpad-resize"
  (statement := /-- \emph{$\mathsf{Mul}$ at any larger width, as a generator}, with the
    library's bound $\beta'(c_0,T)$. -/)]
theorem Realizes.eqFormula_mulPad_resize [DecidableEq V] {B₁ B₂ U : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) {T e D : ℕ} {πx πy : PTK.Derivation V} (hW : 1 ≤ max B₁ B₂)
    (hWU : max B₁ B₂ ≤ U) (hUT : U ≤ T) (hx : ROperand hyps T e D x πx)
    (hy : ROperand hyps T e D y πy) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (mulPadResize.gen A hWU x y πx πy) hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.mulPad x y)
        (A.toArithTemplates.mulOf (resize x U) (resize y U))]) := by
  have hT1 : 1 ≤ T := by have := hx.width_le; omega
  have hU1 : 1 ≤ U := hW.trans hWU
  have p₁ := Realizes.eqFormula_mulOf_resize A x y hW hWU (le_max_left _ _) (le_max_right _ _)
    hx.1 hy.1 hx.2.1 hy.2.1 he1 hD hx.2.2 hy.2.2
  have hZ := size_depth_subst_pair (A.mul _) x y hW (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1
    ((A.size_mul_le _ hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_mul_le _ hW)
  have ht : T + T + 2 * (T + U + 1) ≤ 8 * T ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) T
    omega
  exact Realizes.resize_chain p₁ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_pair (A.mul _) x y hU1 (by omega) (by omega) hx.1 hy.1 hx.2.1 hy.2.1
      he1 (A.size_mul_le _ hU1) (A.depth_mul_le _ hU1))
    he1 hD (one_le_c₀ A.toArithPackage) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ht

example [DecidableEq V] : type_of% (@eqFormula_mulPad_resize.{u} V hyps A.toArithPackage) :=
  fun x y _ _ _ hW hWU hUT hx hy he1 hD => by
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    exact (Realizes.eqFormula_mulPad_resize A x y hW hWU hUT ⟨hx.1, hx.2.1, hxπ⟩
      ⟨hy.1, hy.2.1, hyπ⟩ he1 hD).derives

/-- The realized form of `Cert.Congr.eqFormula_sumOf_congr_cast`: the generator of the
congruence reads the second family with its own index type, so no reindexing enters the
generator (size `3 * congrSize`). -/
@[blueprint "uni:congr-sumof-cast"
  (statement := /-- \emph{Congruence of $\mathsf{Sum}_{m,U}$ for families indexed by $m=m'$, as
    a generator}: the generator of the congruence of $\mathsf{Sum}_{m,U}$, with three times
    the library's size. -/)]
theorem Realizes.eqFormula_sumOf_congr_cast [DecidableEq V] {m m' U : ℕ} (hmm : m = m')
    {Bs : Fin m → ℕ} {Bs' : Fin m' → ℕ} (x : ∀ t, Interface V (Bs t))
    (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U)
    (Γ : List (Formula V)) {d M e D : ℕ} {σ : ℕ → PTK.Derivation V}
    (h : ∀ t : Fin m,
      PTK.Realizes (σ t) hyps d s (Γ ⟹ [eqFormula (x t) (x' (Fin.cast hmm t))]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (sumOfCongr.gen A.toArithPackage m U x x' Γ σ) hyps D
      (3 * congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.sumOf fun t => resize (x t) U)
        (A.toArithTemplates.sumOf fun t => resize (x' t) U)]) := by
  subst hmm
  exact Realizes.eqFormula_sumOf_congr A.toArithPackage x x' hU hB hB' Γ h hM hM' he he' he1 hΓ
    hd hD

/-- Generator of `eqFormula_sumOf_list_congr`: the two padding bridges of the lists and the
congruence at the common width, joined by the bridge. -/
@[blueprint "uni:congr-sumof-list-congr-gen"
  (statement := /-- The generator of the congruence of $\mathsf{Sum}$ for two lists of operands
    of different widths: the two padding bridges to the common width and the congruence of
    the families at that width, joined by the bridge. -/)]
def sumListCongr.gen [DecidableEq V] (l l' : List (Σ B : ℕ, Interface V B))
    (Γ : List (Formula V)) (τ τ' σ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  bridge.gen
    (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
    (A.toArithTemplates.sumOf fun t : Fin l.length =>
      resize (l.get t).2 (max (maxWidth l) (maxWidth l')))
    (A.toArithTemplates.sumOf fun t : Fin l'.length =>
      resize (l'.get t).2 (max (maxWidth l) (maxWidth l')))
    (A.toArithTemplates.sumOf fun t : Fin l'.length => resize (l'.get t).2 (maxWidth l')) Γ
    (sumOfResize.gen A l.length (le_max_left (maxWidth l) (maxWidth l'))
      (fun t : Fin l.length => (l.get t).2) τ)
    (sumOfCongr.gen A.toArithPackage l.length (max (maxWidth l) (maxWidth l'))
      (fun t : Fin l.length => (l.get t).2) (fun t : Fin l'.length => (l'.get t).2) Γ σ)
    (sumOfResize.gen A l'.length (le_max_right (maxWidth l) (maxWidth l'))
      (fun t : Fin l'.length => (l'.get t).2) τ')

/-- The realized form of `Cert.Congr.eqFormula_sumOf_list_congr` (size `3 * bound A.c₀ T`);
the realizers of the canonicality of the operands and of the equalities indexed by the
position. -/
@[blueprint "uni:congr-sumof-list-congr"
  (statement := /-- \emph{Congruence of $\mathsf{Sum}$ for two lists of operands, as a
    generator.} Under the hypotheses of the library statement, the operands at position $i$
    with the realizers $\tau(i),\tau'(i)$ of their canonicality and the equalities at position
    $i$ with the realizers $\sigma(i)$, the generator realizes
    $\mathsf{PTK}[D,\ 3\beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(\mathsf{Sum}_{m,W}(\mathrm{pad}_W\vec x),\mathsf{Sum}_{m,W'}(\mathrm{pad}_{W'}
    \vec x'))$ (three times the library's size). -/)]
theorem Realizes.eqFormula_sumOf_list_congr [DecidableEq V] (l l' : List (Σ B : ℕ, Interface V B))
    (hlen : l.length = l'.length) (Γ : List (Formula V)) {T e D : ℕ} {τ τ' σ : ℕ → PTK.Derivation V}
    (hT1 : 1 ≤ T) (hm : l.length ≤ T)
    (hl : ∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i))
    (hl' : ∀ (i : ℕ) (hi : i < l'.length), ROperand hyps T e D (l'.get ⟨i, hi⟩).2 (τ' i))
    (h : ∀ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length),
      PTK.Realizes (σ i) hyps D s (Γ ⟹ [eqFormula (l.get ⟨i, hi⟩).2 (l'.get ⟨i, hi'⟩).2]))
    (hΓ : Formula.depthList Γ ≤ D) (hs : s ≤ 137 * T ^ 3)
    (hg : Formula.sizeList Γ ≤ 54 * T ^ 3) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (sumListCongr.gen A l l' Γ τ τ' σ) hyps D (3 * bound A.c₀ T)
      (Γ ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
        (A.toArithTemplates.sumOf fun t : Fin l'.length =>
          resize (l'.get t).2 (maxWidth l'))]) := by
  obtain ⟨hW1, hWle, hWT⟩ := Can.maxWidth_bounds l
  obtain ⟨hW1', hWle', hWT'⟩ := Can.maxWidth_bounds l'
  have hxl : ∀ t : Fin l.length, ROperand hyps T e D (l.get t).2 (τ t) := fun t => hl t.1 t.2
  have hxl' : ∀ t : Fin l'.length, ROperand hyps T e D (l'.get t).2 (τ' t) := fun t =>
    hl' t.1 t.2
  have hWT₀ : maxWidth l ≤ T := hWT T hT1 fun x hx => by
    obtain ⟨t, rfl⟩ := List.get_of_mem hx
    have := (hxl t).width_le
    omega
  have hWT₀' : maxWidth l' ≤ T := hWT' T hT1 fun x hx => by
    obtain ⟨t, rfl⟩ := List.get_of_mem hx
    have := (hxl' t).width_le
    omega
  have hWU : maxWidth l ≤ max (maxWidth l) (maxWidth l') := le_max_left _ _
  have hWU' : maxWidth l' ≤ max (maxWidth l) (maxWidth l') := le_max_right _ _
  have hUT : max (maxWidth l) (maxWidth l') ≤ T := max_le hWT₀ hWT₀'
  have hU1 : 1 ≤ max (maxWidth l) (maxWidth l') := hW1.trans hWU
  have hB : ∀ t : Fin l.length, (l.get t).1 ≤ maxWidth l := fun t => hWle _ (List.get_mem l t)
  have hB' : ∀ t : Fin l'.length, (l'.get t).1 ≤ maxWidth l' := fun t =>
    hWle' _ (List.get_mem l' t)
  have p₁ := Realizes.eqFormula_sumOf_resize A (fun t : Fin l.length => (l.get t).2) hW1 hWU hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 hD (fun t => (hxl t).2.2)
  have p₂ : PTK.Realizes (sumOfResize.gen A l'.length hWU' (fun t : Fin l'.length => (l'.get t).2)
      τ') hyps D
      (padSize (A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ *
        (T + 2 * max (maxWidth l) (maxWidth l')))
        (l.length * (T + T + max (maxWidth l) (maxWidth l') + 1)))
      ([] ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin l'.length =>
          resize (l'.get t).2 (max (maxWidth l) (maxWidth l')))
        (A.toArithTemplates.sumOf fun t : Fin l'.length =>
          resize (l'.get t).2 (maxWidth l'))]) :=
    (Realizes.eqFormula_sumOf_resize A (fun t : Fin l'.length => (l'.get t).2) hW1'
      hWU' hB' (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1 hD
      (fun t => (hxl' t).2.2)).mono_bounds le_rfl (by rw [hlen])
  have c := Realizes.eqFormula_sumOf_congr_cast A hlen (fun t : Fin l.length => (l.get t).2)
    (fun t : Fin l'.length => (l'.get t).2) hU1 (fun t => (hB t).trans hWU)
    (fun t => (hB' t).trans hWU') Γ (fun t => h t.1 t.2 (hlen ▸ t.2)) (fun t => (hxl t).1)
    (fun t => (hxl' t).1) (fun t => (hxl t).2.1) (fun t => (hxl' t).2.1) he1 hΓ le_rfl hD
  have hSW : A.c₀ * (l.length + maxWidth l) ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU _) _)
  have hSW' : A.c₀ * (l'.length + maxWidth l') ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ := by
    rw [hlen]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU' _) _)
  have hSU' : A.c₀ * (l'.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ := by
    rw [hlen]
  have hZ := size_depth_subst_family (A.sum _ _) (fun t : Fin l.length => (l.get t).2) hW1 hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 ((A.size_sum_le _ _ hW1).trans hSW)
    (A.depth_sum_le _ _ hW1)
  have hZ' := size_depth_subst_family (A.sum _ _) (fun t : Fin l'.length => (l'.get t).2)
    hW1' hB' (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1
    ((A.size_sum_le _ _ hW1').trans hSW') (A.depth_sum_le _ _ hW1')
  have ht : l.length * (T + T + max (maxWidth l) (maxWidth l') + 1) ≤ 8 * T ^ 2 := by
    have h1 : l.length * (T + T + max (maxWidth l) (maxWidth l') + 1) ≤ T * (4 * T) :=
      Nat.mul_le_mul hm (by omega)
    have h2 : T * (4 * T) = 4 * T ^ 2 := by ring
    omega
  exact Realizes.congr_chain p₁ c p₂ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_family (A.sum _ _) (fun t : Fin l.length => (l.get t).2) hU1
      (fun t => (hB t).trans hWU) (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
      (A.size_sum_le _ _ hU1) (A.depth_sum_le _ _ hU1))
    (size_depth_subst_family (A.sum _ _) (fun t : Fin l'.length => (l'.get t).2) hU1
      (fun t => (hB' t).trans hWU') (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1
      ((A.size_sum_le _ _ hU1).trans hSU') (A.depth_sum_le _ _ hU1))
    ⟨hZ'.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ'.2⟩ he1 hD
    (one_le_c₀ A.toArithPackage) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg hs ht ht

/-- Generator of `eqFormula_sumOf_list_resize`: the symmetry of the padding bridge. -/
@[blueprint "uni:congr-sumof-list-resize-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Sum}_{m,W}(\mathrm{pad}_W
    \vec x),\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x))$: the symmetry of the padding bridge. -/)]
def sumListResize.gen [DecidableEq V] (l : List (Σ B : ℕ, Interface V B)) {U : ℕ}
    (hWU : maxWidth l ≤ U) (τ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  symmOf.gen (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 U)
    (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) []
    (sumOfResize.gen A l.length hWU (fun t : Fin l.length => (l.get t).2) τ)

/-- The realized form of `Cert.Congr.eqFormula_sumOf_list_resize` (the library's bound). -/
@[blueprint "uni:congr-sumof-list-resize"
  (statement := /-- \emph{$\mathsf{Sum}$ of a list at any larger width, as a generator}, with
    the library's bound. -/)]
theorem Realizes.eqFormula_sumOf_list_resize [DecidableEq V] (l : List (Σ B : ℕ, Interface V B))
    {U T e D : ℕ} {τ : ℕ → PTK.Derivation V} (hT1 : 1 ≤ T) (hm : l.length ≤ T)
    (hl : ∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i))
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (sumListResize.gen A l hWU τ) hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
        (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 U)]) := by
  obtain ⟨hW1, hWle, -⟩ := Can.maxWidth_bounds l
  have hU1 : 1 ≤ U := hW1.trans hWU
  have hxl : ∀ t : Fin l.length, ROperand hyps T e D (l.get t).2 (τ t) := fun t => hl t.1 t.2
  have hB : ∀ t : Fin l.length, (l.get t).1 ≤ maxWidth l := fun t => hWle _ (List.get_mem l t)
  have p₁ := Realizes.eqFormula_sumOf_resize A (fun t : Fin l.length => (l.get t).2) hW1 hWU hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 hD (fun t => (hxl t).2.2)
  have hZ := size_depth_subst_family (A.sum _ _) (fun t : Fin l.length => (l.get t).2) hW1 hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
    ((A.size_sum_le _ _ hW1).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU _) _)))
    (A.depth_sum_le _ _ hW1)
  have ht : l.length * (T + T + U + 1) ≤ 8 * T ^ 2 := by
    have h1 : l.length * (T + T + U + 1) ≤ T * (4 * T) := Nat.mul_le_mul hm (by omega)
    have h2 : T * (4 * T) = 4 * T ^ 2 := by ring
    omega
  exact Realizes.resize_chain p₁ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_family (A.sum _ _) (fun t : Fin l.length => (l.get t).2) hU1
      (fun t => (hB t).trans hWU) (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
      (A.size_sum_le _ _ hU1) (A.depth_sum_le _ _ hU1))
    he1 hD (one_le_c₀ A.toArithPackage) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ht

/-- The realized form of `Cert.Congr.eqFormula_prodOf_congr_cast`: the generator of the
congruence reads the second family with its own index type, so no reindexing enters the
generator (size `3 * congrSize`). -/
@[blueprint "uni:congr-prodof-cast"
  (statement := /-- \emph{Congruence of $\mathsf{Prod}_{m,U}$ for families indexed by $m=m'$, as
    a generator}: the generator of the congruence of $\mathsf{Prod}_{m,U}$, with three times
    the library's size. -/)]
theorem Realizes.eqFormula_prodOf_congr_cast [DecidableEq V] {m m' U : ℕ} (hmm : m = m')
    {Bs : Fin m → ℕ} {Bs' : Fin m' → ℕ} (x : ∀ t, Interface V (Bs t))
    (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U)
    (Γ : List (Formula V)) {d M e D : ℕ} {σ : ℕ → PTK.Derivation V}
    (h : ∀ t : Fin m,
      PTK.Realizes (σ t) hyps d s (Γ ⟹ [eqFormula (x t) (x' (Fin.cast hmm t))]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (prodOfCongr.gen A.toArithPackage m U x x' Γ σ) hyps D
      (3 * congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.prodOf fun t => resize (x t) U)
        (A.toArithTemplates.prodOf fun t => resize (x' t) U)]) := by
  subst hmm
  exact Realizes.eqFormula_prodOf_congr A.toArithPackage x x' hU hB hB' Γ h hM hM' he he' he1 hΓ
    hd hD

/-- Generator of `eqFormula_prodOf_list_congr`: the two padding bridges of the lists and the
congruence at the common width, joined by the bridge. -/
@[blueprint "uni:congr-prodof-list-congr-gen"
  (statement := /-- The generator of the congruence of $\mathsf{Prod}$ for two lists of operands
    of different widths: the two padding bridges to the common width and the congruence of
    the families at that width, joined by the bridge. -/)]
def prodListCongr.gen [DecidableEq V] (l l' : List (Σ B : ℕ, Interface V B))
    (Γ : List (Formula V)) (τ τ' σ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  bridge.gen
    (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
    (A.toArithTemplates.prodOf fun t : Fin l.length =>
      resize (l.get t).2 (max (maxWidth l) (maxWidth l')))
    (A.toArithTemplates.prodOf fun t : Fin l'.length =>
      resize (l'.get t).2 (max (maxWidth l) (maxWidth l')))
    (A.toArithTemplates.prodOf fun t : Fin l'.length => resize (l'.get t).2 (maxWidth l')) Γ
    (prodOfResize.gen A l.length (le_max_left (maxWidth l) (maxWidth l'))
      (fun t : Fin l.length => (l.get t).2) τ)
    (prodOfCongr.gen A.toArithPackage l.length (max (maxWidth l) (maxWidth l'))
      (fun t : Fin l.length => (l.get t).2) (fun t : Fin l'.length => (l'.get t).2) Γ σ)
    (prodOfResize.gen A l'.length (le_max_right (maxWidth l) (maxWidth l'))
      (fun t : Fin l'.length => (l'.get t).2) τ')

/-- The realized form of `Cert.Congr.eqFormula_prodOf_list_congr` (size `3 * bound A.c₀ T`);
the realizers of the canonicality of the operands and of the equalities indexed by the
position. -/
@[blueprint "uni:congr-prodof-list-congr"
  (statement := /-- \emph{Congruence of $\mathsf{Prod}$ for two lists of operands, as a
    generator.} Under the hypotheses of the library statement, the operands at position $i$
    with the realizers $\tau(i),\tau'(i)$ of their canonicality and the equalities at position
    $i$ with the realizers $\sigma(i)$, the generator realizes
    $\mathsf{PTK}[D,\ 3\beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(\mathsf{Prod}_{m,W}(\mathrm{pad}_W\vec x),\mathsf{Prod}_{m,W'}(\mathrm{pad}_{W'}
    \vec x'))$ (three times the library's size). -/)]
theorem Realizes.eqFormula_prodOf_list_congr [DecidableEq V] (l l' : List (Σ B : ℕ, Interface V B))
    (hlen : l.length = l'.length) (Γ : List (Formula V)) {T e D : ℕ} {τ τ' σ : ℕ → PTK.Derivation V}
    (hT1 : 1 ≤ T) (hm : l.length ≤ T)
    (hl : ∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i))
    (hl' : ∀ (i : ℕ) (hi : i < l'.length), ROperand hyps T e D (l'.get ⟨i, hi⟩).2 (τ' i))
    (h : ∀ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length),
      PTK.Realizes (σ i) hyps D s (Γ ⟹ [eqFormula (l.get ⟨i, hi⟩).2 (l'.get ⟨i, hi'⟩).2]))
    (hΓ : Formula.depthList Γ ≤ D) (hs : s ≤ 137 * T ^ 3)
    (hg : Formula.sizeList Γ ≤ 54 * T ^ 3) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (prodListCongr.gen A l l' Γ τ τ' σ) hyps D (3 * bound A.c₀ T)
      (Γ ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
        (A.toArithTemplates.prodOf fun t : Fin l'.length =>
          resize (l'.get t).2 (maxWidth l'))]) := by
  obtain ⟨hW1, hWle, hWT⟩ := Can.maxWidth_bounds l
  obtain ⟨hW1', hWle', hWT'⟩ := Can.maxWidth_bounds l'
  have hxl : ∀ t : Fin l.length, ROperand hyps T e D (l.get t).2 (τ t) := fun t => hl t.1 t.2
  have hxl' : ∀ t : Fin l'.length, ROperand hyps T e D (l'.get t).2 (τ' t) := fun t =>
    hl' t.1 t.2
  have hWT₀ : maxWidth l ≤ T := hWT T hT1 fun x hx => by
    obtain ⟨t, rfl⟩ := List.get_of_mem hx
    have := (hxl t).width_le
    omega
  have hWT₀' : maxWidth l' ≤ T := hWT' T hT1 fun x hx => by
    obtain ⟨t, rfl⟩ := List.get_of_mem hx
    have := (hxl' t).width_le
    omega
  have hWU : maxWidth l ≤ max (maxWidth l) (maxWidth l') := le_max_left _ _
  have hWU' : maxWidth l' ≤ max (maxWidth l) (maxWidth l') := le_max_right _ _
  have hUT : max (maxWidth l) (maxWidth l') ≤ T := max_le hWT₀ hWT₀'
  have hU1 : 1 ≤ max (maxWidth l) (maxWidth l') := hW1.trans hWU
  have hB : ∀ t : Fin l.length, (l.get t).1 ≤ maxWidth l := fun t => hWle _ (List.get_mem l t)
  have hB' : ∀ t : Fin l'.length, (l'.get t).1 ≤ maxWidth l' := fun t =>
    hWle' _ (List.get_mem l' t)
  have p₁ := Realizes.eqFormula_prodOf_resize A (fun t : Fin l.length => (l.get t).2) hW1 hWU hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 hD (fun t => (hxl t).2.2)
  have p₂ : PTK.Realizes (prodOfResize.gen A l'.length hWU' (fun t : Fin l'.length => (l'.get t).2)
      τ') hyps D
      (padSize (A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ *
        (T + 2 * max (maxWidth l) (maxWidth l')))
        (l.length * (T + T + max (maxWidth l) (maxWidth l') + 1)))
      ([] ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin l'.length =>
          resize (l'.get t).2 (max (maxWidth l) (maxWidth l')))
        (A.toArithTemplates.prodOf fun t : Fin l'.length =>
          resize (l'.get t).2 (maxWidth l'))]) :=
    (Realizes.eqFormula_prodOf_resize A (fun t : Fin l'.length => (l'.get t).2) hW1'
      hWU' hB' (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1 hD
      (fun t => (hxl' t).2.2)).mono_bounds le_rfl (by rw [hlen])
  have c := Realizes.eqFormula_prodOf_congr_cast A hlen (fun t : Fin l.length => (l.get t).2)
    (fun t : Fin l'.length => (l'.get t).2) hU1 (fun t => (hB t).trans hWU)
    (fun t => (hB' t).trans hWU') Γ (fun t => h t.1 t.2 (hlen ▸ t.2)) (fun t => (hxl t).1)
    (fun t => (hxl' t).1) (fun t => (hxl t).2.1) (fun t => (hxl' t).2.1) he1 hΓ le_rfl hD
  have hSW : A.c₀ * (l.length + maxWidth l) ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU _) _)
  have hSW' : A.c₀ * (l'.length + maxWidth l') ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ := by
    rw [hlen]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU' _) _)
  have hSU' : A.c₀ * (l'.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ := by
    rw [hlen]
  have hZ := size_depth_subst_family (A.prod _ _) (fun t : Fin l.length => (l.get t).2) hW1 hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 ((A.size_prod_le _ _ hW1).trans hSW)
    (A.depth_prod_le _ _ hW1)
  have hZ' := size_depth_subst_family (A.prod _ _) (fun t : Fin l'.length => (l'.get t).2)
    hW1' hB' (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1
    ((A.size_prod_le _ _ hW1').trans hSW') (A.depth_prod_le _ _ hW1')
  have ht : l.length * (T + T + max (maxWidth l) (maxWidth l') + 1) ≤ 8 * T ^ 2 := by
    have h1 : l.length * (T + T + max (maxWidth l) (maxWidth l') + 1) ≤ T * (4 * T) :=
      Nat.mul_le_mul hm (by omega)
    have h2 : T * (4 * T) = 4 * T ^ 2 := by ring
    omega
  exact Realizes.congr_chain p₁ c p₂ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_family (A.prod _ _) (fun t : Fin l.length => (l.get t).2) hU1
      (fun t => (hB t).trans hWU) (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
      (A.size_prod_le _ _ hU1) (A.depth_prod_le _ _ hU1))
    (size_depth_subst_family (A.prod _ _) (fun t : Fin l'.length => (l'.get t).2) hU1
      (fun t => (hB' t).trans hWU') (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1
      ((A.size_prod_le _ _ hU1).trans hSU') (A.depth_prod_le _ _ hU1))
    ⟨hZ'.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ'.2⟩ he1 hD
    (one_le_c₀ A.toArithPackage) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg hs ht ht

/-- Generator of `eqFormula_prodOf_list_resize`: the symmetry of the padding bridge. -/
@[blueprint "uni:congr-prodof-list-resize-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Prod}_{m,W}(\mathrm{pad}_W
    \vec x),\mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x))$: the symmetry of the padding bridge. -/)]
def prodListResize.gen [DecidableEq V] (l : List (Σ B : ℕ, Interface V B)) {U : ℕ}
    (hWU : maxWidth l ≤ U) (τ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  symmOf.gen (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 U)
    (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l)) []
    (prodOfResize.gen A l.length hWU (fun t : Fin l.length => (l.get t).2) τ)

/-- The realized form of `Cert.Congr.eqFormula_prodOf_list_resize` (the library's bound). -/
@[blueprint "uni:congr-prodof-list-resize"
  (statement := /-- \emph{$\mathsf{Prod}$ of a list at any larger width, as a generator}, with
    the library's bound. -/)]
theorem Realizes.eqFormula_prodOf_list_resize [DecidableEq V] (l : List (Σ B : ℕ, Interface V B))
    {U T e D : ℕ} {τ : ℕ → PTK.Derivation V} (hT1 : 1 ≤ T) (hm : l.length ≤ T)
    (hl : ∀ (i : ℕ) (hi : i < l.length), ROperand hyps T e D (l.get ⟨i, hi⟩).2 (τ i))
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (prodListResize.gen A l hWU τ) hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
        (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 U)]) := by
  obtain ⟨hW1, hWle, -⟩ := Can.maxWidth_bounds l
  have hU1 : 1 ≤ U := hW1.trans hWU
  have hxl : ∀ t : Fin l.length, ROperand hyps T e D (l.get t).2 (τ t) := fun t => hl t.1 t.2
  have hB : ∀ t : Fin l.length, (l.get t).1 ≤ maxWidth l := fun t => hWle _ (List.get_mem l t)
  have p₁ := Realizes.eqFormula_prodOf_resize A (fun t : Fin l.length => (l.get t).2) hW1 hWU hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 hD (fun t => (hxl t).2.2)
  have hZ := size_depth_subst_family (A.prod _ _) (fun t : Fin l.length => (l.get t).2) hW1 hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
    ((A.size_prod_le _ _ hW1).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU _) _)))
    (A.depth_prod_le _ _ hW1)
  have ht : l.length * (T + T + U + 1) ≤ 8 * T ^ 2 := by
    have h1 : l.length * (T + T + U + 1) ≤ T * (4 * T) := Nat.mul_le_mul hm (by omega)
    have h2 : T * (4 * T) = 4 * T ^ 2 := by ring
    omega
  exact Realizes.resize_chain p₁ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_family (A.prod _ _) (fun t : Fin l.length => (l.get t).2) hU1
      (fun t => (hB t).trans hWU) (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
      (A.size_prod_le _ _ hU1) (A.depth_prod_le _ _ hU1))
    he1 hD (one_le_c₀ A.toArithPackage) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ht

/-! ### The encoding of an operation is the template at any larger width -/

/-- The realized form of `Cert.Congr.enc_add_eq`: the generator of `eqFormula_addPad_resize` at
the encodings. -/
@[blueprint "uni:congr-enc-add-eq"
  (statement := /-- \emph{$[\![a+b]\!]$ at any larger width, as a generator}: the generator of
    $\mathsf{Add}$ at any larger width at the encodings, with the library's bound. -/)]
theorem Realizes.enc_add_eq [DecidableEq V] (a b : Expr V) {U T e D : ℕ}
    {πa πb : PTK.Derivation V}
    (hWU : max (enc A.toArithTemplates a).1 (enc A.toArithTemplates b).1 ≤ U) (hUT : U ≤ T)
    (ha : ROperand hyps T e D (enc A.toArithTemplates a).2 πa)
    (hb : ROperand hyps T e D (enc A.toArithTemplates b).2 πb) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (addPadResize.gen A hWU (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2
        πa πb) hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.add a b)).2
        (A.toArithTemplates.addOf (resize (enc A.toArithTemplates a).2 U)
          (resize (enc A.toArithTemplates b).2 U))]) :=
  Realizes.eqFormula_addPad_resize A _ _ (EncSize.one_le_max_enc _ a b) hWU hUT ha hb he1 hD

/-- The realized form of `Cert.Congr.enc_mul_eq`. -/
@[blueprint "uni:congr-enc-mul-eq"
  (statement := /-- \emph{$[\![a\cdot b]\!]$ at any larger width, as a generator}, with the
    library's bound. -/)]
theorem Realizes.enc_mul_eq [DecidableEq V] (a b : Expr V) {U T e D : ℕ}
    {πa πb : PTK.Derivation V}
    (hWU : max (enc A.toArithTemplates a).1 (enc A.toArithTemplates b).1 ≤ U) (hUT : U ≤ T)
    (ha : ROperand hyps T e D (enc A.toArithTemplates a).2 πa)
    (hb : ROperand hyps T e D (enc A.toArithTemplates b).2 πb) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (mulPadResize.gen A hWU (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2
        πa πb) hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.mul a b)).2
        (A.toArithTemplates.mulOf (resize (enc A.toArithTemplates a).2 U)
          (resize (enc A.toArithTemplates b).2 U))]) :=
  Realizes.eqFormula_mulPad_resize A _ _ (EncSize.one_le_max_enc _ a b) hWU hUT ha hb he1 hD

/-- The realized form of `Cert.Congr.enc_sum_eq` (realizers on the positions of the list). -/
@[blueprint "uni:congr-enc-sum-eq"
  (statement := /-- \emph{$[\![\sum\mathbf e]\!]$ at any larger width, as a generator}: the
    generator of $\mathsf{Sum}$ of a list at any larger width at the list of the encodings,
    with the library's bound. -/)]
theorem Realizes.enc_sum_eq [DecidableEq V] (es : List (Expr V)) {U T e D : ℕ}
    {τ : ℕ → PTK.Derivation V} (hT1 : 1 ≤ T) (hm : es.length ≤ T)
    (hl : ∀ (i : ℕ) (hi : i < (encList A.toArithTemplates es).length),
      ROperand hyps T e D ((encList A.toArithTemplates es).get ⟨i, hi⟩).2 (τ i))
    (hWU : maxWidth (encList A.toArithTemplates es) ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (sumListResize.gen A (encList A.toArithTemplates es) hWU τ) hyps D
      (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.sum es)).2
        (A.toArithTemplates.sumOf fun t : Fin (encList A.toArithTemplates es).length =>
          resize ((encList A.toArithTemplates es).get t).2 U)]) :=
  Realizes.eqFormula_sumOf_list_resize A (encList A.toArithTemplates es) hT1
    (by rw [length_encList]; exact hm) hl hWU hUT he1 hD

/-- The realized form of `Cert.Congr.enc_prod_eq` (realizers on the positions of the list). -/
@[blueprint "uni:congr-enc-prod-eq"
  (statement := /-- \emph{$[\![\prod\mathbf e]\!]$ at any larger width, as a generator}, with
    the library's bound. -/)]
theorem Realizes.enc_prod_eq [DecidableEq V] (es : List (Expr V)) {U T e D : ℕ}
    {τ : ℕ → PTK.Derivation V} (hT1 : 1 ≤ T) (hm : es.length ≤ T)
    (hl : ∀ (i : ℕ) (hi : i < (encList A.toArithTemplates es).length),
      ROperand hyps T e D ((encList A.toArithTemplates es).get ⟨i, hi⟩).2 (τ i))
    (hWU : maxWidth (encList A.toArithTemplates es) ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (prodListResize.gen A (encList A.toArithTemplates es) hWU τ) hyps D
      (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.prod es)).2
        (A.toArithTemplates.prodOf fun t : Fin (encList A.toArithTemplates es).length =>
          resize ((encList A.toArithTemplates es).get t).2 U)]) :=
  Realizes.eqFormula_prodOf_list_resize A (encList A.toArithTemplates es) hT1
    (by rw [length_encList]; exact hm) hl hWU hUT he1 hD

end Ops

/-! ### The antecedent of a congruence axiom -/

/-- The realized form of `Cert.Congr.ctx_derives`: every formula of the context by the
generator of `derives_of_mem`. -/
@[blueprint "uni:congr-ctx-derives"
  (statement := /-- \emph{A context of equalities of bounded interfaces, with generators.} Under
    the hypotheses of the library statement, $\mathrm{dp}(\Gamma)\le D$, $|\Gamma|\le54T^3$,
    and for every formula $F$ of $\Gamma$ the weakened initial sequent realizes
    $\mathsf{PTK}[D,\ 137T^3]\vdash_{\mathcal H}\Gamma\Rightarrow F$. -/)]
theorem Realizes.ctx_derives {T e D : ℕ} (hT1 : 1 ≤ T) (he1 : 1 ≤ e) (hD : e + 4 ≤ D)
    (hΓ : ∀ F ∈ Γ, ∃ (B B' : ℕ) (x : Interface V B) (x' : Interface V B'),
      F = eqFormula x x' ∧ x.size ≤ T ∧ x'.size ≤ T ∧ x.depth ≤ e ∧ x'.depth ≤ e)
    (hlen : Γ.length ≤ 2 * T) :
    Formula.depthList Γ ≤ D ∧ Formula.sizeList Γ ≤ 54 * T ^ 3 ∧
      ∀ F ∈ Γ, PTK.Realizes (derivesOfMem.gen F Γ) hyps D (137 * T ^ 3) (Γ ⟹ [F]) := by
  have h23 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have h13 : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT1
  have hsz : ∀ F ∈ Γ, F.size ≤ 27 * T ^ 2 := by
    intro F hF
    obtain ⟨B, B', x, x', rfl, hx, hx', -, -⟩ := hΓ F hF
    calc (eqFormula x x').size ≤ 3 * (x.size + x'.size + 1) ^ 2 := size_eqFormula_le x x'
      _ ≤ 3 * (3 * T) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 27 * T ^ 2 := by ring
  obtain ⟨hdp, hg, -⟩ := _root_.TC0SubExp.Cert.Congr.ctx_derives (hyps := hyps) hT1 he1 hD hΓ hlen
  refine ⟨hdp, hg, fun F hF => (Realizes.derives_of_mem hF hdp).mono_bounds le_rfl ?_⟩
  have := hsz F hF
  omega

example : type_of% @ctx_derives.{u} := fun hT1 he1 hD hΓ hlen => by
  obtain ⟨h1, h2, h3⟩ := Realizes.ctx_derives hT1 he1 hD hΓ hlen
  exact ⟨h1, h2, fun F hF => (h3 F hF).derives⟩

end Congr

end Cert

end TC0SubExp
