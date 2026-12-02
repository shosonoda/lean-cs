import TC0SubExp.Cert.Compile.Ring
import TC0SubExp.Uniform.Compile.CongrD

/-!
# The ring axioms as generators, part A (stage U4, part Q4, `Ring`)

The twin of `TC0SubExp/Cert/Compile/Ring.lean`: every statement that produces a PTK derivation, in
the order of the file, as a named generator (`X.gen`), the realized statement (`Ring.Realizes.x`)
and the library statement recovered (an `example`); part A: the chains, the operands,
commutativity and associativity; `RingB.lean` has distributivity, the constants, the negative and
the end statements. The pure declarations of the library file (`lvl`, `ringSize`, `pad_const`,
`neg_pad`, …) are used unchanged. The certificates are in `RingCert.lean`.

Forms:
* an operand that enters a congruence or a law carries the realizer of its canonicality
  (`Congr.ROperand`); an operand used only for its size and depth stays a `Congr.Operand`;
* the instance of a law at the width `U` is the erased chain of part P2a (`eraseChain.gen` with
  the law generator of `A : ArithPackageGen`, the default formula `⊥`), with the operands as a
  family on numbers (`fun _ => X`, `pairN X Y`, `tripleN X Y Z`);
* the common width of three operands is `max (max B₁ B₂) B₃` (the library takes any `U` with
  these bounds);
* **bounds**: the congruences across widths carry the factor `3` of the flat congruence
  (`3 * Congr.bound c₀ T`); it is absorbed by `3 * N ≤ eqSize N` where the library uses
  `bound ≤ lvl₂`, so that **every bound of the library is kept** (`ringSize`).
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace Cert

namespace Ring

variable {V : Type u} {hyps : Set (Sequent V)} {B₁ B₂ B₃ : ℕ}

/-! ### Families of three operands on numbers -/

/-- The triple `(a, b, c)` as a family on numbers: `a` at `0`, `b` at `1`, `c` elsewhere. -/
@[blueprint "uni:ring-triple-n"
  (statement := /-- The family on $\mathbb N$ with the values $a$ at $0$, $b$ at $1$ and $c$
    elsewhere (the operands of the ternary laws; only the indices $0,1,2$ are read). -/)]
def tripleN {β : Type u} (a b c : β) (n : ℕ) : β := pairN a (pairN b c (n - 1)) n

@[blueprint "uni:ring-triple-n-fin3"
  (statement := /-- On $\{0,1,2\}$ the triple family is the vector $(a,b,c)$. -/)]
theorem tripleN_fin3 {β : Type u} (a b c : β) (t : Fin 3) : tripleN a b c t = ![a, b, c] t := by
  fin_cases t <;> rfl

@[blueprint "aux:uni-ring-three-le-eqsize"
  (statement := /-- $3N\le\varepsilon(N)$: the factor $3$ of the flat congruence is absorbed
    by the size of the equality formula of a law. -/)]
theorem three_le_eqSize (N : ℕ) : 3 * N ≤ eqSize N := by
  unfold eqSize
  nlinarith

/-! ### Equality formulas: steps with a common bound -/

@[blueprint "uni:ring-symm-le"
  (statement := /-- \emph{Symmetry with a common bound, as a generator.} Under the hypotheses
    of the library statement, with a realizer $\pi$ of $\Rightarrow\mathrm{Eq}(x,y)$, the
    generator of symmetry realizes $\mathsf{PTK}[D,\sigma(N)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}(y,x)$. -/)]
theorem Realizes.symm_le [DecidableEq V] {x : Interface V B₁} {y : Interface V B₂}
    {D s N e : ℕ} {π : PTK.Derivation V}
    (h : PTK.Realizes π hyps D s ([] ⟹ [eqFormula x y])) (hs : s ≤ N) (hx : x.size ≤ N)
    (hy : y.size ≤ N) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Realizes (Congr.symmOf.gen x y [] π) hyps D (stepSize N) ([] ⟹ [eqFormula y x]) := by
  refine (Congr.Realizes.eqFormula_symm_of h (by omega)).mono_bounds le_rfl ?_
  have h3 : (x.size + y.size + 1) ^ 3 ≤ (3 * N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [Formula.sizeList_nil]
  unfold stepSize
  omega

example : type_of% @symm_le.{u} := fun h hs hx hy hxd hyd he1 hD => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizes
  exact (Realizes.symm_le h hs hx hy hxd hyd he1 hD).derives

@[blueprint "uni:ring-trans-le"
  (statement := /-- \emph{Transitivity with a common bound, as a generator.} Under the
    hypotheses of the library statement, with realizers $\pi_1,\pi_2$, the generator of
    transitivity realizes $\mathsf{PTK}[D,\sigma(N)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}(x,z)$. -/)]
theorem Realizes.trans_le [DecidableEq V] {x : Interface V B₁} {y : Interface V B₂}
    {z : Interface V B₃} {D s₁ s₂ N e : ℕ} {π₁ π₂ : PTK.Derivation V}
    (h₁ : PTK.Realizes π₁ hyps D s₁ ([] ⟹ [eqFormula x y]))
    (h₂ : PTK.Realizes π₂ hyps D s₂ ([] ⟹ [eqFormula y z])) (hs₁ : s₁ ≤ N) (hs₂ : s₂ ≤ N)
    (hx : x.size ≤ N) (hy : y.size ≤ N) (hz : z.size ≤ N) (hxd : x.depth ≤ e)
    (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Realizes (Congr.transOf.gen x y z [] π₁ π₂) hyps D (stepSize N)
      ([] ⟹ [eqFormula x z]) := by
  refine (Congr.Realizes.eqFormula_trans_of h₁ h₂ (by omega)).mono_bounds le_rfl ?_
  have h3 : (x.size + y.size + z.size + 1) ^ 3 ≤ (3 * N + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  rw [Formula.sizeList_nil]
  unfold stepSize
  omega

example : type_of% @trans_le.{u} := fun h₁ h₂ hs₁ hs₂ hx hy hz hxd hyd hzd he1 hD => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (Realizes.trans_le h₁ h₂ hs₁ hs₂ hx hy hz hxd hyd hzd he1 hD).derives

@[blueprint "uni:ring-eq-of-law"
  (statement := /-- \emph{The conclusion of a law as an equality formula, as a generator.}
    Under the hypotheses of the library statement, with the realizers of the sequents of
    $X\doteq Y$ given as an aligned list, the introduction of the equality formula realizes
    $\mathsf{PTK}[D,\varepsilon(N)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(X,Y)$. -/)]
theorem Realizes.eq_of_law [DecidableEq V] {X : Interface V B₁} {Y : Interface V B₂}
    {D s N e : ℕ} {πs : List (PTK.Derivation V)}
    (key : PTK.RealizesEach πs hyps D s (X ≐ Y)) (hs : s ≤ N) (hX : X.size ≤ N)
    (hY : Y.size ≤ N) (hXd : X.depth ≤ e) (hYd : Y.depth ≤ e) (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Realizes (Congr.eqOfEqSeqsNil.gen X Y πs) hyps D (eqSize N)
      ([] ⟹ [eqFormula X Y]) := by
  refine (Congr.Realizes.eqFormula_of_eqSeqs_nil key hX hY hXd hYd he1 hD).mono_bounds le_rfl ?_
  unfold eqSize
  exact Nat.mul_le_mul_left _ (by omega)

example : type_of% @eq_of_law.{u} := fun key hs hX hY hXd hYd he1 hD => by
  classical
  obtain ⟨πs, hπs⟩ := PTK.DerivesEach.exists_realizesEach key
  exact (Realizes.eq_of_law hπs hs hX hY hXd hYd he1 hD).derives

/-- Generator of `chain_two`: the law as an equality formula, then the symmetric of the bridge
by transitivity. -/
@[blueprint "uni:ring-chain-two-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(L,R)$ from the realizers of
    $L\doteq R'$ and of $\Rightarrow\mathrm{Eq}(R,R')$: the introduction of
    $\mathrm{Eq}(L,R')$, the symmetry of the second, and transitivity. -/)]
def chainTwo.gen [DecidableEq V] (L : Interface V B₁) (R' : Interface V B₂)
    (R : Interface V B₃) (πs : List (PTK.Derivation V)) (π₃ : PTK.Derivation V) :
    PTK.Derivation V :=
  Congr.transOf.gen L R' R [] (Congr.eqOfEqSeqsNil.gen L R' πs) (Congr.symmOf.gen R R' [] π₃)

@[blueprint "uni:ring-chain-two"
  (statement := /-- \emph{A law and one bridge, as a generator.} Under the hypotheses of the
    library statement, with realizers, the generator realizes
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(L,R)$. -/)]
theorem Realizes.chain_two [DecidableEq V] {L : Interface V B₁} {R' : Interface V B₂}
    {R : Interface V B₃} {c₀ T D s s₃ e : ℕ} {πs : List (PTK.Derivation V)}
    {π₃ : PTK.Derivation V} (key : PTK.RealizesEach πs hyps D s (L ≐ R'))
    (h₃ : PTK.Realizes π₃ hyps D s₃ ([] ⟹ [eqFormula R R'])) (hs : s ≤ lvl₂ c₀ T)
    (hs₃ : s₃ ≤ lvl₂ c₀ T) (hL : L.size ≤ lvl₂ c₀ T) (hR' : R'.size ≤ lvl₂ c₀ T)
    (hR : R.size ≤ lvl₂ c₀ T) (hLd : L.depth ≤ e) (hRd' : R'.depth ≤ e) (hRd : R.depth ≤ e)
    (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Realizes (chainTwo.gen L R' R πs π₃) hyps D (ringSize c₀ T)
      ([] ⟹ [eqFormula L R]) := by
  obtain ⟨-, -, -, -, -, -, g1, g2, g3, g4⟩ := ringSize_facts c₀ T
  have lw := Realizes.eq_of_law key hs hL hR' hLd hRd' he1 hD
  have sy := Realizes.symm_le h₃ (N := eqSize (lvl₂ c₀ T)) (by omega) (by omega) (by omega)
    hRd hRd' he1 hD
  exact (Realizes.trans_le lw sy g2 le_rfl (by omega) (by omega) (by omega) hLd hRd' hRd he1
    hD).mono_bounds le_rfl g4

example : type_of% @chain_two.{u} := by
  intro V hyps B₁ B₂ B₃ L R' R c₀ T D s s₃ e key h₃ hs hs₃ hL hR' hR hLd hRd' hRd he1 hD
  classical
  obtain ⟨πs, hπs⟩ := PTK.DerivesEach.exists_realizesEach key
  obtain ⟨_, h₃⟩ := h₃.exists_realizes
  exact (Realizes.chain_two hπs h₃ hs hs₃ hL hR' hR hLd hRd' hRd he1 hD).derives

/-- Generator of `chain_three`: the first bridge and the law by transitivity, then the
symmetric of the second bridge by transitivity. -/
@[blueprint "uni:ring-chain-three-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(L,R)$ from realizers of
    $\Rightarrow\mathrm{Eq}(L,L')$, of $L'\doteq R'$ and of $\Rightarrow\mathrm{Eq}(R,R')$:
    two transitivities and one symmetry. -/)]
def chainThree.gen [DecidableEq V] {B₄ : ℕ} (L : Interface V B₁) (L' : Interface V B₂)
    (R' : Interface V B₃) (R : Interface V B₄) (π₁ : PTK.Derivation V)
    (πs : List (PTK.Derivation V)) (π₃ : PTK.Derivation V) : PTK.Derivation V :=
  Congr.transOf.gen L R' R []
    (Congr.transOf.gen L L' R' [] π₁ (Congr.eqOfEqSeqsNil.gen L' R' πs))
    (Congr.symmOf.gen R R' [] π₃)

@[blueprint "uni:ring-chain-three"
  (statement := /-- \emph{A law and two bridges, as a generator.} Under the hypotheses of the
    library statement, with realizers, the generator realizes
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(L,R)$. -/)]
theorem Realizes.chain_three [DecidableEq V] {B₄ : ℕ} {L : Interface V B₁}
    {L' : Interface V B₂} {R' : Interface V B₃} {R : Interface V B₄} {c₀ T D s₁ s s₃ e : ℕ}
    {π₁ π₃ : PTK.Derivation V} {πs : List (PTK.Derivation V)}
    (h₁ : PTK.Realizes π₁ hyps D s₁ ([] ⟹ [eqFormula L L']))
    (key : PTK.RealizesEach πs hyps D s (L' ≐ R'))
    (h₃ : PTK.Realizes π₃ hyps D s₃ ([] ⟹ [eqFormula R R']))
    (hs₁ : s₁ ≤ stepSize (eqSize (lvl₂ c₀ T))) (hs : s ≤ lvl₂ c₀ T)
    (hs₃ : s₃ ≤ stepSize (eqSize (lvl₂ c₀ T))) (hL : L.size ≤ lvl₂ c₀ T)
    (hL' : L'.size ≤ lvl₂ c₀ T) (hR' : R'.size ≤ lvl₂ c₀ T) (hR : R.size ≤ lvl₂ c₀ T)
    (hLd : L.depth ≤ e) (hLd' : L'.depth ≤ e) (hRd' : R'.depth ≤ e) (hRd : R.depth ≤ e)
    (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Realizes (chainThree.gen L L' R' R π₁ πs π₃) hyps D (ringSize c₀ T)
      ([] ⟹ [eqFormula L R]) := by
  obtain ⟨-, -, -, -, -, -, g1, g2, g3, -⟩ := ringSize_facts c₀ T
  have lw := Realizes.eq_of_law key hs hL' hR' hLd' hRd' he1 hD
  have t₁ := Realizes.trans_le h₁ lw (N := stepSize (eqSize (lvl₂ c₀ T))) hs₁ g2 (by omega)
    (by omega) (by omega) hLd hLd' hRd' he1 hD
  have sy := Realizes.symm_le h₃ (N := stepSize (eqSize (lvl₂ c₀ T))) hs₃ (by omega)
    (by omega) hRd hRd' he1 hD
  unfold ringSize
  exact Realizes.trans_le t₁ sy le_rfl le_rfl (by omega) (by omega) (by omega) hLd hRd' hRd he1
    hD

example : type_of% @chain_three.{u} := by
  intro V hyps B₁ B₂ B₃ B₄ L L' R' R c₀ T D s₁ s s₃ e h₁ key h₃ hs₁ hs hs₃ hL hL' hR' hR hLd
    hLd' hRd' hRd he1 hD
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨πs, hπs⟩ := PTK.DerivesEach.exists_realizesEach key
  obtain ⟨_, h₃⟩ := h₃.exists_realizes
  exact (Realizes.chain_three h₁ hπs h₃ hs₁ hs hs₃ hL hL' hR' hR hLd hLd' hRd' hRd he1
    hD).derives

/-! ### Operands are closed under the templates -/

variable (A : ArithPackageGen)

@[blueprint "uni:ring-operand-resize"
  (statement := /-- \emph{Padding of an operand, with its realizer.} If $x$ is an operand with
    the bounds $(T,e,D)$ and the realizer $\pi$, $B\le U\le T$ and $e,D\ge1$, then
    $\mathrm{pad}_U(x)$ is an operand with the bounds $(4T,e,D)$ and the realizer of the
    padding of the canonicality. -/)]
theorem Realizes.operand_resize {U T e D : ℕ} {x : Interface V B₁} {π : PTK.Derivation V}
    (hx : Congr.ROperand hyps T e D x π) (h : B₁ ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e)
    (hD : 1 ≤ D) :
    Congr.ROperand hyps (4 * T) e D (resize x U) (PTK.canSeqPad.gen x U π) :=
  (hx.resize h he1 hD).mono (by have := hx.width_le; omega) le_rfl le_rfl

example : type_of% @operand_resize.{u} := fun hx h hUT he1 hD => by
  obtain ⟨_, hπ⟩ := hx.2.2.exists_realizes
  exact (Realizes.operand_resize ⟨hx.1, hx.2.1, hπ⟩ h hUT he1 hD).operand

/-- The realizer of the canonicality of `Add_U(pad_U x, pad_U y)`: the canonicality law of
`Add` after the paddings of the realizers of the operands. -/
@[blueprint "uni:ring-can-addof-gen"
  (statement := /-- The generator of $\mathrm{Can}(\mathsf{Add}_U(\mathrm{pad}_Ux,
    \mathrm{pad}_Uy))$: the generator of the canonicality law of $\mathsf{Add}$ at the
    padded realizers of $\mathrm{Can}(x),\mathrm{Can}(y)$. -/)]
def canAddOf.gen (U : ℕ) (x : Interface V B₁) (y : Interface V B₂) (πx πy : PTK.Derivation V) :
    PTK.Derivation V :=
  ArithPackageGen.addOfCan.gen A (resize x U) (resize y U) (PTK.canSeqPad.gen x U πx)
    (PTK.canSeqPad.gen y U πy)

/-- The realizer of the canonicality of `Mul_U(pad_U x, pad_U y)`. -/
@[blueprint "uni:ring-can-mulof-gen"
  (statement := /-- The generator of $\mathrm{Can}(\mathsf{Mul}_U(\mathrm{pad}_Ux,
    \mathrm{pad}_Uy))$. -/)]
def canMulOf.gen (U : ℕ) (x : Interface V B₁) (y : Interface V B₂) (πx πy : PTK.Derivation V) :
    PTK.Derivation V :=
  ArithPackageGen.mulOfCan.gen A (resize x U) (resize y U) (PTK.canSeqPad.gen x U πx)
    (PTK.canSeqPad.gen y U πy)

@[blueprint "uni:ring-operand-addof"
  (statement := /-- \emph{Operands are closed under $\mathsf{Add}_U$, with realizers.} Under
    the hypotheses of the library statement, with realizers $\pi_x,\pi_y$,
    $\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)$ is an operand with the bounds
    $(\ell(c_0,T),d_0+e,D)$ and the realizer of its canonicality. -/)]
theorem Realizes.operand_addOf {U T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    {πx πy : PTK.Derivation V} (hU : 1 ≤ U) (h₁ : B₁ ≤ U) (h₂ : B₂ ≤ U) (hUT : U ≤ T)
    (hx : Congr.ROperand hyps T e D x πx) (hy : Congr.ROperand hyps T e D y πy) (he1 : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) :
    Congr.ROperand hyps (lvl A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.addOf (resize x U) (resize y U)) (canAddOf.gen A U x y πx πy) := by
  obtain ⟨-, -, -, hl⟩ := lvl_facts A.c₀ T
  have ox := hx.resize h₁ he1 (by omega : 1 ≤ D)
  have oy := hy.resize h₂ he1 (by omega : 1 ≤ D)
  have hsd := Congr.size_depth_subst_pair (A.add U) x y hU h₁ h₂ hx.1 hy.1 hx.2.1 hy.2.1 he1
    (A.size_add_le U hU) (A.depth_add_le U hU)
  have hcan := ArithPackageGen.Realizes.canSeq_addOf A hU (resize x U) (resize y U) ox.1 oy.1
    ox.2.1 oy.2.1 hD ox.2.2 oy.2.2
  have hpow : A.c₀ * U ^ A.c₀ ≤ A.c₀ * T ^ A.c₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUT _)
  have hm₁ : A.c₀ * U ^ A.c₀ * (T + U) ≤ A.c₀ * T ^ A.c₀ * (4 * T) :=
    Nat.mul_le_mul hpow (by omega)
  have hm₂ : A.c₀ * U ^ A.c₀ * (2 * T + U + 1) ≤ A.c₀ * T ^ A.c₀ * (4 * T) :=
    Nat.mul_le_mul hpow (by omega)
  exact ⟨hsd.1.trans (by omega), hsd.2, hcan.mono_bounds le_rfl (by omega)⟩

example : type_of% (@operand_addOf.{u} V hyps B₁ B₂ A.toArithPackage) :=
  fun x y hU h₁ h₂ hUT hx hy he1 hD => by
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    exact (Realizes.operand_addOf A x y hU h₁ h₂ hUT ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩ he1
      hD).operand

@[blueprint "uni:ring-operand-mulof"
  (statement := /-- \emph{Operands are closed under $\mathsf{Mul}_U$, with realizers.} -/)]
theorem Realizes.operand_mulOf {U T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    {πx πy : PTK.Derivation V} (hU : 1 ≤ U) (h₁ : B₁ ≤ U) (h₂ : B₂ ≤ U) (hUT : U ≤ T)
    (hx : Congr.ROperand hyps T e D x πx) (hy : Congr.ROperand hyps T e D y πy) (he1 : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) :
    Congr.ROperand hyps (lvl A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.mulOf (resize x U) (resize y U)) (canMulOf.gen A U x y πx πy) := by
  obtain ⟨-, -, -, hl⟩ := lvl_facts A.c₀ T
  have ox := hx.resize h₁ he1 (by omega : 1 ≤ D)
  have oy := hy.resize h₂ he1 (by omega : 1 ≤ D)
  have hsd := Congr.size_depth_subst_pair (A.mul U) x y hU h₁ h₂ hx.1 hy.1 hx.2.1 hy.2.1 he1
    (A.size_mul_le U hU) (A.depth_mul_le U hU)
  have hcan := ArithPackageGen.Realizes.canSeq_mulOf A hU (resize x U) (resize y U) ox.1 oy.1
    ox.2.1 oy.2.1 hD ox.2.2 oy.2.2
  have hpow : A.c₀ * U ^ A.c₀ ≤ A.c₀ * T ^ A.c₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUT _)
  have hm₁ : A.c₀ * U ^ A.c₀ * (T + U) ≤ A.c₀ * T ^ A.c₀ * (4 * T) :=
    Nat.mul_le_mul hpow (by omega)
  have hm₂ : A.c₀ * U ^ A.c₀ * (2 * T + U + 1) ≤ A.c₀ * T ^ A.c₀ * (4 * T) :=
    Nat.mul_le_mul hpow (by omega)
  exact ⟨hsd.1.trans (by omega), hsd.2, hcan.mono_bounds le_rfl (by omega)⟩

example : type_of% (@operand_mulOf.{u} V hyps B₁ B₂ A.toArithPackage) :=
  fun x y hU h₁ h₂ hUT hx hy he1 hD => by
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    exact (Realizes.operand_mulOf A x y hU h₁ h₂ hUT ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩ he1
      hD).operand

@[blueprint "uni:ring-operand-addpad"
  (statement := /-- \emph{$\mathsf{Add}(x,y)$ is an operand, with a realizer}: the realizer of
    the canonicality of $\mathsf{Add}_W(\mathrm{pad}_Wx,\mathrm{pad}_Wy)$,
    $W=\max(B_x,B_y)$. -/)]
theorem Realizes.operand_addPad {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    {πx πy : PTK.Derivation V} (hW : 1 ≤ max B₁ B₂) (hx : Congr.ROperand hyps T e D x πx)
    (hy : Congr.ROperand hyps T e D y πy) (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.ROperand hyps (lvl A.c₀ T) (A.d₀ + e) D (A.toArithTemplates.addPad x y)
      (canAddOf.gen A (max B₁ B₂) x y πx πy) :=
  Realizes.operand_addOf A x y hW (le_max_left _ _) (le_max_right _ _)
    (by have := hx.width_le; have := hy.width_le; omega) hx hy he1 hD

example : type_of% (@operand_addPad.{u} V hyps B₁ B₂ A.toArithPackage) :=
  fun x y hW hx hy he1 hD => by
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    exact (Realizes.operand_addPad A x y hW ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩ he1
      hD).operand

@[blueprint "uni:ring-operand-mulpad"
  (statement := /-- \emph{$\mathsf{Mul}(x,y)$ is an operand, with a realizer.} -/)]
theorem Realizes.operand_mulPad {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    {πx πy : PTK.Derivation V} (hW : 1 ≤ max B₁ B₂) (hx : Congr.ROperand hyps T e D x πx)
    (hy : Congr.ROperand hyps T e D y πy) (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.ROperand hyps (lvl A.c₀ T) (A.d₀ + e) D (A.toArithTemplates.mulPad x y)
      (canMulOf.gen A (max B₁ B₂) x y πx πy) :=
  Realizes.operand_mulOf A x y hW (le_max_left _ _) (le_max_right _ _)
    (by have := hx.width_le; have := hy.width_le; omega) hx hy he1 hD

example : type_of% (@operand_mulPad.{u} V hyps B₁ B₂ A.toArithPackage) :=
  fun x y hW hx hy he1 hD => by
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    exact (Realizes.operand_mulPad A x y hW ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩ he1
      hD).operand

@[blueprint "uni:ring-resize-self-le"
  (statement := /-- \emph{An operand is provably equal to its padding, as a generator}, with
    the bound $\ell(c_0,T)$ of the library. -/)]
theorem Realizes.resize_self_le [DecidableEq V] {U T e D : ℕ} {x : Interface V B₁} (c₀ : ℕ)
    (hx : Congr.Operand hyps T e D x) (h : B₁ ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e)
    (hD : e + 4 ≤ D) :
    PTK.Realizes (Congr.resizeSelf.gen x U) hyps D (lvl c₀ T)
      ([] ⟹ [eqFormula x (resize x U)]) := by
  obtain ⟨-, -, f3, -⟩ := lvl_facts c₀ T
  have h2 : 39 * (2 * x.size + U) ^ 2 ≤ 39 * (3 * T) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hx.1; omega) 2)
  exact (Congr.Realizes.eqFormula_resize_self x h).mono_bounds (by have := hx.2.1; omega)
    (by omega)

example : type_of% @resize_self_le.{u} := fun c₀ hx h hUT he1 hD => by
  classical
  exact (Realizes.resize_self_le c₀ hx h hUT he1 hD).derives

/-! ### Commutativity -/


/-- Generator of `addPad_comm`: the erased law at the larger width `U` after the paddings of the
realizers of the operands, then the bridge of `add(y, x)` to the width `U`. -/
@[blueprint "uni:ring-addpad-comm-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Add}(x,y),\mathsf{Add}(y,x))$:
    the erased generator of the commutative law at $U=\max(B_x,B_y)$ at the padded operands,
    the symmetric of the padding bridge of $\mathsf{Add}(y,x)$, and transitivity. -/)]
def addPadComm.gen [DecidableEq V] (x : Interface V B₁) (y : Interface V B₂)
    (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  chainTwo.gen (A.toArithTemplates.addPad x y)
    (A.toArithTemplates.addOf (resize y (max B₁ B₂)) (resize x (max B₁ B₂)))
    (A.toArithTemplates.addPad y x)
    (eraseChain.gen 2 (max B₁ B₂) (pairN (resize x (max B₁ B₂)) (resize y (max B₁ B₂))) .bot
      (pairN (PTK.canSeqPad.gen x (max B₁ B₂) πx) (PTK.canSeqPad.gen y (max B₁ B₂) πy))
      (A.addCommGen (max B₁ B₂)))
    (Congr.addPadResize.gen A (max_comm B₂ B₁).le y x πy πx)

@[blueprint "uni:ring-addpad-comm"
  (statement := /-- \emph{Commutativity of $\mathsf{Add}$ at two operands, as a generator.}
    Under the hypotheses of the library statement, with realizers $\pi_x,\pi_y$ of the
    canonicality of the operands, the generator realizes
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Add}(x,y),\mathsf{Add}(y,x))$ (the library's bound). -/)]
theorem Realizes.addPad_comm [DecidableEq V] {T e D : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) {πx πy : PTK.Derivation V} (hB₁ : 1 ≤ B₁)
    (hx : Congr.ROperand hyps T e D x πx) (hy : Congr.ROperand hyps T e D y πy) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (addPadComm.gen A x y πx πy) hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.addPad x y) (A.toArithTemplates.addPad y x)]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have wy := hy.width_le
  have hU : 1 ≤ max B₁ B₂ := le_max_of_le_left hB₁
  have hU' : 1 ≤ max B₂ B₁ := le_max_of_le_right hB₁
  have hUT : max B₁ B₂ ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := Ring.operand_addPad A.toArithPackage x y hU hx.operand hy.operand he1 hD₁
  have oM := Ring.operand_addOf A.toArithPackage y x hU (le_max_right _ _) (le_max_left _ _) hUT
    hy.operand hx.operand he1 hD₁
  have oR := Ring.operand_addPad A.toArithPackage y x hU' hy.operand hx.operand he1 hD₁
  have oX := Realizes.operand_resize hx (le_max_left B₁ B₂) hUT he1 (by omega)
  have oY := Realizes.operand_resize hy (le_max_right B₁ B₂) hUT he1 (by omega)
  have key := (A.addCommLaw_realized _ hU).assign_chain_erase rfl
    ![resize x (max B₁ B₂), resize y (max B₁ B₂)] _ (pairN_fin2 _ _) Formula.bot
    (t := ![4 * T, 4 * T])
    (σ := pairN (PTK.canSeqPad.gen x (max B₁ B₂) πx) (PTK.canSeqPad.gen y (max B₁ B₂) πy))
    (Fin.forall_fin_two.2 ⟨oX.1, oY.1⟩) (by omega) (Fin.forall_fin_two.2 ⟨oX.2.1, oY.2.1⟩)
    (by rw [(Congr.size_depth_bot (V := V)).1]; omega)
    (by rw [(Congr.size_depth_bot (V := V)).2]; omega) hD₁
    (Fin.forall_fin_two.2 ⟨oX.2.2, oY.2.2⟩)
  have hc : ((A.toArithTemplates.addCommLaw (max B₁ B₂)).subst
      (ArithVar.assign ![resize x (max B₁ B₂), resize y (max B₁ B₂)])).concl =
      (A.toArithTemplates.addOf (resize x (max B₁ B₂)) (resize y (max B₁ B₂)) ≐
        A.toArithTemplates.addOf (resize y (max B₁ B₂)) (resize x (max B₁ B₂))) := by
    simp [Law.subst, ArithTemplates.addCommLaw, ArithVar.input_subst_assign]
  rw [hc, Fin.sum_univ_two] at key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T ≤ 12 * T)
  have r := Congr.Realizes.eqFormula_addPad_resize A y x hU' (max_comm B₂ B₁).le hUT hy hx he1
    (by omega)
  exact Realizes.chain_two (L := A.toArithTemplates.addPad x y) key r
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
    (by omega) (by have := oL.1; omega) (by have := oM.1; omega) (by have := oR.1; omega)
    oL.2.1 oM.2.1 oR.2.1 (by omega) (by omega)

example : type_of% (@addPad_comm.{u} V hyps B₁ B₂ A.toArithPackage) :=
  fun x y hB₁ hx hy he1 hD => by
    classical
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    exact (Realizes.addPad_comm A x y hB₁ ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩ he1 hD).derives


/-- Generator of `mulPad_comm`: the erased law at the larger width `U` after the paddings of the
realizers of the operands, then the bridge of `mul(y, x)` to the width `U`. -/
@[blueprint "uni:ring-mulpad-comm-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(\mathsf{Mul}(x,y),\mathsf{Mul}(y,x))$:
    the erased generator of the commutative law at $U=\max(B_x,B_y)$ at the padded operands,
    the symmetric of the padding bridge of $\mathsf{Mul}(y,x)$, and transitivity. -/)]
def mulPadComm.gen [DecidableEq V] (x : Interface V B₁) (y : Interface V B₂)
    (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  chainTwo.gen (A.toArithTemplates.mulPad x y)
    (A.toArithTemplates.mulOf (resize y (max B₁ B₂)) (resize x (max B₁ B₂)))
    (A.toArithTemplates.mulPad y x)
    (eraseChain.gen 2 (max B₁ B₂) (pairN (resize x (max B₁ B₂)) (resize y (max B₁ B₂))) .bot
      (pairN (PTK.canSeqPad.gen x (max B₁ B₂) πx) (PTK.canSeqPad.gen y (max B₁ B₂) πy))
      (A.mulCommGen (max B₁ B₂)))
    (Congr.mulPadResize.gen A (max_comm B₂ B₁).le y x πy πx)

@[blueprint "uni:ring-mulpad-comm"
  (statement := /-- \emph{Commutativity of $\mathsf{Mul}$ at two operands, as a generator.}
    Under the hypotheses of the library statement, with realizers $\pi_x,\pi_y$ of the
    canonicality of the operands, the generator realizes
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Mul}(x,y),\mathsf{Mul}(y,x))$ (the library's bound). -/)]
theorem Realizes.mulPad_comm [DecidableEq V] {T e D : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) {πx πy : PTK.Derivation V} (hB₁ : 1 ≤ B₁)
    (hx : Congr.ROperand hyps T e D x πx) (hy : Congr.ROperand hyps T e D y πy) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (mulPadComm.gen A x y πx πy) hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.mulPad x y) (A.toArithTemplates.mulPad y x)]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have wy := hy.width_le
  have hU : 1 ≤ max B₁ B₂ := le_max_of_le_left hB₁
  have hU' : 1 ≤ max B₂ B₁ := le_max_of_le_right hB₁
  have hUT : max B₁ B₂ ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := Ring.operand_mulPad A.toArithPackage x y hU hx.operand hy.operand he1 hD₁
  have oM := Ring.operand_mulOf A.toArithPackage y x hU (le_max_right _ _) (le_max_left _ _) hUT
    hy.operand hx.operand he1 hD₁
  have oR := Ring.operand_mulPad A.toArithPackage y x hU' hy.operand hx.operand he1 hD₁
  have oX := Realizes.operand_resize hx (le_max_left B₁ B₂) hUT he1 (by omega)
  have oY := Realizes.operand_resize hy (le_max_right B₁ B₂) hUT he1 (by omega)
  have key := (A.mulCommLaw_realized _ hU).assign_chain_erase rfl
    ![resize x (max B₁ B₂), resize y (max B₁ B₂)] _ (pairN_fin2 _ _) Formula.bot
    (t := ![4 * T, 4 * T])
    (σ := pairN (PTK.canSeqPad.gen x (max B₁ B₂) πx) (PTK.canSeqPad.gen y (max B₁ B₂) πy))
    (Fin.forall_fin_two.2 ⟨oX.1, oY.1⟩) (by omega) (Fin.forall_fin_two.2 ⟨oX.2.1, oY.2.1⟩)
    (by rw [(Congr.size_depth_bot (V := V)).1]; omega)
    (by rw [(Congr.size_depth_bot (V := V)).2]; omega) hD₁
    (Fin.forall_fin_two.2 ⟨oX.2.2, oY.2.2⟩)
  have hc : ((A.toArithTemplates.mulCommLaw (max B₁ B₂)).subst
      (ArithVar.assign ![resize x (max B₁ B₂), resize y (max B₁ B₂)])).concl =
      (A.toArithTemplates.mulOf (resize x (max B₁ B₂)) (resize y (max B₁ B₂)) ≐
        A.toArithTemplates.mulOf (resize y (max B₁ B₂)) (resize x (max B₁ B₂))) := by
    simp [Law.subst, ArithTemplates.mulCommLaw, ArithVar.input_subst_assign]
  rw [hc, Fin.sum_univ_two] at key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T ≤ 12 * T)
  have r := Congr.Realizes.eqFormula_mulPad_resize A y x hU' (max_comm B₂ B₁).le hUT hy hx he1
    (by omega)
  exact Realizes.chain_two (L := A.toArithTemplates.mulPad x y) key r
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
    (by omega) (by have := oL.1; omega) (by have := oM.1; omega) (by have := oR.1; omega)
    oL.2.1 oM.2.1 oR.2.1 (by omega) (by omega)

example : type_of% (@mulPad_comm.{u} V hyps B₁ B₂ A.toArithPackage) :=
  fun x y hB₁ hx hy he1 hD => by
    classical
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    exact (Realizes.mulPad_comm A x y hB₁ ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩ he1 hD).derives

/-! ### Associativity -/

/-- Generator of `addPad_assoc`, with `U` the largest of the three widths and `X, Y, Z` the
paddings: the two congruences of the outer operations across widths (from the padding bridges
of the inner ones and the paddings of the operands), the erased law at the width `U`, and the
chain. -/
@[blueprint "uni:ring-addpad-assoc-gen"
  (statement := /-- The generator of the associativity of $\mathsf{Add}$ at three operands:
    with $U=\max(B_x,B_y,B_z)$ and $X,Y,Z$ the paddings, the congruences of the outer
    operations across widths from $\mathrm{Eq}(\mathsf{Add}(x,y),\mathsf{Add}_U(X,Y))$,
    $\mathrm{Eq}(z,Z)$, resp. $\mathrm{Eq}(x,X)$, $\mathrm{Eq}(\mathsf{Add}(y,z),
    \mathsf{Add}_U(Y,Z))$; the erased generator of the law at $(X,Y,Z)$; two transitivities
    and one symmetry. -/)]
def addPadAssoc.gen [DecidableEq V] (x : Interface V B₁) (y : Interface V B₂)
    (z : Interface V B₃) (πx πy πz : PTK.Derivation V) : PTK.Derivation V :=
  chainThree.gen (A.toArithTemplates.addPad (A.toArithTemplates.addPad x y) z)
    (A.toArithTemplates.addPad (A.toArithTemplates.addOf (resize x (max (max B₁ B₂) B₃))
      (resize y (max (max B₁ B₂) B₃))) (resize z (max (max B₁ B₂) B₃)))
    (A.toArithTemplates.addPad (resize x (max (max B₁ B₂) B₃))
      (A.toArithTemplates.addOf (resize y (max (max B₁ B₂) B₃)) (resize z (max (max B₁ B₂) B₃))))
    (A.toArithTemplates.addPad x (A.toArithTemplates.addPad y z))
    (Congr.addPadCongr.gen A (A.toArithTemplates.addPad x y) z
      (A.toArithTemplates.addOf (resize x (max (max B₁ B₂) B₃)) (resize y (max (max B₁ B₂) B₃)))
      (resize z (max (max B₁ B₂) B₃)) [] (canAddOf.gen A (max B₁ B₂) x y πx πy) πz
      (canAddOf.gen A (max (max B₁ B₂) B₃) x y πx πy)
      (PTK.canSeqPad.gen z (max (max B₁ B₂) B₃) πz)
      (Congr.addPadResize.gen A (le_max_left (max B₁ B₂) B₃) x y πx πy)
      (Congr.resizeSelf.gen z (max (max B₁ B₂) B₃)))
    (eraseChain.gen 3 (max (max B₁ B₂) B₃)
      (tripleN (resize x (max (max B₁ B₂) B₃)) (resize y (max (max B₁ B₂) B₃))
        (resize z (max (max B₁ B₂) B₃))) .bot
      (tripleN (PTK.canSeqPad.gen x (max (max B₁ B₂) B₃) πx)
        (PTK.canSeqPad.gen y (max (max B₁ B₂) B₃) πy)
        (PTK.canSeqPad.gen z (max (max B₁ B₂) B₃) πz))
      (A.addAssocGen (max (max B₁ B₂) B₃)))
    (Congr.addPadCongr.gen A x (A.toArithTemplates.addPad y z) (resize x (max (max B₁ B₂) B₃))
      (A.toArithTemplates.addOf (resize y (max (max B₁ B₂) B₃)) (resize z (max (max B₁ B₂) B₃)))
      [] πx (canAddOf.gen A (max B₂ B₃) y z πy πz) (PTK.canSeqPad.gen x (max (max B₁ B₂) B₃) πx)
      (canAddOf.gen A (max (max B₁ B₂) B₃) y z πy πz)
      (Congr.resizeSelf.gen x (max (max B₁ B₂) B₃))
      (Congr.addPadResize.gen A (max_le ((le_max_right B₁ B₂).trans (le_max_left _ B₃))
        (le_max_right _ B₃)) y z πy πz))

@[blueprint "uni:ring-addpad-assoc"
  (statement := /-- \emph{Associativity of $\mathsf{Add}$ at three operands, as a
    generator.} Under the hypotheses of the library statement, with realizers of the
    canonicality of the operands, the generator realizes
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Add}(\mathsf{Add}(x,y),z),\mathsf{Add}(x,\mathsf{Add}(y,z))\bigr)$ (the
    library's bound: the factor $3$ of the congruences is absorbed by $3N\le\varepsilon(N)$).
    -/)]
theorem Realizes.addPad_assoc [DecidableEq V] {T e D : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) (z : Interface V B₃) {πx πy πz : PTK.Derivation V} (hB₁ : 1 ≤ B₁)
    (hB₂ : 1 ≤ B₂) (hx : Congr.ROperand hyps T e D x πx) (hy : Congr.ROperand hyps T e D y πy)
    (hz : Congr.ROperand hyps T e D z πz) (he1 : 1 ≤ e) (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (addPadAssoc.gen A x y z πx πy πz) hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.addPad (A.toArithTemplates.addPad x y) z)
        (A.toArithTemplates.addPad x (A.toArithTemplates.addPad y z))]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -⟩ := ringSize_facts A.c₀ T
  obtain ⟨-, -, -, f4⟩ := lvl_facts A.c₀ T
  have g9 := three_le_eqSize (lvl₂ A.c₀ T)
  have g10 := le_stepSize (eqSize (lvl₂ A.c₀ T))
  have wx := hx.width_le
  have wy := hy.width_le
  have wz := hz.width_le
  have hU₁ : B₁ ≤ max (max B₁ B₂) B₃ := by omega
  have hU₂ : B₂ ≤ max (max B₁ B₂) B₃ := by omega
  have hU₃ : B₃ ≤ max (max B₁ B₂) B₃ := by omega
  have hUT : max (max B₁ B₂) B₃ ≤ T := by omega
  have hU : 1 ≤ max (max B₁ B₂) B₃ := hB₁.trans hU₁
  have hD₁ : A.d₀ + e ≤ D := by omega
  have hD₂ : A.d₀ + (A.d₀ + e) ≤ D := by omega
  have he₁ : 1 ≤ A.d₀ + e := by omega
  /-- The operands of the outer operations, with realizers. -/
  have oxy := Realizes.operand_addPad A x y (le_max_of_le_left hB₁) hx hy he1 hD₁
  have oyz := Realizes.operand_addPad A y z (le_max_of_le_left hB₂) hy hz he1 hD₁
  have oXY := Realizes.operand_addOf A x y hU hU₁ hU₂ hUT hx hy he1 hD₁
  have oYZ := Realizes.operand_addOf A y z hU hU₂ hU₃ hUT hy hz he1 hD₁
  have oX := Realizes.operand_resize hx hU₁ hUT he1 (by omega)
  have oY := Realizes.operand_resize hy hU₂ hUT he1 (by omega)
  have oZ := Realizes.operand_resize hz hU₃ hUT he1 (by omega)
  have ox₁ := hx.mono g1 (by omega : e ≤ A.d₀ + e) le_rfl
  have oz₁ := hz.mono g1 (by omega : e ≤ A.d₀ + e) le_rfl
  have oX₁ := oX.mono (by omega : 4 * T ≤ lvl A.c₀ T) (by omega : e ≤ A.d₀ + e) le_rfl
  have oZ₁ := oZ.mono (by omega : 4 * T ≤ lvl A.c₀ T) (by omega : e ≤ A.d₀ + e) le_rfl
  /-- The inner operations are the templates at the width $U$; an operand is its padding. -/
  have p₁ := (Congr.Realizes.eqFormula_addPad_resize A x y (le_max_of_le_left hB₁)
    (le_max_left (max B₁ B₂) B₃) hUT hx hy he1 (by omega)).mono_bounds le_rfl g2
  have p₂ := (Congr.Realizes.eqFormula_addPad_resize A y z (le_max_of_le_left hB₂)
    (max_le ((le_max_right B₁ B₂).trans (le_max_left _ B₃)) (le_max_right _ B₃)) hUT hy hz he1
    (by omega)).mono_bounds le_rfl g2
  have q₁ := Realizes.resize_self_le A.c₀ hz.operand hU₃ hUT he1 (by omega)
  have q₂ := Realizes.resize_self_le A.c₀ hx.operand hU₁ hUT he1 (by omega)
  /-- Congruence of the outer operations across widths (three times the library's size). -/
  have l₁ := Congr.Realizes.eqFormula_addPad_congr A (A.toArithTemplates.addPad x y) z
    (A.toArithTemplates.addOf (resize x (max (max B₁ B₂) B₃)) (resize y (max (max B₁ B₂) B₃)))
    (resize z (max (max B₁ B₂) B₃)) [] (by omega) (by omega) oxy oz₁ oXY oZ₁ p₁ q₁
    (le_cube _) (by simp) he₁ (by omega)
  have l₂ := Congr.Realizes.eqFormula_addPad_congr A x (A.toArithTemplates.addPad y z)
    (resize x (max (max B₁ B₂) B₃))
    (A.toArithTemplates.addOf (resize y (max (max B₁ B₂) B₃)) (resize z (max (max B₁ B₂) B₃)))
    [] (by omega) (by omega) ox₁ oyz oX₁ oYZ q₂ p₂ (le_cube _) (by simp) he₁ (by omega)
  /-- The four interfaces of the chain. -/
  have oL := Ring.operand_addPad A.toArithPackage (A.toArithTemplates.addPad x y) z (by omega)
    oxy.operand oz₁.operand he₁ hD₂
  have oL' := Ring.operand_addPad A.toArithPackage
    (A.toArithTemplates.addOf (resize x (max (max B₁ B₂) B₃)) (resize y (max (max B₁ B₂) B₃)))
    (resize z (max (max B₁ B₂) B₃)) (by omega) oXY.operand oZ₁.operand he₁ hD₂
  have oR' := Ring.operand_addPad A.toArithPackage (resize x (max (max B₁ B₂) B₃))
    (A.toArithTemplates.addOf (resize y (max (max B₁ B₂) B₃)) (resize z (max (max B₁ B₂) B₃)))
    (by omega) oX₁.operand oYZ.operand he₁ hD₂
  have oR := Ring.operand_addPad A.toArithPackage x (A.toArithTemplates.addPad y z) (by omega)
    ox₁.operand oyz.operand he₁ hD₂
  /-- The law at the width $U$, erased. -/
  have key := (A.addAssocLaw_realized _ hU).assign_chain_erase rfl
    ![resize x (max (max B₁ B₂) B₃), resize y (max (max B₁ B₂) B₃),
      resize z (max (max B₁ B₂) B₃)] _ (tripleN_fin3 _ _ _) Formula.bot
    (t := ![4 * T, 4 * T, 4 * T])
    (σ := tripleN (PTK.canSeqPad.gen x (max (max B₁ B₂) B₃) πx)
      (PTK.canSeqPad.gen y (max (max B₁ B₂) B₃) πy)
      (PTK.canSeqPad.gen z (max (max B₁ B₂) B₃) πz))
    (forall_fin_three oX.1 oY.1 oZ.1) (by omega) (forall_fin_three oX.2.1 oY.2.1 oZ.2.1)
    (by rw [(Congr.size_depth_bot (V := V)).1]; omega)
    (by rw [(Congr.size_depth_bot (V := V)).2]; omega) hD₁
    (forall_fin_three oX.2.2 oY.2.2 oZ.2.2)
  have hc : ((A.toArithTemplates.addAssocLaw (max (max B₁ B₂) B₃)).subst
      (ArithVar.assign ![resize x (max (max B₁ B₂) B₃), resize y (max (max B₁ B₂) B₃),
        resize z (max (max B₁ B₂) B₃)])).concl =
      (A.toArithTemplates.addPad (A.toArithTemplates.addOf (resize x (max (max B₁ B₂) B₃))
        (resize y (max (max B₁ B₂) B₃))) (resize z (max (max B₁ B₂) B₃)) ≐
      A.toArithTemplates.addPad (resize x (max (max B₁ B₂) B₃))
        (A.toArithTemplates.addOf (resize y (max (max B₁ B₂) B₃))
          (resize z (max (max B₁ B₂) B₃)))) := by
    simp [Law.subst, ArithTemplates.addAssocLaw, ArithVar.input_subst_assign]
  rw [hc, Fin.sum_univ_three] at key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T + 4 * T ≤ 12 * T)
  exact Realizes.chain_three l₁ key l₂ (by omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; omega)
    (by omega) (by have := oL.1; omega) (by have := oL'.1; omega) (by have := oR'.1; omega)
    (by have := oR.1; omega) oL.2.1 oL'.2.1 oR'.2.1 oR.2.1 (by omega) (by omega)

example : type_of% (@addPad_assoc.{u} V hyps B₁ B₂ B₃ A.toArithPackage) :=
  fun x y z hB₁ hB₂ hx hy hz he1 hD => by
    classical
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    obtain ⟨_, hzπ⟩ := hz.2.2.exists_realizes
    exact (Realizes.addPad_assoc A x y z hB₁ hB₂ ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩
      ⟨hz.1, hz.2.1, hzπ⟩ he1 hD).derives

/-- Generator of `mulPad_assoc`, with `U` the largest of the three widths and `X, Y, Z` the
paddings: the two congruences of the outer operations across widths (from the padding bridges
of the inner ones and the paddings of the operands), the erased law at the width `U`, and the
chain. -/
@[blueprint "uni:ring-mulpad-assoc-gen"
  (statement := /-- The generator of the associativity of $\mathsf{Mul}$ at three operands:
    with $U=\max(B_x,B_y,B_z)$ and $X,Y,Z$ the paddings, the congruences of the outer
    operations across widths from $\mathrm{Eq}(\mathsf{Mul}(x,y),\mathsf{Mul}_U(X,Y))$,
    $\mathrm{Eq}(z,Z)$, resp. $\mathrm{Eq}(x,X)$, $\mathrm{Eq}(\mathsf{Mul}(y,z),
    \mathsf{Mul}_U(Y,Z))$; the erased generator of the law at $(X,Y,Z)$; two transitivities
    and one symmetry. -/)]
def mulPadAssoc.gen [DecidableEq V] (x : Interface V B₁) (y : Interface V B₂)
    (z : Interface V B₃) (πx πy πz : PTK.Derivation V) : PTK.Derivation V :=
  chainThree.gen (A.toArithTemplates.mulPad (A.toArithTemplates.mulPad x y) z)
    (A.toArithTemplates.mulPad (A.toArithTemplates.mulOf (resize x (max (max B₁ B₂) B₃))
      (resize y (max (max B₁ B₂) B₃))) (resize z (max (max B₁ B₂) B₃)))
    (A.toArithTemplates.mulPad (resize x (max (max B₁ B₂) B₃))
      (A.toArithTemplates.mulOf (resize y (max (max B₁ B₂) B₃)) (resize z (max (max B₁ B₂) B₃))))
    (A.toArithTemplates.mulPad x (A.toArithTemplates.mulPad y z))
    (Congr.mulPadCongr.gen A (A.toArithTemplates.mulPad x y) z
      (A.toArithTemplates.mulOf (resize x (max (max B₁ B₂) B₃)) (resize y (max (max B₁ B₂) B₃)))
      (resize z (max (max B₁ B₂) B₃)) [] (canMulOf.gen A (max B₁ B₂) x y πx πy) πz
      (canMulOf.gen A (max (max B₁ B₂) B₃) x y πx πy)
      (PTK.canSeqPad.gen z (max (max B₁ B₂) B₃) πz)
      (Congr.mulPadResize.gen A (le_max_left (max B₁ B₂) B₃) x y πx πy)
      (Congr.resizeSelf.gen z (max (max B₁ B₂) B₃)))
    (eraseChain.gen 3 (max (max B₁ B₂) B₃)
      (tripleN (resize x (max (max B₁ B₂) B₃)) (resize y (max (max B₁ B₂) B₃))
        (resize z (max (max B₁ B₂) B₃))) .bot
      (tripleN (PTK.canSeqPad.gen x (max (max B₁ B₂) B₃) πx)
        (PTK.canSeqPad.gen y (max (max B₁ B₂) B₃) πy)
        (PTK.canSeqPad.gen z (max (max B₁ B₂) B₃) πz))
      (A.mulAssocGen (max (max B₁ B₂) B₃)))
    (Congr.mulPadCongr.gen A x (A.toArithTemplates.mulPad y z) (resize x (max (max B₁ B₂) B₃))
      (A.toArithTemplates.mulOf (resize y (max (max B₁ B₂) B₃)) (resize z (max (max B₁ B₂) B₃)))
      [] πx (canMulOf.gen A (max B₂ B₃) y z πy πz) (PTK.canSeqPad.gen x (max (max B₁ B₂) B₃) πx)
      (canMulOf.gen A (max (max B₁ B₂) B₃) y z πy πz)
      (Congr.resizeSelf.gen x (max (max B₁ B₂) B₃))
      (Congr.mulPadResize.gen A (max_le ((le_max_right B₁ B₂).trans (le_max_left _ B₃))
        (le_max_right _ B₃)) y z πy πz))

@[blueprint "uni:ring-mulpad-assoc"
  (statement := /-- \emph{Associativity of $\mathsf{Mul}$ at three operands, as a
    generator.} Under the hypotheses of the library statement, with realizers of the
    canonicality of the operands, the generator realizes
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Mul}(\mathsf{Mul}(x,y),z),\mathsf{Mul}(x,\mathsf{Mul}(y,z))\bigr)$ (the
    library's bound: the factor $3$ of the congruences is absorbed by $3N\le\varepsilon(N)$).
    -/)]
theorem Realizes.mulPad_assoc [DecidableEq V] {T e D : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) (z : Interface V B₃) {πx πy πz : PTK.Derivation V} (hB₁ : 1 ≤ B₁)
    (hB₂ : 1 ≤ B₂) (hx : Congr.ROperand hyps T e D x πx) (hy : Congr.ROperand hyps T e D y πy)
    (hz : Congr.ROperand hyps T e D z πz) (he1 : 1 ≤ e) (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (mulPadAssoc.gen A x y z πx πy πz) hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.mulPad (A.toArithTemplates.mulPad x y) z)
        (A.toArithTemplates.mulPad x (A.toArithTemplates.mulPad y z))]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -⟩ := ringSize_facts A.c₀ T
  obtain ⟨-, -, -, f4⟩ := lvl_facts A.c₀ T
  have g9 := three_le_eqSize (lvl₂ A.c₀ T)
  have g10 := le_stepSize (eqSize (lvl₂ A.c₀ T))
  have wx := hx.width_le
  have wy := hy.width_le
  have wz := hz.width_le
  have hU₁ : B₁ ≤ max (max B₁ B₂) B₃ := by omega
  have hU₂ : B₂ ≤ max (max B₁ B₂) B₃ := by omega
  have hU₃ : B₃ ≤ max (max B₁ B₂) B₃ := by omega
  have hUT : max (max B₁ B₂) B₃ ≤ T := by omega
  have hU : 1 ≤ max (max B₁ B₂) B₃ := hB₁.trans hU₁
  have hD₁ : A.d₀ + e ≤ D := by omega
  have hD₂ : A.d₀ + (A.d₀ + e) ≤ D := by omega
  have he₁ : 1 ≤ A.d₀ + e := by omega
  /-- The operands of the outer operations, with realizers. -/
  have oxy := Realizes.operand_mulPad A x y (le_max_of_le_left hB₁) hx hy he1 hD₁
  have oyz := Realizes.operand_mulPad A y z (le_max_of_le_left hB₂) hy hz he1 hD₁
  have oXY := Realizes.operand_mulOf A x y hU hU₁ hU₂ hUT hx hy he1 hD₁
  have oYZ := Realizes.operand_mulOf A y z hU hU₂ hU₃ hUT hy hz he1 hD₁
  have oX := Realizes.operand_resize hx hU₁ hUT he1 (by omega)
  have oY := Realizes.operand_resize hy hU₂ hUT he1 (by omega)
  have oZ := Realizes.operand_resize hz hU₃ hUT he1 (by omega)
  have ox₁ := hx.mono g1 (by omega : e ≤ A.d₀ + e) le_rfl
  have oz₁ := hz.mono g1 (by omega : e ≤ A.d₀ + e) le_rfl
  have oX₁ := oX.mono (by omega : 4 * T ≤ lvl A.c₀ T) (by omega : e ≤ A.d₀ + e) le_rfl
  have oZ₁ := oZ.mono (by omega : 4 * T ≤ lvl A.c₀ T) (by omega : e ≤ A.d₀ + e) le_rfl
  /-- The inner operations are the templates at the width $U$; an operand is its padding. -/
  have p₁ := (Congr.Realizes.eqFormula_mulPad_resize A x y (le_max_of_le_left hB₁)
    (le_max_left (max B₁ B₂) B₃) hUT hx hy he1 (by omega)).mono_bounds le_rfl g2
  have p₂ := (Congr.Realizes.eqFormula_mulPad_resize A y z (le_max_of_le_left hB₂)
    (max_le ((le_max_right B₁ B₂).trans (le_max_left _ B₃)) (le_max_right _ B₃)) hUT hy hz he1
    (by omega)).mono_bounds le_rfl g2
  have q₁ := Realizes.resize_self_le A.c₀ hz.operand hU₃ hUT he1 (by omega)
  have q₂ := Realizes.resize_self_le A.c₀ hx.operand hU₁ hUT he1 (by omega)
  /-- Congruence of the outer operations across widths (three times the library's size). -/
  have l₁ := Congr.Realizes.eqFormula_mulPad_congr A (A.toArithTemplates.mulPad x y) z
    (A.toArithTemplates.mulOf (resize x (max (max B₁ B₂) B₃)) (resize y (max (max B₁ B₂) B₃)))
    (resize z (max (max B₁ B₂) B₃)) [] (by omega) (by omega) oxy oz₁ oXY oZ₁ p₁ q₁
    (le_cube _) (by simp) he₁ (by omega)
  have l₂ := Congr.Realizes.eqFormula_mulPad_congr A x (A.toArithTemplates.mulPad y z)
    (resize x (max (max B₁ B₂) B₃))
    (A.toArithTemplates.mulOf (resize y (max (max B₁ B₂) B₃)) (resize z (max (max B₁ B₂) B₃)))
    [] (by omega) (by omega) ox₁ oyz oX₁ oYZ q₂ p₂ (le_cube _) (by simp) he₁ (by omega)
  /-- The four interfaces of the chain. -/
  have oL := Ring.operand_mulPad A.toArithPackage (A.toArithTemplates.mulPad x y) z (by omega)
    oxy.operand oz₁.operand he₁ hD₂
  have oL' := Ring.operand_mulPad A.toArithPackage
    (A.toArithTemplates.mulOf (resize x (max (max B₁ B₂) B₃)) (resize y (max (max B₁ B₂) B₃)))
    (resize z (max (max B₁ B₂) B₃)) (by omega) oXY.operand oZ₁.operand he₁ hD₂
  have oR' := Ring.operand_mulPad A.toArithPackage (resize x (max (max B₁ B₂) B₃))
    (A.toArithTemplates.mulOf (resize y (max (max B₁ B₂) B₃)) (resize z (max (max B₁ B₂) B₃)))
    (by omega) oX₁.operand oYZ.operand he₁ hD₂
  have oR := Ring.operand_mulPad A.toArithPackage x (A.toArithTemplates.mulPad y z) (by omega)
    ox₁.operand oyz.operand he₁ hD₂
  /-- The law at the width $U$, erased. -/
  have key := (A.mulAssocLaw_realized _ hU).assign_chain_erase rfl
    ![resize x (max (max B₁ B₂) B₃), resize y (max (max B₁ B₂) B₃),
      resize z (max (max B₁ B₂) B₃)] _ (tripleN_fin3 _ _ _) Formula.bot
    (t := ![4 * T, 4 * T, 4 * T])
    (σ := tripleN (PTK.canSeqPad.gen x (max (max B₁ B₂) B₃) πx)
      (PTK.canSeqPad.gen y (max (max B₁ B₂) B₃) πy)
      (PTK.canSeqPad.gen z (max (max B₁ B₂) B₃) πz))
    (forall_fin_three oX.1 oY.1 oZ.1) (by omega) (forall_fin_three oX.2.1 oY.2.1 oZ.2.1)
    (by rw [(Congr.size_depth_bot (V := V)).1]; omega)
    (by rw [(Congr.size_depth_bot (V := V)).2]; omega) hD₁
    (forall_fin_three oX.2.2 oY.2.2 oZ.2.2)
  have hc : ((A.toArithTemplates.mulAssocLaw (max (max B₁ B₂) B₃)).subst
      (ArithVar.assign ![resize x (max (max B₁ B₂) B₃), resize y (max (max B₁ B₂) B₃),
        resize z (max (max B₁ B₂) B₃)])).concl =
      (A.toArithTemplates.mulPad (A.toArithTemplates.mulOf (resize x (max (max B₁ B₂) B₃))
        (resize y (max (max B₁ B₂) B₃))) (resize z (max (max B₁ B₂) B₃)) ≐
      A.toArithTemplates.mulPad (resize x (max (max B₁ B₂) B₃))
        (A.toArithTemplates.mulOf (resize y (max (max B₁ B₂) B₃))
          (resize z (max (max B₁ B₂) B₃)))) := by
    simp [Law.subst, ArithTemplates.mulAssocLaw, ArithVar.input_subst_assign]
  rw [hc, Fin.sum_univ_three] at key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T + 4 * T ≤ 12 * T)
  exact Realizes.chain_three l₁ key l₂ (by omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; omega)
    (by omega) (by have := oL.1; omega) (by have := oL'.1; omega) (by have := oR'.1; omega)
    (by have := oR.1; omega) oL.2.1 oL'.2.1 oR'.2.1 oR.2.1 (by omega) (by omega)

example : type_of% (@mulPad_assoc.{u} V hyps B₁ B₂ B₃ A.toArithPackage) :=
  fun x y z hB₁ hB₂ hx hy hz he1 hD => by
    classical
    obtain ⟨_, hxπ⟩ := hx.2.2.exists_realizes
    obtain ⟨_, hyπ⟩ := hy.2.2.exists_realizes
    obtain ⟨_, hzπ⟩ := hz.2.2.exists_realizes
    exact (Realizes.mulPad_assoc A x y z hB₁ hB₂ ⟨hx.1, hx.2.1, hxπ⟩ ⟨hy.1, hy.2.1, hyπ⟩
      ⟨hz.1, hz.2.1, hzπ⟩ he1 hD).derives

end Ring

end Cert

end TC0SubExp
