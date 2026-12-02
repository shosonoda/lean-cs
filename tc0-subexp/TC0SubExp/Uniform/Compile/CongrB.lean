import TC0SubExp.Uniform.Compile.CongrA

/-!
# The congruence of the operations as packs, part B (stage U4, part Q3, `Congr`)

The twin of `TC0SubExp/Cert/Compile/Congr.lean` from the padding bridge to the two chains:
`eqFormula_of_eqSeqs_nil`, `eqFormula_of_padLaw`, the padding bridges at one width and at
arbitrary widths, the bridge of the equality formulas, operands, and the two chains. The
conventions are those of `CongrA.lean`; the certificates are in `CongrCertB.lean`.

Forms:
* an instance of a padding law of the package is the erased chain of part P2a
  (`eraseChain.gen` with the erased law generator of `A : ArithPackageGen`, the default formula
  of the decoding `⊥`, which has size `1 ≤ M` and depth `1 ≤ e`); its conclusion is an aligned
  list of realizers, read at the positions of the sequents of `X ≐ Y` (`eqSeqs_getElem?`);
* the interfaces that a generator passes to the generators of the equality formula are the
  erased templates decoded at the operands (`addE`, `mulE`, `sumE`, `prodE`), equal to the
  library's `addOf`, `mulOf`, `sumOf`, `prodOf` (`addE_eq`, …);
* an operand (`Congr.Operand`) carries a realizer of its canonicality sequent
  (`ROperand … x π`); the encodings of first-order expressions with full tables are operands
  with the realizer `Can.canGen A c a` (`Realizes.exists_operand`);
* **bounds**: the congruence chain carries the factor `3` of the template congruence
  (`3 * bound c₀ T`); every other statement of this part has the library's bound.
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace Cert

namespace Congr

variable {V : Type u} {hyps : Set (Sequent V)} {Γ : List (Formula V)} {d s s₁ s₂ s₃ : ℕ}
  {B B' B'' : ℕ}

/-! ### Positions of the sequents of an equality judgement -/

theorem length_flatMap_pair {β : Type*} (a b : ℕ → β) (n : ℕ) :
    ((List.range n).flatMap fun j => [a j, b j]).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    omega

theorem getElem?_flatMap_pair {β : Type*} (a b : ℕ → β) : ∀ n i, i < n →
    ((List.range n).flatMap fun j => [a j, b j])[2 * i]? = some (a i) ∧
      ((List.range n).flatMap fun j => [a j, b j])[2 * i + 1]? = some (b i)
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hlen := length_flatMap_pair a b n
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact getElem?_flatMap_pair a b n i h
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      simp

theorem eqSeqs_eq_range (x : Interface V B) (y : Interface V B') :
    (x ≐ y) = [[x.sign] ⟹ [y.sign], [y.sign] ⟹ [x.sign]] ++
      (List.range (max B B')).flatMap fun i =>
        [[magAt x i] ⟹ [magAt y i], [magAt y i] ⟹ [magAt x i]] := by
  rw [Interface.eqSeqs, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp only [Formula.iffSeqs, pad_mag]

/-- The sequents of `x ≐ y` at their positions. -/
@[blueprint "uni:congr-eqseqs-get"
  (statement := /-- The sequents of $x\doteq y$ at the positions $0,1$ are
    $x^\pm\Rightarrow y^\pm$ and $y^\pm\Rightarrow x^\pm$, at the positions $2i+2,2i+3$
    ($i<\max(B,B')$) $x_{[i]}\Rightarrow y_{[i]}$ and $y_{[i]}\Rightarrow x_{[i]}$. -/)]
theorem eqSeqs_getElem? (x : Interface V B) (y : Interface V B') :
    (x ≐ y)[0]? = some ([x.sign] ⟹ [y.sign]) ∧ (x ≐ y)[1]? = some ([y.sign] ⟹ [x.sign]) ∧
      ∀ i, i < max B B' → (x ≐ y)[2 * i + 2]? = some ([magAt x i] ⟹ [magAt y i]) ∧
        (x ≐ y)[2 * i + 3]? = some ([magAt y i] ⟹ [magAt x i]) := by
  rw [eqSeqs_eq_range]
  simp only [List.cons_append, List.nil_append]
  refine ⟨rfl, rfl, fun i hi => ?_⟩
  exact getElem?_flatMap_pair (fun j => [magAt x j] ⟹ [magAt y j])
    (fun j => [magAt y j] ⟹ [magAt x j]) _ i hi

/-! ### The erased operations -/

section Erased

variable (A : ArithPackage)

/-- `Add(a, b)` as the erased template decoded at the pair `(a, b)`. -/
@[blueprint "uni:congr-add-e"
  (statement := /-- $\mathsf{Add}_U(a,b)$ as the erased template $\mathsf{Add}_U$ decoded at
    the pair $(a,b)$. -/)]
def addE (U : ℕ) (a b : Interface V U) : Interface V (U + 1) :=
  (eraseI (A.add U)).subst (decodeN 2 U (pairN a b) .bot)

/-- `Mul(a, b)` as the erased template decoded at the pair `(a, b)`. -/
@[blueprint "uni:congr-mul-e"
  (statement := /-- $\mathsf{Mul}_U(a,b)$ as the erased template decoded at $(a,b)$. -/)]
def mulE (U : ℕ) (a b : Interface V U) : Interface V (2 * U) :=
  (eraseI (A.mul U)).subst (decodeN 2 U (pairN a b) .bot)

/-- `Sum_m` of a family on numbers as the erased template decoded at the family. -/
@[blueprint "uni:congr-sum-e"
  (statement := /-- $\mathsf{Sum}_{m,U}$ of a family on numbers as the erased template decoded
    at the family. -/)]
def sumE (m U : ℕ) (XN : ℕ → Interface V U) : Interface V (U + Nat.clog 2 (m + 1)) :=
  (eraseI (A.sum m U)).subst (decodeN m U XN .bot)

/-- `Prod_m` of a family on numbers as the erased template decoded at the family. -/
@[blueprint "uni:congr-prod-e"
  (statement := /-- $\mathsf{Prod}_{m,U}$ of a family on numbers as the erased template decoded
    at the family. -/)]
def prodE (m U : ℕ) (XN : ℕ → Interface V U) : Interface V (m * U + 1) :=
  (eraseI (A.prod m U)).subst (decodeN m U XN .bot)

theorem addE_eq {U : ℕ} (a b : Interface V U) :
    addE A U a b = A.toArithTemplates.addOf a b :=
  subst_eraseI_decodeN (A.add U) ![a, b] (pairN a b) (pairN_fin2 a b) _

theorem mulE_eq {U : ℕ} (a b : Interface V U) :
    mulE A U a b = A.toArithTemplates.mulOf a b :=
  subst_eraseI_decodeN (A.mul U) ![a, b] (pairN a b) (pairN_fin2 a b) _

theorem sumE_eq {m U : ℕ} (xs : Fin m → Interface V U) (XN : ℕ → Interface V U)
    (hX : ∀ t : Fin m, XN t = xs t) : sumE A m U XN = A.toArithTemplates.sumOf xs :=
  subst_eraseI_decodeN (A.sum m U) xs XN hX _

theorem prodE_eq {m U : ℕ} (xs : Fin m → Interface V U) (XN : ℕ → Interface V U)
    (hX : ∀ t : Fin m, XN t = xs t) : prodE A m U XN = A.toArithTemplates.prodOf xs :=
  subst_eraseI_decodeN (A.prod m U) xs XN hX _

end Erased

/-! ### From the conclusion of a law to the equality formula -/

/-- Generator of `eqFormula_of_eqSeqs_nil`: the introduction of the equality formula from the
members of an aligned list of realizers of the sequents of `X ≐ Y`, read at their positions. -/
@[blueprint "uni:congr-eq-of-eqseqs-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(X,Y)$ from a list
    $(\pi_0,\pi_1,\dots)$ aligned with the sequents of $X\doteq Y$: the introduction of the
    equality formula with $\pi_0,\pi_1$ at the sign bits and $\pi_{2i+2},\pi_{2i+3}$ at the
    magnitude bits $i$. -/)]
def eqOfEqSeqsNil.gen [DecidableEq V] (X : Interface V B) (Y : Interface V B')
    (πs : List (PTK.Derivation V)) : PTK.Derivation V :=
  PTK.eqFormulaIntro.gen X Y [] [] ((πs.drop 0).headD []) ((πs.drop 1).headD [])
    (fun i => (πs.drop (2 * i + 2)).headD []) (fun i => (πs.drop (2 * i + 3)).headD [])

/-- Pack of `Cert.Congr.eqFormula_of_eqSeqs_nil`. -/
@[blueprint "uni:congr-eq-of-eqseqs-pack"
  (statement := /-- If $\pi_0,\pi_1,\dots$ realize the sequents of $X\doteq Y$ with depth $D$ and
    size $s$ and $X,Y$ have size $\le N$ and depth $\le e$ ($e\ge1$, $D\ge e+4$), the generator
    realizes $\mathsf{PTK}[D,\ 2N(2s+16N+23)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(X,Y)$. -/)]
def eqOfEqSeqsNil.pack [DecidableEq V] (X : Interface V B) (Y : Interface V B')
    (πs : List (PTK.Derivation V)) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {D e N s : ℕ},
      PTK.RealizesEach πs hyps D s (X ≐ Y) → X.size ≤ N → Y.size ≤ N → X.depth ≤ e →
      Y.depth ≤ e → 1 ≤ e → e + 4 ≤ D →
      PTK.Realizes ρ hyps D (2 * N * (2 * s + 16 * N + 23)) ([] ⟹ [eqFormula X Y])} :=
  ⟨eqOfEqSeqsNil.gen X Y πs, fun {hyps D e N s} key hX hY hXd hYd he1 hD => by
    obtain ⟨g0, g1, gm⟩ := eqSeqs_getElem? X Y
    have hE := depth_eqFormula_le X Y
    refine (PTK.Realizes.eqFormula_intro (hyps := hyps) (d := D) (s := s) X Y [] []
      ⟨key.getElem_drop g0, key.getElem_drop g1⟩
      fun i hi => ⟨key.getElem_drop (gm i hi).1, key.getElem_drop (gm i hi).2⟩).mono_bounds
      (by omega) ?_
    simp only [sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (by omega) (by omega)⟩

theorem Realizes.eqFormula_of_eqSeqs_nil [DecidableEq V] {X : Interface V B}
    {Y : Interface V B'} {D e N : ℕ} {πs : List (PTK.Derivation V)}
    (key : PTK.RealizesEach πs hyps D s (X ≐ Y)) (hX : X.size ≤ N) (hY : Y.size ≤ N)
    (hXd : X.depth ≤ e) (hYd : Y.depth ≤ e) (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Realizes (eqOfEqSeqsNil.gen X Y πs) hyps D (2 * N * (2 * s + 16 * N + 23))
      ([] ⟹ [eqFormula X Y]) :=
  (eqOfEqSeqsNil.pack X Y πs).2 key hX hY hXd hYd he1 hD

example : type_of% @eqFormula_of_eqSeqs_nil.{u} := fun key hX hY hXd hYd he1 hD => by
  classical
  obtain ⟨πs, hπs⟩ := PTK.DerivesEach.exists_realizesEach key
  exact (Realizes.eqFormula_of_eqSeqs_nil hπs hX hY hXd hYd he1 hD).derives

/-- Generator of `eqFormula_of_padLaw`: the generator of the equality formula at the two erased
templates decoded at the two families. -/
@[blueprint "uni:congr-eq-of-padlaw-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(y_U[\vec X],y_W[\vec x])$ from the
    realizers of the instance of a padding law: the erased templates decoded at the two
    families, then the introduction of the equality formula. -/)]
def padLawEq.gen [DecidableEq V] (m U W : ℕ) {w w' : ℕ} (yUN : Interface ℕ w)
    (yWN : Interface ℕ w') (XNU : ℕ → Interface V U) (XNW : ℕ → Interface V W)
    (πs : List (PTK.Derivation V)) : PTK.Derivation V :=
  eqOfEqSeqsNil.gen (yUN.subst (decodeN m U XNU .bot)) (yWN.subst (decodeN m W XNW .bot)) πs

/-- The realized form of `Cert.Congr.eqFormula_of_padLaw` (the library's bound). -/
@[blueprint "uni:congr-eq-of-padlaw"
  (statement := /-- \emph{The instance of a padding law as an equality formula, as a
    generator.} Under the hypotheses of the library statement, the realizers of the sequents of
    $y_U[\vec X]\doteq y_W[\vec x]$ given as an aligned list, the generator at the erased
    templates realizes $\mathsf{PTK}[D,\ \pi(SM,t)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(y_U[\vec X],y_W[\vec x])$. -/)]
theorem Realizes.eqFormula_of_padLaw [DecidableEq V] {m W U w w' : ℕ}
    (yU : Interface (ArithVar m U) w) (yW : Interface (ArithVar m W) w')
    (xsU : Fin m → Interface V U) (xsW : Fin m → Interface V W) (XNU : ℕ → Interface V U)
    (XNW : ℕ → Interface V W) (hXU : ∀ t : Fin m, XNU t = xsU t)
    (hXW : ∀ t : Fin m, XNW t = xsW t) {M e D S d₀ t : ℕ} {πs : List (PTK.Derivation V)}
    (key : PTK.RealizesEach πs hyps D s
      (yU.subst (ArithVar.assign xsU) ≐ yW.subst (ArithVar.assign xsW)))
    (hSU : yU.size ≤ S) (hSW : yW.size ≤ S) (hdU : yU.depth ≤ d₀) (hdW : yW.depth ≤ d₀)
    (hMU : ∀ i, (xsU i).size ≤ M) (hMW : ∀ i, (xsW i).size ≤ M) (h1 : 1 ≤ M)
    (heU : ∀ i, (xsU i).depth ≤ e) (heW : ∀ i, (xsW i).depth ≤ e) (he1 : 1 ≤ e)
    (hD : d₀ + e + 4 ≤ D) (hs : s ≤ t + S * M) :
    PTK.Realizes (padLawEq.gen m U W (eraseI yU) (eraseI yW) XNU XNW πs) hyps D
      (padSize (S * M) t)
      ([] ⟹ [eqFormula (yU.subst (ArithVar.assign xsU)) (yW.subst (ArithVar.assign xsW))]) := by
  rw [padLawEq.gen, subst_eraseI_decodeN yU xsU XNU hXU, subst_eraseI_decodeN yW xsW XNW hXW]
  have hX := (Interface.size_subst_le (ArithVar.size_assign_le hMU) h1 yU).trans
    (Nat.mul_le_mul_right _ hSU)
  have hY := (Interface.size_subst_le (ArithVar.size_assign_le hMW) h1 yW).trans
    (Nat.mul_le_mul_right _ hSW)
  have hXd := Interface.depth_subst_le (ArithVar.depth_assign_le heU) yU
  have hYd := Interface.depth_subst_le (ArithVar.depth_assign_le heW) yW
  refine (Realizes.eqFormula_of_eqSeqs_nil key hX hY (e := d₀ + e) (by omega) (by omega)
    (by omega) hD).mono_bounds le_rfl ?_
  unfold padSize
  exact Nat.mul_le_mul_left _ (by omega)

example : type_of% @eqFormula_of_padLaw.{u} := by
  intro V hyps s m W U w w' yU yW xsU xsW M e D S d₀ t key hSU hSW hdU hdW hMU hMW h1 heU heW
    he1 hD hs
  classical
  obtain ⟨πs, hπs⟩ := PTK.DerivesEach.exists_realizesEach key
  exact (Realizes.eqFormula_of_padLaw yU yW xsU xsW (finExt m xsU (ifaceBot U))
    (finExt m xsW (ifaceBot W)) (finExt_val _ _) (finExt_val _ _) hπs hSU hSW hdU hdW hMU hMW h1
    heU heW he1 hD hs).derives

theorem size_depth_bot : (Formula.bot : Formula V).size = 1 ∧ (Formula.bot : Formula V).depth = 1 :=
  ⟨rfl, rfl⟩

/-! ### Change of width: the padding bridge -/

section Pad

variable (A : ArithPackageGen)

/-- Generator of `eqFormula_addOf_pad`: the erased chain of the padding law of `Add`, then the
equality formula. -/
@[blueprint "uni:congr-addof-pad-gen"
  (statement := /-- The generator of the padding bridge of $\mathsf{Add}$ at one width: the
    erased generator of the padding law decoded at $(x,y)$ after the realizers of
    $\mathrm{Can}(x),\mathrm{Can}(y)$, then the introduction of the equality formula. -/)]
def addOfPad.gen [DecidableEq V] {W U : ℕ} (hWU : W ≤ U) (x y : Interface V W)
    (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  padLawEq.gen 2 U W (eraseI (A.add U)) (eraseI (A.add W)) (pairN (resize x U) (resize y U))
    (pairN x y) (eraseChain.gen 2 W (pairN x y) .bot (pairN πx πy) (A.addPaddingGen W U hWU))

/-- Generator of `eqFormula_mulOf_pad`. -/
@[blueprint "uni:congr-mulof-pad-gen"
  (statement := /-- The generator of the padding bridge of $\mathsf{Mul}$ at one width. -/)]
def mulOfPad.gen [DecidableEq V] {W U : ℕ} (hWU : W ≤ U) (x y : Interface V W)
    (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  padLawEq.gen 2 U W (eraseI (A.mul U)) (eraseI (A.mul W)) (pairN (resize x U) (resize y U))
    (pairN x y) (eraseChain.gen 2 W (pairN x y) .bot (pairN πx πy) (A.mulPaddingGen W U hWU))

/-- Generator of `eqFormula_sumOf_pad` (the operands as a family on numbers). -/
@[blueprint "uni:congr-sumof-pad-gen"
  (statement := /-- The generator of the padding bridge of $\mathsf{Sum}_m$ at one width: the
    erased generator of the padding law decoded at the family, after the realizers of the
    canonicality of the operands, then the introduction of the equality formula. -/)]
def sumOfPad.gen [DecidableEq V] (m : ℕ) {W U : ℕ} (hWU : W ≤ U) (XN : ℕ → Interface V W)
    (σ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  padLawEq.gen m U W (eraseI (A.sum m U)) (eraseI (A.sum m W)) (fun n => resize (XN n) U) XN
    (eraseChain.gen m W XN .bot σ (A.sumPaddingGen m W U hWU))

/-- Generator of `eqFormula_prodOf_pad`. -/
@[blueprint "uni:congr-prodof-pad-gen"
  (statement := /-- The generator of the padding bridge of $\mathsf{Prod}_m$ at one width. -/)]
def prodOfPad.gen [DecidableEq V] (m : ℕ) {W U : ℕ} (hWU : W ≤ U) (XN : ℕ → Interface V W)
    (σ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  padLawEq.gen m U W (eraseI (A.prod m U)) (eraseI (A.prod m W)) (fun n => resize (XN n) U) XN
    (eraseChain.gen m W XN .bot σ (A.prodPaddingGen m W U hWU))

theorem pairN_resize {W U : ℕ} (hWU : W ≤ U) (x y : Interface V W) (t : Fin 2) :
    pairN (resize x U) (resize y U) t = ![x.pad hWU, y.pad hWU] t := by
  rw [pairN_fin2]
  fin_cases t <;> rfl

/-- The realized form of `Cert.Congr.eqFormula_addOf_pad` (the library's bound). -/
@[blueprint "uni:congr-addof-pad"
  (statement := /-- \emph{Padding bridge for $\mathsf{Add}$, one width, as a generator.} Under
    the hypotheses of the library statement, with realizers of $\mathrm{Can}(x),\mathrm{Can}(y)$,
    the generator realizes $\mathsf{PTK}[D,\ \pi(c_0U^{c_0}(M+U),s_x+s_y)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}(\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy),
    \mathsf{Add}_W(x,y))$. -/)]
theorem Realizes.eqFormula_addOf_pad [DecidableEq V] {W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U)
    (x y : Interface V W) {M e D sx sy : ℕ} {πx πy : PTK.Derivation V} (hMx : x.size ≤ M)
    (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) (hx : PTK.Realizes πx hyps D sx x.canSeq)
    (hy : PTK.Realizes πy hyps D sy y.canSeq) :
    PTK.Realizes (addOfPad.gen A hWU x y πx πy) hyps D
      (padSize (A.c₀ * U ^ A.c₀ * (M + U)) (sx + sy))
      ([] ⟹ [eqFormula (A.toArithTemplates.addOf (x.pad hWU) (y.pad hWU))
        (A.toArithTemplates.addOf x y)]) := by
  have h1 : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le W)).trans (x.width_lt_size.trans hMx)
  have hb := size_depth_bot (V := V)
  have key := (A.addPaddingLaw_realized W U hWU hW).assign_chain_erase rfl ![x, y] (pairN x y)
    (pairN_fin2 x y) Formula.bot (t := ![sx, sy]) (σ := pairN πx πy)
    (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1 (Fin.forall_fin_two.2 ⟨hex, hey⟩) (by omega)
    (by omega) (by omega) (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have hc : ((A.addPaddingLaw W U hWU).subst (ArithVar.assign ![x, y])).concl =
      (A.toArithTemplates.addOf (x.pad hWU) (y.pad hWU) ≐ A.toArithTemplates.addOf x y) := by
    simp [Law.subst, ArithTemplates.addPaddingLaw, ArithVar.input_subst_assign]
  rw [hc, Fin.sum_univ_two] at key
  exact Realizes.eqFormula_of_padLaw (A.add U) (A.add W) ![x.pad hWU, y.pad hWU] ![x, y]
    _ _ (pairN_resize hWU x y) (pairN_fin2 x y)
    (M := M + U) (e := e) key (A.size_add_le U (hW.trans hWU))
    ((A.size_add_le W hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_add_le U (hW.trans hWU)) (A.depth_add_le W hW)
    (Fin.forall_fin_two.2 ⟨(x.size_pad hWU).le.trans (by omega),
      (y.size_pad hWU).le.trans (by omega)⟩)
    (Fin.forall_fin_two.2 ⟨hMx.trans (Nat.le_add_right _ _), hMy.trans (Nat.le_add_right _ _)⟩)
    (by omega)
    (Fin.forall_fin_two.2 ⟨(x.depth_pad_le hWU).trans (max_le hex he1),
      (y.depth_pad_le hWU).trans (max_le hey he1)⟩)
    (Fin.forall_fin_two.2 ⟨hex, hey⟩) he1 hD
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

/-- The realized form of `Cert.Congr.eqFormula_mulOf_pad` (the library's bound). -/
@[blueprint "uni:congr-mulof-pad"
  (statement := /-- \emph{Padding bridge for $\mathsf{Mul}$, one width, as a generator}, with
    the library's bound. -/)]
theorem Realizes.eqFormula_mulOf_pad [DecidableEq V] {W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U)
    (x y : Interface V W) {M e D sx sy : ℕ} {πx πy : PTK.Derivation V} (hMx : x.size ≤ M)
    (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) (hx : PTK.Realizes πx hyps D sx x.canSeq)
    (hy : PTK.Realizes πy hyps D sy y.canSeq) :
    PTK.Realizes (mulOfPad.gen A hWU x y πx πy) hyps D
      (padSize (A.c₀ * U ^ A.c₀ * (M + U)) (sx + sy))
      ([] ⟹ [eqFormula (A.toArithTemplates.mulOf (x.pad hWU) (y.pad hWU))
        (A.toArithTemplates.mulOf x y)]) := by
  have h1 : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le W)).trans (x.width_lt_size.trans hMx)
  have hb := size_depth_bot (V := V)
  have key := (A.mulPaddingLaw_realized W U hWU hW).assign_chain_erase rfl ![x, y] (pairN x y)
    (pairN_fin2 x y) Formula.bot (t := ![sx, sy]) (σ := pairN πx πy)
    (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1 (Fin.forall_fin_two.2 ⟨hex, hey⟩) (by omega)
    (by omega) (by omega) (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have hc : ((A.mulPaddingLaw W U hWU).subst (ArithVar.assign ![x, y])).concl =
      (A.toArithTemplates.mulOf (x.pad hWU) (y.pad hWU) ≐ A.toArithTemplates.mulOf x y) := by
    simp [Law.subst, ArithTemplates.mulPaddingLaw, ArithVar.input_subst_assign]
  rw [hc, Fin.sum_univ_two] at key
  exact Realizes.eqFormula_of_padLaw (A.mul U) (A.mul W) ![x.pad hWU, y.pad hWU] ![x, y]
    _ _ (pairN_resize hWU x y) (pairN_fin2 x y)
    (M := M + U) (e := e) key (A.size_mul_le U (hW.trans hWU))
    ((A.size_mul_le W hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_mul_le U (hW.trans hWU)) (A.depth_mul_le W hW)
    (Fin.forall_fin_two.2 ⟨(x.size_pad hWU).le.trans (by omega),
      (y.size_pad hWU).le.trans (by omega)⟩)
    (Fin.forall_fin_two.2 ⟨hMx.trans (Nat.le_add_right _ _), hMy.trans (Nat.le_add_right _ _)⟩)
    (by omega)
    (Fin.forall_fin_two.2 ⟨(x.depth_pad_le hWU).trans (max_le hex he1),
      (y.depth_pad_le hWU).trans (max_le hey he1)⟩)
    (Fin.forall_fin_two.2 ⟨hex, hey⟩) he1 hD
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

/-- The realized form of `Cert.Congr.eqFormula_sumOf_pad` (the library's bound). -/
@[blueprint "uni:congr-sumof-pad"
  (statement := /-- \emph{Padding bridge for $\mathsf{Sum}_m$, one width, as a generator.}
    Under the hypotheses of the library statement, the operands given on numbers and the
    realizers $\sigma(i)$ of $\mathrm{Can}(x_i)$, the generator realizes
    $\mathsf{PTK}[D,\ \pi(c_0(m+U)^{c_0}(M+U),\sum_it_i)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x),\mathsf{Sum}_{m,W}(\vec x))$. -/)]
theorem Realizes.eqFormula_sumOf_pad [DecidableEq V] {m W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U)
    (xs : Fin m → Interface V W) (XN : ℕ → Interface V W) (hX : ∀ t : Fin m, XN t = xs t)
    {M e D : ℕ} {t : Fin m → ℕ} {σ : ℕ → PTK.Derivation V} (hM : ∀ i, (xs i).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hcan : ∀ i : Fin m, PTK.Realizes (σ i) hyps D (t i) (xs i).canSeq) :
    PTK.Realizes (sumOfPad.gen A m hWU XN σ) hyps D
      (padSize (A.c₀ * (m + U) ^ A.c₀ * (M + U)) (∑ i, t i))
      ([] ⟹ [eqFormula (A.toArithTemplates.sumOf fun i => (xs i).pad hWU)
        (A.toArithTemplates.sumOf xs)]) := by
  have hb := size_depth_bot (V := V)
  have key := (A.sumPaddingLaw_realized m W U hWU hW).assign_chain_erase rfl xs XN hX
    Formula.bot hM h1 he (by omega) (by omega) (by omega) hcan
  have hc : ((A.sumPaddingLaw m W U hWU).subst (ArithVar.assign xs)).concl =
      ((A.toArithTemplates.sumOf fun i => (xs i).pad hWU) ≐ A.toArithTemplates.sumOf xs) := by
    simp [Law.subst, ArithTemplates.sumPaddingLaw, ArithVar.input_subst_assign]
  rw [hc] at key
  exact Realizes.eqFormula_of_padLaw (A.sum m U) (A.sum m W) (fun i => (xs i).pad hWU) xs
    (fun n => resize (XN n) U) XN (fun t => by rw [hX]; rfl) hX
    (M := M + U) (e := e) key (A.size_sum_le m U (hW.trans hWU))
    ((A.size_sum_le m W hW).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU m) _)))
    (A.depth_sum_le m U (hW.trans hWU)) (A.depth_sum_le m W hW)
    (fun i => ((xs i).size_pad hWU).le.trans (by have := hM i; omega))
    (fun i => (hM i).trans (Nat.le_add_right _ _)) (by omega)
    (fun i => ((xs i).depth_pad_le hWU).trans (max_le (he i) he1)) he he1 hD
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

/-- The realized form of `Cert.Congr.eqFormula_prodOf_pad` (the library's bound). -/
@[blueprint "uni:congr-prodof-pad"
  (statement := /-- \emph{Padding bridge for $\mathsf{Prod}_m$, one width, as a generator},
    with the library's bound. -/)]
theorem Realizes.eqFormula_prodOf_pad [DecidableEq V] {m W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U)
    (xs : Fin m → Interface V W) (XN : ℕ → Interface V W) (hX : ∀ t : Fin m, XN t = xs t)
    {M e D : ℕ} {t : Fin m → ℕ} {σ : ℕ → PTK.Derivation V} (hM : ∀ i, (xs i).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hcan : ∀ i : Fin m, PTK.Realizes (σ i) hyps D (t i) (xs i).canSeq) :
    PTK.Realizes (prodOfPad.gen A m hWU XN σ) hyps D
      (padSize (A.c₀ * (m + U) ^ A.c₀ * (M + U)) (∑ i, t i))
      ([] ⟹ [eqFormula (A.toArithTemplates.prodOf fun i => (xs i).pad hWU)
        (A.toArithTemplates.prodOf xs)]) := by
  have hb := size_depth_bot (V := V)
  have key := (A.prodPaddingLaw_realized m W U hWU hW).assign_chain_erase rfl xs XN hX
    Formula.bot hM h1 he (by omega) (by omega) (by omega) hcan
  have hc : ((A.prodPaddingLaw m W U hWU).subst (ArithVar.assign xs)).concl =
      ((A.toArithTemplates.prodOf fun i => (xs i).pad hWU) ≐ A.toArithTemplates.prodOf xs) := by
    simp [Law.subst, ArithTemplates.prodPaddingLaw, ArithVar.input_subst_assign]
  rw [hc] at key
  exact Realizes.eqFormula_of_padLaw (A.prod m U) (A.prod m W) (fun i => (xs i).pad hWU) xs
    (fun n => resize (XN n) U) XN (fun t => by rw [hX]; rfl) hX
    (M := M + U) (e := e) key (A.size_prod_le m U (hW.trans hWU))
    ((A.size_prod_le m W hW).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU m) _)))
    (A.depth_prod_le m U (hW.trans hWU)) (A.depth_prod_le m W hW)
    (fun i => ((xs i).size_pad hWU).le.trans (by have := hM i; omega))
    (fun i => (hM i).trans (Nat.le_add_right _ _)) (by omega)
    (fun i => ((xs i).depth_pad_le hWU).trans (max_le (he i) he1)) he he1 hD
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

example [DecidableEq V] : type_of% (@eqFormula_addOf_pad.{u} V hyps A.toArithPackage) :=
  fun hW hWU x y _ _ _ _ _ hMx hMy hex hey he1 hD hx hy => by
    obtain ⟨_, hx⟩ := hx.exists_realizes
    obtain ⟨_, hy⟩ := hy.exists_realizes
    exact (Realizes.eqFormula_addOf_pad A hW hWU x y hMx hMy hex hey he1 hD hx hy).derives

example [DecidableEq V] : type_of% (@eqFormula_sumOf_pad.{u} V hyps A.toArithPackage) :=
  fun hW hWU xs _ _ _ _ hM h1 he he1 hD hcan => by
    obtain ⟨σ, hσ⟩ := PTK.exists_fam_of_derives fun i => (hcan i).exists_realizes
    exact (Realizes.eqFormula_sumOf_pad A hW hWU xs (finExt _ xs (ifaceBot _)) (finExt_val _ _)
      hM h1 he he1 hD hσ).derives

/-- Generator of `eqFormula_addOf_resize`: the padding bridge at the paddings to `W`. -/
@[blueprint "uni:congr-addof-resize-gen"
  (statement := /-- The generator of the padding bridge of $\mathsf{Add}$ for operands of
    widths $\le W$: the paddings of the canonicality of the operands to $W$, then the padding
    bridge at one width. -/)]
def addOfResize.gen [DecidableEq V] {B₁ B₂ W U : ℕ} (hWU : W ≤ U) (x : Interface V B₁)
    (y : Interface V B₂) (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  addOfPad.gen A hWU (resize x W) (resize y W) (PTK.canSeqPad.gen x W πx) (PTK.canSeqPad.gen y W πy)

/-- Generator of `eqFormula_mulOf_resize`. -/
@[blueprint "uni:congr-mulof-resize-gen"
  (statement := /-- The generator of the padding bridge of $\mathsf{Mul}$ for operands of
    widths $\le W$. -/)]
def mulOfResize.gen [DecidableEq V] {B₁ B₂ W U : ℕ} (hWU : W ≤ U) (x : Interface V B₁)
    (y : Interface V B₂) (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  mulOfPad.gen A hWU (resize x W) (resize y W) (PTK.canSeqPad.gen x W πx) (PTK.canSeqPad.gen y W πy)

/-- Generator of `eqFormula_sumOf_resize`: the family read through `famR`, the realizers of the
canonicality padded. -/
@[blueprint "uni:congr-sumof-resize-gen"
  (statement := /-- The generator of the padding bridge of $\mathsf{Sum}_m$ for a family of
    operands of widths $\le W$. -/)]
def sumOfResize.gen [DecidableEq V] (m : ℕ) {W U : ℕ} (hWU : W ≤ U) {Bs : Fin m → ℕ}
    (x : (i : Fin m) → Interface V (Bs i)) (σ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  sumOfPad.gen A m hWU (famR x W) fun n => PTK.canSeqPad.gen (famN x n).2 W (famApp σ n)

/-- Generator of `eqFormula_prodOf_resize`. -/
@[blueprint "uni:congr-prodof-resize-gen"
  (statement := /-- The generator of the padding bridge of $\mathsf{Prod}_m$ for a family of
    operands of widths $\le W$. -/)]
def prodOfResize.gen [DecidableEq V] (m : ℕ) {W U : ℕ} (hWU : W ≤ U) {Bs : Fin m → ℕ}
    (x : (i : Fin m) → Interface V (Bs i)) (σ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  prodOfPad.gen A m hWU (famR x W) fun n => PTK.canSeqPad.gen (famN x n).2 W (famApp σ n)

/-- The realized form of `Cert.Congr.eqFormula_addOf_resize` (the library's bound). -/
@[blueprint "uni:congr-addof-resize"
  (statement := /-- \emph{Padding bridge for $\mathsf{Add}$, as a generator}, with the
    library's bound $\pi(c_0U^{c_0}(M+2U),\ s_x+s_y+2(M+U+1))$. -/)]
theorem Realizes.eqFormula_addOf_resize [DecidableEq V] {B₁ B₂ W U : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) (hW : 1 ≤ W) (hWU : W ≤ U) (hB₁ : B₁ ≤ W) (hB₂ : B₂ ≤ W)
    {M e D sx sy : ℕ} {πx πy : PTK.Derivation V} (hMx : x.size ≤ M) (hMy : y.size ≤ M)
    (hex : x.depth ≤ e) (hey : y.depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hx : PTK.Realizes πx hyps D sx x.canSeq) (hy : PTK.Realizes πy hyps D sy y.canSeq) :
    PTK.Realizes (addOfResize.gen A hWU x y πx πy) hyps D
      (padSize (A.c₀ * U ^ A.c₀ * (M + 2 * U)) (sx + sy + 2 * (M + U + 1)))
      ([] ⟹ [eqFormula (A.toArithTemplates.addOf (resize x U) (resize y U))
        (A.toArithTemplates.addOf (resize x W) (resize y W))]) := by
  have key := Realizes.eqFormula_addOf_pad A hW hWU (resize x W) (resize y W) (M := M + W)
    (e := e) ((size_depth_resize_le x hB₁).1.trans (Nat.add_le_add_right hMx W))
    ((size_depth_resize_le y hB₂).1.trans (Nat.add_le_add_right hMy W))
    ((size_depth_resize_le x hB₁).2.trans (max_le hex he1))
    ((size_depth_resize_le y hB₂).2.trans (max_le hey he1)) he1 hD
    (hx.canSeq_pad hB₁ (by omega)) (hy.canSeq_pad hB₂ (by omega))
  have e₁ : (resize x W).pad hWU = resize x U := resize_resize x hB₁ U
  have e₂ : (resize y W).pad hWU = resize y U := resize_resize y hB₂ U
  rw [e₁, e₂] at key
  exact key.mono_bounds le_rfl (padSize_mono (Nat.mul_le_mul_left _ (by omega)) (by omega))

/-- The realized form of `Cert.Congr.eqFormula_mulOf_resize` (the library's bound). -/
@[blueprint "uni:congr-mulof-resize"
  (statement := /-- \emph{Padding bridge for $\mathsf{Mul}$, as a generator}, with the
    library's bound. -/)]
theorem Realizes.eqFormula_mulOf_resize [DecidableEq V] {B₁ B₂ W U : ℕ} (x : Interface V B₁)
    (y : Interface V B₂) (hW : 1 ≤ W) (hWU : W ≤ U) (hB₁ : B₁ ≤ W) (hB₂ : B₂ ≤ W)
    {M e D sx sy : ℕ} {πx πy : PTK.Derivation V} (hMx : x.size ≤ M) (hMy : y.size ≤ M)
    (hex : x.depth ≤ e) (hey : y.depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hx : PTK.Realizes πx hyps D sx x.canSeq) (hy : PTK.Realizes πy hyps D sy y.canSeq) :
    PTK.Realizes (mulOfResize.gen A hWU x y πx πy) hyps D
      (padSize (A.c₀ * U ^ A.c₀ * (M + 2 * U)) (sx + sy + 2 * (M + U + 1)))
      ([] ⟹ [eqFormula (A.toArithTemplates.mulOf (resize x U) (resize y U))
        (A.toArithTemplates.mulOf (resize x W) (resize y W))]) := by
  have key := Realizes.eqFormula_mulOf_pad A hW hWU (resize x W) (resize y W) (M := M + W)
    (e := e) ((size_depth_resize_le x hB₁).1.trans (Nat.add_le_add_right hMx W))
    ((size_depth_resize_le y hB₂).1.trans (Nat.add_le_add_right hMy W))
    ((size_depth_resize_le x hB₁).2.trans (max_le hex he1))
    ((size_depth_resize_le y hB₂).2.trans (max_le hey he1)) he1 hD
    (hx.canSeq_pad hB₁ (by omega)) (hy.canSeq_pad hB₂ (by omega))
  have e₁ : (resize x W).pad hWU = resize x U := resize_resize x hB₁ U
  have e₂ : (resize y W).pad hWU = resize y U := resize_resize y hB₂ U
  rw [e₁, e₂] at key
  exact key.mono_bounds le_rfl (padSize_mono (Nat.mul_le_mul_left _ (by omega)) (by omega))

/-- The realizers of the canonicality of a family, padded, at the members of the family. -/
theorem realizes_canSeqPad_fam {m W : ℕ} {Bs : Fin m → ℕ}
    (x : (i : Fin m) → Interface V (Bs i)) (hB : ∀ i, Bs i ≤ W) {D t M : ℕ}
    {σ : ℕ → PTK.Derivation V} (hD : 1 ≤ D) (hM : ∀ i, (x i).size ≤ M)
    (hcan : ∀ i : Fin m, PTK.Realizes (σ i) hyps D t (x i).canSeq) (i : Fin m) :
    PTK.Realizes (PTK.canSeqPad.gen (famN x i).2 W (famApp σ i)) hyps D (t + (M + W + 1))
      (resize (x i) W).canSeq := by
  rw [famN_val]
  exact ((hcan i).canSeq_pad (hB i) hD).mono_bounds le_rfl (by have := hM i; omega)

/-- The realized form of `Cert.Congr.eqFormula_sumOf_resize` (the library's bound). -/
@[blueprint "uni:congr-sumof-resize"
  (statement := /-- \emph{Padding bridge for $\mathsf{Sum}_m$, as a generator}, with the
    library's bound $\pi(c_0(m+U)^{c_0}(M+2U),\ m(t+M+U+1))$; the realizers $\sigma(i)$ of the
    canonicality of the operands on numbers. -/)]
theorem Realizes.eqFormula_sumOf_resize [DecidableEq V] {m W U : ℕ} {Bs : Fin m → ℕ}
    (x : ∀ i, Interface V (Bs i)) (hW : 1 ≤ W) (hWU : W ≤ U) (hB : ∀ i, Bs i ≤ W)
    {M e D t : ℕ} {σ : ℕ → PTK.Derivation V} (hM : ∀ i, (x i).size ≤ M)
    (he : ∀ i, (x i).depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hcan : ∀ i : Fin m, PTK.Realizes (σ i) hyps D t (x i).canSeq) :
    PTK.Realizes (sumOfResize.gen A m hWU x σ) hyps D
      (padSize (A.c₀ * (m + U) ^ A.c₀ * (M + 2 * U)) (m * (t + M + U + 1)))
      ([] ⟹ [eqFormula (A.toArithTemplates.sumOf fun i => resize (x i) U)
        (A.toArithTemplates.sumOf fun i => resize (x i) W)]) := by
  have key := Realizes.eqFormula_sumOf_pad A hW hWU (fun i => resize (x i) W) (famR x W)
    (famR_val x W) (M := M + W) (e := e) (t := fun _ => t + (M + W + 1))
    (σ := fun n => PTK.canSeqPad.gen (famN x n).2 W (famApp σ n))
    (fun i => (size_depth_resize_le (x i) (hB i)).1.trans (Nat.add_le_add_right (hM i) W))
    (by omega) (fun i => (size_depth_resize_le (x i) (hB i)).2.trans (max_le (he i) he1))
    he1 hD (realizes_canSeqPad_fam x hB (by omega) hM hcan)
  have e₁ : (fun i => (resize (x i) W).pad hWU) = fun i => resize (x i) U :=
    funext fun i => resize_resize (x i) (hB i) U
  rw [e₁] at key
  refine key.mono_bounds le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact padSize_mono (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

/-- The realized form of `Cert.Congr.eqFormula_prodOf_resize` (the library's bound). -/
@[blueprint "uni:congr-prodof-resize"
  (statement := /-- \emph{Padding bridge for $\mathsf{Prod}_m$, as a generator}, with the
    library's bound. -/)]
theorem Realizes.eqFormula_prodOf_resize [DecidableEq V] {m W U : ℕ} {Bs : Fin m → ℕ}
    (x : ∀ i, Interface V (Bs i)) (hW : 1 ≤ W) (hWU : W ≤ U) (hB : ∀ i, Bs i ≤ W)
    {M e D t : ℕ} {σ : ℕ → PTK.Derivation V} (hM : ∀ i, (x i).size ≤ M)
    (he : ∀ i, (x i).depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hcan : ∀ i : Fin m, PTK.Realizes (σ i) hyps D t (x i).canSeq) :
    PTK.Realizes (prodOfResize.gen A m hWU x σ) hyps D
      (padSize (A.c₀ * (m + U) ^ A.c₀ * (M + 2 * U)) (m * (t + M + U + 1)))
      ([] ⟹ [eqFormula (A.toArithTemplates.prodOf fun i => resize (x i) U)
        (A.toArithTemplates.prodOf fun i => resize (x i) W)]) := by
  have key := Realizes.eqFormula_prodOf_pad A hW hWU (fun i => resize (x i) W) (famR x W)
    (famR_val x W) (M := M + W) (e := e) (t := fun _ => t + (M + W + 1))
    (σ := fun n => PTK.canSeqPad.gen (famN x n).2 W (famApp σ n))
    (fun i => (size_depth_resize_le (x i) (hB i)).1.trans (Nat.add_le_add_right (hM i) W))
    (by omega) (fun i => (size_depth_resize_le (x i) (hB i)).2.trans (max_le (he i) he1))
    he1 hD (realizes_canSeqPad_fam x hB (by omega) hM hcan)
  have e₁ : (fun i => (resize (x i) W).pad hWU) = fun i => resize (x i) U :=
    funext fun i => resize_resize (x i) (hB i) U
  rw [e₁] at key
  refine key.mono_bounds le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact padSize_mono (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

example [DecidableEq V] : type_of% (@eqFormula_sumOf_resize.{u} V hyps A.toArithPackage) :=
  fun x hW hWU hB _ _ _ _ hM he he1 hD hcan => by
    obtain ⟨σ, hσ⟩ := PTK.exists_fam_of_derives fun i => (hcan i).exists_realizes
    exact (Realizes.eqFormula_sumOf_resize A x hW hWU hB hM he he1 hD hσ).derives

end Pad

/-! ### The bridge -/

/-- Generator of `eqFormula_bridge`: symmetry of the first equality, weakenings, and two
transitivities. -/
@[blueprint "uni:congr-bridge-gen"
  (statement := /-- The generator of the bridge $\Gamma\Rightarrow\mathrm{Eq}(Z,Z')$ from
    $\Rightarrow\mathrm{Eq}(X,Z)$, $\Gamma\Rightarrow\mathrm{Eq}(X,X')$ and
    $\Rightarrow\mathrm{Eq}(X',Z')$: symmetry, weakening to $\Gamma$, two transitivities. -/)]
def bridge.gen [DecidableEq V] {B₁ B₂ B₃ B₄ : ℕ} (Z : Interface V B₁) (X : Interface V B₂)
    (X' : Interface V B₃) (Z' : Interface V B₄) (Γ : List (Formula V))
    (π₁ π₂ π₃ : PTK.Derivation V) : PTK.Derivation V :=
  transOf.gen Z X' Z' Γ
    (transOf.gen Z X X' Γ
      (PTK.weakenLe.gen [] [eqFormula Z X] Γ [eqFormula Z X] (symmOf.gen X Z [] π₁)) π₂)
    (PTK.weakenLe.gen [] [eqFormula X' Z'] Γ [eqFormula X' Z'] π₃)

/-- Pack of `Cert.Congr.eqFormula_bridge` (the library's bound). -/
@[blueprint "uni:congr-bridge-pack"
  (statement := /-- \emph{Bridge, as a generator.} If $\pi_1,\pi_2,\pi_3$ realize the three
    equalities of the library statement, the generator realizes
    $\mathsf{PTK}[d,\ s_1+s_2+s_3+25286(N+1)^3+12|\Gamma|]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(Z,Z')$. -/)]
def bridge.pack [DecidableEq V] {B₁ B₂ B₃ B₄ : ℕ} (Z : Interface V B₁) (X : Interface V B₂)
    (X' : Interface V B₃) (Z' : Interface V B₄) (Γ : List (Formula V))
    (π₁ π₂ π₃ : PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ s₃ N e : ℕ},
      PTK.Realizes π₁ hyps d s₁ ([] ⟹ [eqFormula X Z]) →
      PTK.Realizes π₂ hyps d s₂ (Γ ⟹ [eqFormula X X']) →
      PTK.Realizes π₃ hyps d s₃ ([] ⟹ [eqFormula X' Z']) →
      Z.size ≤ N → X.size ≤ N → X'.size ≤ N → Z'.size ≤ N →
      Z.depth ≤ e → X.depth ≤ e → X'.depth ≤ e → Z'.depth ≤ e → 1 ≤ e → e + 4 ≤ d →
      PTK.Realizes ρ hyps d (s₁ + s₂ + s₃ + 25286 * (N + 1) ^ 3 + 12 * Formula.sizeList Γ)
        (Γ ⟹ [eqFormula Z Z'])} :=
  ⟨bridge.gen Z X X' Z' Γ π₁ π₂ π₃,
    fun {hyps d s₁ s₂ s₃ N e} h₁ h₂ h₃ hZ hX hX' hZ' hZd hXd hXd' hZd' he1 hd => by
    have hΓ := h₂.depth_le
    have a := Realizes.eqFormula_symm_of h₁ (by omega)
    have ad := a.depth_le
    have cd := h₃.depth_le
    have a' := a.weaken_le (Γ' := Γ) (Δ' := [eqFormula Z X])
      (L := Formula.sizeList Γ + (eqFormula Z X).size + 1) (List.nil_subset _)
      (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have c' := h₃.weaken_le (Γ' := Γ) (Δ' := [eqFormula X' Z'])
      (L := Formula.sizeList Γ + (eqFormula X' Z').size + 1) (List.nil_subset _)
      (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have t₁ := Realizes.eqFormula_trans_of a' h₂ (by omega)
    have t₂ := Realizes.eqFormula_trans_of t₁ c' (by omega)
    refine t₂.mono_bounds le_rfl ?_
    have k1 : (X.size + Z.size + 1) ^ 3 ≤ 8 * (N + 1) ^ 3 := by
      calc (X.size + Z.size + 1) ^ 3 ≤ (2 * (N + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * (N + 1) ^ 3 := by ring
    have k2 : (Z.size + X.size + X'.size + 1) ^ 3 ≤ 27 * (N + 1) ^ 3 := by
      calc (Z.size + X.size + X'.size + 1) ^ 3 ≤ (3 * (N + 1)) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
        _ = 27 * (N + 1) ^ 3 := by ring
    have k3 : (Z.size + X'.size + Z'.size + 1) ^ 3 ≤ 27 * (N + 1) ^ 3 := by
      calc (Z.size + X'.size + Z'.size + 1) ^ 3 ≤ (3 * (N + 1)) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
        _ = 27 * (N + 1) ^ 3 := by ring
    have hq : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hc : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have k4 : (eqFormula Z X).size ≤ 12 * (N + 1) ^ 2 := by
      calc (eqFormula Z X).size ≤ 3 * (Z.size + X.size + 1) ^ 2 := size_eqFormula_le Z X
        _ ≤ 3 * (2 * (N + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 12 * (N + 1) ^ 2 := by ring
    have k5 : (eqFormula X' Z').size ≤ 12 * (N + 1) ^ 2 := by
      calc (eqFormula X' Z').size ≤ 3 * (X'.size + Z'.size + 1) ^ 2 := size_eqFormula_le X' Z'
        _ ≤ 3 * (2 * (N + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 12 * (N + 1) ^ 2 := by ring
    simp only [sizeList_nil, Nat.mul_zero, Nat.add_zero]
    omega⟩

theorem Realizes.eqFormula_bridge [DecidableEq V] {B₁ B₂ B₃ B₄ : ℕ} {Z : Interface V B₁}
    {X : Interface V B₂} {X' : Interface V B₃} {Z' : Interface V B₄} {N e : ℕ}
    {π₁ π₂ π₃ : PTK.Derivation V} (h₁ : PTK.Realizes π₁ hyps d s₁ ([] ⟹ [eqFormula X Z]))
    (h₂ : PTK.Realizes π₂ hyps d s₂ (Γ ⟹ [eqFormula X X']))
    (h₃ : PTK.Realizes π₃ hyps d s₃ ([] ⟹ [eqFormula X' Z']))
    (hZ : Z.size ≤ N) (hX : X.size ≤ N) (hX' : X'.size ≤ N) (hZ' : Z'.size ≤ N)
    (hZd : Z.depth ≤ e) (hXd : X.depth ≤ e) (hXd' : X'.depth ≤ e) (hZd' : Z'.depth ≤ e)
    (he1 : 1 ≤ e) (hd : e + 4 ≤ d) :
    PTK.Realizes (bridge.gen Z X X' Z' Γ π₁ π₂ π₃) hyps d
      (s₁ + s₂ + s₃ + 25286 * (N + 1) ^ 3 + 12 * Formula.sizeList Γ) (Γ ⟹ [eqFormula Z Z']) :=
  (bridge.pack Z X X' Z' Γ π₁ π₂ π₃).2 h₁ h₂ h₃ hZ hX hX' hZ' hZd hXd hXd' hZd' he1 hd

example : type_of% @eqFormula_bridge.{u} := by
  intro V hyps Γ d s₁ s₂ s₃ B₁ B₂ B₃ B₄ Z X X' Z' N e h₁ h₂ h₃ hZ hX hX' hZ' hZd hXd hXd' hZd'
    he1 hd
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  obtain ⟨_, h₃⟩ := h₃.exists_realizes
  exact (Realizes.eqFormula_bridge h₁ h₂ h₃ hZ hX hX' hZ' hZd hXd hXd' hZd' he1 hd).derives

/-! ### Operands with realizers -/

/-- `Operand hyps T e D x` with a realizer `π` of the canonicality sequent. -/
@[blueprint "uni:congr-roperand"
  (statement := /-- An interface $x$ is an \emph{operand with the bounds $(T,e,D)$ and the
    realizer $\pi$} if $|x|\le T$, $\mathrm{dp}(x)\le e$ and $\pi$ realizes
    $\mathsf{PTK}[D,T]\vdash_{\mathcal H}\mathrm{Can}(x)$. -/)]
def ROperand (hyps : Set (Sequent V)) (T e D : ℕ) {B : ℕ} (x : Interface V B)
    (π : PTK.Derivation V) : Prop :=
  x.size ≤ T ∧ x.depth ≤ e ∧ PTK.Realizes π hyps D T x.canSeq

@[blueprint "uni:congr-roperand-operand"
  (statement := /-- An operand with a realizer is an operand. -/)]
theorem ROperand.operand {x : Interface V B} {T e D : ℕ} {π : PTK.Derivation V}
    (h : ROperand hyps T e D x π) : Operand hyps T e D x :=
  ⟨h.1, h.2.1, h.2.2.derives⟩

@[blueprint "uni:congr-roperand-width"
  (statement := /-- A $B$-interface that is an operand with the bounds $(T,e,D)$ has
    $B+1\le T$. -/)]
theorem ROperand.width_le {x : Interface V B} {T e D : ℕ} {π : PTK.Derivation V}
    (h : ROperand hyps T e D x π) : B + 1 ≤ T :=
  x.width_lt_size.trans h.1

@[blueprint "uni:congr-roperand-mono"
  (statement := /-- \emph{Monotonicity of operands, with the same realizer.} -/)]
theorem ROperand.mono {x : Interface V B} {T T' e e' D D' : ℕ} {π : PTK.Derivation V}
    (h : ROperand hyps T e D x π) (hT : T ≤ T') (he : e ≤ e') (hD : D ≤ D') :
    ROperand hyps T' e' D' x π :=
  ⟨h.1.trans hT, h.2.1.trans he, h.2.2.mono_bounds hD hT⟩

/-- `Cert.Congr.Operand.resize` with the realizer `canSeqPad.gen x U π`. -/
@[blueprint "uni:congr-roperand-resize"
  (statement := /-- \emph{Padding of an operand, as a generator.} If $x$ is an operand with the
    bounds $(T,e,D)$ and the realizer $\pi$, $B\le U$ and $e,D\ge1$, then
    $\mathrm{pad}_U(x)$ is an operand with the bounds $(2T+U+1,e,D)$ and the realizer of the
    padding of the canonicality. -/)]
theorem ROperand.resize {x : Interface V B} {T e D U : ℕ}
    {π : PTK.Derivation V} (h : ROperand hyps T e D x π) (hBU : B ≤ U) (he1 : 1 ≤ e)
    (hD : 1 ≤ D) : ROperand hyps (2 * T + U + 1) e D (Cert.resize x U) (PTK.canSeqPad.gen x U π) :=
  ⟨(size_depth_resize_le x hBU).1.trans (by have := h.1; omega),
    (size_depth_resize_le x hBU).2.trans (max_le h.2.1 he1),
    (h.2.2.canSeq_pad hBU hD).mono_bounds le_rfl (by have := h.1; omega)⟩

example : type_of% @Operand.resize.{u} := fun h hBU he1 hD => by
  classical
  obtain ⟨_, h⟩ := h.2.2.exists_realizes
  exact (ROperand.resize ⟨‹Operand _ _ _ _ _›.1, ‹Operand _ _ _ _ _›.2.1, h⟩ hBU he1 hD).operand

/-- `Cert.Congr.exists_operand` for first-order expressions with full tables, with the realizer
`Can.canGen A c a` of the canonicality of the encoding. -/
@[blueprint "uni:congr-exists-operand"
  (statement := /-- \emph{The encodings are operands, with generators.} For every package with
    law generators and every $c$ there is $Q\ge1$ such that for every first-order expression
    $a$ with full tables, $\mathrm{od}(a)\le k\le c$, $|a|\le n$ and every $D\ge3+k(d_0+2)$,
    the encoding $[\![a]\!]$ is an operand with the bounds $(Qn^Q,3+k(d_0+2),D)$ and the
    realizer $\mathrm{canGen}_c(a)$. -/)]
theorem Realizes.exists_operand (A : ArithPackageGen) (c : ℕ) : ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ (V : Type u) [DecidableEq V] (a : CertFO.FExpr V) (k n D : ℕ), a.full = true →
      a.opDepth ≤ k → k ≤ c → a.size ≤ n → 3 + k * (A.d₀ + 2) ≤ D →
      ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2)) D
        (enc A.toArithTemplates a.toExpr).2 (Can.canGen A c a) := by
  obtain ⟨K₀, hK₀⟩ := size_enc_le A.toArithPackage c
  obtain ⟨K₁, hK₁⟩ := Can.Realizes.exists_bound A c
  refine ⟨max (max K₀ K₁) 1, le_max_right _ _, fun V _ a k n D hf hak hkc han hD => ?_⟩
  have han' : a.toExpr.size ≤ n := by rw [CertFO.FExpr.size_toExpr]; exact han
  have hak' : a.toExpr.opDepth ≤ k := by rw [CertFO.FExpr.opDepth_toExpr]; exact hak
  have hn1 : 1 ≤ n := (Expr.size_pos a.toExpr).trans_le han'
  have hmul := Nat.mul_le_mul_right (A.d₀ + 2) hak
  refine ⟨(hK₀ V a.toExpr (hak'.trans hkc)).trans
    (Can.poly_mono (le_max_of_le_left (le_max_left _ _)) han' hn1),
    (depth_enc_le A.toArithPackage a.toExpr).trans (by rw [CertFO.FExpr.opDepth_toExpr]; omega),
    ?_⟩
  exact (hK₁ V a (hak.trans hkc) hf).mono_bounds (by omega)
    (Can.poly_mono (le_max_of_le_left (le_max_right _ _)) (by rwa [← CertFO.FExpr.size_toExpr])
      hn1)

/-! ### The two chains -/

/-- The realized form of `Cert.Congr.congr_chain`: the generator of the bridge; the congruence
in the middle has three times the library's size, and so has the conclusion
(`3 * bound c₀ T`). -/
@[blueprint "uni:congr-chain"
  (statement := /-- \emph{The congruence chain, as a generator.} Under the hypotheses of the
    library statement, with realizers of the three equalities, the middle one of size
    $3\gamma(\dots)$, the generator of the bridge realizes
    $\mathsf{PTK}[D,\ 3\beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(Z,Z')$
    (three times the library's size). -/)]
theorem Realizes.congr_chain [DecidableEq V] {B₁ B₂ B₃ B₄ : ℕ} {Z : Interface V B₁}
    {X : Interface V B₂} {X' : Interface V B₃} {Z' : Interface V B₄}
    {c₀ d₀ S T U t₁ t₂ e D : ℕ} {π₁ π₂ π₃ : PTK.Derivation V}
    (p₁ : PTK.Realizes π₁ hyps D (padSize (S * (T + 2 * U)) t₁) ([] ⟹ [eqFormula X Z]))
    (c : PTK.Realizes π₂ hyps D
      (3 * congrSize S (T + U) (Formula.sizeList Γ)
        (s + 69 * (2 * T + 1) ^ 2 + 3 * Formula.sizeList Γ)) (Γ ⟹ [eqFormula X X']))
    (p₂ : PTK.Realizes π₃ hyps D (padSize (S * (T + 2 * U)) t₂) ([] ⟹ [eqFormula X' Z']))
    (hZ : Z.size ≤ S * (T + U) ∧ Z.depth ≤ d₀ + e)
    (hX : X.size ≤ S * (T + U) ∧ X.depth ≤ d₀ + e)
    (hX' : X'.size ≤ S * (T + U) ∧ X'.depth ≤ d₀ + e)
    (hZ' : Z'.size ≤ S * (T + U) ∧ Z'.depth ≤ d₀ + e)
    (he1 : 1 ≤ e) (hD : d₀ + e + 4 ≤ D) (hc₀ : 1 ≤ c₀) (hT1 : 1 ≤ T) (hU : U ≤ T)
    (hS : S ≤ c₀ * (2 * T) ^ c₀) (hg : Formula.sizeList Γ ≤ 54 * T ^ 3)
    (hs : s ≤ 137 * T ^ 3) (ht₁ : t₁ ≤ 8 * T ^ 2) (ht₂ : t₂ ≤ 8 * T ^ 2) :
    PTK.Realizes (bridge.gen Z X X' Z' Γ π₁ π₂ π₃) hyps D (3 * bound c₀ T)
      (Γ ⟹ [eqFormula Z Z']) := by
  have hS1 : 1 ≤ c₀ * (2 * T) ^ c₀ :=
    Nat.mul_le_mul hc₀ (Nat.one_le_pow _ _ (by omega))
  have hTR : T ≤ c₀ * (2 * T) ^ c₀ * T := Nat.le_mul_of_pos_left T hS1
  refine (Realizes.eqFormula_bridge p₁ c p₂ hZ.1 hX.1 hX'.1 hZ'.1 hZ.2 hX.2 hX'.2 hZ'.2
    (by omega) hD).mono_bounds le_rfl ?_
  rw [bound]
  have tot := total_le hT1 hTR hU (Nat.mul_le_mul_right T hS)
    (hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 3)))
    (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 3)))
    (ht₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 2)))
    (ht₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 2)))
  refine le_trans ?_ (Nat.mul_le_mul_left 3 tot)
  clear tot
  omega

/-- The realized form of `Cert.Congr.resize_chain` (the library's bound; the generator of the
symmetry). -/
@[blueprint "uni:congr-resize-chain"
  (statement := /-- \emph{The change-of-width chain, as a generator.} Under the hypotheses of
    the library statement, with a realizer $\pi_1$ of $\Rightarrow\mathrm{Eq}(X,Z)$, the
    generator of the symmetry realizes $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}(Z,X)$. -/)]
theorem Realizes.resize_chain [DecidableEq V] {B₁ B₂ : ℕ} {Z : Interface V B₁}
    {X : Interface V B₂} {c₀ d₀ S T U t₁ e D : ℕ} {π₁ : PTK.Derivation V}
    (p₁ : PTK.Realizes π₁ hyps D (padSize (S * (T + 2 * U)) t₁) ([] ⟹ [eqFormula X Z]))
    (hZ : Z.size ≤ S * (T + U) ∧ Z.depth ≤ d₀ + e)
    (hX : X.size ≤ S * (T + U) ∧ X.depth ≤ d₀ + e)
    (he1 : 1 ≤ e) (hD : d₀ + e + 4 ≤ D) (hc₀ : 1 ≤ c₀) (hT1 : 1 ≤ T) (hU : U ≤ T)
    (hS : S ≤ c₀ * (2 * T) ^ c₀) (ht₁ : t₁ ≤ 8 * T ^ 2) :
    PTK.Realizes (symmOf.gen X Z [] π₁) hyps D (bound c₀ T) ([] ⟹ [eqFormula Z X]) := by
  have hS1 : 1 ≤ c₀ * (2 * T) ^ c₀ :=
    Nat.mul_le_mul hc₀ (Nat.one_le_pow _ _ (by omega))
  have hTR : T ≤ c₀ * (2 * T) ^ c₀ * T := Nat.le_mul_of_pos_left T hS1
  refine (Realizes.eqFormula_symm_of p₁ (by omega)).mono_bounds le_rfl ?_
  have k1 : (X.size + Z.size + 1) ^ 3 ≤ 8 * (S * (T + U) + 1) ^ 3 := by
    calc (X.size + Z.size + 1) ^ 3 ≤ (2 * (S * (T + U) + 1)) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (S * (T + U) + 1) ^ 3 := by ring
  have tot := total_le (g := 0) (s := 0) (t₂ := 0) hT1 hTR hU (Nat.mul_le_mul_right T hS)
    (Nat.zero_le _) (Nat.zero_le _)
    (ht₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 2))) (Nat.zero_le _)
  rw [bound]
  refine le_trans ?_ tot
  clear tot
  rw [sizeList_nil]
  omega

example : type_of% @resize_chain.{u} := by
  intro V hyps B₁ B₂ Z X c₀ d₀ S T U t₁ e D p₁ hZ hX he1 hD hc₀ hT1 hU hS ht₁
  classical
  obtain ⟨_, p₁⟩ := p₁.exists_realizes
  exact (Realizes.resize_chain p₁ hZ hX he1 hD hc₀ hT1 hU hS ht₁).derives

end Congr

end Cert

end TC0SubExp
