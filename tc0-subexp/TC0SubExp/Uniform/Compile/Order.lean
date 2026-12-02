import TC0SubExp.Cert.Compile.Order
import TC0SubExp.Uniform.Compile.Equality
import TC0SubExp.Uniform.Compile.CanB
import TC0SubExp.Uniform.Compile.LawsN

/-!
# The order and integrality axioms of the compile layer as packs (stage P2, part Q3)

The twin of `TC0SubExp/Cert/Compile/Order.lean`: every statement of that file that produces a
PTK derivation, in the order of the file, as a pack (`X.pack`) or a generator written by hand
(`X.gen`), the realized statement (`realizes_x`) and the library statement recovered (an
`example` of the type `type_of% @lib`). The conventions are those of
`Uniform/Compile/Equality.lean` and `CanA.lean`; every generator takes `[DecidableEq V]`. The
certificates are in `OrderCert.lean`.

Forms:
* **The deduction theorem** is `PTK.addCtxGenN` (several discharged hypotheses,
  `Pilot/ProofRest.lean`): the discharged hypotheses `Ds` are a list computed from the data
  (the nonnegativity or nonvanishing sequents of the padded operands and the sequents of the
  equality judgement of the law), their realizers a function of the sequent classified by its
  shape (`T.succ = []` for a nonnegativity sequent, `T.ante = []` for the nonvanishing one,
  the equality sequents otherwise); the **kept** hypotheses are the canonicality sequents of
  the padded operands. The deduction theorem is applied to the instance of the erased law
  *before* the derivations of these canonicality sequents are chained in front
  (`chainFin.gen 2`), so the hypotheses of the statements stay an arbitrary set; the library
  chains first, and its bound is recovered by monotonicity.
* The instance of an erased law (`Law.Realized.assign_erase`) is read at its conclusions by
  `lookupGen` (`Pilot/ByCases.lean`).
* The family over the sequents of an equality judgement (`eqSeqs_ctx_of_eqFormula`) is one
  generator of the sequent, which falls back to reflexivity when the two bits are beyond the
  widths of the equality formula (they are both `⊥` there).
-/

namespace TC0SubExp

namespace Cert

universe u

open Formula PTK

namespace Order

variable {V : Type u} {B B' C C' : ℕ}

/-! ### Generic PTK derivations -/

/-- Pack of `Cert.Order.derives_bot_left`. -/
@[blueprint "uni:order-bot-left-pack"
  (statement := /-- \emph{Ex falso, as a generator.} The initial sequent $\bot\Rightarrow$
    weakened to $S=(\bot,\Gamma\Rightarrow\Delta)$ realizes
    $\mathsf{PTK}[d,\ 2+|S|]\vdash_{\mathcal H}S$ if $\mathrm{dp}(S)\le d$. -/)]
def botLeft.pack [DecidableEq V] (Γ Δ : List (Formula V)) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d : ℕ},
      Sequent.depth (Formula.bot :: Γ ⟹ Δ) ≤ d →
      PTK.Realizes ρ hyps d (2 + Sequent.size (Formula.bot :: Γ ⟹ Δ)) (Formula.bot :: Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d} hd => by
    have h1 : 1 ≤ d := by seq_arith
    exact ((PTK.Realizes.thr_succ_nil (hyps := hyps) 0).mono_bounds h1 le_rfl).weaken_of_depth_le
      (List.cons_subset_cons _ (List.nil_subset Γ)) (List.nil_subset Δ) hd⟩

/-- The generator of `botLeft.pack`. -/
def botLeft.gen [DecidableEq V] (Γ Δ : List (Formula V)) : PTK.Derivation V :=
  (botLeft.pack Γ Δ).1

theorem realizes_bot_left [DecidableEq V] {hyps : Set (Sequent V)} {d : ℕ}
    (Γ Δ : List (Formula V)) (hd : Sequent.depth (Formula.bot :: Γ ⟹ Δ) ≤ d) :
    PTK.Realizes (botLeft.gen Γ Δ) hyps d (2 + Sequent.size (Formula.bot :: Γ ⟹ Δ))
      (Formula.bot :: Γ ⟹ Δ) :=
  (botLeft.pack Γ Δ).2 hd

example : type_of% @derives_bot_left.{u} := fun Γ Δ hd => by
  classical
  exact (realizes_bot_left Γ Δ hd).derives

/-- Pack of `Cert.Order.derives_nn_ctx`. -/
@[blueprint "uni:order-nn-ctx-pack"
  (statement := /-- \emph{The nonnegativity sequent with a context, as a generator.} If
    $\neg F\in\Gamma$ and $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$, the weakening of
    $\neg F,F\Rightarrow$ realizes $\mathsf{PTK}[d,\ 5|F|+|\Gamma|+|\Delta|+4]
    \vdash_{\mathcal H}F,\Gamma\Rightarrow\Delta$. -/)]
def nnCtx.pack [DecidableEq V] (F : Formula V) (Γ Δ : List (Formula V)) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d : ℕ}, Formula.neg F ∈ Γ →
      Sequent.depth (Γ ⟹ Δ) ≤ d →
      PTK.Realizes ρ hyps d (5 * F.size + sizeList Γ + sizeList Δ + 4) (F :: Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d} hF hd => by
    have hFd : F.depth + 1 ≤ d := by
      have h := PTK.depth_le_of_mem_ante hF hd
      rwa [Formula.depth_neg] at h
    refine (((PTK.Realizes.neg_ax_left (hyps := hyps) F).mono_bounds hFd le_rfl).weaken_le
      (Γ' := F :: Γ) (Δ' := Δ) (L := F.size + sizeList Γ + sizeList Δ + 1)
      (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hF, List.cons_subset_cons F (List.nil_subset Γ)⟩)
      (List.nil_subset Δ) ?_ ?_).mono_bounds le_rfl ?_
    · seq_arith
    · seq_arith
    · omega⟩

/-- The generator of `nnCtx.pack`. -/
def nnCtx.gen [DecidableEq V] (F : Formula V) (Γ Δ : List (Formula V)) : PTK.Derivation V :=
  (nnCtx.pack F Γ Δ).1

theorem realizes_nn_ctx [DecidableEq V] {hyps : Set (Sequent V)} {d : ℕ}
    {Γ Δ : List (Formula V)} (F : Formula V) (hF : Formula.neg F ∈ Γ)
    (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    PTK.Realizes (nnCtx.gen F Γ Δ) hyps d (5 * F.size + sizeList Γ + sizeList Δ + 4)
      (F :: Γ ⟹ Δ) :=
  (nnCtx.pack F Γ Δ).2 hF hd

example : type_of% @derives_nn_ctx.{u} := fun F hF hd => by
  classical
  exact (realizes_nn_ctx F hF hd).derives

/-- The generator of `Cert.Order.eqSeqs_ctx_of_eqFormula`, as a function of the sequent
`T = [F] ⟹ [G]` (read by `headD`): the generator of `PTK.Derives.eqSeqs_of_eqFormula` if
`F ⟺ G` or `G ⟺ F` is an argument of the equality formula, reflexivity `F, Γ ⟹ F, Δ`
otherwise (two bits beyond the widths of `x` and `y`, both `⊥`). -/
@[blueprint "uni:order-eqseqs-ctx-gen"
  (statement := /-- The generator of the passage from an equality formula
    $\mathrm{Eq}(x,y)\in\Gamma$ to the equality judgement of two interfaces with the same
    bits: for $T=(F\Rightarrow G)$, the elimination of the argument $F\leftrightarrow G$ (or
    $G\leftrightarrow F$) of $\mathrm{Eq}(x,y)$ weakened to the context if it is an argument
    (a membership test), and $F,\Gamma\Rightarrow F,\Delta$ otherwise. -/)]
def eqSeqsCtx.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (T : Sequent V) : PTK.Derivation V :=
  if iffFormula (T.ante.headD Formula.bot) (T.succ.headD Formula.bot) ∈ eqArgs x y ∨
      iffFormula (T.succ.headD Formula.bot) (T.ante.headD Formula.bot) ∈ eqArgs x y then
    PTK.eqSeqsOfEqFormula.gen x y Γ Δ T
  else PTK.impRefl.gen (T.ante.headD Formula.bot) Γ Δ

/-- One sequent `[F] ⟹ [G]` of the equality judgement of two interfaces with the bits of `x`
and `y`: either `F ⟺ G` or `G ⟺ F` is an argument of the equality formula, or `F = G = ⊥`. -/
@[blueprint "uni:order-eqseqs-ctx-cases"
  (statement := /-- Every sequent of $x'\doteq y'$, for interfaces with the bits of $x$ and
    $y$, is $F\Rightarrow G$ with $|F|+|G|\le|x|+|y|$ and either $F\leftrightarrow G$ or
    $G\leftrightarrow F$ an argument of $\mathrm{Eq}(x,y)$, or $F=G=\bot$. -/)]
theorem eqSeqsCtx_cases {x : Interface V B} {y : Interface V B'} {x' : Interface V C}
    {y' : Interface V C'} (hxs : x'.sign = x.sign) (hys : y'.sign = y.sign)
    (hxm : ∀ i, magAt x' i = magAt x i) (hym : ∀ i, magAt y' i = magAt y i) {T : Sequent V}
    (hT : T ∈ (x' ≐ y')) :
    ∃ F G : Formula V, T = ([F] ⟹ [G]) ∧ F.size + G.size ≤ x.size + y.size ∧
      ((iffFormula F G ∈ eqArgs x y ∨ iffFormula G F ∈ eqArgs x y) ∨
        F = Formula.bot ∧ G = Formula.bot) := by
  have hsx := size_sign_le x
  have hsy := size_sign_le y
  rcases mem_eqSeqs_iff.1 hT with (rfl | rfl) | ⟨i, -, rfl | rfl⟩
  · exact ⟨_, _, by rw [hxs, hys], by omega, Or.inl (Or.inl (sign_mem_eqArgs x y))⟩
  · exact ⟨_, _, by rw [hxs, hys], by omega, Or.inl (Or.inr (sign_mem_eqArgs x y))⟩
  · have h1 := size_magAt_le x i
    have h2 := size_magAt_le y i
    refine ⟨_, _, by rw [hxm, hym], by omega, ?_⟩
    by_cases hi : i < max B B'
    · exact Or.inl (Or.inl (magAt_mem_eqArgs x y hi))
    · exact Or.inr ⟨magAt_of_le x (le_of_not_gt fun h => hi (lt_max_of_lt_left h)),
        magAt_of_le y (le_of_not_gt fun h => hi (lt_max_of_lt_right h))⟩
  · have h1 := size_magAt_le x i
    have h2 := size_magAt_le y i
    refine ⟨_, _, by rw [hxm, hym], by omega, ?_⟩
    by_cases hi : i < max B B'
    · exact Or.inl (Or.inr (magAt_mem_eqArgs x y hi))
    · exact Or.inr ⟨magAt_of_le y (le_of_not_gt fun h => hi (lt_max_of_lt_right h)),
        magAt_of_le x (le_of_not_gt fun h => hi (lt_max_of_lt_left h))⟩

/-- `Cert.Order.eqSeqs_ctx_of_eqFormula` with the generator named. -/
@[blueprint "uni:order-eqseqs-ctx"
  (statement := /-- \emph{From the equality formula to the equality judgement of interfaces
    with the same bits, as a family of generators.} Under the hypotheses of the library
    statement, the generator at every sequent $T$ of $x'\doteq y'$ realizes
    $\mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}T[\Gamma,\Delta]$,
    $N=|x|+|y|$. -/)]
theorem realizes_eqSeqs_ctx [DecidableEq V] {hyps : Set (Sequent V)} {d : ℕ}
    {Γ Δ : List (Formula V)} (x : Interface V B) (y : Interface V B') (x' : Interface V C)
    (y' : Interface V C') (hxs : x'.sign = x.sign) (hys : y'.sign = y.sign)
    (hxm : ∀ i, magAt x' i = magAt x i) (hym : ∀ i, magAt y' i = magAt y i)
    (hΓ : eqFormula x y ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    ∀ T ∈ (x' ≐ y'), PTK.Realizes (eqSeqsCtx.gen x y Γ Δ T) hyps d
      (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ)) (T.addCtx Γ Δ) := by
  intro T hT
  obtain ⟨F, G, rfl, hs, hm | ⟨rfl, rfl⟩⟩ := eqSeqsCtx_cases hxs hys hxm hym hT
  · have he : (eqFormula x y).depth ≤ d := depth_le_of_mem_ante hΓ hd
    rw [depth_eqFormula_eq] at he
    have h : PTK.Realizes (andIffElimEither.gen F G (eqArgs x y)) hyps d
        (60 * (x.size + y.size + 1) ^ 2) ([eqFormula x y, F] ⟹ [G]) :=
      (PTK.Realizes.and_iff_elim_either hm).mono_bounds he
        (eqElim_size_le _ _ (sizeList_eqArgs_le x y))
    have hsz := eqCtx_size_le (x.size + y.size) (F.size + G.size) (sizeList Γ + sizeList Δ) hs
    unfold eqSeqsCtx.gen
    simp only [List.headD_cons, hm, ↓reduceIte]
    refine (h.weaken_pair hΓ hd).mono_bounds le_rfl ?_
    seq_arith
  · by_cases hm : iffFormula Formula.bot Formula.bot ∈ eqArgs x y ∨
        iffFormula (V := V) Formula.bot Formula.bot ∈ eqArgs x y
    · have he : (eqFormula x y).depth ≤ d := depth_le_of_mem_ante hΓ hd
      rw [depth_eqFormula_eq] at he
      have h : PTK.Realizes (andIffElimEither.gen Formula.bot Formula.bot (eqArgs x y)) hyps d
          (60 * (x.size + y.size + 1) ^ 2) ([eqFormula x y, Formula.bot] ⟹ [Formula.bot]) :=
        (PTK.Realizes.and_iff_elim_either hm).mono_bounds he
          (eqElim_size_le _ _ (sizeList_eqArgs_le x y))
      have hsz := eqCtx_size_le (x.size + y.size) (Formula.bot.size + Formula.bot.size)
        (sizeList Γ + sizeList Δ) hs
      unfold eqSeqsCtx.gen
      simp only [List.headD_cons, hm, ↓reduceIte]
      refine (h.weaken_pair hΓ hd).mono_bounds le_rfl ?_
      seq_arith
    · have he : (eqFormula x y).depth ≤ d := depth_le_of_mem_ante hΓ hd
      have hde := depth_eqFormula_eq x y
      have hdS : Sequent.depth (Formula.bot :: Γ ⟹ Formula.bot :: Δ) ≤ d := by seq_arith
      have key := (PTK.Realizes.imp_refl (hyps := hyps) Formula.bot Γ Δ).mono_bounds hdS
        (s' := 61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ)) (by
          have h1 : x.size + y.size + 1 ≤ (x.size + y.size + 1) ^ 2 := by nlinarith
          seq_arith)
      unfold eqSeqsCtx.gen
      simp only [List.headD_cons, hm, ↓reduceIte]
      exact key

example : type_of% @eqSeqs_ctx_of_eqFormula.{u} :=
    fun x y x' y' hxs hys hxm hym hΓ hd T hT => by
  classical
  exact (realizes_eqSeqs_ctx x y x' y' hxs hys hxm hym hΓ hd T hT).derives

/-- The generator of `Cert.Order.eqFormula_of_eqSeqs_ctx`: the introduction of the equality
formula of `x`, `y` from the family `σ` read at the sequents of the bits of `x`, `y`. -/
@[blueprint "uni:order-formula-of-eqseqs-ctx-gen"
  (statement := /-- The generator of the passage from the equality judgement to the equality
    formula of interfaces with the same bits: the introduction of $\mathrm{Eq}(x,y)$ from the
    lists of lines $\sigma(T)$ at the sequents $T$ of the sign bits and of the magnitude bits
    of $x$ and $y$. -/)]
def eqFormulaOfEqSeqsCtx.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (σ : Sequent V → PTK.Derivation V) : PTK.Derivation V :=
  eqFormulaIntro.gen x y Γ Δ (σ ([x.sign] ⟹ [y.sign])) (σ ([y.sign] ⟹ [x.sign]))
    (fun i => σ ([magAt x i] ⟹ [magAt y i])) (fun i => σ ([magAt y i] ⟹ [magAt x i]))

/-- `Cert.Order.eqFormula_of_eqSeqs_ctx` with the generator named. -/
@[blueprint "uni:order-formula-of-eqseqs-ctx"
  (statement := /-- \emph{From the equality judgement to the equality formula of interfaces
    with the same bits, as a generator.} Under the hypotheses of the library statement, if
    $\sigma(T)$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}T[\Gamma,\Delta]$ for every
    sequent $T$ of $x'\doteq y'$, the generator realizes
    $\mathsf{PTK}[\max(d,\mathrm{dp}(\mathrm{Eq}(x,y))),\ N(2s+8(N+|\Gamma|+|\Delta|)+23)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y),\Delta$. -/)]
theorem realizes_eqFormula_of_eqSeqs_ctx [DecidableEq V] {hyps : Set (Sequent V)} {d s : ℕ}
    (x : Interface V B) (y : Interface V B') (x' : Interface V C) (y' : Interface V C')
    (hxs : x'.sign = x.sign) (hys : y'.sign = y.sign)
    (hxm : ∀ i, magAt x' i = magAt x i) (hym : ∀ i, magAt y' i = magAt y i)
    (hW : max B B' ≤ max C C') (Γ Δ : List (Formula V)) {σ : Sequent V → PTK.Derivation V}
    (h : ∀ T ∈ (x' ≐ y'), PTK.Realizes (σ T) hyps d s (T.addCtx Γ Δ)) :
    PTK.Realizes (eqFormulaOfEqSeqsCtx.gen x y Γ Δ σ) hyps (max d (eqFormula x y).depth)
      ((x.size + y.size) * (2 * s + 8 * (x.size + y.size + sizeList Γ + sizeList Δ) + 23))
      (Γ ⟹ eqFormula x y :: Δ) := by
  have a1 := h _ (mem_eqSeqs_iff.2 (Or.inl (Or.inl rfl)))
  have a2 := h _ (mem_eqSeqs_iff.2 (Or.inl (Or.inr rfl)))
  rw [hxs, hys] at a1 a2
  refine PTK.Realizes.eqFormula_intro x y Γ Δ ⟨a1, a2⟩ fun i hi => ?_
  have b1 := h _ (mem_eqSeqs_iff.2 (Or.inr ⟨i, hi.trans_le hW, Or.inl rfl⟩))
  have b2 := h _ (mem_eqSeqs_iff.2 (Or.inr ⟨i, hi.trans_le hW, Or.inr rfl⟩))
  rw [hxm, hym] at b1 b2
  exact ⟨b1, b2⟩

example : type_of% @eqFormula_of_eqSeqs_ctx.{u} := fun x y x' y' hxs hys hxm hym hW Γ Δ h => by
  classical
  have hex : ∀ T, ∃ π : PTK.Derivation _, T ∈ (x' ≐ y') → PTK.Realizes π _ _ _ (T.addCtx Γ Δ) :=
    fun T => by
      by_cases hT : T ∈ (x' ≐ y')
      · obtain ⟨π, hπ⟩ := (h T hT).exists_realizes
        exact ⟨π, fun _ => hπ⟩
      · exact ⟨[], fun h => absurd h hT⟩
  choose σ hσ using hex
  exact (realizes_eqFormula_of_eqSeqs_ctx x y x' y' hxs hys hxm hym hW Γ Δ hσ).derives

/-- The generator of `Cert.Order.eqFormula_zero_or_mags`: the introduction of
`Eq(x, 0)` with `Can(x)` weakened for the sign bit, the initial sequent of a magnitude bit
weakened (positions below the width) and ex falso for everything else. -/
@[blueprint "uni:order-zero-or-mags-gen"
  (statement := /-- The generator of ``$x=0$ or $x\ne0$'': the introduction of
    $\mathrm{Eq}(x,\underline0)$ in the context $\Rightarrow\Delta$ from the weakening of the
    lines $\pi$ of $\mathrm{Can}(x)$ (sign bit), the weakened initial sequents
    $x_{[i]}\Rightarrow x_{[i]}$ for $i<B$, and ex falso for the other premises. -/)]
def zeroOrMags.gen [DecidableEq V] (x : Interface V B) (Bz : ℕ) (Δ : List (Formula V))
    (π : PTK.Derivation V) : PTK.Derivation V :=
  eqFormulaIntro.gen x (Interface.const Bz 0 : Interface V Bz) [] Δ
    (weakenLe.gen [x.sign] x.mags [x.sign] (Formula.bot :: Δ) π)
    (botLeft.gen [] (x.sign :: Δ))
    (fun i => if i < B then
        weakenLe.gen [magAt x i] [magAt x i] [magAt x i] (Formula.bot :: Δ) (ax.gen (magAt x i))
      else botLeft.gen [] (Formula.bot :: Δ))
    (fun i => botLeft.gen [] (magAt x i :: Δ))

/-- `Cert.Order.eqFormula_zero_or_mags` with the generator named. -/
@[blueprint "uni:order-zero-or-mags"
  (statement := /-- \emph{``$x=0$ or $x\ne0$'', as a generator.} Under the hypotheses of the
    library statement, with $\pi$ realizing $\mathsf{PTK}[d,s]\vdash_{\mathcal H}
    \mathrm{Can}(x)$, the generator realizes
    $\mathsf{PTK}[d,\ 2R\,(2(s+3R+L+4)+8(2R+L)+23)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}(x,\underline0),\Delta$. -/)]
theorem realizes_eqFormula_zero_or_mags [DecidableEq V] {hyps : Set (Sequent V)} {d s : ℕ}
    (x : Interface V B) (Bz : ℕ) {Δ : List (Formula V)} (hΔ : x.mags ⊆ Δ) {R L : ℕ}
    (hx : x.size ≤ R) (hz : (Interface.const Bz 0 : Interface V Bz).size ≤ R)
    (hL : sizeList Δ ≤ L) {π : PTK.Derivation V} (hcan : PTK.Realizes π hyps d s x.canSeq)
    (hd : depthList Δ ≤ d)
    (hde : (eqFormula x (Interface.const Bz 0 : Interface V Bz)).depth ≤ d) :
    PTK.Realizes (zeroOrMags.gen x Bz Δ π) hyps d
      (2 * R * (2 * (s + 3 * R + L + 4) + 8 * (2 * R + L) + 23))
      ([] ⟹ eqFormula x (Interface.const Bz 0 : Interface V Bz) :: Δ) := by
  have h1 : 1 ≤ d := by
    have h := depth_eqFormula_eq x (Interface.const Bz 0 : Interface V Bz)
    omega
  have hxd : x.depth ≤ d := by
    have h := hcan.depth_le
    rwa [x.size_depth_canSeq.2] at h
  have hsd := depth_sign_le x
  have hss := size_sign_le x
  have hpos := Formula.size_pos x.sign
  /-- $\bot$ implies everything. -/
  have key : ∀ F : Formula V, F.depth ≤ d → F.size ≤ R →
      PTK.Realizes (botLeft.gen [] (F :: Δ)) hyps d (s + 3 * R + L + 4)
        ([Formula.bot] ⟹ F :: Δ) := by
    intro F hF hFs
    refine (realizes_bot_left (hyps := hyps) [] (F :: Δ) (d := d) ?_).mono_bounds le_rfl ?_
    · seq_arith
    · seq_arith
  /-- The sign bit: a weakening of $\mathrm{Can}(x)$. -/
  have hsign : PTK.Realizes (weakenLe.gen [x.sign] x.mags [x.sign] (Formula.bot :: Δ) π) hyps d
      (s + 3 * R + L + 4) ([x.sign] ⟹ Formula.bot :: Δ) := by
    refine (hcan.weaken_le (Γ := [x.sign]) (Δ := x.mags) (Γ' := [x.sign])
      (Δ' := Formula.bot :: Δ) (L := R + L + 2) (List.Subset.refl _)
      (fun F hF => List.mem_cons_of_mem _ (hΔ hF)) ?_ ?_).mono_bounds le_rfl (by omega)
    · seq_arith
    · seq_arith
  /-- A magnitude bit: it is in $\Delta$, or it is $\bot$. -/
  have hmag : ∀ i, PTK.Realizes (if i < B then
        weakenLe.gen [magAt x i] [magAt x i] [magAt x i] (Formula.bot :: Δ) (ax.gen (magAt x i))
      else botLeft.gen [] (Formula.bot :: Δ)) hyps d (s + 3 * R + L + 4)
      ([magAt x i] ⟹ Formula.bot :: Δ) := by
    intro i
    by_cases hi : i < B
    · have hmem : magAt x i ∈ Δ := hΔ (magAt_mem_mags x hi)
      have hFs := size_magAt_le x i
      have hFd := depth_magAt_le x i
      simp only [hi, ↓reduceIte]
      refine (((PTK.Realizes.ax (hyps := hyps) (magAt x i)).mono_bounds (by omega)
        le_rfl).weaken_le (Γ' := [magAt x i]) (Δ' := Formula.bot :: Δ) (L := R + L + 2)
        (List.Subset.refl _) (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hmem, List.nil_subset _⟩)
        ?_ ?_).mono_bounds le_rfl (by omega)
      · seq_arith
      · seq_arith
    · simp only [hi, ↓reduceIte]
      rw [magAt_of_le x (Nat.le_of_not_lt hi)]
      exact key Formula.bot (by seq_arith) (by seq_arith)
  have fin := PTK.Realizes.eqFormula_intro (hyps := hyps) x
    (Interface.const Bz 0 : Interface V Bz) [] Δ (d := d) (s := s + 3 * R + L + 4)
    (by
      rw [sign_const_zero]
      exact ⟨hsign, key x.sign (by omega) (by omega)⟩)
    (fun i _ => by
      rw [magAt_const_zero]
      have hFs := size_magAt_le x i
      have hFd := depth_magAt_le x i
      exact ⟨hmag i, key (magAt x i) (by omega) (by omega)⟩)
  refine fin.mono_bounds (max_le le_rfl hde) (Nat.mul_le_mul (by omega) ?_)
  seq_arith

example : type_of% @eqFormula_zero_or_mags.{u} :=
    fun x Bz Δ hΔ R L hx hz hL hcan hd hde => by
  classical
  obtain ⟨π, hπ⟩ := hcan.exists_realizes
  exact (realizes_eqFormula_zero_or_mags x Bz hΔ hx hz hL hπ hd hde).derives

/-- `Cert.Order.pad_facts` with the generator of the canonicality sequent of the padding
named (`PTK.canSeqPad.gen`, `Compile/CanA.lean`). -/
@[blueprint "uni:order-pad-facts"
  (statement := /-- \emph{A padded operand, with a generator.} Under the hypotheses of the
    library statement, with $\pi$ realizing $\mathsf{PTK}[D,R]\vdash_{\mathcal H}
    \mathrm{Can}(x)$: $\mathrm{pad}_W(x)$ has size $\le2R$ and depth $\le e$, and the
    padding generator realizes $\mathsf{PTK}[D,\ 3R+1]\vdash_{\mathcal H}
    \mathrm{Can}(\mathrm{pad}_W(x))$. -/)]
theorem realizes_pad_facts {hyps : Set (Sequent V)} (x : Interface V B) {W : ℕ} (h : B ≤ W)
    {R e D : ℕ} (hW : W ≤ R) (hx : x.size ≤ R) (hex : x.depth ≤ e) (he : 1 ≤ e) (hD : 1 ≤ D)
    {π : PTK.Derivation V} (hcx : PTK.Realizes π hyps D R x.canSeq) :
    (x.pad h).size ≤ 2 * R ∧ (x.pad h).depth ≤ e ∧
      PTK.Realizes (canSeqPad.gen x W π) hyps D (3 * R + 1) (x.pad h).canSeq := by
  refine ⟨?_, (x.depth_pad_le h).trans (max_le hex he), ?_⟩
  · rw [x.size_pad h]
    omega
  · exact (hcx.canSeq_pad h hD).mono_bounds le_rfl (by omega)

example : type_of% @pad_facts.{u} := fun x W h R e D hW hx hex he hD hcx => by
  obtain ⟨π, hπ⟩ := hcx.exists_realizes
  obtain ⟨h1, h2, h3⟩ := realizes_pad_facts x h hW hx hex he hD hπ
  exact ⟨h1, h2, h3.derives⟩

/-! ### The four order laws at two interfaces of arbitrary widths -/

section Laws

open ArithImpl

variable (A : ArithPackageGen)

/-- Pack of `Cert.Order.derives_sqNonneg`: the erased generator of the law O1 decoded at the
padded operand, after the padding of the derivation of `Can(x)`, then negation right. -/
@[blueprint "uni:order-sq-nonneg-pack"
  (statement := /-- \emph{O1 at an interface, as a generator.} Under the hypotheses of the
    library statement, with $\pi$ realizing $\mathsf{PTK}[D,R]\vdash_{\mathcal H}
    \mathrm{Can}(x)$: the erased generator of the law O1 decoded at $\mathrm{pad}(x)$, after
    the padding of $\pi$, then negation right, realizes
    $\mathsf{PTK}[D,\ 2\lambda(c_0,R)+1]\vdash_{\mathcal H}\
    \Rightarrow\neg\mathsf{Mul}(x,x)^\pm$. -/)]
def sqNonneg.pack (x : Interface V B) (π : PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {R e D : ℕ}, 1 ≤ B → x.size ≤ R →
      x.depth ≤ e → (A.toArithTemplates.mulPad x x).depth ≤ e → 1 ≤ e → A.d₀ + e ≤ D →
      e + 4 ≤ D → PTK.Realizes π hyps D R x.canSeq →
      PTK.Realizes ρ hyps D (2 * lawSize A.c₀ R + 1)
        ([] ⟹ [Formula.neg (A.toArithTemplates.mulPad x x).sign])} :=
  ⟨negR.gen (A.toArithTemplates.mulPad x x).sign [] []
      ((eraseChain.gen 1 (max B B) (fun _ => resize x (max B B)) (resize x (max B B)).sign
        (fun _ => canSeqPad.gen x (max B B) π) (A.sqNonnegGen (max B B))).headD []),
    fun {hyps R e D} hB hx hex hu he hD heD hcx => by
    have hw := x.width_lt_size
    have hW : max B B ≤ R := by omega
    obtain ⟨hps, hpd, hpc⟩ := realizes_pad_facts x (le_max_left B B) hW hx hex he (by omega) hcx
    have hzs := size_sign_le (x.pad (le_max_left B B))
    have hzd := ((x.pad (le_max_left B B)).depth_le_iff e).1 hpd
    /-- The instance of the law O1 at the padded operand. -/
    have key := (A.sqNonnegLaw_realized (max B B) (le_max_of_le_left hB)).assign_chain_erase
      rfl ![x.pad (le_max_left B B)] (fun _ => resize x (max B B)) (fun t => by
        fin_cases t; rfl) (resize x (max B B)).sign (t := ![3 * R + 1])
      (σ := fun _ => canSeqPad.gen x (max B B) π) (Fin.forall_fin_one.2 hps) (by omega)
      (Fin.forall_fin_one.2 hpd) (by have := size_sign_le x; change x.sign.size ≤ _; omega) hzd.1 hD
      (Fin.forall_fin_one.2 hpc)
    have hc : ((A.toArithTemplates.sqNonnegLaw (max B B)).subst
        (ArithVar.assign ![x.pad (le_max_left B B)])).concl =
        [[(A.toArithTemplates.mulPad x x).sign] ⟹ []] := by
      simp only [Law.subst, ArithTemplates.sqNonnegLaw, ArithVar.input_subst_assign,
        List.map_cons, List.map_nil, Interface.nnSeq_subst, ArithTemplates.subst_mulOf,
        Matrix.cons_val_zero]
      rfl
    rw [hc, Fin.sum_univ_one] at key
    have hlaw := lawSize_ge (c₀ := A.c₀) hW
    have key' : PTK.Realizes _ hyps D (lawSize A.c₀ R)
        ([(A.toArithTemplates.mulPad x x).sign] ⟹ []) :=
      key.head.mono_bounds le_rfl (by simp only [Matrix.cons_val_zero]; omega)
    /-- Negation right. -/
    have hs := key'.size_le
    have hsd := depth_sign_le (A.toArithTemplates.mulPad x x)
    refine key'.negR.mono_bounds (by omega) ?_
    seq_arith⟩

/-- The generator of `sqNonneg.pack`. -/
def sqNonneg.gen (x : Interface V B) (π : PTK.Derivation V) : PTK.Derivation V :=
  (sqNonneg.pack A x π).1

@[blueprint "uni:order-sq-nonneg"
  (statement := /-- \emph{O1 at an interface, with the generator named}: the generator of the
    pack realizes the conclusion of the library statement. -/)]
theorem realizes_sqNonneg {hyps : Set (Sequent V)} (x : Interface V B) (hB : 1 ≤ B)
    {R e D : ℕ} {π : PTK.Derivation V} (hx : x.size ≤ R) (hex : x.depth ≤ e)
    (hu : (A.toArithTemplates.mulPad x x).depth ≤ e) (he : 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (heD : e + 4 ≤ D) (hcx : PTK.Realizes π hyps D R x.canSeq) :
    PTK.Realizes (sqNonneg.gen A x π) hyps D (2 * lawSize A.c₀ R + 1)
      ([] ⟹ [Formula.neg (A.toArithTemplates.mulPad x x).sign]) :=
  (sqNonneg.pack A x π).2 hB hx hex hu he hD heD hcx

example {hyps : Set (Sequent V)} :
    type_of% (@derives_sqNonneg.{u} V B hyps A.toArithPackage) :=
  fun x hB R e D hx hex hu he hD heD hcx => by
    obtain ⟨π, hπ⟩ := hcx.exists_realizes
    exact (realizes_sqNonneg A x hB hx hex hu he hD heD hπ).derives

/-- **The deduction theorem at an instance of an erased law on two operands, with the
canonicality derivations chained in front.** The instance of the erased law (realized by
`πs`) is read at its conclusion `S ∈ Ps` (`lookupGen`); its hypotheses beyond the
canonicality sequents are discharged (members of `Ds`, with realizers `ρs T` of `T` with the
context, from the canonicality sequents as further hypotheses); the canonicality sequents are
kept, and their derivations `σ₀`, `σ₁` are chained in front (`chainFin.gen 2`). -/
@[blueprint "uni:order-law-ctx"
  (statement := /-- \emph{An instance of an erased law with discharged hypotheses and a
    context.} Let $L$ be a law on two formal inputs of width $W$ with hypotheses
    $\mathrm{Can}(x_0),\mathrm{Can}(x_1),H_1,\dots,H_r$ whose erasure is realized with depth
    $d$ and size $s$, let $X_0,X_1$ and $z$ be as for the instance of an erased law (size
    $\le M$, depth $\le e$), $d+e\le D$, and let $S$ be a conclusion of $L[\vec X]$. If
    every $H_j[\vec X]$ is in a list $\mathbf D$ of sequents $T$ with realizers of
    $\mathsf{PTK}[D,t]\vdash_{\mathcal H\cup\{\mathrm{Can}(X_0),\mathrm{Can}(X_1)\}}
    T[\Gamma,\Delta]$ and $\sigma_i$ realizes $\mathsf{PTK}[D,t_i]\vdash_{\mathcal H}
    \mathrm{Can}(X_i)$, then $\sigma_0\sigma_1$ followed by the generator of the deduction
    theorem applied to the instance realizes
    $\mathsf{PTK}[D,\ t_0+t_1+sM(t+2+|\Gamma|+|\Delta|)]\vdash_{\mathcal H}
    S[\Gamma,\Delta]$. -/)]
theorem realizes_law_ctx [DecidableEq V] {hyps : Set (Sequent V)} {W : ℕ}
    {L : Law (ArithVar 2 W)} {πs : List (PTK.Derivation ℕ)} {d s : ℕ}
    (h : (Law.erase L).Realized πs d s) (Hs : List (Sequent (ArithVar 2 W)))
    (hL : L.hyps = ArithVar.canSeqs 2 W ++ Hs) (xs : Fin 2 → Interface V W)
    (xs' : ℕ → Interface V W) (hxs : ∀ t : Fin 2, xs' t = xs t) (z : Formula V) {M e D : ℕ}
    (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e) (hz : z.size ≤ M)
    (hze : z.depth ≤ e) (hD : d + e ≤ D) {Ps : List (Sequent V)}
    (hPs : (L.subst (ArithVar.assign xs)).concl = Ps) {S : Sequent V} (hS : S ∈ Ps)
    {Γ Δ : List (Formula V)} (hΓ : depthList Γ ≤ D) (hΔ : depthList Δ ≤ D)
    {Ds : List (Sequent V)} (hDs : ∀ T ∈ Hs.map (Sequent.subst (ArithVar.assign xs)), T ∈ Ds)
    {ρs : Sequent V → PTK.Derivation V} {t : ℕ}
    (hρ : ∀ T ∈ Ds, PTK.Realizes (ρs T) (hyps ∪ Set.range ![(xs 0).canSeq, (xs 1).canSeq]) D t
      (T.addCtx Γ Δ))
    {σ₀ σ₁ : PTK.Derivation V} {t₀ t₁ : ℕ} (hσ₀ : PTK.Realizes σ₀ hyps D t₀ (xs 0).canSeq)
    (hσ₁ : PTK.Realizes σ₁ hyps D t₁ (xs 1).canSeq) :
    PTK.Realizes (chainFin.gen 2 (pairN σ₀ σ₁) (addCtxGenN Γ Δ Ds ρs
        [(xs 0).canSeq, (xs 1).canSeq] (lookupGen Ps (eraseAssign.gen 2 W xs' z πs) S)))
      hyps D (t₀ + t₁ + s * M * (t + 2 + (sizeList Γ + sizeList Δ))) (S.addCtx Γ Δ) := by
  have inst := h.assign_erase xs xs' hxs z hM h1 he hz hze
  unfold Law.Realized at inst
  rw [hPs] at inst
  have hπ := (inst.realizes_lookup hS).mono_bounds hD le_rfl
  /-- The kept hypotheses are the canonicality sequents, the others are discharged. -/
  have hH : ∀ T ∈ {H | H ∈ (L.subst (ArithVar.assign xs)).hyps},
      T ∈ Ds ∨ T ∈ [(xs 0).canSeq, (xs 1).canSeq] := by
    intro T hT
    have hT' : T ∈ (ArithVar.canSeqs 2 W ++ Hs).map (Sequent.subst (ArithVar.assign xs)) := by
      rw [← hL]
      exact hT
    rw [List.map_append, ArithVar.canSeqs_subst_assign, List.mem_append, List.mem_ofFn] at hT'
    rcases hT' with ⟨i, rfl⟩ | hT'
    · right
      fin_cases i <;> simp
    · exact Or.inl (hDs T hT')
  have hhs : ∀ T ∈ [(xs 0).canSeq, (xs 1).canSeq],
      T ∈ hyps ∪ Set.range ![(xs 0).canSeq, (xs 1).canSeq] := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  /-- The deduction theorem. -/
  have hctx := PTK.Realizes.addCtxN Γ Δ hH hhs hρ hΓ hΔ hπ
  /-- The canonicality derivations in front. -/
  have hc := PTK.Realizes.chain_fin (P := ![(xs 0).canSeq, (xs 1).canSeq]) (t := ![t₀, t₁])
    (σ := pairN σ₀ σ₁) (Fin.forall_fin_two.2 ⟨by simpa [pairN] using hσ₀,
      by simpa [pairN] using hσ₁⟩) hctx
  rw [Fin.sum_univ_two] at hc
  exact hc

/-- The size of `realizes_law_ctx` at two padded operands is within the size of the
library's derivation (the library chains the canonicality derivations first and multiplies
their size too). -/
@[blueprint "uni:order-law-ctx-size"
  (statement := /-- For $W\le R$, $1\le Y$ and $X\le Y$:
    $(3R+1)+(3R+1)+c_0W^{c_0}\cdot2R\cdot X\le\lambda(c_0,R)\,Y$. -/)]
theorem law_ctx_size_le {c₀ W R X Y : ℕ} (hW : W ≤ R) (hY : 1 ≤ Y) (hXY : X ≤ Y) :
    3 * R + 1 + (3 * R + 1) + c₀ * W ^ c₀ * (2 * R) * X ≤ lawSize c₀ R * Y := by
  have hlaw := lawSize_ge (c₀ := c₀) hW
  calc _ ≤ (3 * R + 1 + (3 * R + 1)) * Y + c₀ * W ^ c₀ * (2 * R) * Y := by
        have := Nat.mul_le_mul_left (c₀ * W ^ c₀ * (2 * R)) hXY
        nlinarith
    _ = (3 * R + 1 + (3 * R + 1) + c₀ * W ^ c₀ * (2 * R)) * Y := by ring
    _ ≤ lawSize c₀ R * Y := Nat.mul_le_mul_right _ hlaw

/-- Pack of `Cert.Order.derives_addNonneg`: the deduction theorem (`realizes_law_ctx`) at the
erased law O2 with the context `¬x±, ¬y±`, the nonnegativity sequents of the padded operands
discharged by `nnCtx.gen`, then negation right. -/
@[blueprint "uni:order-add-nonneg-pack"
  (statement := /-- \emph{O2 at two interfaces, as a generator.} Under the hypotheses of the
    library statement, with $\pi_x,\pi_y$ realizing $\mathsf{PTK}[D,R]\vdash_{\mathcal H}
    \mathrm{Can}(x)$ and $\mathrm{Can}(y)$: the paddings of $\pi_x,\pi_y$, then the generator
    of the deduction theorem with the context $\neg x^\pm,\neg y^\pm$ applied to the erased
    generator of the law O2 at the padded operands, then negation right, realize
    $\mathsf{PTK}[D,\ 2\lambda(c_0,R)(9R+10)+1]\vdash_{\mathcal H}
    \neg x^\pm,\neg y^\pm\Rightarrow\neg\mathsf{Add}(x,y)^\pm$. -/)]
def addNonneg.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (πx πy : PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {R e D : ℕ}, 1 ≤ max B B' →
      x.size ≤ R → y.size ≤ R → x.depth ≤ e → y.depth ≤ e →
      (A.toArithTemplates.addPad x y).depth ≤ e → 1 ≤ e → A.d₀ + e ≤ D → e + 4 ≤ D →
      PTK.Realizes πx hyps D R x.canSeq → PTK.Realizes πy hyps D R y.canSeq →
      PTK.Realizes ρ hyps D (2 * (lawSize A.c₀ R * (9 * R + 10)) + 1)
        ([Formula.neg x.sign, Formula.neg y.sign] ⟹
          [Formula.neg (A.toArithTemplates.addPad x y).sign])} :=
  ⟨negR.gen (A.toArithTemplates.addPad x y).sign [Formula.neg x.sign, Formula.neg y.sign] []
      (chainFin.gen 2 (pairN (canSeqPad.gen x (max B B') πx) (canSeqPad.gen y (max B B') πy))
        (addCtxGenN [Formula.neg x.sign, Formula.neg y.sign] []
          [(resize x (max B B')).nnSeq, (resize y (max B B')).nnSeq]
          (fun T => nnCtx.gen (T.ante.headD Formula.bot) [Formula.neg x.sign, Formula.neg y.sign]
            [])
          [(resize x (max B B')).canSeq, (resize y (max B B')).canSeq]
          (lookupGen [[(A.toArithTemplates.addPad x y).sign] ⟹ []]
            (eraseAssign.gen 2 (max B B') (pairN (resize x (max B B')) (resize y (max B B')))
              (resize x (max B B')).sign (A.addNonnegGen (max B B')))
            ([(A.toArithTemplates.addPad x y).sign] ⟹ [])))),
    fun {hyps R e D} hB hx hy hex hey hu he hD heD hcx hcy => by
    have hwx := x.width_lt_size
    have hwy := y.width_lt_size
    have hW : max B B' ≤ R := by omega
    obtain ⟨hpas, hpad, hpac⟩ := realizes_pad_facts x (le_max_left B B') hW hx hex he (by omega)
      hcx
    obtain ⟨hpbs, hpbd, hpbc⟩ := realizes_pad_facts y (le_max_right B B') hW hy hey he
      (by omega) hcy
    have hxs := size_sign_le x
    have hys := size_sign_le y
    have hxd := depth_sign_le x
    have hyd := depth_sign_le y
    have hzd := ((x.pad (le_max_left B B')).depth_le_iff e).1 hpad
    have hΓd : depthList [Formula.neg x.sign, Formula.neg y.sign] ≤ D := by seq_arith
    have hctx : Sequent.depth ([Formula.neg x.sign, Formula.neg y.sign] ⟹ []) ≤ D := by
      seq_arith
    /-- The deduction theorem at the instance of the law O2, the nonnegativity sequents
    discharged. -/
    have key := realizes_law_ctx (hyps := hyps) (A.addNonnegLaw_realized (max B B') hB)
      [(ArithVar.input 0).nnSeq, (ArithVar.input 1).nnSeq] rfl
      ![x.pad (le_max_left B B'), y.pad (le_max_right B B')]
      (pairN (resize x (max B B')) (resize y (max B B'))) (pairN_fin2 _ _)
      (resize x (max B B')).sign (M := 2 * R) (Fin.forall_fin_two.2 ⟨hpas, hpbs⟩) (by omega)
      (Fin.forall_fin_two.2 ⟨hpad, hpbd⟩) (by change x.sign.size ≤ _; omega) hzd.1 hD
      (Ps := [[(A.toArithTemplates.addPad x y).sign] ⟹ []]) (by
        simp only [Law.subst, ArithTemplates.addNonnegLaw, List.map_cons, List.map_nil,
          Interface.nnSeq_subst, ArithTemplates.subst_addOf, ArithVar.input_subst_assign,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rfl) (List.mem_singleton_self _) (Γ := [Formula.neg x.sign, Formula.neg y.sign])
      (Δ := []) hΓd (by simp)
      (Ds := [(resize x (max B B')).nnSeq, (resize y (max B B')).nnSeq]) (by
        intro T hT
        simp only [List.map_cons, List.map_nil, Interface.nnSeq_subst,
          ArithVar.input_subst_assign, List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (ρs := fun T => nnCtx.gen (T.ante.headD Formula.bot)
        [Formula.neg x.sign, Formula.neg y.sign] [])
      (t := 7 * R + 6) (by
        intro T hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl
        · exact (realizes_nn_ctx x.sign (by simp) hctx).mono_bounds le_rfl (by seq_arith)
        · exact (realizes_nn_ctx y.sign (by simp) hctx).mono_bounds le_rfl (by seq_arith))
      hpac hpbc
    have hlaw := lawSize_ge (c₀ := A.c₀) hW
    have hs2 : sizeList [Formula.neg x.sign, Formula.neg y.sign] +
        sizeList ([] : List (Formula V)) ≤ 2 * R + 2 := by seq_arith
    have hstep : 3 * R + 1 + (3 * R + 1) + A.c₀ * max B B' ^ A.c₀ * (2 * R) *
        (7 * R + 6 + 2 + (sizeList [Formula.neg x.sign, Formula.neg y.sign] +
          sizeList ([] : List (Formula V)))) ≤ lawSize A.c₀ R * (9 * R + 10) := by
      have e1 : 7 * R + 6 + 2 + (sizeList [Formula.neg x.sign, Formula.neg y.sign] +
          sizeList ([] : List (Formula V))) ≤ 9 * R + 10 := by omega
      calc _ ≤ (3 * R + 1 + (3 * R + 1)) * (9 * R + 10) +
            A.c₀ * max B B' ^ A.c₀ * (2 * R) * (9 * R + 10) := by
              have := Nat.mul_le_mul_left (A.c₀ * max B B' ^ A.c₀ * (2 * R)) e1
              nlinarith
        _ = (3 * R + 1 + (3 * R + 1) + A.c₀ * max B B' ^ A.c₀ * (2 * R)) * (9 * R + 10) := by
              ring
        _ ≤ lawSize A.c₀ R * (9 * R + 10) := Nat.mul_le_mul_right _ hlaw
    have step' := key.mono_bounds le_rfl hstep
    change PTK.Realizes _ hyps D _
      ((A.toArithTemplates.addPad x y).sign :: [Formula.neg x.sign, Formula.neg y.sign] ⟹ [])
      at step'
    /-- Negation right. -/
    have hs := step'.size_le
    have hsd := depth_sign_le (A.toArithTemplates.addPad x y)
    refine step'.negR.mono_bounds (by omega) ?_
    seq_arith⟩

/-- The generator of `addNonneg.pack`. -/
def addNonneg.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  (addNonneg.pack A x y πx πy).1

@[blueprint "uni:order-add-nonneg"
  (statement := /-- \emph{O2 at two interfaces, with the generator named}: the generator of
    the pack realizes the conclusion of the library statement. -/)]
theorem realizes_addNonneg [DecidableEq V] {hyps : Set (Sequent V)} (x : Interface V B)
    (y : Interface V B') (hB : 1 ≤ max B B') {R e D : ℕ} {πx πy : PTK.Derivation V}
    (hx : x.size ≤ R) (hy : y.size ≤ R) (hex : x.depth ≤ e) (hey : y.depth ≤ e)
    (hu : (A.toArithTemplates.addPad x y).depth ≤ e) (he : 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (heD : e + 4 ≤ D) (hcx : PTK.Realizes πx hyps D R x.canSeq)
    (hcy : PTK.Realizes πy hyps D R y.canSeq) :
    PTK.Realizes (addNonneg.gen A x y πx πy) hyps D (2 * (lawSize A.c₀ R * (9 * R + 10)) + 1)
      ([Formula.neg x.sign, Formula.neg y.sign] ⟹
        [Formula.neg (A.toArithTemplates.addPad x y).sign]) :=
  (addNonneg.pack A x y πx πy).2 hB hx hy hex hey hu he hD heD hcx hcy

example {hyps : Set (Sequent V)} :
    type_of% (@derives_addNonneg.{u} V B B' hyps A.toArithPackage) :=
  fun x y hB R e D hx hy hex hey hu he hD heD hcx hcy => by
    classical
    obtain ⟨πx, hπx⟩ := hcx.exists_realizes
    obtain ⟨πy, hπy⟩ := hcy.exists_realizes
    exact (realizes_addNonneg A x y hB hx hy hex hey hu he hD heD hπx hπy).derives

/-- The realizers of the discharged hypotheses of O3 with the context `¬x±, ¬y±,
Eq(u, 0)`: a nonnegativity sequent (empty succedent) by `nnCtx.gen`, a sequent of the
equality judgement of the law by `eqSeqsCtx.gen` at `u`, `0`. -/
@[blueprint "uni:order-add-eq-zero-hyps-gen"
  (statement := /-- The realizers of the hypotheses of the law O3 with a context $\Gamma$: for
    a sequent with an empty succedent the nonnegativity sequent with the context, otherwise
    the passage from $\mathrm{Eq}(u,\underline0)\in\Gamma$ to the equality judgement. -/)]
def addEqZeroHyp.gen [DecidableEq V] (u : Interface V C) (Bz : ℕ) (Γ : List (Formula V))
    (T : Sequent V) : PTK.Derivation V :=
  bif T.succ.isEmpty then nnCtx.gen (T.ante.headD Formula.bot) Γ []
  else eqSeqsCtx.gen u (Interface.const Bz 0 : Interface V Bz) Γ [] T

/-- The generator of `Cert.Order.derives_addEqZero`: for every sequent of
`pad(x) ≐ 0` the deduction theorem at the law O3 (`realizes_law_ctx`), then the introduction
of `Eq(x, 0)` (`eqFormulaOfEqSeqsCtx.gen`). -/
@[blueprint "uni:order-add-eq-zero-gen"
  (statement := /-- The generator of O3 at two interfaces: the introduction of
    $\mathrm{Eq}(x,\underline0)$ in the context $\neg x^\pm,\neg y^\pm,
    \mathrm{Eq}(\mathsf{Add}(x,y),\underline0)\Rightarrow$ from, for every sequent of
    $\mathrm{pad}(x)\doteq\underline0$, the paddings of $\pi_x,\pi_y$ followed by the
    generator of the deduction theorem applied to the erased generator of O3 at the padded
    operands. -/)]
def addEqZero.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') (Bz : ℕ)
    (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  eqFormulaOfEqSeqsCtx.gen x (Interface.const Bz 0 : Interface V Bz)
    [Formula.neg x.sign, Formula.neg y.sign,
      eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] []
    fun S => chainFin.gen 2 (pairN (canSeqPad.gen x (max B B') πx) (canSeqPad.gen y (max B B') πy))
      (addCtxGenN [Formula.neg x.sign, Formula.neg y.sign,
          eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] []
        ([(resize x (max B B')).nnSeq, (resize y (max B B')).nnSeq] ++
          (A.toArithTemplates.addOf (resize x (max B B')) (resize y (max B B')) ≐
            Interface.const (max B B' + 1) 0))
        (addEqZeroHyp.gen (A.toArithTemplates.addPad x y) Bz
          [Formula.neg x.sign, Formula.neg y.sign,
            eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)])
        [(resize x (max B B')).canSeq, (resize y (max B B')).canSeq]
        (lookupGen (resize x (max B B') ≐ Interface.const (max B B') 0)
          (eraseAssign.gen 2 (max B B') (pairN (resize x (max B B')) (resize y (max B B')))
            (resize x (max B B')).sign (A.addEqZeroGen (max B B'))) S))

/-- `Cert.Order.derives_addEqZero` with the generator named. -/
@[blueprint "uni:order-add-eq-zero"
  (statement := /-- \emph{O3 at two interfaces, as a generator.} Under the hypotheses of the
    library statement, with $\pi_x,\pi_y$ realizing the canonicality of $x$ and $y$, the
    generator realizes
    \[ \mathsf{PTK}[D,\ \varepsilon(c_0,R)]\vdash_{\mathcal H}\neg x^\pm,\ \neg y^\pm,\
       \mathrm{Eq}(\mathsf{Add}(x,y),\underline0)\Rightarrow\mathrm{Eq}(x,\underline0). \]
    -/)]
theorem realizes_addEqZero [DecidableEq V] {hyps : Set (Sequent V)} (x : Interface V B)
    (y : Interface V B') (Bz : ℕ) (hB : 1 ≤ max B B') (hBz : Bz ≤ max B B') {R e D : ℕ}
    {πx πy : PTK.Derivation V} (hx : x.size ≤ R) (hy : y.size ≤ R)
    (hus : (A.toArithTemplates.addPad x y).size ≤ R)
    (hz : (Interface.const Bz 0 : Interface V Bz).size ≤ R) (hex : x.depth ≤ e)
    (hey : y.depth ≤ e) (hu : (A.toArithTemplates.addPad x y).depth ≤ e) (he : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) (heD : e + 4 ≤ D) (hcx : PTK.Realizes πx hyps D R x.canSeq)
    (hcy : PTK.Realizes πy hyps D R y.canSeq) :
    PTK.Realizes (addEqZero.gen A x y Bz πx πy) hyps D (eqSize A.c₀ R)
      ([Formula.neg x.sign, Formula.neg y.sign,
          eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] ⟹
        [eqFormula x (Interface.const Bz 0 : Interface V Bz)]) := by
  have hwx := x.width_lt_size
  have hwy := y.width_lt_size
  have hW : max B B' ≤ R := by omega
  obtain ⟨hpas, hpad, hpac⟩ := realizes_pad_facts x (le_max_left B B') hW hx hex he (by omega)
    hcx
  obtain ⟨hpbs, hpbd, hpbc⟩ := realizes_pad_facts y (le_max_right B B') hW hy hey he (by omega)
    hcy
  have hzd' := ((x.pad (le_max_left B B')).depth_le_iff e).1 hpad
  /-- Sizes and depths of the context. -/
  have hzd := EncSize.depth_const_le (V := V) Bz 0
  have hEu : (eqFormula (A.toArithTemplates.addPad x y)
      (Interface.const Bz 0 : Interface V Bz)).size ≤ 3 * (2 * R + 1) ^ 2 :=
    (size_eqFormula_le _ _).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
  have hEud : (eqFormula (A.toArithTemplates.addPad x y)
      (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hExd : (eqFormula x (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hxs := size_sign_le x
  have hys := size_sign_le y
  have hxd := depth_sign_le x
  have hyd := depth_sign_le y
  have hΓs : sizeList [Formula.neg x.sign, Formula.neg y.sign,
      eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] +
      sizeList ([] : List (Formula V)) ≤ ctxSize R := by
    unfold ctxSize
    seq_arith
  have hΓd : depthList [Formula.neg x.sign, Formula.neg y.sign,
      eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] ≤ D := by
    seq_arith
  have hctx : Sequent.depth ([Formula.neg x.sign, Formula.neg y.sign,
      eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] ⟹
      []) ≤ D := by
    seq_arith
  have h61 : 61 * ((A.toArithTemplates.addPad x y).size +
      (Interface.const Bz 0 : Interface V Bz).size + 1) ^ 2 ≤ 61 * (2 * R + 1) ^ 2 :=
    Nat.mul_le_mul_left 61 (Nat.pow_le_pow_left (by omega) 2)
  /-- The deduction theorem at the instance of the law O3, for every sequent of
  $\mathrm{pad}(x)\doteq\underline0$. -/
  have step : ∀ S ∈ (x.pad (le_max_left B B') ≐ Interface.const (max B B') 0),
      PTK.Realizes _ hyps D (lawSize A.c₀ R * (hypSize R + 2 + ctxSize R))
        (S.addCtx [Formula.neg x.sign, Formula.neg y.sign,
          eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)]
          []) := fun S hS => by
    have key := realizes_law_ctx (hyps := hyps) (A.addEqZeroLaw_realized (max B B') hB)
      ([(ArithVar.input 0).nnSeq, (ArithVar.input 1).nnSeq] ++
        (A.toArithTemplates.addOf (ArithVar.input 0) (ArithVar.input 1) ≐
          Interface.const (max B B' + 1) 0)) (List.append_assoc _ _ _)
      ![x.pad (le_max_left B B'), y.pad (le_max_right B B')]
      (pairN (resize x (max B B')) (resize y (max B B'))) (pairN_fin2 _ _)
      (resize x (max B B')).sign (M := 2 * R) (Fin.forall_fin_two.2 ⟨hpas, hpbs⟩) (by omega)
      (Fin.forall_fin_two.2 ⟨hpad, hpbd⟩) (by change x.sign.size ≤ _; omega) hzd'.1 hD
      (Ps := resize x (max B B') ≐ Interface.const (max B B') 0) (by
        simp only [Law.subst, ArithTemplates.addEqZeroLaw, Interface.eqSeqs_subst,
          ArithVar.input_subst_assign, Interface.subst_const, Matrix.cons_val_zero]
        rfl) hS (Γ := [Formula.neg x.sign, Formula.neg y.sign,
          eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)])
      (Δ := []) hΓd (by simp)
      (Ds := [(resize x (max B B')).nnSeq, (resize y (max B B')).nnSeq] ++
          (A.toArithTemplates.addOf (resize x (max B B')) (resize y (max B B')) ≐
            Interface.const (max B B' + 1) 0)) (by
        intro T hT
        simp only [List.map_append, List.map_cons, List.map_nil, Interface.nnSeq_subst,
          Interface.eqSeqs_subst, ArithTemplates.subst_addOf, Interface.subst_const,
          ArithVar.input_subst_assign, Matrix.cons_val_zero, Matrix.cons_val_one] at hT
        exact hT)
      (ρs := addEqZeroHyp.gen (A.toArithTemplates.addPad x y) Bz
          [Formula.neg x.sign, Formula.neg y.sign,
            eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)])
      (t := hypSize R) (by
        intro T hT
        rcases List.mem_append.1 hT with hT | hT
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          rcases hT with rfl | rfl
          · exact (realizes_nn_ctx x.sign (by simp) hctx).mono_bounds le_rfl (by
              unfold hypSize
              omega)
          · exact (realizes_nn_ctx y.sign (by simp) hctx).mono_bounds le_rfl (by
              unfold hypSize
              omega)
        · obtain ⟨F, G, rfl, -, -⟩ := exists_of_mem_eqSeqs hT
          exact (realizes_eqSeqs_ctx (A.toArithTemplates.addPad x y)
            (Interface.const Bz 0 : Interface V Bz)
            (A.toArithTemplates.addOf (x.pad (le_max_left B B')) (y.pad (le_max_right B B')))
            (Interface.const (max B B' + 1) 0) rfl
            ((sign_const_zero _).trans (sign_const_zero _).symm) (fun _ => rfl)
            (fun i => (magAt_const_zero _ i).trans (magAt_const_zero _ i).symm) (by simp) hctx
            _ hT).mono_bounds le_rfl (by
              unfold hypSize
              omega))
      hpac hpbc
    exact key.mono_bounds le_rfl (law_ctx_size_le hW (by omega) (by omega))
  /-- Introduction of the equality formula $\mathrm{Eq}(x,\underline0)$. -/
  have fin := realizes_eqFormula_of_eqSeqs_ctx x (Interface.const Bz 0 : Interface V Bz)
    (x.pad (le_max_left B B')) (Interface.const (max B B') 0) rfl
    ((sign_const_zero _).trans (sign_const_zero _).symm) (magAt_pad x _)
    (fun i => (magAt_const_zero _ i).trans (magAt_const_zero _ i).symm) (by omega) _ _ step
  refine fin.mono_bounds (max_le le_rfl hExd) ?_
  unfold eqSize
  exact Nat.mul_le_mul (by omega) (by omega)

example {hyps : Set (Sequent V)} :
    type_of% (@derives_addEqZero.{u} V B B' hyps A.toArithPackage) :=
  fun x y Bz hB hBz R e D hx hy hus hz hex hey hu he hD heD hcx hcy => by
    classical
    obtain ⟨πx, hπx⟩ := hcx.exists_realizes
    obtain ⟨πy, hπy⟩ := hcy.exists_realizes
    exact (realizes_addEqZero A x y Bz hB hBz hx hy hus hz hex hey hu he hD heD hπx
      hπy).derives

/-- The realizers of the discharged hypotheses of O4 with the context
`Eq(u, 0) ⟹ Eq(x, 0)`: the nonvanishing sequent (empty antecedent) by "`x ≠ 0` or `x = 0`"
(`zeroOrMags.gen`, weakened), a sequent of the equality judgement of the law by
`eqSeqsCtx.gen` at `u`, `0`. -/
@[blueprint "uni:order-mul-eq-zero-hyps-gen"
  (statement := /-- The realizers of the hypotheses of the law O4 with the context
    $\Gamma\Rightarrow\mathrm{Eq}(x,\underline0)$: for a sequent with an empty antecedent the
    weakening of ``$x=0$ or $x\ne0$'' (from the lines $\pi$ of $\mathrm{Can}(x)$), otherwise
    the passage from $\mathrm{Eq}(u,\underline0)\in\Gamma$ to the equality judgement. -/)]
def mulEqZeroHyp.gen [DecidableEq V] (x : Interface V B) (W : ℕ) (u : Interface V C) (Bz : ℕ)
    (Γ : List (Formula V)) (π : PTK.Derivation V) (T : Sequent V) : PTK.Derivation V :=
  bif T.ante.isEmpty then
    weakenLe.gen [] (eqFormula x (Interface.const Bz 0 : Interface V Bz) :: (resize x W).mags) Γ
      ((resize x W).mags ++ [eqFormula x (Interface.const Bz 0 : Interface V Bz)])
      (zeroOrMags.gen x Bz (resize x W).mags π)
  else eqSeqsCtx.gen u (Interface.const Bz 0 : Interface V Bz) Γ
    [eqFormula x (Interface.const Bz 0 : Interface V Bz)] T

/-- The generator of `Cert.Order.derives_mulEqZero`: for every sequent of `pad(y) ≐ 0` the
deduction theorem at the law O4 (`realizes_law_ctx`), the introduction of `Eq(y, 0)`, then
the exchange of the two succedent formulas. -/
@[blueprint "uni:order-mul-eq-zero-gen"
  (statement := /-- The generator of O4 at two interfaces: the introduction of
    $\mathrm{Eq}(y,\underline0)$ in the context
    $\mathrm{Eq}(\mathsf{Mul}(x,y),\underline0)\Rightarrow\mathrm{Eq}(x,\underline0)$ from,
    for every sequent of $\mathrm{pad}(y)\doteq\underline0$, the paddings of $\pi_x,\pi_y$
    followed by the generator of the deduction theorem applied to the erased generator of
    O4 at the padded operands; then a weakening that exchanges the two succedent
    formulas. -/)]
def mulEqZero.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') (Bz : ℕ)
    (πx πy : PTK.Derivation V) : PTK.Derivation V :=
  weakenLe.gen
    [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)]
    [eqFormula y (Interface.const Bz 0 : Interface V Bz),
      eqFormula x (Interface.const Bz 0 : Interface V Bz)]
    [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)]
    [eqFormula x (Interface.const Bz 0 : Interface V Bz),
      eqFormula y (Interface.const Bz 0 : Interface V Bz)]
    (eqFormulaOfEqSeqsCtx.gen y (Interface.const Bz 0 : Interface V Bz)
      [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)]
      [eqFormula x (Interface.const Bz 0 : Interface V Bz)]
      fun S => chainFin.gen 2
        (pairN (canSeqPad.gen x (max B B') πx) (canSeqPad.gen y (max B B') πy))
        (addCtxGenN
          [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)]
          [eqFormula x (Interface.const Bz 0 : Interface V Bz)]
          ([(resize x (max B B')).nzSeq] ++
            (A.toArithTemplates.mulOf (resize x (max B B')) (resize y (max B B')) ≐
              Interface.const (2 * max B B') 0))
          (mulEqZeroHyp.gen x (max B B') (A.toArithTemplates.mulPad x y) Bz
            [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)]
            πx)
          [(resize x (max B B')).canSeq, (resize y (max B B')).canSeq]
          (lookupGen (resize y (max B B') ≐ Interface.const (max B B') 0)
            (eraseAssign.gen 2 (max B B') (pairN (resize x (max B B')) (resize y (max B B')))
              (resize x (max B B')).sign (A.mulEqZeroGen (max B B'))) S)))

/-- `Cert.Order.derives_mulEqZero` with the generator named. -/
@[blueprint "uni:order-mul-eq-zero"
  (statement := /-- \emph{O4 at two interfaces, as a generator.} Under the hypotheses of the
    library statement, with $\pi_x,\pi_y$ realizing the canonicality of $x$ and $y$, the
    generator realizes
    \[ \mathsf{PTK}[D,\ 2\varepsilon(c_0,R)]\vdash_{\mathcal H}
       \mathrm{Eq}(\mathsf{Mul}(x,y),\underline0)\Rightarrow
       \mathrm{Eq}(x,\underline0),\ \mathrm{Eq}(y,\underline0). \] -/)]
theorem realizes_mulEqZero [DecidableEq V] {hyps : Set (Sequent V)} (x : Interface V B)
    (y : Interface V B') (Bz : ℕ) (hB : 1 ≤ max B B') (hBz : Bz ≤ max B B') {R e D : ℕ}
    {πx πy : PTK.Derivation V} (hx : x.size ≤ R) (hy : y.size ≤ R)
    (hus : (A.toArithTemplates.mulPad x y).size ≤ R)
    (hz : (Interface.const Bz 0 : Interface V Bz).size ≤ R) (hex : x.depth ≤ e)
    (hey : y.depth ≤ e) (hu : (A.toArithTemplates.mulPad x y).depth ≤ e) (he : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) (heD : e + 4 ≤ D) (hcx : PTK.Realizes πx hyps D R x.canSeq)
    (hcy : PTK.Realizes πy hyps D R y.canSeq) :
    PTK.Realizes (mulEqZero.gen A x y Bz πx πy) hyps D (2 * eqSize A.c₀ R)
      ([eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)] ⟹
        [eqFormula x (Interface.const Bz 0 : Interface V Bz),
          eqFormula y (Interface.const Bz 0 : Interface V Bz)]) := by
  have hwx := x.width_lt_size
  have hwy := y.width_lt_size
  have hW : max B B' ≤ R := by omega
  obtain ⟨hpas, hpad, hpac⟩ := realizes_pad_facts x (le_max_left B B') hW hx hex he (by omega)
    hcx
  obtain ⟨hpbs, hpbd, hpbc⟩ := realizes_pad_facts y (le_max_right B B') hW hy hey he (by omega)
    hcy
  have hzd' := ((x.pad (le_max_left B B')).depth_le_iff e).1 hpad
  have hxss := size_sign_le x
  /-- Sizes and depths of the context. -/
  have hzd := EncSize.depth_const_le (V := V) Bz 0
  have hEu : (eqFormula (A.toArithTemplates.mulPad x y)
      (Interface.const Bz 0 : Interface V Bz)).size ≤ 3 * (2 * R + 1) ^ 2 :=
    (size_eqFormula_le _ _).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
  have hEx : (eqFormula x (Interface.const Bz 0 : Interface V Bz)).size ≤
      3 * (2 * R + 1) ^ 2 :=
    (size_eqFormula_le _ _).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
  have hEud : (eqFormula (A.toArithTemplates.mulPad x y)
      (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hExd : (eqFormula x (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hEyd : (eqFormula y (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hΓs : sizeList [eqFormula (A.toArithTemplates.mulPad x y)
        (Interface.const Bz 0 : Interface V Bz)] +
      sizeList [eqFormula x (Interface.const Bz 0 : Interface V Bz)] ≤ ctxSize R := by
    unfold ctxSize
    seq_arith
  have hΓd : depthList [eqFormula (A.toArithTemplates.mulPad x y)
      (Interface.const Bz 0 : Interface V Bz)] ≤ D := by
    seq_arith
  have hΔd : depthList [eqFormula x (Interface.const Bz 0 : Interface V Bz)] ≤ D := by
    seq_arith
  have hctx : Sequent.depth ([eqFormula (A.toArithTemplates.mulPad x y)
      (Interface.const Bz 0 : Interface V Bz)] ⟹
      [eqFormula x (Interface.const Bz 0 : Interface V Bz)]) ≤ D := by
    seq_arith
  have h61 : 61 * ((A.toArithTemplates.mulPad x y).size +
      (Interface.const Bz 0 : Interface V Bz).size + 1) ^ 2 ≤ 61 * (2 * R + 1) ^ 2 :=
    Nat.mul_le_mul_left 61 (Nat.pow_le_pow_left (by omega) 2)
  have hms := sizeList_mags_le (x.pad (le_max_left B B'))
  have hmd := depthList_mags_le (x.pad (le_max_left B B'))
  /-- ``$x\ne0$ or $x=0$''. -/
  have hnz : PTK.Realizes (zeroOrMags.gen x Bz (resize x (max B B')).mags πx) hyps D
      (2 * R * (44 * R + 31))
      ([] ⟹ eqFormula x (Interface.const Bz 0 : Interface V Bz) ::
        (x.pad (le_max_left B B')).mags) :=
    (realizes_eqFormula_zero_or_mags x Bz (mags_subset_pad x _) (L := 2 * R) hx hz (by omega)
      hcx (by omega) hExd).mono_bounds le_rfl (Nat.mul_le_mul_left _ (by omega))
  /-- The deduction theorem at the instance of the law O4, for every sequent of
  $\mathrm{pad}(y)\doteq\underline0$. -/
  have step : ∀ S ∈ (y.pad (le_max_right B B') ≐ Interface.const (max B B') 0),
      PTK.Realizes _ hyps D (lawSize A.c₀ R * (hypSize R + 2 + ctxSize R))
        (S.addCtx
          [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)]
          [eqFormula x (Interface.const Bz 0 : Interface V Bz)]) := fun S hS => by
    have key := realizes_law_ctx (hyps := hyps) (A.mulEqZeroLaw_realized (max B B') hB)
      ([(ArithVar.input 0).nzSeq] ++
        (A.toArithTemplates.mulOf (ArithVar.input 0) (ArithVar.input 1) ≐
          Interface.const (2 * max B B') 0)) (List.append_assoc _ _ _)
      ![x.pad (le_max_left B B'), y.pad (le_max_right B B')]
      (pairN (resize x (max B B')) (resize y (max B B'))) (pairN_fin2 _ _)
      (resize x (max B B')).sign (M := 2 * R) (Fin.forall_fin_two.2 ⟨hpas, hpbs⟩) (by omega)
      (Fin.forall_fin_two.2 ⟨hpad, hpbd⟩) (by change x.sign.size ≤ _; omega) hzd'.1 hD
      (Ps := resize y (max B B') ≐ Interface.const (max B B') 0) (by
        simp only [Law.subst, ArithTemplates.mulEqZeroLaw, Interface.eqSeqs_subst,
          ArithVar.input_subst_assign, Interface.subst_const, Matrix.cons_val_one]
        rfl) hS (Γ := [eqFormula (A.toArithTemplates.mulPad x y)
          (Interface.const Bz 0 : Interface V Bz)])
      (Δ := [eqFormula x (Interface.const Bz 0 : Interface V Bz)]) hΓd hΔd
      (Ds := [(resize x (max B B')).nzSeq] ++
          (A.toArithTemplates.mulOf (resize x (max B B')) (resize y (max B B')) ≐
            Interface.const (2 * max B B') 0)) (by
        intro T hT
        simp only [List.map_append, List.map_cons, List.map_nil, Interface.nzSeq_subst,
          Interface.eqSeqs_subst, ArithTemplates.subst_mulOf, Interface.subst_const,
          ArithVar.input_subst_assign, Matrix.cons_val_zero, Matrix.cons_val_one] at hT
        exact hT)
      (ρs := mulEqZeroHyp.gen x (max B B') (A.toArithTemplates.mulPad x y) Bz
          [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)] πx)
      (t := hypSize R) (by
        intro T hT
        rcases List.mem_append.1 hT with hT | hT
        · rw [List.mem_singleton] at hT
          subst hT
          refine ((hnz.weaken_le
            (Γ' := [eqFormula (A.toArithTemplates.mulPad x y)
              (Interface.const Bz 0 : Interface V Bz)])
            (Δ' := (x.pad (le_max_left B B')).mags ++
              [eqFormula x (Interface.const Bz 0 : Interface V Bz)])
            (L := ctxSize R + 2 * R + 1) (List.nil_subset _)
            (List.cons_subset.2 ⟨by simp, List.subset_append_left _ _⟩) ?_ ?_).mono_hyps
            Set.subset_union_left).mono_bounds le_rfl ?_
          · seq_arith
          · seq_arith
          · unfold hypSize
            omega
        · obtain ⟨F, G, rfl, -, -⟩ := exists_of_mem_eqSeqs hT
          exact (realizes_eqSeqs_ctx (A.toArithTemplates.mulPad x y)
            (Interface.const Bz 0 : Interface V Bz)
            (A.toArithTemplates.mulOf (x.pad (le_max_left B B')) (y.pad (le_max_right B B')))
            (Interface.const (2 * max B B') 0) rfl
            ((sign_const_zero _).trans (sign_const_zero _).symm) (fun _ => rfl)
            (fun i => (magAt_const_zero _ i).trans (magAt_const_zero _ i).symm) (by simp) hctx
            _ hT).mono_bounds le_rfl (by
              unfold hypSize
              omega))
      hpac hpbc
    exact key.mono_bounds le_rfl (law_ctx_size_le hW (by omega) (by omega))
  /-- Introduction of the equality formula $\mathrm{Eq}(y,\underline0)$, then exchange. -/
  have fin := realizes_eqFormula_of_eqSeqs_ctx y (Interface.const Bz 0 : Interface V Bz)
    (y.pad (le_max_right B B')) (Interface.const (max B B') 0) rfl
    ((sign_const_zero _).trans (sign_const_zero _).symm) (magAt_pad y _)
    (fun i => (magAt_const_zero _ i).trans (magAt_const_zero _ i).symm) (by omega) _ _ step
  have fin' := fin.mono_bounds (max_le le_rfl hEyd) (s' := eqSize A.c₀ R) (by
    unfold eqSize
    exact Nat.mul_le_mul (by omega) (by omega))
  have hs := fin'.size_le
  have hdp := fin'.depth_le
  refine (fin'.weaken_le (L := eqSize A.c₀ R) (List.Subset.refl _)
    (List.cons_subset.2 ⟨by simp, List.cons_subset.2 ⟨by simp, List.nil_subset _⟩⟩) ?_
    ?_).mono_bounds le_rfl (by omega)
  · seq_arith
  · seq_arith

example {hyps : Set (Sequent V)} :
    type_of% (@derives_mulEqZero.{u} V B B' hyps A.toArithPackage) :=
  fun x y Bz hB hBz R e D hx hy hus hz hex hey hu he hD heD hcx hcy => by
    classical
    obtain ⟨πx, hπx⟩ := hcx.exists_realizes
    obtain ⟨πy, hπy⟩ := hcy.exists_realizes
    exact (realizes_mulEqZero A x y Bz hB hBz hx hy hus hz hex hey hu he hD heD hπx
      hπy).derives

end Laws

/-! ### The encodings: one constant for the size, the depth and canonicality -/

open CertFO in
/-- `Cert.Order.exists_enc_bounds` for first-order expressions with full tables, with the
generator of the canonicality sequent named (`Can.canGen A c`, `Compile/CanB.lean`). -/
@[blueprint "uni:order-enc-bounds"
  (statement := /-- \emph{The three facts about an encoding, with one constant and a
    generator.} For every arithmetic package with law generators and every $c$ there is $Q$
    such that for every first-order expression $e$ with full tables, of operation depth
    $\le c$, and every $n\ge|e|$: the encoding $[\![e]\!]$ has size $\le Q\,n^Q$ and depth
    $\le3+c\,(d_0+2)$, and the generator of canonicality at depth $c$ realizes
    $\mathsf{PTK}[D(d_0,c),\ Q\,n^Q]\vdash\mathrm{Can}([\![e]\!])$. -/)]
theorem realizes_enc_bounds (A : ArithPackageGen) (c : ℕ) : ∃ Q : ℕ,
    ∀ (V : Type u) [DecidableEq V] (e : FExpr V) (n : ℕ), e.opDepth ≤ c → e.full = true →
      e.size ≤ n →
      (enc A.toArithTemplates e.toExpr).2.size ≤ Q * n ^ Q ∧
      (enc A.toArithTemplates e.toExpr).2.depth ≤ 3 + c * (A.d₀ + 2) ∧
      PTK.Realizes (Can.canGen A c e) (∅ : Set (Sequent V)) (compileDepth A.d₀ c) (Q * n ^ Q)
        (enc A.toArithTemplates e.toExpr).2.canSeq := by
  obtain ⟨Q₀, hQ₀⟩ := exists_enc_bounds A.toArithPackage c
  obtain ⟨K₁, hK₁⟩ := Realizes.canSeq_enc A c
  refine ⟨max Q₀ K₁, fun V _ e n he hf hn => ?_⟩
  have he' : e.toExpr.opDepth ≤ c := by rwa [FExpr.opDepth_toExpr]
  have hn' : e.toExpr.size ≤ n := by rwa [FExpr.size_toExpr]
  have hn1 : 1 ≤ n := (Expr.size_pos e.toExpr).trans_le hn'
  obtain ⟨h1, h2, -⟩ := hQ₀ V e.toExpr n he' hn'
  exact ⟨h1.trans (Can.poly_mono (le_max_left _ _) le_rfl hn1), h2,
    (hK₁ V e he hf).mono_bounds le_rfl (Can.poly_mono (le_max_right _ _) hn hn1)⟩

open CertFO in
example (A : ArithPackageGen) : type_of% (@exists_enc_bounds.{u} A.toArithPackage) := by
  intro c
  obtain ⟨Q, hQ⟩ := realizes_enc_bounds A c
  refine ⟨Q, fun V e n he hn => ?_⟩
  classical
  have h := hQ V (ofExpr e) n (by rwa [opDepth_ofExpr]) (FExpr.full_ofExpr e)
    (by rwa [size_ofExpr])
  rw [enc_toExpr_ofExpr] at h
  exact ⟨h.1, h.2.1, h.2.2.derives⟩

/-! ### The four axioms at first-order expressions -/

section Compile

open CertFO ArithImpl

variable (A : ArithPackageGen)

/-- The generator of `⟹ 0 ≤ a·a` at a first-order expression: `sqNonneg.gen` at the encoding at
depth `c` and the generator of its canonicality. -/
@[blueprint "uni:order-sq-gen"
  (statement := /-- The generator of the axiom $\Rightarrow0\le a\cdot a$ at a first-order
    expression $a$ and depth $c$: the generator of O1 at $[\![a]\!]_c$ with the lines of
    $\mathrm{Can}([\![a]\!])$ of the generator of canonicality at depth $c$. -/)]
def orderSq.gen [DecidableEq V] (c : ℕ) (a : FExpr V) : PTK.Derivation V :=
  sqNonneg.gen A (encNT A.toArithTemplates c a).2 (Can.canGen A c a)

/-- The generator of `0 ≤ a, 0 ≤ b ⟹ 0 ≤ a + b` at first-order expressions. -/
@[blueprint "uni:order-add-nonneg-gen-fo"
  (statement := /-- The generator of the axiom $0\le a,0\le b\Rightarrow0\le a+b$ at
    first-order expressions and depth $c$: the generator of O2 at $[\![a]\!]_c,[\![b]\!]_c$
    with the generators of their canonicality. -/)]
def orderAddNonneg.gen [DecidableEq V] (c : ℕ) (a b : FExpr V) : PTK.Derivation V :=
  addNonneg.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (Can.canGen A c a) (Can.canGen A c b)

/-- The generator of `0 ≤ a, 0 ≤ b, a + b = 0 ⟹ a = 0` at first-order expressions. -/
@[blueprint "uni:order-add-eq-zero-gen-fo"
  (statement := /-- The generator of the axiom $0\le a,0\le b,a+b=\underline0\Rightarrow
    a=\underline0$ at first-order expressions and depth $c$: the generator of O3 at
    $[\![a]\!]_c,[\![b]\!]_c$ and the width of $[\![\underline0]\!]$, with the generators of
    their canonicality. -/)]
def orderAddEqZero.gen [DecidableEq V] (c : ℕ) (a b : FExpr V) : PTK.Derivation V :=
  addEqZero.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (enc A.toArithTemplates (Expr.const 0 : Expr V)).1 (Can.canGen A c a) (Can.canGen A c b)

/-- The generator of `a · b = 0 ⟹ a = 0, b = 0` at first-order expressions. -/
@[blueprint "uni:order-mul-eq-zero-gen-fo"
  (statement := /-- The generator of the axiom $a\cdot b=\underline0\Rightarrow
    a=\underline0,b=\underline0$ at first-order expressions and depth $c$: the generator of
    O4 at $[\![a]\!]_c,[\![b]\!]_c$ and the width of $[\![\underline0]\!]$, with the generators
    of their canonicality. -/)]
def orderMulEqZero.gen [DecidableEq V] (c : ℕ) (a b : FExpr V) : PTK.Derivation V :=
  mulEqZero.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (enc A.toArithTemplates (Expr.const 0 : Expr V)).1 (Can.canGen A c a) (Can.canGen A c b)

/-- **The order axioms compile, with named generators** (`Cert.compile_order` at first-order
expressions with full tables). -/
@[blueprint "uni:order-compile-realized"
  (statement := /-- \emph{(O) compiles, with generators.} For every arithmetic package with law
    generators and every $c$ there is $K$ such that for all first-order expressions $a,b$ with
    full tables the generators of the four order axioms at depth $c$ realize their
    compilations with constant $K$ (depth $D(d_0,c)$, size $K\cdot\mathrm{cost}^K$, no
    hypotheses). -/)]
theorem compile_order_realized (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (a b : FExpr V),
    a.full = true → b.full = true →
    ((Axiom.sqNonneg a.toExpr).judgement.depth ≤ c →
      PTK.Realizes (orderSq.gen A c a) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.sqNonneg a.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.sqNonneg a.toExpr).judgement)) ∧
    ((Axiom.addNonneg a.toExpr b.toExpr).judgement.depth ≤ c →
      PTK.Realizes (orderAddNonneg.gen A c a b) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.addNonneg a.toExpr b.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.addNonneg a.toExpr b.toExpr).judgement)) ∧
    ((Axiom.addEqZero a.toExpr b.toExpr).judgement.depth ≤ c →
      PTK.Realizes (orderAddEqZero.gen A c a b) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.addEqZero a.toExpr b.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.addEqZero a.toExpr b.toExpr).judgement)) ∧
    ((Axiom.mulEqZero a.toExpr b.toExpr).judgement.depth ≤ c →
      PTK.Realizes (orderMulEqZero.gen A c a b) ∅ (compileDepth A.d₀ c)
        (K * (Axiom.mulEqZero a.toExpr b.toExpr).cost ^ K)
        (encJ A.toArithTemplates (Axiom.mulEqZero a.toExpr b.toExpr).judgement)) := by
  /-- Step 0 (constants), as in the library: $Q$ for the encodings (the library's constant
  for the sizes and depths, the generator's for canonicality), $K_2$ for $\beta$. -/
  obtain ⟨Q₀, hQ₀⟩ := exists_enc_bounds A.toArithPackage c
  obtain ⟨Q₁, hQ₁⟩ := realizes_enc_bounds A c
  obtain ⟨K₂, hK₂⟩ := polyBdd_bound A.c₀
  obtain ⟨hd1, hd2⟩ := depth_arith A.d₀ c
  set Q := max Q₀ Q₁ with hQdef
  have hE : ∀ (V : Type u) (e : Expr V) (n : ℕ), e.opDepth ≤ c → e.size ≤ n →
      (enc A.toArithTemplates e).2.size ≤ Q * n ^ Q ∧
        (enc A.toArithTemplates e).2.depth ≤ 3 + c * (A.d₀ + 2) := fun V e n he hn => by
    have hn1 : 1 ≤ n := (Expr.size_pos e).trans_le hn
    obtain ⟨h1, h2, -⟩ := hQ₀ V e n he hn
    exact ⟨h1.trans (Can.poly_mono (le_max_left _ _) le_rfl hn1), h2⟩
  have hF : ∀ (V : Type u) [DecidableEq V] (e : FExpr V) (n : ℕ), e.toExpr.opDepth ≤ c →
      e.full = true → e.toExpr.size ≤ n →
      PTK.Realizes (Can.canGen A c e) (∅ : Set (Sequent V)) (compileDepth A.d₀ c) (Q * n ^ Q)
        (enc A.toArithTemplates e.toExpr).2.canSeq := fun V _ e n he hf hn => by
    have hn1 : 1 ≤ n := (Expr.size_pos _).trans_le hn
    rw [FExpr.opDepth_toExpr] at he
    rw [FExpr.size_toExpr] at hn
    exact (hQ₁ V e n he hf hn).2.2.mono_bounds le_rfl
      (Can.poly_mono (le_max_right _ _) le_rfl hn1)
  refine ⟨K₂ * Q ^ K₂ + Q * K₂, fun V _ a b hfa hfb => ⟨?_, ?_, ?_, ?_⟩⟩
  · /-- Step 1 ($0\le a\cdot a$). -/
    intro hc
    obtain ⟨ha, hm⟩ := opDepth_of_sqNonneg hc
    obtain ⟨hsa, hsm⟩ := size_le_cost_sqNonneg a.toExpr
    have hn : 1 ≤ (Axiom.sqNonneg a.toExpr).cost := (Expr.size_pos _).trans_le hsa
    obtain ⟨ea, da⟩ := hE V _ _ ha hsa
    obtain ⟨-, dm⟩ := hE V (.mul a.toExpr a.toExpr) _ hm hsm
    have ca := hF V a _ ha hfa hsa
    have hw := (enc A.toArithTemplates a.toExpr).2.width_lt_size
    unfold orderSq.gen
    rw [encNT_eq _ c a (by rwa [← FExpr.opDepth_toExpr])]
    have key := realizes_sqNonneg A (enc A.toArithTemplates a.toExpr).2
      (one_le_enc_fst _ _) ea da dm (by omega) hd1 hd2 ca
    exact key.mono_bounds le_rfl (le_of_polyBdd hn
      ((le_bound A.c₀ _).1.trans (hK₂ _ (by omega))))
  · /-- Step 2 ($0\le a,\ 0\le b\Rightarrow0\le a+b$). -/
    intro hc
    obtain ⟨ha, hb, hm⟩ := opDepth_of_addNonneg hc
    obtain ⟨hsa, hsb, hsm⟩ := size_le_cost_addNonneg a.toExpr b.toExpr
    have hn : 1 ≤ (Axiom.addNonneg a.toExpr b.toExpr).cost := (Expr.size_pos _).trans_le hsa
    obtain ⟨ea, da⟩ := hE V _ _ ha hsa
    obtain ⟨eb, db⟩ := hE V _ _ hb hsb
    obtain ⟨-, dm⟩ := hE V (.add a.toExpr b.toExpr) _ hm hsm
    have ca := hF V a _ ha hfa hsa
    have cb := hF V b _ hb hfb hsb
    have hw := (enc A.toArithTemplates a.toExpr).2.width_lt_size
    unfold orderAddNonneg.gen
    rw [encNT_eq _ c a (by rwa [← FExpr.opDepth_toExpr]),
      encNT_eq _ c b (by rwa [← FExpr.opDepth_toExpr])]
    have key := realizes_addNonneg A (enc A.toArithTemplates a.toExpr).2
      (enc A.toArithTemplates b.toExpr).2 (le_max_of_le_left (one_le_enc_fst _ _)) ea eb da db
      dm (by omega) hd1 hd2 ca cb
    exact key.mono_bounds le_rfl (le_of_polyBdd hn
      ((le_bound A.c₀ _).2.1.trans (hK₂ _ (by omega))))
  · /-- Step 3 ($0\le a,\ 0\le b,\ a+b=\underline0\Rightarrow a=\underline0$). -/
    intro hc
    obtain ⟨ha, hb, hm, h0⟩ := opDepth_of_addEqZero hc
    obtain ⟨hsa, hsb, hsm, hs0⟩ := size_le_cost_addEqZero a.toExpr b.toExpr
    have hn : 1 ≤ (Axiom.addEqZero a.toExpr b.toExpr).cost := (Expr.size_pos _).trans_le hsa
    obtain ⟨ea, da⟩ := hE V _ _ ha hsa
    obtain ⟨eb, db⟩ := hE V _ _ hb hsb
    obtain ⟨em, dm⟩ := hE V (.add a.toExpr b.toExpr) _ hm hsm
    obtain ⟨e0, -⟩ := hE V (.const 0) _ h0 hs0
    have ca := hF V a _ ha hfa hsa
    have cb := hF V b _ hb hfb hsb
    have hw := (enc A.toArithTemplates a.toExpr).2.width_lt_size
    have h1a := one_le_enc_fst A.toArithTemplates a.toExpr
    unfold orderAddEqZero.gen
    rw [encNT_eq _ c a (by rwa [← FExpr.opDepth_toExpr]),
      encNT_eq _ c b (by rwa [← FExpr.opDepth_toExpr])]
    have key := realizes_addEqZero A (enc A.toArithTemplates a.toExpr).2
      (enc A.toArithTemplates b.toExpr).2 (enc A.toArithTemplates (Expr.const 0 : Expr V)).1
      (le_max_of_le_left h1a)
      (by
        rw [enc_zero_fst]
        exact le_max_of_le_left h1a)
      ea eb em e0 da db dm (by omega) hd1 hd2 ca cb
    exact key.mono_bounds le_rfl (le_of_polyBdd hn
      ((le_bound A.c₀ _).2.2.1.trans (hK₂ _ (by omega))))
  · /-- Step 4 ($a\cdot b=\underline0\Rightarrow a=\underline0,\ b=\underline0$). -/
    intro hc
    obtain ⟨ha, hb, hm, h0⟩ := opDepth_of_mulEqZero hc
    obtain ⟨hsa, hsb, hsm, hs0⟩ := size_le_cost_mulEqZero a.toExpr b.toExpr
    have hn : 1 ≤ (Axiom.mulEqZero a.toExpr b.toExpr).cost := (Expr.size_pos _).trans_le hsa
    obtain ⟨ea, da⟩ := hE V _ _ ha hsa
    obtain ⟨eb, db⟩ := hE V _ _ hb hsb
    obtain ⟨em, dm⟩ := hE V (.mul a.toExpr b.toExpr) _ hm hsm
    obtain ⟨e0, -⟩ := hE V (.const 0) _ h0 hs0
    have ca := hF V a _ ha hfa hsa
    have cb := hF V b _ hb hfb hsb
    have hw := (enc A.toArithTemplates a.toExpr).2.width_lt_size
    have h1a := one_le_enc_fst A.toArithTemplates a.toExpr
    unfold orderMulEqZero.gen
    rw [encNT_eq _ c a (by rwa [← FExpr.opDepth_toExpr]),
      encNT_eq _ c b (by rwa [← FExpr.opDepth_toExpr])]
    have key := realizes_mulEqZero A (enc A.toArithTemplates a.toExpr).2
      (enc A.toArithTemplates b.toExpr).2 (enc A.toArithTemplates (Expr.const 0 : Expr V)).1
      (le_max_of_le_left h1a)
      (by
        rw [enc_zero_fst]
        exact le_max_of_le_left h1a)
      ea eb em e0 da db dm (by omega) hd1 hd2 ca cb
    exact key.mono_bounds le_rfl (le_of_polyBdd hn
      ((le_bound A.c₀ _).2.2.2.trans (hK₂ _ (by omega))))

/-- **The order axioms compile, uniformly** (the end statement for the axiom generator): at
first-order axioms with full tables, the encodings at depth `c` (`encJN`), the constructed
package with law generators. -/
@[blueprint "uni:order-compile-fo"
  (statement := /-- \emph{(O) compiles, uniformly.} For every $c$ there is $K$ such that for
    all first-order expressions $a,b$ with full tables the generators of the four order
    axioms at depth $c$, for the constructed arithmetic package with law generators, realize
    the sequents $[\![J]\!]_c$ of the judgements $J$ of the raw axiom with depth $D(d_0,c)$
    and size $K\cdot\mathrm{cost}^K$, whenever $J$ has operation depth $\le c$. -/)]
theorem compile_order_fo (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (a b : FExpr V),
    a.full = true → b.full = true →
    ((FAxiom.sqNonneg a).judgement.depth ≤ c →
      PTK.Realizes (orderSq.gen arithPackageGen c a) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.sqNonneg a).cost ^ K) (encJN c (FAxiom.sqNonneg a).judgement)) ∧
    ((FAxiom.addNonneg a b).judgement.depth ≤ c →
      PTK.Realizes (orderAddNonneg.gen arithPackageGen c a b) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.addNonneg a b).cost ^ K) (encJN c (FAxiom.addNonneg a b).judgement)) ∧
    ((FAxiom.addEqZero a b).judgement.depth ≤ c →
      PTK.Realizes (orderAddEqZero.gen arithPackageGen c a b) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.addEqZero a b).cost ^ K) (encJN c (FAxiom.addEqZero a b).judgement)) ∧
    ((FAxiom.mulEqZero a b).judgement.depth ≤ c →
      PTK.Realizes (orderMulEqZero.gen arithPackageGen c a b) ∅ (compileDepth arithPackage.d₀ c)
        (K * (FAxiom.mulEqZero a b).cost ^ K) (encJN c (FAxiom.mulEqZero a b).judgement)) := by
  obtain ⟨K, hK⟩ := compile_order_realized arithPackageGen c
  refine ⟨K, fun V _ a b hfa hfb => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hK V a b hfa hfb
  have hT : Tpl = arithPackageGen.toArithTemplates := tpl_eq.trans arithPackageGen_templates.symm
  /-- The translated judgement, cost and depth of a raw axiom, for the four kinds. -/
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
    fun hc => key _ _ rfl rfl hc h₃, fun hc => key _ _ rfl rfl hc h₄⟩

/-- The library's form: the translated order axioms compile, for the constructed arithmetic
package; the derivations are the ones of the generators. -/
@[blueprint "uni:order-compile-fo-axiom"
  (statement := /-- For every $c$ there is $K$ such that the four order axioms at first-order
    expressions with full tables, translated to the certified calculus, compile with constant
    $K$ for the constructed arithmetic package (the form of the library's Lemma). -/)]
theorem compile_order_fo_compiles (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V]
    (a b : FExpr V), a.full = true → b.full = true →
    AxiomCompiles arithPackage c K ((FAxiom.sqNonneg a).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.addNonneg a b).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.addEqZero a b).toAxiom rfl) ∧
    AxiomCompiles arithPackage c K ((FAxiom.mulEqZero a b).toAxiom rfl) := by
  obtain ⟨K, hK⟩ := compile_order_fo c
  refine ⟨K, fun V _ a b hfa hfb => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hK V a b hfa hfb
  have key : ∀ (f : FAxiom V) (hf : f.ok = true) {π : PTK.Derivation V},
      (f.judgement.depth ≤ c → PTK.Realizes π ∅ (compileDepth arithPackage.d₀ c)
        (K * f.cost ^ K) (encJN c f.judgement)) →
      AxiomCompiles arithPackage c K (f.toAxiom hf) := by
    intro f hf π h hc
    rw [FAxiom.judgement_toAxiom] at hc ⊢
    rw [FJudgement.depth_toJ] at hc
    rw [FAxiom.cost_toAxiom, ← tpl_eq, ← encJN_eq (k := c) hc]
    exact (h hc).derives
  exact ⟨key _ rfl h₁, key _ rfl h₂, key _ rfl h₃, key _ rfl h₄⟩

/-- `Cert.compile_order` recovered, for the package of a package with law generators, through
the first-order form `ofExpr` (full by construction; the same operation depths, sizes and
encodings). -/
example : type_of% (@compile_order.{u} A.toArithPackage) := by
  intro c
  obtain ⟨K, hK⟩ := compile_order_realized A c
  refine ⟨K, fun V a b => ?_⟩
  classical
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hK V (ofExpr a) (ofExpr b) (FExpr.full_ofExpr a)
    (FExpr.full_ofExpr b)
  have ea := enc_toExpr_ofExpr A.toArithTemplates a
  have eb := enc_toExpr_ofExpr A.toArithTemplates b
  have da : (ofExpr a).toExpr.opDepth = a.opDepth := by
    rw [FExpr.opDepth_toExpr, opDepth_ofExpr]
  have db : (ofExpr b).toExpr.opDepth = b.opDepth := by
    rw [FExpr.opDepth_toExpr, opDepth_ofExpr]
  have sa : (ofExpr a).toExpr.size = a.size := by rw [FExpr.size_toExpr, size_ofExpr]
  have sb : (ofExpr b).toExpr.size = b.size := by rw [FExpr.size_toExpr, size_ofExpr]
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;>
  · first
    | have h := h₁ (by
        simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
          da, db] using hc)
    | have h := h₂ (by
        simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
          da, db] using hc)
    | have h := h₃ (by
        simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
          da, db] using hc)
    | have h := h₄ (by
        simpa only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
          da, db] using hc)
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size, Expr.size, sa, sb, encJ, List.map_cons, List.map_nil,
      encAtom, enc] at h ⊢
    rw [ea] at h
    try rw [eb] at h
    exact h.derives

end Compile

end Order

end Cert

end TC0SubExp
