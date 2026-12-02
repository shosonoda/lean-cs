import TC0SubExp.Uniform.Compile.CongrA
import TC0SubExp.Uniform.Compile.EqualityCert
import TC0SubExp.Uniform.Compile.CanCert
import TC0SubExp.Uniform.Pilot.FormulaModel

/-!
# Certificates of the generators of the congruence, part A (stage U4, part Q3, `Congr`)

Every generator of `TC0SubExp/Uniform/Compile/CongrA.lean`, in its order, is polynomial-time in
every model for first-order certificates (`PolyTimeCertFOModel`, which has a machine instance),
in the form of `EqualityCert.lean`: one hypothesis per argument, an interface operand by its
width in unary, its sign bit and its list of magnitude bits; a family of interfaces over
`Fin m` by the lists `List.ofFn` of its sign bits and of its lists of magnitude bits (part F); a
family on numbers by its uncurried form; the erased templates of a package by the certificates
of their sign bits and magnitude bits as functions of the widths (hypotheses `hY`, discharged
for the constructed package in `CongrCertC.lean`).
-/

namespace TC0SubExp

open Formula ArithImpl

namespace Cert

namespace Congr

/-- The magnitude bit at a position, as a default read of the list of magnitude bits. -/
theorem magAt_eq_getD {X : Type} {B : ℕ} (y : Interface X B) (i : ℕ) :
    magAt y i = y.mags.getD i Formula.bot := by
  unfold magAt
  split_ifs with h
  · simp [Interface.mags, List.getD_eq_getElem?_getD, h]
  · simp [Interface.mags, List.getD_eq_getElem?_getD, h]

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-! ### Tools -/

/-- The sign bit of a substitution instance of an interface operand. -/
@[fun_prop, blueprint "uni:congr-subst-sign-poly-time"
  (statement := /-- The sign bit of $y\theta$ is polynomial-time in the sign bit of $y$ and the
    substitution (as a function of the input and the variable). -/)]
theorem subst_sign_polyTime {X : Type} [HasCode X] {B : α → ℕ}
    {y : (ξ : α) → Interface X (B ξ)} {θ : α → X → Formula W}
    (hy : PolyTime fun ξ => (y ξ).sign) (hθ : PolyTime fun p : α × X => θ p.1 p.2) :
    PolyTime fun ξ => ((y ξ).subst (θ ξ)).sign :=
  PolyTime.formulaSubst hθ hy

/-- The magnitude bits of a substitution instance of an interface operand. -/
@[fun_prop, blueprint "uni:congr-subst-mags-poly-time"
  (statement := /-- The list of the magnitude bits of $y\theta$ is polynomial-time in the list
    of the magnitude bits of $y$ and the substitution. -/)]
theorem subst_mags_polyTime {X : Type} [HasCode X] {B : α → ℕ}
    {y : (ξ : α) → Interface X (B ξ)} {θ : α → X → Formula W}
    (hy : PolyTime fun ξ => (y ξ).mags) (hθ : PolyTime fun p : α × X => θ p.1 p.2) :
    PolyTime fun ξ => ((y ξ).subst (θ ξ)).mags := by
  have hθ' : PolyTime fun q : (α × Formula X) × X => θ q.1.1 q.2 :=
    hθ.comp (PolyTime.prodMk (PolyTime.fst (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id'))
  have h : PolyTime fun ξ => (y ξ).mags.map (Formula.subst (θ ξ)) :=
    PolyTime.map (f := fun ξ (A : Formula X) => A.subst (θ ξ))
      (PolyTime.formulaSubst (θ := fun p : α × Formula X => θ p.1) hθ'
        (PolyTime.snd PolyTime.id')) hy
  exact h.congr fun ξ => by simp [Interface.mags, Interface.subst, List.map_ofFn,
    Function.comp_def]

@[fun_prop, blueprint "uni:congr-bit-at-poly-time"
  (statement := /-- The bit number $k$ of an interface operand is polynomial-time in its sign
    bit, its list of magnitude bits and $k$. -/)]
theorem bitAt_polyTime {X : Type} [HasCode X] {B : α → ℕ} {y : (ξ : α) → Interface X (B ξ)}
    {k : α → ℕ} (hs : PolyTime fun ξ => (y ξ).sign) (hm : PolyTime fun ξ => (y ξ).mags)
    (hk : PolyTime k) : PolyTime fun ξ => bitAt (y ξ) (k ξ) := by
  have h : PolyTime fun ξ =>
      if k ξ = 0 then (y ξ).sign else (y ξ).mags.getD (k ξ - 1) .bot := by
    refine PolyTime.ite ?_ hs (PolyTime.getD hm (by fun_prop) (by fun_prop))
    have : PolyTime fun ξ => decide (k ξ < 1) := by fun_prop
    exact this.congr fun ξ => by simp
  exact h.congr fun ξ => by simp [bitAt, magAt_eq_getD]

/-- The decoding of a family of interfaces on numbers, as a function of the input and the
variable. -/
@[blueprint "uni:congr-decode-pair-poly-time"
  (statement := /-- The decoding substitution of a family of interfaces on numbers, as a
    function of the input and the variable, is polynomial-time in the number of inputs, the
    width and the family (uncurried). -/)]
theorem decodeN_pair_polyTime {m U : α → ℕ} {XN : (ξ : α) → ℕ → Interface W (U ξ)}
    (hm : PolyTime m) (hU : PolyTime U) (hs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hmags : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags) :
    PolyTime fun p : α × ℕ => decodeN (m p.1) (U p.1) (XN p.1) .bot p.2 := by
  have c : PolyTime fun q : (α × ℕ) × ℕ => (q.1.1, q.2) :=
    PolyTime.prodMk (PolyTime.fst (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
  exact decodeN_polyTime (xs := fun (p : α × ℕ) t => XN p.1 t) (by fun_prop) (by fun_prop)
    (hs.comp c) (hmags.comp c) (by fun_prop) (by fun_prop)

/-! ### Resizing and equality formulas as succedents -/

section Basic

variable [DecidableEq W]

variable {B B' B'' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)}
  {y : (ξ : α) → Interface W (B' ξ)} {z : (ξ : α) → Interface W (B'' ξ)}
  {E F G : α → Formula W} {Γ : α → List (Formula W)} {π π₁ π₂ : α → PTK.Derivation W}
  {U k : α → ℕ}

@[fun_prop] theorem resizeSelf.gen_polyTime (hB : PolyTime B) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags) :
    PolyTime fun ξ => resizeSelf.gen (x ξ) (U ξ) := by
  have hrs : PolyTime fun ξ => (resize (x ξ) (U ξ)).sign := resize_sign_polyTime hxs
  have hrm : PolyTime fun ξ => (resize (x ξ) (U ξ)).mags := resize_mags_polyTime hxm hU
  unfold resizeSelf.gen
  fun_prop

omit [DecidableEq W] in
@[fun_prop] theorem derivesOfMem.gen_polyTime (hE : PolyTime E) (hΓ : PolyTime Γ) :
    PolyTime fun ξ => derivesOfMem.gen (E ξ) (Γ ξ) := by
  unfold derivesOfMem.gen
  fun_prop

omit [DecidableEq W] in
@[fun_prop] theorem cutCtx.gen_polyTime (hE : PolyTime E) (hF : PolyTime F) (hG : PolyTime G)
    (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun ξ => cutCtx.gen (E ξ) (F ξ) (G ξ) (Γ ξ) (π₁ ξ) (π₂ ξ) := by
  unfold cutCtx.gen
  fun_prop

omit [DecidableEq W] in
@[fun_prop] theorem mpCtx.gen_polyTime (hE : PolyTime E) (hF : PolyTime F)
    (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun ξ => mpCtx.gen (E ξ) (F ξ) (Γ ξ) (π₁ ξ) (π₂ ξ) := by
  unfold mpCtx.gen
  fun_prop

@[fun_prop] theorem bitsOfEq.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hπ : PolyTime π) (hk : PolyTime k) :
    PolyTime fun ξ => bitsOfEq.gen (x ξ) (y ξ) (Γ ξ) (π ξ) (k ξ) := by
  have hc : PolyTime fun ξ => decide (k ξ = 0) := by
    have : PolyTime fun ξ => decide (k ξ < 1) := by fun_prop
    exact this.congr fun ξ => by simp
  unfold bitsOfEq.gen
  exact PolyTime.ite hc (by fun_prop) (by fun_prop)

@[fun_prop] theorem symmOf.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hπ : PolyTime π) :
    PolyTime fun ξ => symmOf.gen (x ξ) (y ξ) (Γ ξ) (π ξ) := by
  unfold symmOf.gen
  fun_prop

@[fun_prop] theorem transOf.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hB'' : PolyTime B'')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hzs : PolyTime fun ξ => (z ξ).sign) (hzm : PolyTime fun ξ => (z ξ).mags)
    (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun ξ => transOf.gen (x ξ) (y ξ) (z ξ) (Γ ξ) (π₁ ξ) (π₂ ξ) := by
  unfold transOf.gen
  fun_prop

end Basic

/-! ### Template congruence -/

section Template

variable [DecidableEq W] {m U Wd : α → ℕ} {XN XN' : (ξ : α) → ℕ → Interface W (U ξ)}
  {Γ : α → List (Formula W)} {ς : α → ℕ → PTK.Derivation W × PTK.Derivation W}

@[fun_prop] theorem bitsSubstCongr.gen_polyTime {C : α → Formula ℕ} (hm : PolyTime m)
    (hU : PolyTime U) (hXs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hXm : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags)
    (hXs' : PolyTime fun p : α × ℕ => (XN' p.1 p.2).sign)
    (hXm' : PolyTime fun p : α × ℕ => (XN' p.1 p.2).mags) (hΓ : PolyTime Γ)
    (hς : PolyTime fun p : α × ℕ => ς p.1 p.2) (hC : PolyTime C) :
    PolyTime fun ξ => bitsSubstCongr.gen (m ξ) (U ξ) (XN ξ) (XN' ξ) (Γ ξ) (ς ξ) (C ξ) := by
  unfold bitsSubstCongr.gen
  exact PTK.substCongrFlat.gen_polyTime (decodeN_pair_polyTime hm hU hXs hXm)
    (decodeN_pair_polyTime hm hU hXs' hXm') hΓ (PolyTime.fst hς) (PolyTime.snd hς) hC

@[fun_prop] theorem substCongrEq.gen_polyTime {yN : (ξ : α) → Interface ℕ (Wd ξ)}
    (hm : PolyTime m) (hU : PolyTime U) (hW : PolyTime Wd)
    (hys : PolyTime fun ξ => (yN ξ).sign) (hym : PolyTime fun ξ => (yN ξ).mags)
    (hXs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hXm : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags)
    (hXs' : PolyTime fun p : α × ℕ => (XN' p.1 p.2).sign)
    (hXm' : PolyTime fun p : α × ℕ => (XN' p.1 p.2).mags) (hΓ : PolyTime Γ)
    (hς : PolyTime fun p : α × ℕ => ς p.1 p.2) :
    PolyTime fun ξ => substCongrEq.gen (m ξ) (U ξ) (yN ξ) (XN ξ) (XN' ξ) (Γ ξ) (ς ξ) := by
  have hθ := decodeN_pair_polyTime hm hU hXs hXm
  have hθ' := decodeN_pair_polyTime hm hU hXs' hXm'
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have c : PolyTime fun q : (α × ℕ) × ℕ => (q.1.1, q.2) :=
    PolyTime.prodMk (PolyTime.fst (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
  have hb : PolyTime fun p : α × ℕ =>
      bitsSubstCongr.gen (m p.1) (U p.1) (XN p.1) (XN' p.1) (Γ p.1) (ς p.1)
        (magAt (yN p.1) p.2) :=
    bitsSubstCongr.gen_polyTime (XN := fun p => XN p.1) (XN' := fun p => XN' p.1)
      (ς := fun p => ς p.1) (by fun_prop) (by fun_prop) (hXs.comp c) (hXm.comp c) (hXs'.comp c)
      (hXm'.comp c) (by fun_prop) (hς.comp c) (magAt_polyTime (hym.comp f) n)
  unfold substCongrEq.gen
  exact PTK.eqFormulaIntro.gen_polyTime hW hW (subst_sign_polyTime hys hθ)
    (subst_mags_polyTime hym hθ) (subst_sign_polyTime hys hθ') (subst_mags_polyTime hym hθ')
    hΓ (PolyTime.const _)
    (PolyTime.fst (bitsSubstCongr.gen_polyTime hm hU hXs hXm hXs' hXm' hΓ hς hys))
    (PolyTime.snd (bitsSubstCongr.gen_polyTime hm hU hXs hXm hXs' hXm' hΓ hς hys))
    (PolyTime.fst hb) (PolyTime.snd hb)

end Template

/-! ### Families of operands over `Fin m` and pairs -/

section Fam

variable {γ : Type} [HasCode γ]

omit [HasCode W] in
/-- The widths of a family of interfaces of different widths, read at a number. -/
@[fun_prop, blueprint "uni:congr-fam-n-fst-poly-time"
  (statement := /-- If the list of the widths of $x_0,\dots,x_{m-1}$, the map $g$ and the index
    $n$ are polynomial-time, then so is the width of the extension of the family at $g(y)$,
    read at $n_y$. -/)]
theorem famN_fst_polyTime {m : α → ℕ} {Bs : (x : α) → Fin (m x) → ℕ}
    {xs : (ξ : α) → (t : Fin (m ξ)) → Interface W (Bs ξ t)} {g : γ → α} {n : γ → ℕ}
    (hB : PolyTime fun ξ => List.ofFn (Bs ξ)) (hg : PolyTime g) (hn : PolyTime n) :
    PolyTime fun y => (famN (xs (g y)) (n y)).1 := by
  have h := finExt_polyTime (f := fun ξ t => Bs ξ t) hB hg (PolyTime.const 0) hn
  refine h.congr fun y => ?_
  rw [famN, finExt_comp (fun p : Σ B : ℕ, Interface W B => p.1)]
  rfl

/-- The sign bit of the pair family on numbers. -/
@[fun_prop, blueprint "uni:congr-pair-n-sign-poly-time"
  (statement := /-- The sign bit of the value at $n$ of the pair family $(a,b)$ of interface
    operands of one width is polynomial-time. -/)]
theorem pairN_sign_polyTime {U : α → ℕ} {a b : (ξ : α) → Interface W (U ξ)} {n : α → ℕ}
    (has : PolyTime fun ξ => (a ξ).sign) (hbs : PolyTime fun ξ => (b ξ).sign)
    (hn : PolyTime n) : PolyTime fun ξ => (pairN (a ξ) (b ξ) (n ξ)).sign := by
  have hc : PolyTime fun ξ => decide (n ξ = 0) := by
    have : PolyTime fun ξ => decide (n ξ < 1) := by fun_prop
    exact this.congr fun ξ => by simp
  exact (PolyTime.ite hc has hbs).congr fun ξ => by unfold pairN; split_ifs <;> rfl

/-- The magnitude bits of the pair family on numbers. -/
@[fun_prop, blueprint "uni:congr-pair-n-mags-poly-time"
  (statement := /-- The same for the list of magnitude bits. -/)]
theorem pairN_mags_polyTime {U : α → ℕ} {a b : (ξ : α) → Interface W (U ξ)} {n : α → ℕ}
    (ham : PolyTime fun ξ => (a ξ).mags) (hbm : PolyTime fun ξ => (b ξ).mags)
    (hn : PolyTime n) : PolyTime fun ξ => (pairN (a ξ) (b ξ) (n ξ)).mags := by
  have hc : PolyTime fun ξ => decide (n ξ = 0) := by
    have : PolyTime fun ξ => decide (n ξ < 1) := by fun_prop
    exact this.congr fun ξ => by simp
  exact (PolyTime.ite hc ham hbm).congr fun ξ => by unfold pairN; split_ifs <;> rfl

variable [DecidableEq W] {m m' U : α → ℕ} {Bs : (ξ : α) → Fin (m ξ) → ℕ}
  {Bs' : (ξ : α) → Fin (m' ξ) → ℕ} {x : (ξ : α) → (t : Fin (m ξ)) → Interface W (Bs ξ t)}
  {x' : (ξ : α) → (t : Fin (m' ξ)) → Interface W (Bs' ξ t)} {Γ : α → List (Formula W)}
  {σ : α → ℕ → PTK.Derivation W}

@[fun_prop] theorem famPrem.gen_polyTime (hU : PolyTime U)
    (hB : PolyTime fun ξ => List.ofFn (Bs ξ)) (hB' : PolyTime fun ξ => List.ofFn (Bs' ξ))
    (hxs : PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun t => (x ξ t).mags)
    (hxs' : PolyTime fun ξ => List.ofFn fun t => (x' ξ t).sign)
    (hxm' : PolyTime fun ξ => List.ofFn fun t => (x' ξ t).mags)
    (hΓ : PolyTime Γ) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun p : α × ℕ => famPrem.gen (U p.1) (x p.1) (x' p.1) (Γ p.1) (σ p.1) p.2 := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have q : PolyTime fun p : α × ℕ => p.2 / (U p.1 + 1) := by fun_prop
  unfold famPrem.gen
  exact bitsOfEq.gen_polyTime (famN_fst_polyTime hB f q) (famN_fst_polyTime hB' f q)
    (famN_sign_polyTime hxs f q) (famN_mags_polyTime hxm f q) (famN_sign_polyTime hxs' f q)
    (famN_mags_polyTime hxm' f q) (by fun_prop) (famApp_polyTime hσ f q) (by fun_prop)

@[fun_prop] theorem substFamilyCongr.gen_polyTime {Wd : α → ℕ}
    {yN : (ξ : α) → Interface ℕ (Wd ξ)} (hm : PolyTime m) (hU : PolyTime U)
    (hW : PolyTime Wd) (hys : PolyTime fun ξ => (yN ξ).sign)
    (hym : PolyTime fun ξ => (yN ξ).mags)
    (hB : PolyTime fun ξ => List.ofFn (Bs ξ)) (hB' : PolyTime fun ξ => List.ofFn (Bs' ξ))
    (hxs : PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun t => (x ξ t).mags)
    (hxs' : PolyTime fun ξ => List.ofFn fun t => (x' ξ t).sign)
    (hxm' : PolyTime fun ξ => List.ofFn fun t => (x' ξ t).mags)
    (hΓ : PolyTime Γ) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => substFamilyCongr.gen (m ξ) (U ξ) (yN ξ) (x ξ) (x' ξ) (Γ ξ) (σ ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  unfold substFamilyCongr.gen
  exact substCongrEq.gen_polyTime hm hU hW hys hym (famR_sign_polyTime hxs f n)
    (famR_mags_polyTime hxm f (by fun_prop) n) (famR_sign_polyTime hxs' f n)
    (famR_mags_polyTime hxm' f (by fun_prop) n) hΓ
    (famPrem.gen_polyTime hU hB hB' hxs hxm hxs' hxm' hΓ hσ)

end Fam

section Pair

variable [DecidableEq W] {U B₁ B₂ B₁' B₂' : α → ℕ} {x₁ : (ξ : α) → Interface W (B₁ ξ)}
  {x₂ : (ξ : α) → Interface W (B₂ ξ)} {x₁' : (ξ : α) → Interface W (B₁' ξ)}
  {x₂' : (ξ : α) → Interface W (B₂' ξ)} {Γ : α → List (Formula W)}
  {π₁ π₂ : α → PTK.Derivation W}

@[fun_prop] theorem pairPrem.gen_polyTime (hU : PolyTime U) (hB₁ : PolyTime B₁)
    (hB₂ : PolyTime B₂) (hB₁' : PolyTime B₁') (hB₂' : PolyTime B₂')
    (hx₁s : PolyTime fun ξ => (x₁ ξ).sign) (hx₁m : PolyTime fun ξ => (x₁ ξ).mags)
    (hx₂s : PolyTime fun ξ => (x₂ ξ).sign) (hx₂m : PolyTime fun ξ => (x₂ ξ).mags)
    (hx₁s' : PolyTime fun ξ => (x₁' ξ).sign) (hx₁m' : PolyTime fun ξ => (x₁' ξ).mags)
    (hx₂s' : PolyTime fun ξ => (x₂' ξ).sign) (hx₂m' : PolyTime fun ξ => (x₂' ξ).mags)
    (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun p : α × ℕ =>
      pairPrem.gen (U p.1) (x₁ p.1) (x₂ p.1) (x₁' p.1) (x₂' p.1) (Γ p.1) (π₁ p.1) (π₂ p.1)
        p.2 := by
  have hc : PolyTime fun p : α × ℕ => decide (p.2 / (U p.1 + 1) = 0) := by
    have : PolyTime fun p : α × ℕ => decide (p.2 / (U p.1 + 1) < 1) := by fun_prop
    exact this.congr fun p => by simp
  unfold pairPrem.gen
  exact PolyTime.ite hc (by fun_prop) (by fun_prop)

@[fun_prop] theorem substPairCongr.gen_polyTime {Wd : α → ℕ}
    {yN : (ξ : α) → Interface ℕ (Wd ξ)} (hU : PolyTime U) (hW : PolyTime Wd)
    (hys : PolyTime fun ξ => (yN ξ).sign) (hym : PolyTime fun ξ => (yN ξ).mags)
    (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂) (hB₁' : PolyTime B₁') (hB₂' : PolyTime B₂')
    (hx₁s : PolyTime fun ξ => (x₁ ξ).sign) (hx₁m : PolyTime fun ξ => (x₁ ξ).mags)
    (hx₂s : PolyTime fun ξ => (x₂ ξ).sign) (hx₂m : PolyTime fun ξ => (x₂ ξ).mags)
    (hx₁s' : PolyTime fun ξ => (x₁' ξ).sign) (hx₁m' : PolyTime fun ξ => (x₁' ξ).mags)
    (hx₂s' : PolyTime fun ξ => (x₂' ξ).sign) (hx₂m' : PolyTime fun ξ => (x₂' ξ).mags)
    (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun ξ => substPairCongr.gen (U ξ) (yN ξ) (x₁ ξ) (x₂ ξ) (x₁' ξ) (x₂' ξ) (Γ ξ) (π₁ ξ)
      (π₂ ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have rs : ∀ {B : α → ℕ} {x : (ξ : α) → Interface W (B ξ)}, PolyTime (fun ξ => (x ξ).sign) →
      PolyTime fun p : α × ℕ => (resize (x p.1) (U p.1)).sign := fun h =>
    resize_sign_polyTime (h.comp f)
  have rm : ∀ {B : α → ℕ} {x : (ξ : α) → Interface W (B ξ)}, PolyTime (fun ξ => (x ξ).mags) →
      PolyTime fun p : α × ℕ => (resize (x p.1) (U p.1)).mags := fun h =>
    resize_mags_polyTime (h.comp f) (hU.comp f)
  unfold substPairCongr.gen
  exact substCongrEq.gen_polyTime (PolyTime.const 2) hU hW hys hym
    (pairN_sign_polyTime (rs hx₁s) (rs hx₂s) n) (pairN_mags_polyTime (rm hx₁m) (rm hx₂m) n)
    (pairN_sign_polyTime (rs hx₁s') (rs hx₂s') n) (pairN_mags_polyTime (rm hx₁m') (rm hx₂m') n)
    hΓ (pairPrem.gen_polyTime hU hB₁ hB₂ hB₁' hB₂' hx₁s hx₁m hx₂s hx₂m hx₁s' hx₁m' hx₂s' hx₂m'
      hΓ hπ₁ hπ₂)

end Pair

/-! ### The four templates of a package -/

section Templates

variable [DecidableEq W] (A : ArithPackage)

/-- The erased templates of `A` are polynomial-time in their widths (the hypothesis of the
certificates of the template congruences; discharged for the constructed package). -/
@[blueprint "uni:congr-templates-poly-time"
  (statement := /-- The sign bits and the lists of magnitude bits of the erased templates
    $\mathsf{Add}_U,\mathsf{Mul}_U,\mathsf{Sum}_{m,U},\mathsf{Prod}_{m,U}$ of a package are
    polynomial-time functions of $U$ (and $m$). -/)]
def TemplatesPolyTime : Prop :=
  (PolyTime fun U : ℕ => (eraseI (A.add U)).sign) ∧
    (PolyTime fun U : ℕ => (eraseI (A.add U)).mags) ∧
    (PolyTime fun U : ℕ => (eraseI (A.mul U)).sign) ∧
    (PolyTime fun U : ℕ => (eraseI (A.mul U)).mags) ∧
    (PolyTime fun p : ℕ × ℕ => (eraseI (A.sum p.1 p.2)).sign) ∧
    (PolyTime fun p : ℕ × ℕ => (eraseI (A.sum p.1 p.2)).mags) ∧
    (PolyTime fun p : ℕ × ℕ => (eraseI (A.prod p.1 p.2)).sign) ∧
    PolyTime fun p : ℕ × ℕ => (eraseI (A.prod p.1 p.2)).mags

variable {A} {U B₁ B₂ B₁' B₂' : α → ℕ} {x₁ : (ξ : α) → Interface W (B₁ ξ)}
  {x₂ : (ξ : α) → Interface W (B₂ ξ)} {x₁' : (ξ : α) → Interface W (B₁' ξ)}
  {x₂' : (ξ : α) → Interface W (B₂' ξ)} {Γ : α → List (Formula W)}
  {π₁ π₂ : α → PTK.Derivation W}

@[fun_prop] theorem addOfCongr.gen_polyTime (hA : TemplatesPolyTime A) (hU : PolyTime U)
    (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂) (hB₁' : PolyTime B₁') (hB₂' : PolyTime B₂')
    (hx₁s : PolyTime fun ξ => (x₁ ξ).sign) (hx₁m : PolyTime fun ξ => (x₁ ξ).mags)
    (hx₂s : PolyTime fun ξ => (x₂ ξ).sign) (hx₂m : PolyTime fun ξ => (x₂ ξ).mags)
    (hx₁s' : PolyTime fun ξ => (x₁' ξ).sign) (hx₁m' : PolyTime fun ξ => (x₁' ξ).mags)
    (hx₂s' : PolyTime fun ξ => (x₂' ξ).sign) (hx₂m' : PolyTime fun ξ => (x₂' ξ).mags)
    (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun ξ => addOfCongr.gen A (U ξ) (x₁ ξ) (x₂ ξ) (x₁' ξ) (x₂' ξ) (Γ ξ) (π₁ ξ)
      (π₂ ξ) := by
  unfold addOfCongr.gen
  exact substPairCongr.gen_polyTime hU (by fun_prop) (hA.1.comp hU) (hA.2.1.comp hU) hB₁ hB₂
    hB₁' hB₂' hx₁s hx₁m hx₂s hx₂m hx₁s' hx₁m' hx₂s' hx₂m' hΓ hπ₁ hπ₂

@[fun_prop] theorem mulOfCongr.gen_polyTime (hA : TemplatesPolyTime A) (hU : PolyTime U)
    (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂) (hB₁' : PolyTime B₁') (hB₂' : PolyTime B₂')
    (hx₁s : PolyTime fun ξ => (x₁ ξ).sign) (hx₁m : PolyTime fun ξ => (x₁ ξ).mags)
    (hx₂s : PolyTime fun ξ => (x₂ ξ).sign) (hx₂m : PolyTime fun ξ => (x₂ ξ).mags)
    (hx₁s' : PolyTime fun ξ => (x₁' ξ).sign) (hx₁m' : PolyTime fun ξ => (x₁' ξ).mags)
    (hx₂s' : PolyTime fun ξ => (x₂' ξ).sign) (hx₂m' : PolyTime fun ξ => (x₂' ξ).mags)
    (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun ξ => mulOfCongr.gen A (U ξ) (x₁ ξ) (x₂ ξ) (x₁' ξ) (x₂' ξ) (Γ ξ) (π₁ ξ)
      (π₂ ξ) := by
  unfold mulOfCongr.gen
  exact substPairCongr.gen_polyTime hU (by fun_prop) (hA.2.2.1.comp hU) (hA.2.2.2.1.comp hU)
    hB₁ hB₂ hB₁' hB₂' hx₁s hx₁m hx₂s hx₂m hx₁s' hx₁m' hx₂s' hx₂m' hΓ hπ₁ hπ₂

variable {m m' : α → ℕ} {Bs : (ξ : α) → Fin (m ξ) → ℕ} {Bs' : (ξ : α) → Fin (m' ξ) → ℕ}
  {x : (ξ : α) → (t : Fin (m ξ)) → Interface W (Bs ξ t)}
  {x' : (ξ : α) → (t : Fin (m' ξ)) → Interface W (Bs' ξ t)} {σ : α → ℕ → PTK.Derivation W}

@[fun_prop] theorem sumOfCongr.gen_polyTime (hA : TemplatesPolyTime A) (hm : PolyTime m)
    (hU : PolyTime U)
    (hB : PolyTime fun ξ => List.ofFn (Bs ξ)) (hB' : PolyTime fun ξ => List.ofFn (Bs' ξ))
    (hxs : PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun t => (x ξ t).mags)
    (hxs' : PolyTime fun ξ => List.ofFn fun t => (x' ξ t).sign)
    (hxm' : PolyTime fun ξ => List.ofFn fun t => (x' ξ t).mags)
    (hΓ : PolyTime Γ) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => sumOfCongr.gen A (m ξ) (U ξ) (x ξ) (x' ξ) (Γ ξ) (σ ξ) := by
  have hp : PolyTime fun ξ => (m ξ, U ξ) := PolyTime.prodMk hm hU
  unfold sumOfCongr.gen
  exact substFamilyCongr.gen_polyTime hm hU (by fun_prop) (hA.2.2.2.2.1.comp hp)
    (hA.2.2.2.2.2.1.comp hp) hB hB' hxs hxm hxs' hxm' hΓ hσ

@[fun_prop] theorem prodOfCongr.gen_polyTime (hA : TemplatesPolyTime A) (hm : PolyTime m)
    (hU : PolyTime U)
    (hB : PolyTime fun ξ => List.ofFn (Bs ξ)) (hB' : PolyTime fun ξ => List.ofFn (Bs' ξ))
    (hxs : PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun t => (x ξ t).mags)
    (hxs' : PolyTime fun ξ => List.ofFn fun t => (x' ξ t).sign)
    (hxm' : PolyTime fun ξ => List.ofFn fun t => (x' ξ t).mags)
    (hΓ : PolyTime Γ) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => prodOfCongr.gen A (m ξ) (U ξ) (x ξ) (x' ξ) (Γ ξ) (σ ξ) := by
  have hp : PolyTime fun ξ => (m ξ, U ξ) := PolyTime.prodMk hm hU
  unfold prodOfCongr.gen
  exact substFamilyCongr.gen_polyTime hm hU (by fun_prop) (hA.2.2.2.2.2.2.1.comp hp)
    (hA.2.2.2.2.2.2.2.comp hp) hB hB' hxs hxm hxs' hxm' hΓ hσ

end Templates

end Congr

end Cert

end TC0SubExp
