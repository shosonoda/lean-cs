import TC0SubExp.Uniform.Compile.CongrCertC

/-!
# Certificates of the generators of the congruence of lists (stage U4, part Q4, `cong6`)

The six generators that `CongrCertC.lean` left: `{sum,prod}ListCongr.gen`,
`{sum,prod}ListResize.gen` of `CongrC.lean` and `congr{Sum,Prod}Gen` of `CongrD.lean`, in the
form of `CongrCertA.lean`. A list of interface operands `l` is read by its three component
lists `(l ξ).map Sigma.fst`, `(l ξ).map (·.2.sign)`, `(l ξ).map (·.2.mags)`; for the lists of
encodings `(es ξ).map (encNT A.T c)` these are polynomial-time by `EncPolyTime` (as in
`EncPolyTime.operands`). The relative hypotheses are those of `CongrCertC.lean`, with the
erased padding-law generators of `Sum` and `Prod`; the end statement discharges all of them
for the constructed package.
-/

namespace TC0SubExp

open Formula ArithImpl CertFO

namespace Cert

namespace Congr

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-! ### The families of a list of operands -/

section Lists

variable {l : α → List (Σ B : ℕ, Interface W B)}

omit [PolyTimeCertFOModel] [HasCode α] [HasCode W] in
/-- The family of positions of a list, read through a function, is the mapped list. -/
@[blueprint "uni:congr-ofFn-get-map"
  (statement := /-- $[f(L_t)]_{t<|L|}=\mathrm{map}\ f\ L$. -/)]
theorem ofFn_get_map {X β : Type} (L : List (Σ B : ℕ, Interface X B))
    (f : (Σ B : ℕ, Interface X B) → β) :
    List.ofFn (fun t : Fin L.length => f (L.get t)) = L.map f :=
  List.ext_getElem (by simp) fun i _ _ => by simp

omit [HasCode W] in
/-- The length of a list of operands. -/
@[blueprint "uni:congr-list-length-poly-time"
  (statement := /-- The length of a list of interface operands is polynomial-time if the list
    of their widths is. -/)]
theorem list_length_polyTime (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst) :
    PolyTime fun ξ => (l ξ).length :=
  (show PolyTime fun ξ => ((l ξ).map Sigma.fst).length by fun_prop).congr fun _ =>
    List.length_map _

omit [HasCode W] in
/-- The common width of a list of operands. -/
@[blueprint "uni:congr-list-maxwidth-poly-time"
  (statement := /-- The common width $\max(1,\max_i B_i)$ of a list of interface operands is
    polynomial-time if the list of their widths is. -/)]
theorem list_maxWidth_polyTime (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst) :
    PolyTime fun ξ => maxWidth (l ξ) := by
  have h : PolyTime fun ξ => max 1 (listMax ((l ξ).map Sigma.fst)) := by fun_prop
  exact h.congr fun ξ => (maxWidth_eq_listMax _).symm

omit [HasCode W] in
omit [HasCode W] in
/-- The widths of the family of a list. -/
@[blueprint "uni:congr-list-widths-poly-time"
  (statement := /-- The widths of the family of positions of a list of operands. -/)]
theorem list_widths_polyTime (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst) :
    PolyTime fun ξ => List.ofFn fun t : Fin (l ξ).length => ((l ξ).get t).1 :=
  h1.congr fun ξ => (ofFn_get_map (l ξ) Sigma.fst).symm

/-- The sign bits of the family of a list. -/
@[blueprint "uni:congr-list-signs-poly-time"
  (statement := /-- The sign bits of the family of positions of a list of operands. -/)]
theorem list_signs_polyTime (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign) :
    PolyTime fun ξ => List.ofFn fun t : Fin (l ξ).length => ((l ξ).get t).2.sign :=
  h2.congr fun ξ => (ofFn_get_map (l ξ) fun p => p.2.sign).symm

/-- The magnitude bits of the family of a list. -/
@[blueprint "uni:congr-list-mags-poly-time"
  (statement := /-- The magnitude bits of the family of positions of a list of operands. -/)]
theorem list_mags_polyTime (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) :
    PolyTime fun ξ => List.ofFn fun t : Fin (l ξ).length => ((l ξ).get t).2.mags :=
  h3.congr fun ξ => (ofFn_get_map (l ξ) fun p => p.2.mags).symm

end Lists

/-! ### The congruence of two lists -/

section SumList

variable [DecidableEq W] (A : ArithPackageGen) (hA : TemplatesPolyTime A.toArithPackage)
  (hpad : ∀ {m Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime m → PolyTime Wd → PolyTime U →
    PolyTime fun ξ => A.sumPaddingGen (m ξ) (Wd ξ) (U ξ) (h ξ))
  {l l' : α → List (Σ B : ℕ, Interface W B)} {Γ : α → List (Formula W)}
  {τ τ' σ : α → ℕ → PTK.Derivation W}
include hA hpad

/-- Certificate of `sumListCongr.gen`. -/
@[fun_prop, blueprint "uni:congr-sumof-list-congr-gen-poly-time"
  (statement := /-- The generator of the congruence of $\mathsf{Sum}$ for two lists of
    operands is polynomial-time in the widths, sign bits and magnitude bits of the two lists,
    the antecedent and the realizers at the positions, relative to the certificates of the
    templates and of the padding law of $\mathsf{Sum}$. -/)]
theorem sumListCongr.gen_polyTime (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags)
    (h1' : PolyTime fun ξ => (l' ξ).map Sigma.fst)
    (h2' : PolyTime fun ξ => (l' ξ).map fun p => p.2.sign)
    (h3' : PolyTime fun ξ => (l' ξ).map fun p => p.2.mags) (hΓ : PolyTime Γ)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) (hτ' : PolyTime fun p : α × ℕ => τ' p.1 p.2)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => sumListCongr.gen A (l ξ) (l' ξ) (Γ ξ) (τ ξ) (τ' ξ) (σ ξ) := by
  have hm := list_length_polyTime h1
  have hm' := list_length_polyTime h1'
  have hW := list_maxWidth_polyTime h1
  have hW' := list_maxWidth_polyTime h1'
  have hU : PolyTime fun ξ => max (maxWidth (l ξ)) (maxWidth (l' ξ)) := by fun_prop
  have hB := list_widths_polyTime h1
  have hB' := list_widths_polyTime h1'
  have hxs := list_signs_polyTime h2
  have hxm := list_mags_polyTime h3
  have hxs' := list_signs_polyTime h2'
  have hxm' := list_mags_polyTime h3'
  have hZs := sumOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hZm := sumOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hXs := sumOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hXm := sumOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hXs' := sumOf_sign_polyTime (x := fun ξ t => ((l' ξ).get t).2) hA hm' hU hxs' hxm'
  have hXm' := sumOf_mags_polyTime (x := fun ξ t => ((l' ξ).get t).2) hA hm' hU hxs' hxm'
  have hZs' := sumOf_sign_polyTime (x := fun ξ t => ((l' ξ).get t).2) hA hm' hW' hxs' hxm'
  have hZm' := sumOf_mags_polyTime (x := fun ξ t => ((l' ξ).get t).2) hA hm' hW' hxs' hxm'
  unfold sumListCongr.gen
  exact bridge.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    hZs hZm hXs hXm hXs' hXm' hZs' hZm' hΓ
    (sumOfResize.gen_polyTime A hA (hpad hm hW hU) hm hW hU hxs hxm hτ)
    (sumOfCongr.gen_polyTime hA hm hU hB hB' hxs hxm hxs' hxm' hΓ hσ)
    (sumOfResize.gen_polyTime A hA (hpad hm' hW' hU) hm' hW' hU hxs' hxm' hτ')

/-- Certificate of `sumListResize.gen`. -/
@[fun_prop, blueprint "uni:congr-sumof-list-resize-gen-poly-time"
  (statement := /-- The generator of $\mathsf{Sum}$ of a list at a larger width $U$ is
    polynomial-time in the components of the list, $U$ and the realizers at the positions. -/)]
theorem sumListResize.gen_polyTime {U : α → ℕ} {hWU : ∀ ξ, maxWidth (l ξ) ≤ U ξ}
    (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hU : PolyTime U)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) :
    PolyTime fun ξ => sumListResize.gen A (l ξ) (hWU ξ) (τ ξ) := by
  have hm := list_length_polyTime h1
  have hW := list_maxWidth_polyTime h1
  have hxs := list_signs_polyTime h2
  have hxm := list_mags_polyTime h3
  have hZs := sumOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hZm := sumOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hXs := sumOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hXm := sumOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  unfold sumListResize.gen
  exact symmOf.gen_polyTime (by fun_prop) (by fun_prop) hXs hXm hZs hZm (PolyTime.const _)
    (sumOfResize.gen_polyTime A hA (hpad hm hW hU) hm hW hU hxs hxm hτ)

end SumList

section ProdList

variable [DecidableEq W] (A : ArithPackageGen) (hA : TemplatesPolyTime A.toArithPackage)
  (hpad : ∀ {m Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime m → PolyTime Wd → PolyTime U →
    PolyTime fun ξ => A.prodPaddingGen (m ξ) (Wd ξ) (U ξ) (h ξ))
  {l l' : α → List (Σ B : ℕ, Interface W B)} {Γ : α → List (Formula W)}
  {τ τ' σ : α → ℕ → PTK.Derivation W}
include hA hpad

/-- Certificate of `prodListCongr.gen`. -/
@[fun_prop, blueprint "uni:congr-prodof-list-congr-gen-poly-time"
  (statement := /-- The generator of the congruence of $\mathsf{Prod}$ for two lists of
    operands is polynomial-time in the widths, sign bits and magnitude bits of the two lists,
    the antecedent and the realizers at the positions, relative to the certificates of the
    templates and of the padding law of $\mathsf{Prod}$. -/)]
theorem prodListCongr.gen_polyTime (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags)
    (h1' : PolyTime fun ξ => (l' ξ).map Sigma.fst)
    (h2' : PolyTime fun ξ => (l' ξ).map fun p => p.2.sign)
    (h3' : PolyTime fun ξ => (l' ξ).map fun p => p.2.mags) (hΓ : PolyTime Γ)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) (hτ' : PolyTime fun p : α × ℕ => τ' p.1 p.2)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => prodListCongr.gen A (l ξ) (l' ξ) (Γ ξ) (τ ξ) (τ' ξ) (σ ξ) := by
  have hm := list_length_polyTime h1
  have hm' := list_length_polyTime h1'
  have hW := list_maxWidth_polyTime h1
  have hW' := list_maxWidth_polyTime h1'
  have hU : PolyTime fun ξ => max (maxWidth (l ξ)) (maxWidth (l' ξ)) := by fun_prop
  have hB := list_widths_polyTime h1
  have hB' := list_widths_polyTime h1'
  have hxs := list_signs_polyTime h2
  have hxm := list_mags_polyTime h3
  have hxs' := list_signs_polyTime h2'
  have hxm' := list_mags_polyTime h3'
  have hZs := prodOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hZm := prodOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hXs := prodOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hXm := prodOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hXs' := prodOf_sign_polyTime (x := fun ξ t => ((l' ξ).get t).2) hA hm' hU hxs' hxm'
  have hXm' := prodOf_mags_polyTime (x := fun ξ t => ((l' ξ).get t).2) hA hm' hU hxs' hxm'
  have hZs' := prodOf_sign_polyTime (x := fun ξ t => ((l' ξ).get t).2) hA hm' hW' hxs' hxm'
  have hZm' := prodOf_mags_polyTime (x := fun ξ t => ((l' ξ).get t).2) hA hm' hW' hxs' hxm'
  unfold prodListCongr.gen
  exact bridge.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    hZs hZm hXs hXm hXs' hXm' hZs' hZm' hΓ
    (prodOfResize.gen_polyTime A hA (hpad hm hW hU) hm hW hU hxs hxm hτ)
    (prodOfCongr.gen_polyTime hA hm hU hB hB' hxs hxm hxs' hxm' hΓ hσ)
    (prodOfResize.gen_polyTime A hA (hpad hm' hW' hU) hm' hW' hU hxs' hxm' hτ')

/-- Certificate of `prodListResize.gen`. -/
@[fun_prop, blueprint "uni:congr-prodof-list-resize-gen-poly-time"
  (statement := /-- The generator of $\mathsf{Prod}$ of a list at a larger width $U$ is
    polynomial-time in the components of the list, $U$ and the realizers at the positions. -/)]
theorem prodListResize.gen_polyTime {U : α → ℕ} {hWU : ∀ ξ, maxWidth (l ξ) ≤ U ξ}
    (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hU : PolyTime U)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) :
    PolyTime fun ξ => prodListResize.gen A (l ξ) (hWU ξ) (τ ξ) := by
  have hm := list_length_polyTime h1
  have hW := list_maxWidth_polyTime h1
  have hxs := list_signs_polyTime h2
  have hxm := list_mags_polyTime h3
  have hZs := prodOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hZm := prodOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hXs := prodOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hXm := prodOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  unfold prodListResize.gen
  exact symmOf.gen_polyTime (by fun_prop) (by fun_prop) hXs hXm hZs hZm (PolyTime.const _)
    (prodOfResize.gen_polyTime A hA (hpad hm hW hU) hm hW hU hxs hxm hτ)

end ProdList

/-! ### The compiled congruence axioms of sums and products -/

section Enc

variable {E : FExpr W → Σ B : ℕ, Interface W B} {es : α → List (FExpr W)}

omit [HasCode W] in
/-- The three component lists of a list of encodings. -/
@[blueprint "uni:congr-enc-list-poly-time"
  (statement := /-- For a polynomial-time encoding $E$ and a polynomial-time list of
    expressions, the widths, the sign bits and the magnitude bits of the encodings of the list
    are polynomial-time lists. -/)]
theorem encList_polyTime [HasCode W] (hE : EncPolyTime E) (hes : PolyTime es) :
    (PolyTime fun ξ => ((es ξ).map E).map Sigma.fst) ∧
      (PolyTime fun ξ => ((es ξ).map E).map fun p => p.2.sign) ∧
      PolyTime fun ξ => ((es ξ).map E).map fun p => p.2.mags := by
  have h1 : PolyTime fun p : α × FExpr W => (E p.2).1 := hE.fst' (PolyTime.snd PolyTime.id')
  have h2 : PolyTime fun p : α × FExpr W => (E p.2).2.sign :=
    hE.sign' (PolyTime.snd PolyTime.id')
  have h3 : PolyTime fun p : α × FExpr W => (E p.2).2.mags :=
    hE.mags' (PolyTime.snd PolyTime.id')
  refine ⟨?_, ?_, ?_⟩
  · exact (show PolyTime fun ξ => (es ξ).map fun e => (E e).1 by fun_prop).congr fun ξ => by
      rw [List.map_map]; rfl
  · exact (show PolyTime fun ξ => (es ξ).map fun e => (E e).2.sign by fun_prop).congr
      fun ξ => by rw [List.map_map]; rfl
  · exact (show PolyTime fun ξ => (es ξ).map fun e => (E e).2.mags by fun_prop).congr
      fun ξ => by rw [List.map_map]; rfl

end Enc

section Aux

variable (A : ArithPackageGen)
  (hE : ∀ k, EncPolyTime (encNT A.toArithTemplates k : FExpr W → Σ B : ℕ, Interface W B))
include hE

/-- The antecedent of a congruence axiom of sums or products. -/
@[blueprint "uni:congr-ctxl-poly-time"
  (statement := /-- The antecedent $\mathrm{Eq}([\![e_i]\!],[\![e'_i]\!])$, $i<m$, of a
    congruence axiom of $\sum$ or $\prod$ is polynomial-time in the two lists. -/)]
theorem ctxL_polyTime (c : ℕ) {es es' : α → List (FExpr W)} (hes : PolyTime es)
    (hes' : PolyTime es') : PolyTime fun ξ => ctxL A c (es ξ) (es' ξ) := by
  have f : PolyTime fun q : α × FExpr W × FExpr W => q.2.1 :=
    PolyTime.fst (PolyTime.snd PolyTime.id')
  have g : PolyTime fun q : α × FExpr W × FExpr W => q.2.2 :=
    PolyTime.snd (PolyTime.snd PolyTime.id')
  unfold ctxL
  exact PolyTime.zipWithFO (f := fun _ a a' => eqFormula (encNT A.toArithTemplates c a).2
    (encNT A.toArithTemplates c a').2)
    (eqFormula_polyTime ((hE c).fst' f) ((hE c).fst' g) ((hE c).sign' f) ((hE c).mags' f)
      ((hE c).sign' g) ((hE c).mags' g)) hes hes'

/-- The realizers at the positions of a list of expressions, as a function of the input and
the position. -/
@[blueprint "uni:congr-getd-can-poly-time"
  (statement := /-- The generator of the canonicality of the encoding of the expression at
    position $i$ of a list is polynomial-time in the list and $i$. -/)]
theorem canGen_getD_polyTime [DecidableEq W] [PolyTimeCRTData] [Inhabited W]
    (hF : Can.FieldsPolyTime A) (c : ℕ) {es : α → List (FExpr W)} (hes : PolyTime es) :
    PolyTime fun p : α × ℕ => Can.canGen A c ((es p.1).getD p.2 (.const 0)) :=
  Can.canGen_polyTime' hF hE c (PolyTime.getD (hes.comp (PolyTime.fst PolyTime.id'))
    (PolyTime.snd PolyTime.id') (PolyTime.const _))

/-- The realizers of the formulas of the antecedent at the positions. -/
@[blueprint "uni:congr-getd-mem-poly-time"
  (statement := /-- The generator of the formula at position $i$ of the antecedent of a
    congruence axiom of $\sum$ or $\prod$ is polynomial-time in the lists and $i$. -/)]
theorem derivesOfMem_getD_polyTime (c : ℕ) {es es' : α → List (FExpr W)} (hes : PolyTime es)
    (hes' : PolyTime es') :
    PolyTime fun p : α × ℕ => derivesOfMem.gen
      (eqFormula (encNT A.toArithTemplates c ((es p.1).getD p.2 (.const 0))).2
        (encNT A.toArithTemplates c ((es' p.1).getD p.2 (.const 0))).2)
      (ctxL A c (es p.1) (es' p.1)) := by
  classical
  have g1 : PolyTime fun p : α × ℕ => (es p.1).getD p.2 (.const 0) :=
    PolyTime.getD (hes.comp (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
      (PolyTime.const _)
  have g2 : PolyTime fun p : α × ℕ => (es' p.1).getD p.2 (.const 0) :=
    PolyTime.getD (hes'.comp (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
      (PolyTime.const _)
  exact derivesOfMem.gen_polyTime (eqFormula_polyTime ((hE c).fst' g1) ((hE c).fst' g2)
    ((hE c).sign' g1) ((hE c).mags' g1) ((hE c).sign' g2) ((hE c).mags' g2))
    (ctxL_polyTime A hE c (hes.comp (PolyTime.fst PolyTime.id'))
      (hes'.comp (PolyTime.fst PolyTime.id')))

end Aux

section Gen

variable [DecidableEq W] [PolyTimeCRTData] [Inhabited W] (A : ArithPackageGen)
  (hA : TemplatesPolyTime A.toArithPackage)
  (hF : Can.FieldsPolyTime A)
  (hE : ∀ k, EncPolyTime (encNT A.toArithTemplates k : FExpr W → Σ B : ℕ, Interface W B))
include hA hF hE

/-- **Certificate of the generator of the compiled congruence axiom of `∑`.** -/
@[fun_prop, blueprint "uni:congr-sum-gen-poly-time"
  (statement := /-- The generator of the compiled congruence axiom of $\sum$ is
    polynomial-time in the two lists of first-order operands, relative to the certificates of
    the templates, of the padding laws and of the canonicality laws of the package and of its
    encodings. -/)]
theorem congrSumGen_polyTime
    (hpad : ∀ {m Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime m → PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.sumPaddingGen (m ξ) (Wd ξ) (U ξ) (h ξ))
    (c : ℕ) {es es' : α → List (FExpr W)} (hes : PolyTime es) (hes' : PolyTime es') :
    PolyTime fun ξ => congrSumGen A c (es ξ) (es' ξ) := by
  obtain ⟨h1, h2, h3⟩ := encList_polyTime (hE c) hes
  obtain ⟨h1', h2', h3'⟩ := encList_polyTime (hE c) hes'
  unfold congrSumGen
  exact sumListCongr.gen_polyTime A hA hpad h1 h2 h3 h1' h2' h3'
    (ctxL_polyTime A hE c hes hes') (canGen_getD_polyTime A hE hF c hes)
    (canGen_getD_polyTime A hE hF c hes') (derivesOfMem_getD_polyTime A hE c hes hes')

/-- **Certificate of the generator of the compiled congruence axiom of `∏`.** -/
@[fun_prop, blueprint "uni:congr-prod-gen-poly-time"
  (statement := /-- The generator of the compiled congruence axiom of $\prod$ is
    polynomial-time in the two lists of first-order operands, relative to the certificates of
    the templates, of the padding laws and of the canonicality laws of the package and of its
    encodings. -/)]
theorem congrProdGen_polyTime
    (hpad : ∀ {m Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime m → PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.prodPaddingGen (m ξ) (Wd ξ) (U ξ) (h ξ))
    (c : ℕ) {es es' : α → List (FExpr W)} (hes : PolyTime es) (hes' : PolyTime es') :
    PolyTime fun ξ => congrProdGen A c (es ξ) (es' ξ) := by
  obtain ⟨h1, h2, h3⟩ := encList_polyTime (hE c) hes
  obtain ⟨h1', h2', h3'⟩ := encList_polyTime (hE c) hes'
  unfold congrProdGen
  exact prodListCongr.gen_polyTime A hA hpad h1 h2 h3 h1' h2' h3'
    (ctxL_polyTime A hE c hes hes') (canGen_getD_polyTime A hE hF c hes)
    (canGen_getD_polyTime A hE hF c hes') (derivesOfMem_getD_polyTime A hE c hes hes')

end Gen

/-! ### The end certificate -/

/-- **The generators of the four compiled congruence axioms at the constructed package are
polynomial-time** (all relative hypotheses discharged). -/
@[blueprint "uni:congr-gen4-arith-package-poly-time"
  (statement := /-- For the constructed package with law generators and every $c$, the
    generators of the compiled congruence axioms of $+$, $\cdot$, $\sum$ and $\prod$ are
    polynomial-time in their first-order operands (two pairs of expressions, two lists of
    expressions), in every model for first-order certificates with the modular primitives and
    the data of the Chinese remaindering. -/)]
theorem congrGen_arithPackageGen_polyTime [PolyTimeCRTData] [Inhabited W] [DecidableEq W]
    [PolyTimeModPrims] (c : ℕ) {a a' b b' : α → FExpr W} (ha : PolyTime a) (ha' : PolyTime a')
    (hb : PolyTime b) (hb' : PolyTime b') {es es' : α → List (FExpr W)} (hes : PolyTime es)
    (hes' : PolyTime es') :
    (PolyTime fun ξ => congrAddGen arithPackageGen c (a ξ) (a' ξ) (b ξ) (b' ξ)) ∧
      (PolyTime fun ξ => congrMulGen arithPackageGen c (a ξ) (a' ξ) (b ξ) (b' ξ)) ∧
      (PolyTime fun ξ => congrSumGen arithPackageGen c (es ξ) (es' ξ)) ∧
      PolyTime fun ξ => congrProdGen arithPackageGen c (es ξ) (es' ξ) := by
  have hE : ∀ k, EncPolyTime (encNT arithPackageGen.toArithTemplates k :
      FExpr W → Σ B : ℕ, Interface W B) := fun k => by
    rw [arithPackageGen_templates, ← tpl_eq]
    exact encNT_tpl_polyTime k
  obtain ⟨h1, h2⟩ := congrAddMulGen_arithPackageGen_polyTime c ha ha' hb hb'
  exact ⟨h1, h2, congrSumGen_polyTime arithPackageGen templatesPolyTime_arithPackageGen
    Can.fieldsPolyTime_arithPackageGen hE
    (fun hm hW hU => arithPackageGen_sumPaddingGen_polyTime hm hW hU) c hes hes',
    congrProdGen_polyTime arithPackageGen templatesPolyTime_arithPackageGen
    Can.fieldsPolyTime_arithPackageGen hE
    (fun hm hW hU => arithPackageGen_prodPaddingGen_polyTime hm hW hU) c hes hes'⟩

end Congr

end Cert

end TC0SubExp
