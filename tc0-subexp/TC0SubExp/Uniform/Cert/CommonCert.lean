import TC0SubExp.Uniform.Cert.Common
import TC0SubExp.Uniform.Cert.CommonFlatCertB

/-!
# Certificates of the generators of `basis_cert` and `common_cert` (stage U5, parts M)

* `P.basisCert.gen_polyTime`, `P.commonCert.gen_polyTime`: the erased generators are
  polynomial-time in the layout view, the views of the terms and the views of a family of
  prefix bases (`PBIs`), with the form of `CommonFlatCert.lean`. The zero test is transported
  to the positions of the terms (`commonZero_pos`, no default term), and the representation
  without terms is the branch of the empty sum.
* **The end certificates** `P.commonCert.gen_polyTime_view`, `P.basisCert.gen_polyTime_view`:
  at the representation `ofView ℓ h t` of a well-formed view and the computed family of prefix
  bases `prefixBasisOf` (with its views `pbView` and `pbIs_pbView`), the erased generator is a
  polynomial-time function of the views `(ℓ, t)` alone: no basis and no hypothesis about a
  basis is left. `LRealizes.common_cert_view` is the realized statement at the computed
  family: its only hypothesis is the vanishing of the representation.
-/

namespace TC0SubExp

namespace CFB

open Cert CertFO Certified BlockProduct

/-! ### The zero test at the positions of the terms -/

section Positional

variable {V W : Type} [DecidableEq V] [DecidableEq W]

@[blueprint "uni:cfb-common-zero-gen-transport"
  (statement := /-- Transport of the generator of the zero test: renaming of the variables
    along an injection and reindexing of the terms along a map. -/)]
theorem commonZero_gen_transport {f : V → W} (hf : Function.Injective f) {ι κ : Type}
    (e : κ → ι) (ks : List κ) (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ) (Vx : ι → Expr V)
    (πI : ι → List (FStep V)) :
    (Lin.L.commonZero.gen (ks.map e) Δ u P Vx πI).map (FStep.map f) =
      Lin.L.commonZero.gen ks Δ (fun k => u (e k)) (fun k k' => P (e k) (e k'))
        (fun k => (Vx (e k)).rename f) (fun k => (πI (e k)).map (FStep.map f)) := by
  erase_simp [Lin.L.commonZero.gen, Lin.L.commonZero.pack, lcert_unfold,
    Cert.Example.L.mulSum.gen_map, lincombComp_gen_transport hf, ofExpr_rename,
    ofAtom_rename, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:cfb-common-zero-pos"
  (statement := /-- The erased generator of the zero test over a list of terms is the
    generator over the positions $0,\dots,|l|-1$, with the families read at the positions. -/)]
theorem commonZero_pos {f : V → W} (hf : Function.Injective f) {ι : Type} (l : List ι)
    (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ) (Vx : ι → Expr V) (πI : ι → List (FStep V)) :
    (Lin.L.commonZero.gen l Δ u P Vx πI).map (FStep.map f) =
      Lin.L.commonZero.gen (List.range l.length) Δ (posF l u 0) (posF2 l P 0)
        (posF l (fun i => (Vx i).rename f) (.const 0))
        (posF l (fun i => (πI i).map (FStep.map f)) []) := by
  have h1 := commonZero_gen_transport hf (fun k : Fin l.length => l[k])
    (List.finRange l.length) Δ u P Vx πI
  rw [map_finRange_getElem_id] at h1
  have h2 := commonZero_gen_transport (f := (id : W → W)) Function.injective_id Fin.val
    (List.finRange l.length) Δ (posF l u 0) (posF2 l P 0)
    (posF l (fun i => (Vx i).rename f) (.const 0))
    (posF l (fun i => (πI i).map (FStep.map f)) [])
  simp only [map_val_finRange, fstep_map_id_fun, List.map_id_fun, id_eq, expr_rename_id,
    posF_val, posF2_val] at h2
  exact h1.trans h2.symm

end Positional

@[blueprint "uni:cfb-sum-nil-erase"
  (statement := /-- The erased generator of the empty sum is the generator of the empty sum
    over the numbers (it has no variable). -/)]
theorem sumNil_erase (n : ℕ) :
    (Cert.L.sumNil.gen ([] : List (Atom (Fin n)))).map (FStep.map Fin.val) =
      Cert.L.sumNil.gen ([] : List (Atom ℕ)) := by
  erase_simp [Cert.L.sumNil.gen, lcert_unfold]

/-! ### Certificates -/

section Certs

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[blueprint "uni:common-basis-cert-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{basis\_cert} is polynomial-time}
    in the layout view, the views of the terms, the views of the prefix bases, the level and
    the position of the term. -/)]
theorem P.basisCert.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} {i : (x : α) → ι x} {iN : α → ℕ} (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (hip : PolyTime iN) :
    PolyTime fun x =>
      (Certified.P.basisCert.gen (F x) (B x) (j x) (i x)).map (FStep.map Fin.val) :=
  P.flatLevels.gen_polyTime hℓ hv hvs hp hℓp hvsp hpp hjp
    (P.statedOfFlat.gen_polyTime hℓ hv hvs hp hi hℓp hvsp hpp hjp hip)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:common-common-cert-gent-poly-time"
  (statement := /-- The erased generator of \texttt{common\_cert} for a representation with
    terms is polynomial-time in the layout view, the views of the terms and the views of the
    prefix bases (the zero test over the positions of the terms). -/)]
theorem P.commonCert.genT_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2) :
    PolyTime fun x => (Certified.P.commonCert.genT (F x) (B x)).map (FStep.map Fin.val) := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  have hpos : ∀ x a (ha : a < (enum (ι x)).length), (enum (ι x))[a]? = some (enum (ι x))[a] :=
    fun x a ha => List.getElem?_eq_getElem ha
  have hview : ∀ x a (ha : a < (enum (ι x)).length),
      v x (enum (ι x))[a] = (vs x).getD a (0, []) :=
    fun x a ha => view_eq_getD (0, []) (hvs x) (hpos x a ha)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hvs₂ := polyTime_fst (β := ℕ × ℕ) hvsp
  have hpL : PolyTime fun x => p x (ℓ x).1 :=
    PolyTime.comp (g := fun x => (x, (ℓ x).1)) hpp (by fun_prop)
  have hpL₁ := polyTime_fst (β := ℕ) hpL
  have hpL₂ := polyTime_fst (β := ℕ × ℕ) hpL
  have hl : PolyTime fun x => List.range (enum (ι x)).length :=
    (show PolyTime fun x => List.range (vs x).length by fun_prop).congr fun x => by rw [hlen]
  have hΔ : PolyTime fun x => (B x (ℓ x).1).den :=
    (show PolyTime fun x => (p x (ℓ x).1).2.1 by fun_prop).congr fun x => ((hp x _).2.1).symm
  have hu : PolyTime fun q : α × ℕ => posF (enum (ι q.1)) (F q.1).coeff 0 q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        ((vs q.1).getD q.2 (0, [])).1 else 0 by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (G := fun a => ((vs q.1).getD a (0, [])).1)
      (fun a ha => by rw [(hv _ _).1, hview _ a ha]), hlen]
  have hP : PolyTime fun q : α × ℕ × ℕ =>
      posF2 (enum (ι q.1)) (B q.1 (ℓ q.1).1).proj 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (vs q.1).length then
        (if q.2.2 < (vs q.1).length then
          ((p q.1 (ℓ q.1).1).2.2.2.getD q.2.1 []).getD q.2.2 0 else 0) else 0 by
      fun_prop).congr fun q => ?_
    rw [posF2_eq_ite (fun a b ha hb => (hp _ _).proj_entry (hpos _ a ha) (hpos _ b hb)), hlen]
  have hV : PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (fun i => ((F q.1).vecExpr (ℓ q.1).1 i).rename Fin.val)
        (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        vecOf (ℓ q.1) (ℓ q.1).1 ((vs q.1).getD q.2 (0, [])) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite
      (G := fun a => vecOf (ℓ q.1) (ℓ q.1).1 ((vs q.1).getD a (0, [])))
      (fun a ha => by rw [ofExpr_rename, img_vecExpr_termIs (hv _ _), hview _ a ha]), hlen]
    rfl
  have hπI : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i => (P.flatHyp.gen (F q.1) (B q.1) (ℓ q.1).1 i).map (FStep.map Fin.val)) [] q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        hypF (ℓ q.1) (ℓ q.1).1 (p q.1 (ℓ q.1).1).2.1 ((p q.1 (ℓ q.1).1).2.2.2.getD q.2 [])
          (vs q.1) ((vs q.1).getD q.2 (0, [])) else [] by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (fun a ha => flatHyp_erase (hv _) (hvs _) (hp _ _) (hpos _ a ha)), hlen]
  have hz : PolyTime fun x => (Lin.L.commonZero.gen (enum (ι x)) (B x (ℓ x).1).den (F x).coeff
      (B x (ℓ x).1).proj ((F x).vecExpr (ℓ x).1)
      fun i => P.flatHyp.gen (F x) (B x) (ℓ x).1 i).map (FStep.map Fin.val) := by
    simp only [commonZero_pos Fin.val_injective]
    exact Lin.L.commonZero.gen_polyTime hl hΔ hu hP hV hπI
  exact P.flatLevels.gen_polyTime hℓ hv hvs hp hℓp hvsp hpp (by fun_prop) hz

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:common-common-cert-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{common\_cert} is polynomial-time}
    in the layout view, the views of the terms and the views of the prefix bases: the empty
    sum if there is no term (a test on the length of the view), otherwise the flattened
    identities of all levels and the zero test. -/)]
theorem P.commonCert.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2) :
    PolyTime fun x => (Certified.P.commonCert.gen (F x) (B x)).map (FStep.map Fin.val) := by
  have hT := P.commonCert.genT_polyTime hℓ hv hvs hp hℓp hvsp hpp
  have h0 : PolyTime fun _ : α => Cert.L.sumNil.gen ([] : List (Atom ℕ)) := by fun_prop
  refine (show PolyTime fun x => if (vs x).length = 0 then Cert.L.sumNil.gen [] else
      (Certified.P.commonCert.genT (F x) (B x)).map (FStep.map Fin.val) by fun_prop).congr
    fun x => ?_
  have hlen : (enum (ι x)).length = (vs x).length := by rw [← hvs x, List.length_map]
  unfold Certified.P.commonCert.gen
  by_cases he : (vs x).length = 0
  · have he' : enum (ι x) = [] := List.eq_nil_of_length_eq_zero (hlen.trans he)
    simp only [he, he', List.isEmpty_nil, ↓reduceIte, sumNil_erase]
  · have he' : (enum (ι x)).isEmpty = false :=
      List.isEmpty_eq_false_iff.2 fun h => he (by rw [← hlen, h, List.length_nil])
    simp only [he, he', Bool.false_eq_true, ↓reduceIte]

/-! ### The end certificates: the computed prefix bases of a view -/

open Uniform.Side in
@[blueprint "uni:common-common-cert-gen-poly-time-view"
  (statement := /-- \textbf{The end certificate of \texttt{thm:common}.} For a well-formed
    view $(\ell,t)$ (layout and terms), the erased generator of \texttt{common\_cert} at the
    representation of the view and at the computed family of prefix bases
    \texttt{prefixBasisOf} is a polynomial-time function of $(\ell,t)$: no basis and no
    hypothesis about a basis is left (the views of the bases are \texttt{pbView}, proved
    correct by \texttt{pbIs\_pbView} from the well-formedness alone). -/)]
theorem P.commonCert.gen_polyTime_view {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {t : α → TView}
    (ht : ∀ x, TView.WF (ℓ x) (t x)) (hℓp : PolyTime ℓ) (htp : PolyTime t) :
    PolyTime fun x => (Certified.P.commonCert.gen (ofView (ℓ x) (hℓ x) (t x))
      (prefixBasisOf (ofView (ℓ x) (hℓ x) (t x)))).map (FStep.map Fin.val) :=
  P.commonCert.gen_polyTime hℓ (ι := fun x => Fin (t x).length) (v := fun x i => (t x)[i])
    (fun x i => termIs_ofView (ht x) i) (vs := t)
    (fun x => by rw [enum_fin, Uniform.Side.map_finRange_getElem])
    (p := fun x j => pbView (ℓ x) (t x) j) (fun x j => pbIs_pbView (hℓ x) (ht x) j) hℓp htp
    (PolyTime.comp (g := fun q : α × ℕ => (ℓ q.1, t q.1, q.2)) pbView_polyTime (by fun_prop))

open Uniform.Side in
@[blueprint "uni:common-basis-cert-gen-poly-time-view"
  (statement := /-- \textbf{The end certificate of \texttt{lem:basis}.} For a well-formed view
    $(\ell,t)$, the erased generator of \texttt{basis\_cert} at the representation of the
    view, the computed family of prefix bases, a level $j$ and a term $i$ is a polynomial-time
    function of $(\ell,t)$, $j$ and the number of $i$. -/)]
theorem P.basisCert.gen_polyTime_view {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {t : α → TView}
    (ht : ∀ x, TView.WF (ℓ x) (t x)) {j : α → ℕ} {i : (x : α) → Fin (t x).length}
    (hℓp : PolyTime ℓ) (htp : PolyTime t) (hjp : PolyTime j)
    (hip : PolyTime fun x => (i x).val) :
    PolyTime fun x => (Certified.P.basisCert.gen (ofView (ℓ x) (hℓ x) (t x))
      (prefixBasisOf (ofView (ℓ x) (hℓ x) (t x))) (j x) (i x)).map (FStep.map Fin.val) :=
  P.basisCert.gen_polyTime hℓ (ι := fun x => Fin (t x).length) (v := fun x i => (t x)[i])
    (fun x i => termIs_ofView (ht x) i) (vs := t)
    (fun x => by rw [enum_fin, Uniform.Side.map_finRange_getElem])
    (p := fun x j => pbView (ℓ x) (t x) j) (fun x j => pbIs_pbView (hℓ x) (ht x) j)
    (iN := fun x => (i x).val) (fun x => by simp [enum_fin]) hℓp htp
    (PolyTime.comp (g := fun q : α × ℕ => (ℓ q.1, t q.1, q.2)) pbView_polyTime (by fun_prop))
    hjp hip

end Certs

end CFB

open Uniform.Side Cert CertFO in
@[blueprint "uni:common-common-cert-view"
  (statement := /-- \textbf{\texttt{thm:common} at the computed prefix bases.} There is an
    absolute constant $K$ such that for every view $(\ell,t)$ whose representation $F$
    vanishes identically, the generator of \texttt{common\_cert} at $F$ and the computed family
    \texttt{prefixBasisOf} realizes $\Rightarrow[\![F]\!]=\underline0$ with the cost
    $K(\mathrm{size}(F)+2)^K$. The only hypothesis is the vanishing of $F$. -/)]
theorem Certified.LRealizes.common_cert_view : ∃ K : ℕ, ∀ (ℓ : LView) (h : ℓ.OK) (t : TView),
    (∀ x, (ofView ℓ h t).eval x = 0) →
    LRealizes (Certified.P.commonCert.gen (ofView ℓ h t) (prefixBasisOf (ofView ℓ h t)))
      (∅ : Set (Judgement (Fin ℓ.2.length))) certDepth (K * ((ofView ℓ h t).size + 2) ^ K)
      ([] ⟹ᶜ [.eq (ofView ℓ h t).toExpr (.const 0)]) := by
  obtain ⟨K, hK⟩ := Certified.LRealizes.common_cert.{0, 0}
  exact ⟨K, fun ℓ h t h0 => hK _ _ _ _ _ _ h0⟩

end TC0SubExp
