import Architect
import TC0SubExp.Uniform.Side.Coloring
import TC0SubExp.Atlas.Design
import Mathlib.Data.FinEnum

/-!
# The labelling of the atlas design as functions

Computable twins of the existence statements of `Atlas/Design.lean`, on top of the computed
colourings of `Uniform/Side/Coloring.lean`. The edges, the vertices and the strata are
enumerated by duplicate-free lists that contain every element (the hypotheses `*n`, `*c`).

* `countMatrixZ`: the count matrix of `Atlas.countMatrix` with integer entries, computed by
  filtering the list of edges; `countMatrixZ_eq`: it is the library's matrix.
* `countColoring`, `countColoring_spec`: the conclusion of `Atlas.exists_count_coloring`.
* `labelU`, `labelV`, `labelling_typed_spec`: the conclusion of
  `Atlas.exists_balanced_labelling_typed`; `labelling_atlas_spec`: the conclusion of
  `Atlas.constant_discrepancy_atlas`.
* `binEquiv`: the explicit bijection `Fin (2 ^ Q) ≃ (Fin Q → Bool)` (binary digits);
  `labelling_typedLoad_le_spec`, `labelling_load_le_spec`: the conclusions of
  `Atlas.exists_labelling_typedLoad_le` and `Atlas.exists_labelling_load_le`, with the word set
  identified with the binary words by an explicit equivalence (it replaces
  `Fintype.equivOfCardEq`); `finEnumBinEquiv` gives one for every `[FinEnum W]` with
  `2 ^ Q` elements.
-/

namespace TC0SubExp.Uniform.Side

open Finset TC0SubExp.Atlas

/-! ## Counting along a list -/

@[blueprint "uni:side-length-filter-eq-card"
  (statement := /-- For a duplicate-free list $L$ that contains every element of a finite type
    $X$ and a decidable property $P$, the number of entries of $L$ with $P$ is
    $\#\{x:\ P(x)\}$. -/)]
theorem length_filter_eq_card {X : Type*} [Fintype X] (xs : List X)
    (hn : xs.Nodup) (hc : ∀ x, x ∈ xs) (P : X → Prop) [DecidablePred P] :
    (xs.filter fun x => decide (P x)).length = #{x | P x} := by
  classical
  rw [← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]
  congr 1
  ext x
  simp [hc x]

@[blueprint "uni:side-opt-rows"
  (statement := /-- The rows of a count matrix as a list: the total row, then the class
    rows in the order of the list of classes. -/)]
def optRows {R : Type*} (rows : List R) : List (Option R) := none :: rows.map some

@[blueprint "uni:side-opt-rows-nodup"
  (statement := /-- The list of rows of a count matrix has no duplicate. -/)]
theorem optRows_nodup {R : Type*} (rows : List R) (hn : rows.Nodup) : (optRows rows).Nodup :=
  List.nodup_cons.mpr ⟨by simp, hn.map (Option.some_injective _)⟩

@[blueprint "uni:side-opt-rows-mem"
  (statement := /-- The list of rows of a count matrix contains every row. -/)]
theorem mem_optRows {R : Type*} (rows : List R) (hc : ∀ r, r ∈ rows) (o : Option R) :
    o ∈ optRows rows := by
  cases o <;> simp [optRows, hc]

/-! ## The count colouring -/

section Count

variable {C Ev R : Type*}

@[blueprint "uni:side-count-matrix-z"
  (statement := /-- The count matrix with integer entries, computed from a list of the edges:
    $A_{r,c}=\#\{e\in L_{\mathit{Ev}}:\ f(e)=c,\ \mathrm{cls}(e)=r\}$ and
    $A_{\mathrm{tot},c}=\#\{e\in L_{\mathit{Ev}}:\ f(e)=c\}$. -/)]
def countMatrixZ [DecidableEq C] [DecidableEq R] (es : List Ev) (f : Ev → C) (cls : Ev → R) :
    Option R → C → ℤ
  | none, c => ((es.filter fun e => f e = c).length : ℤ)
  | some r, c => ((es.filter fun e => f e = c ∧ cls e = r).length : ℤ)

@[blueprint "uni:side-count-matrix-z-eq"
  (statement := /-- If the list of edges is duplicate-free and complete, the computed count
    matrix is the library's count matrix. -/)]
theorem countMatrixZ_eq [Fintype Ev] [DecidableEq C] [DecidableEq R]
    (es : List Ev) (hen : es.Nodup) (hec : ∀ e, e ∈ es) (f : Ev → C) (cls : Ev → R)
    (o : Option R) (c : C) : ((countMatrixZ es f cls o c : ℤ) : ℚ) = countMatrix f cls o c := by
  cases o with
  | none =>
    simp only [countMatrixZ, countMatrix, Int.cast_natCast]
    rw [length_filter_eq_card es hen hec (fun e => f e = c)]
  | some r =>
    simp only [countMatrixZ, countMatrix, Int.cast_natCast]
    rw [length_filter_eq_card es hen hec (fun e => f e = c ∧ cls e = r)]

@[blueprint "uni:side-count-coloring"
  (statement := /-- The computed count colouring: the computed colouring with $2^Q$ colours
    (\texttt{coloring}) of the integer count matrix, rows listed as the total row followed by
    the classes. -/)]
def countColoring [DecidableEq C] [DecidableEq R] (es : List Ev) (rows : List R)
    (cols : List C) (f : Ev → C) (cls : Ev → R) (Q : ℕ) : C → (Fin Q → Bool) :=
  coloring (countMatrixZ es f cls) (optRows rows) cols Q

@[blueprint "uni:side-count-coloring-spec"
  (statement := /-- \textbf{One side of the design, computed} (the conclusion of
    \texttt{exists\_count\_coloring}). Let $f:\mathit{Ev}\to C$ have at most $\Delta$ edges at
    every vertex and let $\mathrm{cls}:\mathit{Ev}\to R$ classify the edges; let
    duplicate-free lists contain every edge, every class and every vertex. For the computed
    colouring $\chi:C\to\{0,1\}^Q$, every class $r$ and every colour $k$,
    $$\Big|\#\{e:\ \mathrm{cls}(e)=r,\ \chi(f(e))=k\}-\frac{\#\{e:\ \mathrm{cls}(e)=r\}}{2^Q}
      \Big|\le2\Delta\Big(2-\frac2{2^Q}\Big),\qquad
      \Big|\#\{e:\ \chi(f(e))=k\}-\frac{|\mathit{Ev}|}{2^Q}\Big|\le
      2\Delta\Big(2-\frac2{2^Q}\Big).$$ -/)]
theorem countColoring_spec [Finite C] [Finite R] [Fintype Ev] [DecidableEq C]
    [DecidableEq R] (es : List Ev) (hen : es.Nodup) (hec : ∀ e, e ∈ es)
    (rows : List R) (hrn : rows.Nodup) (hrc : ∀ r, r ∈ rows) (cols : List C)
    (hcn : cols.Nodup) (hcc : ∀ c, c ∈ cols) (f : Ev → C) (cls : Ev → R) (Δ : ℕ)
    (hdeg : ∀ c, #{e | f e = c} ≤ Δ) (Q : ℕ) :
    (∀ r k, |((#{e | cls e = r ∧ countColoring es rows cols f cls Q (f e) = k} : ℕ) : ℚ)
        - ((#{e | cls e = r} : ℕ) : ℚ) / 2 ^ Q| ≤ 2 * Δ * (2 - 2 / 2 ^ Q)) ∧
    ∀ k, |((#{e | countColoring es rows cols f cls Q (f e) = k} : ℕ) : ℚ)
        - (Fintype.card Ev : ℚ) / 2 ^ Q| ≤ 2 * Δ * (2 - 2 / 2 ^ Q) := by
  have := Fintype.ofFinite C
  have := Fintype.ofFinite R
  have heq := countMatrixZ_eq es hen hec f cls
  /- Step 1: the integer count matrix is nonnegative, and its column sums are
  `2 deg ≤ 2 Δ` (it is the library's count matrix). -/
  have hA : ∀ o c, 0 ≤ countMatrixZ es f cls o c := fun o c => by
    cases o <;> simp [countMatrixZ]
  have hd : ∀ c, ∑ o, (countMatrixZ es f cls o c : ℚ) ≤ 2 * (Δ : ℚ) := fun c => by
    simp only [heq]
    rw [countMatrix_col_sum]
    have h : ((#{e | f e = c} : ℕ) : ℚ) ≤ Δ := by exact_mod_cast hdeg c
    linarith
  /- Step 2: the computed colouring with `2 ^ Q` colours. -/
  have hχ := coloring_spec (countMatrixZ es f cls) hA (2 * Δ) (by positivity) hd (optRows rows)
    (optRows_nodup rows hrn) (mem_optRows rows hrc) cols hcn hcc Q
  simp only [heq] at hχ
  /- Step 3: read the rows of the classes and the total row. -/
  refine ⟨fun r k => ?_, fun k => ?_⟩
  · have h := hχ (some r) k
    rw [countMatrix_some_filter_sum, countMatrix_some_sum] at h
    exact h
  · have h := hχ none k
    rw [countMatrix_none_filter_sum, countMatrix_none_sum] at h
    exact h

end Count

/-! ## The balanced labelling -/

section Design

variable {U V E Ty : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq Ty]

@[blueprint "uni:side-label-u"
  (statement := /-- The computed labelling of the $U$ side: the count colouring of the
    $U$-endpoints with the strata as classes. -/)]
def labelU (G : Bigraph U V E) (ty : E → Ty) (es : List E) (us : List U) (tys : List Ty)
    (Q : ℕ) : U → (Fin Q → Bool) :=
  countColoring es tys us G.src ty Q

@[blueprint "uni:side-label-v"
  (statement := /-- The computed labelling of the $V$ side: the count colouring of the
    $V$-endpoints with the pairs (stratum, $U$-colour of the source) as classes, listed as
    $L_T\times\{0,1\}^Q$. -/)]
def labelV (G : Bigraph U V E) (ty : E → Ty) (es : List E) (us : List U) (vs : List V)
    (tys : List Ty) (Q : ℕ) : V → (Fin Q → Bool) :=
  countColoring es (tys ×ˢ allVecs Q) vs G.tgt
    (fun e => (ty e, labelU G ty es us tys Q (G.src e))) Q

variable [Finite U] [Finite V] [Fintype E]

@[blueprint "uni:side-labelling-typed-spec"
  (statement := /-- \textbf{Balanced labelling, computed} (the conclusion of
    \texttt{exists\_balanced\_labelling\_typed}). For every bipartite multigraph of maximum
    degree at most $\Delta$, every partition $E=\dot\bigcup_tE_t$, every $Q$ ($K=2^Q$) and
    duplicate-free complete lists of the edges, the vertices and the strata, the computed
    labelling satisfies for all $t,a,b$
    $$\big|m^{(t)}_{ab}-|E_t|/K^2\big|\le4\Delta(1-1/K^2),\qquad
      |r_a-M/K|\le4\Delta(1-1/K),\qquad|c_b-M/K|\le4\Delta(1-1/K).$$ -/)]
theorem labelling_typed_spec [Finite Ty] (G : Bigraph U V E) (ty : E → Ty) (Δ Q : ℕ)
    (hΔ : G.MaxDegLE Δ)
    (es : List E) (hen : es.Nodup) (hec : ∀ e, e ∈ es) (us : List U) (hun : us.Nodup)
    (huc : ∀ u, u ∈ us) (vs : List V) (hvn : vs.Nodup) (hvc : ∀ v, v ∈ vs) (tys : List Ty)
    (htn : tys.Nodup) (htc : ∀ t, t ∈ tys) :
    (∀ t a b, |((typedLoad G ty (labelU G ty es us tys Q) (labelV G ty es us vs tys Q)
          t a b : ℕ) : ℚ) - ((#{e | ty e = t} : ℕ) : ℚ) / ((2 : ℚ) ^ Q) ^ 2|
        ≤ 4 * Δ * (1 - 1 / ((2 : ℚ) ^ Q) ^ 2)) ∧
    (∀ a, |((rowMass G (labelU G ty es us tys Q) a : ℕ) : ℚ)
        - (Fintype.card E : ℚ) / 2 ^ Q| ≤ 4 * Δ * (1 - 1 / 2 ^ Q)) ∧
    ∀ b, |((colMass G (labelV G ty es us vs tys Q) b : ℕ) : ℚ)
        - (Fintype.card E : ℚ) / 2 ^ Q| ≤ 4 * Δ * (1 - 1 / 2 ^ Q) := by
  set ℓU := labelU G ty es us tys Q
  set ℓV := labelV G ty es us vs tys Q
  /- Step 1 (the `U` side): rows = strata, plus the total row. -/
  obtain ⟨hU1, hU2⟩ := countColoring_spec es hen hec tys htn htc us hun huc G.src ty Δ hΔ.1 Q
  /- Step 2 (the `V` side): rows = pairs (stratum, `U`-colour), plus the total row. -/
  obtain ⟨hV1, hV2⟩ := countColoring_spec es hen hec (tys ×ˢ allVecs Q)
    (htn.product (nodup_allVecs Q))
    (fun p => List.mem_product.mpr ⟨htc p.1, mem_allVecs Q p.2⟩) vs hvn hvc G.tgt
    (fun e => (ty e, ℓU (G.src e))) Δ hΔ.2 Q
  refine ⟨fun t a b => ?_, fun a => ?_, fun b => ?_⟩
  · /- Step 3: the two errors add up to `4 Δ (1 - 1 / K²)` (the library's arithmetic). -/
    have h1 : |((#{e | (ty e, ℓU (G.src e)) = (t, a) ∧ ℓV (G.tgt e) = b} : ℕ) : ℚ)
        - ((#{e | (ty e, ℓU (G.src e)) = (t, a)} : ℕ) : ℚ) / 2 ^ Q|
        ≤ 2 * Δ * (2 - 2 / 2 ^ Q) :=
      hV1 (t, a) b
    have h2 := hU1 t a
    have e1 : #{e | (ty e, ℓU (G.src e)) = (t, a) ∧ ℓV (G.tgt e) = b}
        = typedLoad G ty ℓU ℓV t a b := by
      unfold typedLoad
      refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
      simp [and_assoc]
    have e2 : #{e | (ty e, ℓU (G.src e)) = (t, a)} = #{e | ty e = t ∧ ℓU (G.src e) = a} := by
      refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
      simp
    rw [e1, e2] at h1
    exact abs_sub_le_two_rounds _ _ _ Δ (2 ^ Q) (by positivity) h1 h2
  · have h := hU2 a
    have e : (2 : ℚ) * Δ * (2 - 2 / 2 ^ Q) = 4 * Δ * (1 - 1 / 2 ^ Q) := by ring
    rw [e] at h
    exact h
  · have h := hV2 b
    have e : (2 : ℚ) * Δ * (2 - 2 / 2 ^ Q) = 4 * Δ * (1 - 1 / 2 ^ Q) := by ring
    rw [e] at h
    exact h

@[blueprint "uni:side-labelling-atlas-spec"
  (statement := /-- \textbf{Constant-discrepancy atlas, computed} (the conclusion of
    \texttt{constant\_discrepancy\_atlas}). For the computed labelling, besides the three
    bounds of the balanced labelling, $m^{(t)}_{ab}\le\lfloor|E_t|/K^2\rfloor+4\Delta$, and for
    every signature map on the binary words separate completion of the strata has
    $N\le M+4\Delta|T|K^2$ cells. -/)]
theorem labelling_atlas_spec [Fintype Ty] (G : Bigraph U V E) (ty : E → Ty) (Δ Q : ℕ)
    (hΔ : G.MaxDegLE Δ)
    (es : List E) (hen : es.Nodup) (hec : ∀ e, e ∈ es) (us : List U) (hun : us.Nodup)
    (huc : ∀ u, u ∈ us) (vs : List V) (hvn : vs.Nodup) (hvc : ∀ v, v ∈ vs) (tys : List Ty)
    (htn : tys.Nodup) (htc : ∀ t, t ∈ tys) :
    (∀ t a b, |((typedLoad G ty (labelU G ty es us tys Q) (labelV G ty es us vs tys Q)
          t a b : ℕ) : ℚ) - ((#{e | ty e = t} : ℕ) : ℚ) / ((2 : ℚ) ^ Q) ^ 2|
        ≤ 4 * Δ * (1 - 1 / ((2 : ℚ) ^ Q) ^ 2)) ∧
    (∀ a, |((rowMass G (labelU G ty es us tys Q) a : ℕ) : ℚ)
        - (Fintype.card E : ℚ) / 2 ^ Q| ≤ 4 * Δ * (1 - 1 / 2 ^ Q)) ∧
    (∀ b, |((colMass G (labelV G ty es us vs tys Q) b : ℕ) : ℚ)
        - (Fintype.card E : ℚ) / 2 ^ Q| ≤ 4 * Δ * (1 - 1 / 2 ^ Q)) ∧
    (∀ t a b, typedLoad G ty (labelU G ty es us tys Q) (labelV G ty es us vs tys Q) t a b
        ≤ #{e | ty e = t} / (2 ^ Q) ^ 2 + 4 * Δ) ∧
    ∀ (S : Type) [DecidableEq S] (sg : (Fin Q → Bool) → (Fin Q → Bool) → S),
      ∑ t, ∑ a, ∑ b,
          sigMax sg (typedLoad G ty (labelU G ty es us tys Q) (labelV G ty es us vs tys Q) t)
            (sg a b)
        ≤ Fintype.card E + 4 * Δ * Fintype.card Ty * (2 ^ Q) ^ 2 := by
  set ℓU := labelU G ty es us tys Q
  set ℓV := labelV G ty es us vs tys Q
  obtain ⟨h, hr, hc⟩ :=
    labelling_typed_spec G ty Δ Q hΔ es hen hec us hun huc vs hvn hvc tys htn htc
  /- The loads as natural numbers: `m ≤ ⌊|E_t| / K²⌋ + 4 Δ` (library arithmetic). -/
  have hnat : ∀ t a b, typedLoad G ty ℓU ℓV t a b ≤ #{e | ty e = t} / (2 ^ Q) ^ 2 + 4 * Δ :=
    fun t a b => by
      have h' := h t a b
      have h'' : |((typedLoad G ty ℓU ℓV t a b : ℕ) : ℚ)
          - ((#{e | ty e = t} : ℕ) : ℚ) / (((2 ^ Q : ℕ) : ℚ)) ^ 2|
          ≤ 4 * Δ * (1 - 1 / (((2 ^ Q : ℕ) : ℚ)) ^ 2) := by
        push_cast
        exact h'
      exact nat_le_div_add _ _ _ _ (by positivity)
        (nat_mul_le_of_abs_sub_le _ _ Δ (2 ^ Q) (by positivity) h'')
  refine ⟨h, hr, hc, hnat, fun S _ sg => ?_⟩
  /- The padding: every padded multiplicity is a load, and `∑ t, |E_t| = M`. -/
  have hpad := typed_padding_le sg (typedLoad G ty ℓU ℓV) (fun t => #{e | ty e = t}) (4 * Δ)
    (by simpa [card_binary_word] using hnat)
  rwa [sum_card_type, card_binary_word] at hpad

end Design

/-! ## Arbitrary word sets -/

@[blueprint "uni:side-bin-equiv"
  (statement := /-- The explicit bijection $\{0,\dots,2^Q-1\}\cong\{0,1\}^Q$: a number and
    its $Q$ binary digits (least significant digit first). -/)]
def binEquiv (Q : ℕ) : Fin (2 ^ Q) ≃ (Fin Q → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl (Fin Q)) finTwoEquiv)

@[blueprint "uni:side-fin-enum-bin-equiv"
  (statement := /-- A finite enumerable set $W$ with $2^Q$ elements is identified with the
    binary words of length $Q$: its enumeration followed by the binary digits. -/)]
def finEnumBinEquiv (W : Type*) [FinEnum W] (Q : ℕ) (hW : FinEnum.card W = 2 ^ Q) :
    W ≃ (Fin Q → Bool) :=
  FinEnum.equiv.trans ((finCongr hW).trans (binEquiv Q))

section Words

variable {U V E Ty : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq Ty]

omit [DecidableEq U] [DecidableEq V] in
@[blueprint "uni:side-typed-load-equiv"
  (statement := /-- Relabelling by a bijection of word sets moves the stratum loads along
    it. -/)]
theorem typedLoad_equiv_comp [Fintype E] {W W' : Type*} [DecidableEq W] [DecidableEq W']
    (G : Bigraph U V E) (ty : E → Ty) (eq : W ≃ W') (ℓU : U → W') (ℓV : V → W') (t : Ty)
    (a b : W) :
    typedLoad G ty (fun u => eq.symm (ℓU u)) (fun v => eq.symm (ℓV v)) t a b
      = typedLoad G ty ℓU ℓV t (eq a) (eq b) := by
  unfold typedLoad
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  simp [Equiv.symm_apply_eq]

variable [Finite U] [Finite V] [Fintype E]

@[blueprint "uni:side-labelling-typed-load-le-spec"
  (statement := /-- \textbf{Constant-discrepancy atlas, arbitrary word set, computed} (the
    conclusion of \texttt{exists\_labelling\_typedLoad\_le}). Let $W$ be a set of words with
    an explicit bijection $W\cong\{0,1\}^Q$ ($K=2^Q$). The computed labelling, carried to $W$
    along the bijection, has $m^{(t)}_{ab}\le\lfloor|E_t|/K^2\rfloor+4\Delta$ for all
    $t,a,b$. -/)]
theorem labelling_typedLoad_le_spec [Finite Ty] (G : Bigraph U V E) (ty : E → Ty) (Δ Q : ℕ)
    (hΔ : G.MaxDegLE Δ) {W : Type*} [DecidableEq W] (eq : W ≃ (Fin Q → Bool))
    (es : List E) (hen : es.Nodup) (hec : ∀ e, e ∈ es) (us : List U) (hun : us.Nodup)
    (huc : ∀ u, u ∈ us) (vs : List V) (hvn : vs.Nodup) (hvc : ∀ v, v ∈ vs) (tys : List Ty)
    (htn : tys.Nodup) (htc : ∀ t, t ∈ tys) :
    ∀ t a b, typedLoad G ty (fun u => eq.symm (labelU G ty es us tys Q u))
        (fun v => eq.symm (labelV G ty es us vs tys Q v)) t a b
      ≤ #{e | ty e = t} / (2 ^ Q) ^ 2 + 4 * Δ := by
  have := Fintype.ofFinite Ty
  /- Transport the binary labelling along the explicit bijection. -/
  obtain ⟨-, -, -, h, -⟩ :=
    labelling_atlas_spec G ty Δ Q hΔ es hen hec us hun huc vs hvn hvc tys htn htc
  intro t a b
  rw [typedLoad_equiv_comp]
  exact h t _ _

@[blueprint "uni:side-labelling-load-le-spec"
  (statement := /-- \textbf{Constant-discrepancy atlas, unstratified, computed} (the
    conclusion of \texttt{exists\_labelling\_load\_le}). Let $W$ be a finite set of words
    with an explicit bijection $W\cong\{0,1\}^Q$. The computed labelling (one stratum),
    carried to $W$, has $m_{ab}\le\lfloor M/K^2\rfloor+4\Delta$ for all $a,b$, and for every
    signature map on $W$ the completion has $N\le M+4\Delta K^2$ cells. -/)]
theorem labelling_load_le_spec (G : Bigraph U V E) (Δ Q : ℕ) (hΔ : G.MaxDegLE Δ)
    {W : Type*} [Fintype W] [DecidableEq W] (eq : W ≃ (Fin Q → Bool))
    (es : List E) (hen : es.Nodup) (hec : ∀ e, e ∈ es) (us : List U) (hun : us.Nodup)
    (huc : ∀ u, u ∈ us) (vs : List V) (hvn : vs.Nodup) (hvc : ∀ v, v ∈ vs) :
    (∀ a b, pairLoad G (fun u => eq.symm (labelU G (fun _ : E => ()) es us [()] Q u))
        (fun v => eq.symm (labelV G (fun _ : E => ()) es us vs [()] Q v)) a b
      ≤ Fintype.card E / (2 ^ Q) ^ 2 + 4 * Δ) ∧
    ∀ (S : Type) [DecidableEq S] (sg : W → W → S),
      ∑ a, ∑ b, sigMax sg
          (pairLoad G (fun u => eq.symm (labelU G (fun _ : E => ()) es us [()] Q u))
          (fun v => eq.symm (labelV G (fun _ : E => ()) es us vs [()] Q v))) (sg a b)
        ≤ Fintype.card E + 4 * Δ * (2 ^ Q) ^ 2 := by
  set ℓU := fun u => eq.symm (labelU G (fun _ : E => ()) es us [()] Q u)
  set ℓV := fun v => eq.symm (labelV G (fun _ : E => ()) es us vs [()] Q v)
  have h := labelling_typedLoad_le_spec G (fun _ : E => ()) Δ Q hΔ eq es hen hec us hun huc
    vs hvn hvc [()] (List.nodup_singleton _) (fun _ => List.mem_singleton.mpr rfl)
  have hW : Fintype.card W = 2 ^ Q := by
    rw [Fintype.card_congr eq, card_binary_word]
  have hload : ∀ a b, pairLoad G ℓU ℓV a b ≤ Fintype.card E / (2 ^ Q) ^ 2 + 4 * Δ :=
    fun a b => by
      have h' := h () a b
      simpa [typedLoad_unit, Finset.card_univ] using h'
  refine ⟨hload, fun S _ sg => ?_⟩
  have h1 := sum_sigMax_le sg (pairLoad G ℓU ℓV) _ (by simpa [hW] using hload)
  rw [hW] at h1
  exact h1.trans (sq_mul_div_add_le _ _ _)

end Words

end TC0SubExp.Uniform.Side
