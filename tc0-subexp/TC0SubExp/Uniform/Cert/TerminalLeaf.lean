import TC0SubExp.Uniform.Cert.TerminalOrb

/-!
# The terminal expansion of a leaf with its lists named (stage U5, part MT)

The producing statements of `Certified/TerminalLeaf.lean` with the list of flat first-order
steps named (pack, generator, realized statement, the library's statement recovered).

* The three generic rules `tab_const₀`, `prod_eq_zero₀`, `scalar_shuffle₀` (namespace
  `Cert`). `prod_eq_zero₀` splits its product at the zero factor; the library's proof takes
  the split by `List.append_of_mem` (an existence), so the twin is stated for the split
  `l₁ ++ e :: l₂` given explicitly, and the library's statement is recovered from it.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

universe u

section Generic

variable {V : Type u} [DecidableEq V]

namespace L

/-- `Cert.Derives.tab_const₀`. -/
@[blueprint "uni:mt-tab-const0-pack"
  (statement := /-- The pack of \texttt{tab\_const0}: a list of flat steps realizing, for a
    constant table $f\equiv k$ and $|\mathrm{Tab}_f(\mathbf x)|+|\underline k|+2\le W$,
    $\mathsf{Cert}[c,(W+1)W]\vdash\ \Rightarrow\mathrm{Tab}_f(\mathbf x)=\underline k$. -/)]
def tabConst₀.pack (xs : List V) (f : List Bool → ℤ) (k : ℤ) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      (∀ a : List Bool, a.length = xs.length → f a = k) →
      (tab xs f).size + (const k : Expr V).size + 2 ≤ W →
      LRealizes ρ H c ((W + 1) * W) ([] ⟹ᶜ [.eq (tab xs f) (const k)])} :=
  ⟨_, fun {H c W} hf hW => by
    refine (LRealizes.tab_const (H := H) (Γ := []) xs f k hf
      (Example.depthList_nil_le c)).mono_cost ?_
    have h2 : 2 ^ xs.length ≤ (tab xs f).size := by
      simp only [Expr.size]
      exact Nat.le_mul_of_pos_right _ (by omega)
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (by omega) hW⟩

/-- The generator of `tab_const₀`. -/
@[blueprint "uni:mt-tab-const0-gen"
  (statement := /-- The generator of \texttt{tab\_const0}. -/)]
def tabConst₀.gen (xs : List V) (f : List Bool → ℤ) (k : ℤ) : List (FStep V) :=
  (tabConst₀.pack xs f k).1

/-- `Cert.Derives.prod_eq_zero₀`, for the product split at the zero factor. -/
@[blueprint "uni:mt-prod-eq-zero0-pack"
  (statement := /-- The pack of \texttt{prod\_eq\_zero0} for the product split at its zero
    factor, $\prod(\mathbf a,e,\mathbf b)$: from a list realizing $\Rightarrow e=\underline0$
    it builds a list realizing $\Rightarrow\prod(\mathbf a,e,\mathbf b)=\underline0$ with the
    library's cost. -/)]
def prodEqZero₀.pack (l₁ l₂ : List (Expr V)) (e : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s W dd : ℕ},
      LRealizes π H c s ([] ⟹ᶜ [.eq e (const 0)]) → sizeList (l₁ ++ e :: l₂) + 4 ≤ W →
      opDepthList (l₁ ++ e :: l₂) ≤ dd → dd + 5 ≤ c →
      LRealizes ρ H c (10 ^ 9 * (W + 4) ^ 2 + 10 ^ 7 * s)
        ([] ⟹ᶜ [.eq (prod (l₁ ++ e :: l₂)) (const 0)])} :=
  ⟨_, fun {H c s W dd} h hW hd hc => by
    simp only [sizeList_append, sizeList] at hW
    simp only [opDepthList_append, opDepthList] at hd
    have a1 := LRealizes.prod_append₀ (H := H) (c := c) l₁ (e :: l₂) (W := W)
      (by simp only [sizeList]; omega) (by simp only [opDepthList]; omega)
    have a2 := LRealizes.prod_cons₀ (H := H) (c := c) e l₂ (W := W) (by omega) (by omega)
    have a3 := LRealizes.mul_right₀ (prod l₂) (W := W) (by simp only [Expr.size]; omega) h
      (by simp only [opDepth]; omega)
    have a4 := LRealizes.zero_mul₀ (H := H) (c := c) (prod l₂) (W := W)
      (by simp only [Expr.size]; omega) (by simp only [opDepth]; omega)
    have a5 := (a2.eq_trans₀ a3).eq_trans₀ a4
    have a6 := LRealizes.mul_left₀ (prod l₁) (W := W) (by simp only [Expr.size]; omega) a5
      (by simp only [opDepth, opDepthList]; omega)
    have a7 := LRealizes.mul_zero₀ (H := H) (c := c) (prod l₁) (W := W)
      (by simp only [Expr.size]; omega) (by simp only [opDepth]; omega)
    refine ((a1.eq_trans₀ a6).eq_trans₀ a7).mono_cost ?_
    linarith [Nat.zero_le (W ^ 2), Nat.zero_le W, Nat.zero_le s]⟩

/-- The generator of `prod_eq_zero₀`. -/
@[blueprint "uni:mt-prod-eq-zero0-gen"
  (statement := /-- The generator of \texttt{prod\_eq\_zero0}, a function of $\mathbf a$,
    $\mathbf b$, $e$ and the list of the premise. -/)]
def prodEqZero₀.gen (l₁ l₂ : List (Expr V)) (e : Expr V) (π : List (FStep V)) :
    List (FStep V) :=
  (prodEqZero₀.pack l₁ l₂ e π).1

/-- `Cert.Derives.scalar_shuffle₀`. -/
@[blueprint "uni:mt-scalar-shuffle0-pack"
  (statement := /-- The pack of \texttt{scalar\_shuffle0}: from a list realizing
    $\Rightarrow\Phi\cdot F=R$ a list realizing $\Rightarrow\Phi\cdot(\underline
    a\cdot(\underline b\cdot F))=\underline{ab}\cdot R$ with the library's cost. -/)]
def scalarShuffle₀.pack (Φ F R : Expr V) (a b : ℤ) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s W : ℕ},
      LRealizes π H c s ([] ⟹ᶜ [.eq (mul Φ F) R]) →
      Φ.size + F.size + (const a : Expr V).size + (const b : Expr V).size
        + (const (a * b) : Expr V).size + 8 ≤ W →
      max Φ.opDepth F.opDepth + 3 ≤ c → R.opDepth + 1 ≤ c →
      LRealizes ρ H c (10 ^ 10 * (W + 1) + 200 * s)
        ([] ⟹ᶜ [.eq (mul Φ (mul (const a) (mul (const b) F))) (mul (const (a * b)) R)])} :=
  ⟨_, fun {H c s W} h hW hc hR => by
    have s1 := (LRealizes.mul_assoc₀ (H := H) (c := c) (const a) (const b) F (W := W)
      (by omega) (by simp only [opDepth]; omega)).eq_symm₀
    have s2 := LRealizes.closed_eq₀ (H := H) (c := c) (mul (const a) (const b))
      (const (a * b)) (W := W) (by simp only [Expr.size] at hW ⊢; omega) rfl rfl
      (fun σ => by simp [eval]) (by simp only [opDepth]; omega)
    have s2' := LRealizes.mul_right₀ F (W := W) (by omega) s2 (by simp only [opDepth]; omega)
    have s12 := s1.eq_trans₀ s2'
    have s3 := LRealizes.mul_left₀ Φ (W := W) (by omega) s12 (by simp only [opDepth]; omega)
    have s4 := (LRealizes.mul_assoc₀ (H := H) (c := c) Φ (const (a * b)) F (W := W)
      (by omega) (by simp only [opDepth]; omega)).eq_symm₀
    have s5 := LRealizes.mul_right₀ F (W := W) (by omega)
      (LRealizes.mul_comm₀ (H := H) (c := c) Φ (const (a * b)) (W := W) (by omega)
        (by simp only [opDepth]; omega)) (by simp only [opDepth]; omega)
    have s6 := LRealizes.mul_assoc₀ (H := H) (c := c) (const (a * b)) Φ F (W := W) (by omega)
      (by simp only [opDepth]; omega)
    have s7 := LRealizes.mul_left₀ (const (a * b)) (W := W) (by omega) h
      (by simp only [opDepth]; omega)
    refine ((((s3.eq_trans₀ s4).eq_trans₀ s5).eq_trans₀ s6).eq_trans₀ s7).mono_cost ?_
    linarith [Nat.zero_le W, Nat.zero_le s]⟩

/-- The generator of `scalar_shuffle₀`. -/
@[blueprint "uni:mt-scalar-shuffle0-gen"
  (statement := /-- The generator of \texttt{scalar\_shuffle0}. -/)]
def scalarShuffle₀.gen (Φ F R : Expr V) (a b : ℤ) (π : List (FStep V)) : List (FStep V) :=
  (scalarShuffle₀.pack Φ F R a b π).1

end L

@[blueprint "uni:mt-lrealizes-tab-const0"
  (statement := /-- \emph{Constant tables, budget form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.tab_const₀ {H : Set (Judgement V)} {c : ℕ} (xs : List V) (f : List Bool → ℤ)
    (k : ℤ) {W : ℕ} (hf : ∀ a : List Bool, a.length = xs.length → f a = k)
    (hW : (tab xs f).size + (const k : Expr V).size + 2 ≤ W) :
    LRealizes (L.tabConst₀.gen xs f k) H c ((W + 1) * W) ([] ⟹ᶜ [.eq (tab xs f) (const k)]) :=
  (L.tabConst₀.pack xs f k).2 hf hW

@[blueprint "uni:mt-lrealizes-prod-eq-zero0"
  (statement := /-- \emph{A product with a zero factor, with the list named}, for the product
    split at the factor: under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.prod_eq_zero₀ {H : Set (Judgement V)} {c : ℕ} (l₁ l₂ : List (Expr V))
    {e : Expr V} {π : List (FStep V)} {s W dd : ℕ}
    (h : LRealizes π H c s ([] ⟹ᶜ [.eq e (const 0)])) (hW : sizeList (l₁ ++ e :: l₂) + 4 ≤ W)
    (hd : opDepthList (l₁ ++ e :: l₂) ≤ dd) (hc : dd + 5 ≤ c) :
    LRealizes (L.prodEqZero₀.gen l₁ l₂ e π) H c (10 ^ 9 * (W + 4) ^ 2 + 10 ^ 7 * s)
      ([] ⟹ᶜ [.eq (prod (l₁ ++ e :: l₂)) (const 0)]) :=
  (L.prodEqZero₀.pack l₁ l₂ e π).2 h hW hd hc

@[blueprint "uni:mt-lrealizes-scalar-shuffle0"
  (statement := /-- \emph{Two constant factors, with the list named}, under the hypotheses and
    with the cost of the library's rule. -/)]
theorem LRealizes.scalar_shuffle₀ {H : Set (Judgement V)} {c : ℕ} (Φ F R : Expr V) (a b : ℤ)
    {π : List (FStep V)} {s W : ℕ} (h : LRealizes π H c s ([] ⟹ᶜ [.eq (mul Φ F) R]))
    (hW : Φ.size + F.size + (const a : Expr V).size + (const b : Expr V).size
      + (const (a * b) : Expr V).size + 8 ≤ W)
    (hc : max Φ.opDepth F.opDepth + 3 ≤ c) (hR : R.opDepth + 1 ≤ c) :
    LRealizes (L.scalarShuffle₀.gen Φ F R a b π) H c (10 ^ 10 * (W + 1) + 200 * s)
      ([] ⟹ᶜ [.eq (mul Φ (mul (const a) (mul (const b) F))) (mul (const (a * b)) R)]) :=
  (L.scalarShuffle₀.pack Φ F R a b π).2 h hW hc hR

end Generic

section Recovered

example : type_of% @Derives.tab_const₀.{u} := by
  intro V H c xs f k W hf hW
  classical
  exact (LRealizes.tab_const₀ xs f k hf hW).derives

example : type_of% @Derives.prod_eq_zero₀.{u} := by
  intro V H c es e he s W dd h hW hd hc
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  exact (LRealizes.prod_eq_zero₀ l₁ l₂ h hW hd hc).derives

example : type_of% @Derives.scalar_shuffle₀.{u} := by
  intro V H c Φ F R a b s W h hW hc hR
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.scalar_shuffle₀ Φ F R a b h hW hc hR).derives

end Recovered

end Cert

/-! ### Renaming of lists of expressions -/

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

universe v w u₁ u₂ u₃

section RenameLists

variable {V : Type v} {V' : Type w}

@[blueprint "uni:mt-rename-prod"
  (statement := /-- $(\prod\mathbf e)^\theta=\prod(\mathbf e^\theta)$. -/)]
theorem rename_prod (θ : V → V') (l : List (Expr V)) :
    (prod l).rename θ = prod (l.map (Expr.rename θ)) := by
  simp only [Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:mt-rename-sum"
  (statement := /-- $(\sum\mathbf e)^\theta=\sum(\mathbf e^\theta)$. -/)]
theorem rename_sum (θ : V → V') (l : List (Expr V)) :
    (sum l).rename θ = sum (l.map (Expr.rename θ)) := by
  simp only [Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:mt-size-list-map-rename"
  (statement := /-- Renaming keeps the total size of a list of expressions. -/)]
theorem sizeList_rename_map (θ : V → V') (l : List (Expr V)) :
    sizeList (l.map (Expr.rename θ)) = sizeList l := by
  have h := Expr.size_rename θ (prod l)
  rw [rename_prod] at h
  simpa only [Expr.size, Nat.add_right_cancel_iff] using h

@[blueprint "uni:mt-depth-list-map-rename"
  (statement := /-- Renaming keeps the operation depth of a list of expressions. -/)]
theorem opDepthList_rename_map (θ : V → V') (l : List (Expr V)) :
    opDepthList (l.map (Expr.rename θ)) = opDepthList l := by
  have h := Expr.opDepth_rename θ (prod l)
  rw [rename_prod] at h
  simpa only [Expr.opDepth, Nat.add_right_cancel_iff] using h

@[blueprint "uni:mt-rename-id-fun"
  (statement := /-- Renaming along the identity is the identity function. -/)]
theorem rename_id_fun : (Expr.rename id : Expr V → Expr V) = id := funext rename_id'

end RenameLists

/-! ### The predicates regrouped by physical block -/

/-- The cost of `phi_blocks`. -/
@[blueprint "uni:mt-phi-cost"
  (statement := /-- The cost $13(600(W+1)^2(W+4)+6300(W+1)(W+4))$ of \texttt{phi\_blocks}. -/)]
def phiCost (W : ℕ) : ℕ := 13 * (600 * (W + 1) ^ 2 * (W + 4) + 9 * (700 * (W + 1) * (W + 4)))

section PhiList

variable {V : Type v} [DecidableEq V]

namespace L

/-- `Certified.phi_blocks` in list form: a flat product `ps` regrouped into the products of
the lists `bs[g]`. -/
@[blueprint "uni:mt-phi-list-pack"
  (statement := /-- \texttt{phi\_blocks} in list form: for a permutation of a flat product
    $\mathbf p$ onto the concatenation of lists $\mathbf b_g$, entries of depth $0$, $c\ge3$
    and $|\mathbf p|+1+|\mathbf b|\le W$, a list realizing $\Rightarrow\prod\mathbf
    p=\prod(\prod\mathbf b_g)_g$. -/)]
def phiList.pack (ps : List (Expr V)) (bs : List (List (Expr V))) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, 3 ≤ c →
      ps.Perm ((List.range bs.length).flatMap fun g => bs.getD g []) →
      (∀ e ∈ ps, e.opDepth = 0) → sizeList ps + 1 + bs.length ≤ W →
      LRealizes ρ H c (phiCost W) ([] ⟹ᶜ [.eq (prod ps)
        (prod ((List.range bs.length).map fun g => prod (bs.getD g [])))])} :=
  ⟨_, fun {H c W} hc hperm hd hW => by
    have hs := Lists.sizeList_perm hperm
    have d1 : opDepthList ps ≤ 0 := opDepthList_le_iff.2 fun e he => (hd e he).le
    have d2 := Lists.opDepthList_perm hperm
    have e1 := LRealizes.prod_perm₀ (H := H) (c := c) hperm (W := W) (by omega) (by omega)
    have e2 := LRealizes.prod_flatMap₀ (H := H) (c := c) (List.range bs.length)
      (fun g => bs.getD g []) (W := W) (by rw [← hs, List.length_range]; omega) (by omega)
    exact e1.eq_trans₀ e2.eq_symm₀⟩

/-- The generator of the regrouping by physical block, in list form. -/
@[blueprint "uni:mt-phi-list-gen"
  (statement := /-- The generator of the regrouping of a flat product, list form. -/)]
def phiList.gen (ps : List (Expr V)) (bs : List (List (Expr V))) : List (FStep V) :=
  (phiList.pack ps bs).1

end L

end PhiList

section PhiBlocks

variable {U V E : Type*} {d ℓ : ℕ} [FinEnum U] [FinEnum V] [FinEnum E] [DecidableEq E]
  [DecidableEq U] [DecidableEq V]

/-- The predicate tables of a network in the order of `Φ`. -/
@[blueprint "uni:mt-phi-ps"
  (statement := /-- The predicate tables of a network in the order of $\Phi$. -/)]
noncomputable def phiPs (N : Network U V E) : List (Expr (E ⊕ E)) :=
  (enum U).map N.predUExpr ++ (enum V).map N.predVExpr

/-- The predicate tables of every physical block of a direction. -/
@[blueprint "uni:mt-phi-bs"
  (statement := /-- The predicate tables of every physical block of a direction. -/)]
noncomputable def phiBs (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ) (s : Fin d) :
    List (List (Expr (E ⊕ E))) :=
  (List.finRange ℓ).map fun g => ((enum U).filter fun u => A.labU u s = g).map N.predUExpr ++
    ((enum V).filter fun v => A.labV v s = g).map N.predVExpr

namespace L

/-- The generator of `phi_blocks`, renamed along `θ`. -/
@[blueprint "uni:mt-phi-gen-r"
  (statement := /-- The generator of \texttt{phi\_blocks} renamed along $\theta$: the list form
    at the renamed predicate tables. -/)]
noncomputable def phi.genR {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V') (N : Network U V E)
    (A : Atlas.Atlas N.toBigraph d ℓ) (s : Fin d) : List (FStep V') :=
  phiList.gen ((phiPs N).map (Expr.rename θ)) ((phiBs N A s).map (List.map (Expr.rename θ)))

/-- The generator of `phi_blocks`. -/
@[blueprint "uni:mt-phi-gen"
  (statement := /-- The generator of \texttt{phi\_blocks}. -/)]
noncomputable def phi.gen (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ) (s : Fin d) :
    List (FStep (E ⊕ E)) :=
  phiList.gen (phiPs N) (phiBs N A s)

@[blueprint "uni:mt-phi-gen-r-id"
  (statement := /-- Renamed along the identity, the generator of \texttt{phi\_blocks} is the
    generator. -/)]
theorem phi.genR_id (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ) (s : Fin d) :
    phi.genR id N A s = phi.gen N A s := by
  simp only [phi.genR, phi.gen, rename_id_fun, List.map_id_fun, List.map_id]

end L

@[blueprint "uni:mt-map-range-phi-bs"
  (statement := /-- The products of the renamed lists of the blocks are the renamed
    $\Phi_{s,g}$. -/)]
theorem map_range_phiBs (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ) (s : Fin d)
    {V' : Type w} (θ : E ⊕ E → V') :
    (List.range ((phiBs N A s).map (List.map (Expr.rename θ))).length).map (fun g =>
      prod (((phiBs N A s).map (List.map (Expr.rename θ))).getD g [])) =
      ((List.finRange ℓ).map fun g => N.phiBlockExpr A s g).map (Expr.rename θ) := by
  rw [map_range_getD _ [] prod rfl, phiBs, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, Network.phiBlockExpr, rename_prod]

/-- **The predicates regrouped by physical block, renamed, with the list named.** -/
@[blueprint "uni:mt-phi-blocks-rename"
  (statement := /-- \textbf{The predicates regrouped by physical block, renamed, with the list
    named}, with the library's cost and hypotheses. -/)]
theorem LRealizes.phi_blocks_rename (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (s : Fin d) {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V') {c W : ℕ}
    {H : Set (Judgement V')} (hc : 3 ≤ c) (hW : N.phiExpr.size + ℓ ≤ W) :
    LRealizes (L.phi.genR θ N A s) H c (phiCost W)
      ([] ⟹ᶜ [.eq (N.phiExpr.rename θ)
        ((Expr.prod ((List.finRange ℓ).map fun g => N.phiBlockExpr A s g)).rename θ)]) := by
  have key := (L.phiList.pack ((phiPs N).map (Expr.rename θ))
    ((phiBs N A s).map (List.map (Expr.rename θ)))).2 (H := H) (c := c) (W := W) hc ?perm ?d ?W
  · change LRealizes _ H c (phiCost W) ([] ⟹ᶜ [.eq ((prod (phiPs N)).rename θ)
      ((Expr.prod ((List.finRange ℓ).map fun g => N.phiBlockExpr A s g)).rename θ)])
    rw [rename_prod, rename_prod, ← map_range_phiBs]
    exact key
  case perm =>
    have h := flatMap_eq_flatMap_range_getD ((phiBs N A s).map (List.map (Expr.rename θ))) []
      id
    simp only [id] at h
    rw [← h, List.flatMap_map]
    refine ((N.perm_phiBlocks A s).map (Expr.rename θ)).symm.trans (List.Perm.of_eq ?_)
    simp only [phiBs, List.flatMap_map, List.map_flatMap]
    rfl
  case d =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    rw [Expr.opDepth_rename]
    rcases List.mem_append.1 he' with he' | he'
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 he'
      rfl
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he'
      rfl
  case W =>
    rw [sizeList_rename_map, List.length_map, phiBs, List.length_map, List.length_finRange]
    simp only [Network.phiExpr, Expr.size] at hW
    exact hW

/-- **The predicates regrouped by physical block, with the list named.** -/
@[blueprint "uni:mt-phi-blocks"
  (statement := /-- \textbf{The predicates regrouped by physical block, with the list named}
    (\texttt{phi\_blocks}). -/)]
theorem LRealizes.phi_blocks (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ) (s : Fin d)
    {c W : ℕ} {H : Set (Judgement (E ⊕ E))} (hc : 3 ≤ c) (hW : N.phiExpr.size + ℓ ≤ W) :
    LRealizes (L.phi.gen N A s) H c (phiCost W)
      ([] ⟹ᶜ [.eq N.phiExpr (.prod ((List.finRange ℓ).map fun g => N.phiBlockExpr A s g))]) := by
  have h := LRealizes.phi_blocks_rename N A s id (H := H) hc hW
  rwa [L.phi.genR_id, rename_id', rename_id'] at h

example : type_of% @phi_blocks := by
  intro U V E d L _ _ _ _ _ _ N A s c W H hc hW
  exact (LRealizes.phi_blocks N A s hc hW).derives

end PhiBlocks

/-! ### A leaf without records -/

/-- The cost of `leaf_zero` at the budget `W`. -/
@[blueprint "uni:mt-leaf-zero-cost"
  (statement := /-- The cost of the derivation of a leaf without records at the budget $W$ (the
    costs of its rules composed). -/)]
def leafZeroCost (W : ℕ) : ℕ :=
  13 * (13 * (13 * (4 * W + 4 + 13 * (13 * (4 * W + 4 + (10 ^ 9 * (W + 4) ^ 2 +
    10 ^ 7 * ((W + 1) * W))) + 4010 * (W + 1))) + 4010 * (W + 1)) + (2 * W + 4))

@[blueprint "uni:mt-leaf-zero-cost-poly"
  (statement := /-- The cost of a leaf without records is polynomially bounded. -/)]
theorem leafZeroCost_polyBdd : Order.PolyBdd leafZeroCost := by
  unfold leafZeroCost
  polyBdd_tac

section LeafZeroList

variable {V : Type v} [DecidableEq V]

namespace L

/-- `Certified.leaf_zero` in list form: `Φ · (g · ∏(l₁, Tab_f(xs), l₂)) = ∑()` for a zero
table `f`. -/
@[blueprint "uni:mt-leaf-zero-list-pack"
  (statement := /-- \texttt{leaf\_zero} in list form: for a zero table $\mathrm{Tab}_f(\mathbf
    x)$ inside a product $\prod(\mathbf a,\mathrm{Tab}_f(\mathbf x),\mathbf b)$ of tables, a
    list realizing $\Rightarrow\Phi\cdot(\underline g\cdot\prod(\dots))=\sum()$. -/)]
def leafZeroList.pack (Φ : Expr V) (g : ℤ) (l₁ : List (Expr V)) (xs : List V)
    (f : List Bool → ℤ) (l₂ : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, 5 ≤ c →
      (∀ a : List Bool, a.length = xs.length → f a = 0) → Φ.opDepth ≤ 1 →
      (∀ e ∈ l₁ ++ tab xs f :: l₂, e.opDepth = 0) → g.natAbs ≤ 1 →
      Φ.size + (prod (l₁ ++ tab xs f :: l₂)).size + 16 ≤ W →
      LRealizes ρ H c (leafZeroCost W)
        ([] ⟹ᶜ [.eq (mul Φ (mul (const g) (prod (l₁ ++ tab xs f :: l₂)))) (sum [])])} :=
  ⟨_, fun {H c W} hc hf dΦ hd hg hW => by
    have hω : (tab xs f).size ≤ sizeList (l₁ ++ tab xs f :: l₂) :=
      size_le_sizeList (List.mem_append_right _ List.mem_cons_self)
    have hε : (const g : Expr V).size ≤ 3 := Atlas.Atlas.size_const_le hg
    have h0s : (const 0 : Expr V).size = 2 := by simp [Expr.size]
    have dL : opDepthList (l₁ ++ tab xs f :: l₂) ≤ 0 :=
      opDepthList_le_iff.2 fun e he => (hd e he).le
    simp only [Expr.size] at hW
    have z1 := Cert.LRealizes.tab_const₀ (H := H) (c := c) xs f 0 hf (W := W)
      (by rw [h0s]; omega)
    have z2 := Cert.LRealizes.prod_eq_zero₀ (H := H) (c := c) l₁ l₂ z1 (W := W) (by omega) dL
      (by omega)
    have z3 := LRealizes.mul_left₀ (const g) (W := W) (by omega) z2
      (by simp only [Expr.opDepth]; omega)
    have z4 := LRealizes.mul_zero₀ (H := H) (c := c) (const g : Expr V) (W := W) (by omega)
      (by simp only [Expr.opDepth]; omega)
    have z5 := LRealizes.mul_left₀ Φ (W := W) (by omega) (z3.eq_trans₀ z4)
      (by simp only [Expr.opDepth]; omega)
    have z6 := LRealizes.mul_zero₀ (H := H) (c := c) Φ (W := W) (by omega) (by omega)
    have z7 := LRealizes.closed_eq₀ (H := H) (c := c) (const 0 : Expr V) (sum [])
      (W := W) (by simp only [Expr.size, sizeList] at h0s ⊢; omega) rfl rfl
      (fun σ => by simp [Expr.eval, Expr.evalList])
      (by simp only [Expr.opDepth, opDepthList]; omega)
    exact (z5.eq_trans₀ z6).eq_trans₀ z7⟩

/-- The generator of a leaf without records, in list form. -/
@[blueprint "uni:mt-leaf-zero-list-gen"
  (statement := /-- The generator of a leaf without records, list form. -/)]
def leafZeroList.gen (Φ : Expr V) (g : ℤ) (l₁ : List (Expr V)) (xs : List V)
    (f : List Bool → ℤ) (l₂ : List (Expr V)) : List (FStep V) :=
  (leafZeroList.pack Φ g l₁ xs f l₂).1

end L

end LeafZeroList

section LeafZero

open Atlas Kernel Lift

variable {U V E : Type*} {d ℓ : ℕ} [FinEnum U] [FinEnum V] [Fintype E] [FinEnum E]
  [DecidableEq E] [DecidableEq U] [DecidableEq V]

/-- The coefficient `A_λ` as a product over a list of the orbits. -/
@[blueprint "uni:mt-coeff-expr-l"
  (statement := /-- The expression of $A_\lambda$ as the product over a list of the orbits. -/)]
noncomputable def coeffExprL {G : Bigraph U V E} (A : Atlas.Atlas G d ℓ) (os : List A.Orbit)
    (lam : A.Index) : Expr (E ⊕ E) :=
  .prod (os.map fun ω => A.orbitCoeffExpr ω (lam ω))

omit [FinEnum U] [FinEnum V] [DecidableEq U] [DecidableEq V] in
@[blueprint "uni:mt-coeff-expr-l-enum"
  (statement := /-- At the enumeration of the orbits it is the library's expression of
    $A_\lambda$. -/)]
theorem coeffExprL_enum {G : Bigraph U V E} (A : Atlas.Atlas G d ℓ) [FinEnum A.Orbit]
    (lam : A.Index) : coeffExprL A (enum A.Orbit) lam = A.coeffExpr lam := rfl

omit [Fintype E] in
@[blueprint "uni:mt-map-split-idx-of"
  (statement := /-- A list is split at the first occurrence of an element:
    $f(l)=f(l_{<k}),f(a),f(l_{>k})$ with $k$ the index of $a$. -/)]
theorem map_split_idxOf {α β : Type*} [DecidableEq α] (f : α → β) {l : List α} {a : α}
    (ha : a ∈ l) : l.map f =
      (l.take (l.idxOf a)).map f ++ f a :: (l.drop (l.idxOf a + 1)).map f := by
  have hk : l.idxOf a < l.length := List.idxOf_lt_length_iff.2 ha
  conv_lhs => rw [← List.take_append_drop (l.idxOf a) l, List.drop_eq_getElem_cons hk]
  rw [List.getElem_idxOf hk, List.map_append, List.map_cons]

namespace L

/-- The generator of `leaf_zero`, renamed along `θ`. -/
@[blueprint "uni:mt-leaf-zero-gen-r"
  (statement := /-- The generator of \texttt{leaf\_zero} renamed along $\theta$: the list form
    at the renamed coefficient tables split at the first occurrence of $\omega_0$ in $o$. -/)]
noncomputable def leafZero.genR {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V')
    (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ) (os : List A.Orbit) (lam : A.Index)
    (ω₀ : A.Orbit) : List (FStep V') :=
  leafZeroList.gen (N.phiExpr.rename θ) A.globalSign
    (((os.take (os.idxOf ω₀)).map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ))
    ((A.orbitVars ω₀).map θ)
    (fun a => tagCoeff (A.orbitDim ω₀) (A.rowLabel ω₀ (endU (assignOf (A.orbitVars ω₀) a)))
      (A.colLabel ω₀ (endV (assignOf (A.orbitVars ω₀) a))) (lam ω₀))
    (((os.drop (os.idxOf ω₀ + 1)).map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ))

end L

/-- **A leaf without records, renamed, with the list named.** -/
@[blueprint "uni:mt-leaf-zero-rename"
  (statement := /-- \textbf{A leaf without records, renamed, with the list named}, for a list
    $o$ of the orbits. -/)]
theorem LRealizes.leaf_zero_rename (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ω₀ : A.Orbit) {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V') {c W : ℕ}
    {H : Set (Judgement V')} (hπ : IsAdaptedFamily π)
    (h0 : orbitRecs (ω₀.signature.dirIndex s) (lam ω₀) = ∅) (hc : 5 ≤ c)
    (hW : N.phiExpr.size + (coeffExprL A os lam).size + 16 ≤ W) :
    LRealizes (L.leafZero.genR θ N A os lam ω₀) H c (leafZeroCost W)
      ([] ⟹ᶜ [.eq ((Expr.mul N.phiExpr (.mul (.const A.globalSign) (coeffExprL A os lam))).rename
        θ) (.sum [])]) := by
  have hsplit := map_split_idxOf (fun ω => A.orbitCoeffExpr ω (lam ω)) (hos.2 ω₀)
  have key := (L.leafZeroList.pack (N.phiExpr.rename θ) A.globalSign
    (((os.take (os.idxOf ω₀)).map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ))
    ((A.orbitVars ω₀).map θ)
    (fun a => tagCoeff (A.orbitDim ω₀) (A.rowLabel ω₀ (endU (assignOf (A.orbitVars ω₀) a)))
      (A.colLabel ω₀ (endV (assignOf (A.orbitVars ω₀) a))) (lam ω₀))
    (((os.drop (os.idxOf ω₀ + 1)).map fun ω => A.orbitCoeffExpr ω (lam ω)).map
      (Expr.rename θ))).2 (H := H) (c := c) (W := W) hc
    (fun a _ => A.tagCoeff_eq_zero_of_recs_empty π hπ s ω₀ _ h0 _ _)
    (by rw [Expr.opDepth_rename]; exact N.opDepth_phiExpr_le) ?d
    (A.natAbs_globalSign).le ?W
  · have e : (coeffExprL A os lam).rename θ = prod
        ((((os.take (os.idxOf ω₀)).map fun ω => A.orbitCoeffExpr ω (lam ω)).map
          (Expr.rename θ)) ++ tab ((A.orbitVars ω₀).map θ) (fun a =>
            tagCoeff (A.orbitDim ω₀) (A.rowLabel ω₀ (endU (assignOf (A.orbitVars ω₀) a)))
              (A.colLabel ω₀ (endV (assignOf (A.orbitVars ω₀) a))) (lam ω₀)) ::
          (((os.drop (os.idxOf ω₀ + 1)).map fun ω => A.orbitCoeffExpr ω (lam ω)).map
            (Expr.rename θ))) := by
      rw [coeffExprL, hsplit, rename_prod, List.map_append, List.map_cons]
      rfl
    change LRealizes _ H c (leafZeroCost W) ([] ⟹ᶜ [.eq (mul (N.phiExpr.rename θ)
      (mul (const A.globalSign) ((coeffExprL A os lam).rename θ))) (sum [])])
    rw [e]
    exact key
  case d =>
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      rw [Expr.opDepth_rename]
      obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he'
      rfl
    · rcases List.mem_cons.1 he with rfl | he
      · rfl
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        rw [Expr.opDepth_rename]
        obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he'
        rfl
  case W =>
    have e : prod ((((os.take (os.idxOf ω₀)).map fun ω => A.orbitCoeffExpr ω (lam ω)).map
          (Expr.rename θ)) ++ tab ((A.orbitVars ω₀).map θ) (fun a =>
            tagCoeff (A.orbitDim ω₀) (A.rowLabel ω₀ (endU (assignOf (A.orbitVars ω₀) a)))
              (A.colLabel ω₀ (endV (assignOf (A.orbitVars ω₀) a))) (lam ω₀)) ::
          (((os.drop (os.idxOf ω₀ + 1)).map fun ω => A.orbitCoeffExpr ω (lam ω)).map
            (Expr.rename θ))) = (coeffExprL A os lam).rename θ := by
      rw [coeffExprL, hsplit, rename_prod, List.map_append, List.map_cons]
      rfl
    rw [e, Expr.size_rename, Expr.size_rename]
    exact hW

/-- **A leaf without records is zero, with the list named** (`leaf_zero` on a list of the
orbits). -/
@[blueprint "uni:mt-leaf-zero"
  (statement := /-- \textbf{A leaf without records is zero, with the list named}
    (\texttt{leaf\_zero} on an enumeration of the orbits). -/)]
theorem LRealizes.leaf_zero : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [FinEnum U] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq U]
    [DecidableEq V] [DecidableEq E] (N : Network U V E) (d ℓ : ℕ)
    (A : Atlas.Atlas N.toBigraph d ℓ) (os : List A.Orbit), Uniform.Side.IsEnum os →
    ∀ (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ω₀ : A.Orbit) (c W : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → orbitRecs (ω₀.signature.dirIndex s) (lam ω₀) = ∅ → 5 ≤ c →
    N.phiExpr.size + (coeffExprL A os lam).size + 16 ≤ W →
    LRealizes (L.leafZero.genR id N A os lam ω₀) H c (p W)
      ([] ⟹ᶜ [.eq (.mul N.phiExpr (.mul (.const A.globalSign) (coeffExprL A os lam)))
        (.sum [])]) :=
  ⟨leafZeroCost, leafZeroCost_polyBdd, fun U V E _ _ _ _ _ _ _ N d ℓ A os hos π s lam ω₀ c W H
    hπ h0 hc hW => by
    have h := LRealizes.leaf_zero_rename N A hos π s lam ω₀ id (H := H) hπ h0 hc hW
    rwa [rename_id'] at h⟩

example : type_of% @leaf_zero.{u₁, u₂, u₃} := by
  obtain ⟨p, hp, h⟩ := LRealizes.leaf_zero.{u₁, u₂, u₃}
  refine ⟨p, hp, fun U V E _ _ _ _ _ _ _ _ _ N d L A _ π s lam ω₀ c W H hπ h0 hc hW => ?_⟩
  exact (h U V E N d L A (enum A.Orbit) (isEnum_enum _) π s lam ω₀ c W H hπ h0 hc hW).derives

end LeafZero

/-! ### The terminal representation and the tuple of length one -/

section Reindex

open Atlas Kernel Lift

variable {U V E : Type*} {d ℓ : ℕ} [Fintype U] [Fintype V] [Fintype E] [FinEnum E]
  [DecidableEq E]

/-- The expression of a block product with its terms over an explicit list. -/
@[blueprint "uni:mt-to-expr-l"
  (statement := /-- The expression of a block product with its terms over an explicit list of
    indices. -/)]
noncomputable def toExprL {X ι : Type*} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} (F : BlockProduct blk ι)
    (l : List ι) : Expr X :=
  .sum (l.map F.termExpr)

@[blueprint "uni:mt-to-expr-l-enum"
  (statement := /-- Over the enumeration of the index type it is the library's expression. -/)]
theorem toExprL_enum {X ι : Type*} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) : toExprL F (enum ι) = F.toExpr := rfl

@[blueprint "uni:mt-perm-enum-of-is-enum"
  (statement := /-- An enumeration of a type is a permutation of its \texttt{FinEnum} list. -/)]
theorem perm_enum_of_isEnum {α : Type*} [FinEnum α] {l : List α} (hl : Uniform.Side.IsEnum l) :
    l.Perm (enum α) :=
  (List.perm_ext_iff_of_nodup hl.1 (nodup_enum α)).2 fun a => by simp [hl.2 a, mem_enum]

namespace L

/-- The generator of `leaf_reindex` for explicit lists of the records and of the tuple
records, renamed along `θ`. -/
@[blueprint "uni:mt-leaf-reindex-gen-r"
  (statement := /-- The generator of \texttt{leaf\_reindex} for explicit lists of the records
    and the tuple records, renamed along $\theta$: one permutation of a sum. -/)]
noncomputable def leafReindex.genR {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V')
    (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) (l₁ : List ↥(A.records s (μ default)))
    (l₂ : List ↥(A.tupleRecords s μ)) : List (FStep V') :=
  Cert.L.sumPerm₀.gen ((l₁.map (N.terminalRep A π s (μ default)).termExpr).map (Expr.rename θ))
    ((l₂.map (N.tupleRep A π s [] μ).termExpr).map (Expr.rename θ))

end L

/-- **The terminal representation and the tuple of length one, renamed, with the list
named**, for explicit enumerations of the records and of the tuple records. -/
@[blueprint "uni:mt-leaf-reindex-rename"
  (statement := /-- \textbf{The terminal representation and the tuple of length one, renamed,
    with the list named}, for explicit enumerations. -/)]
theorem LRealizes.leaf_reindex_rename (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) {l₁ : List ↥(A.records s (μ default))}
    (hl₁ : Uniform.Side.IsEnum l₁) {l₂ : List ↥(A.tupleRecords s μ)}
    (hl₂ : Uniform.Side.IsEnum l₂) {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V') {c W : ℕ}
    {H : Set (Judgement V')} (hc : 5 ≤ c)
    (hW : (toExprL (N.tupleRep A π s [] μ) l₂).size ≤ W) :
    LRealizes (L.leafReindex.genR θ N A π s μ l₁ l₂) H c (600 * (W + 1) ^ 2 * (W + 4))
      ([] ⟹ᶜ [.eq ((toExprL (N.terminalRep A π s (μ default)) l₁).rename θ)
        ((toExprL (N.tupleRep A π s [] μ) l₂).rename θ)]) := by
  have hperm : (l₁.map (N.terminalRep A π s (μ default)).termExpr).Perm
      (l₂.map (N.tupleRep A π s [] μ).termExpr) := by
    classical
    let _ : FinEnum ↥(A.records s (μ default)) := FinEnum.ofList l₁ fun a => hl₁.2 a
    let _ : FinEnum ↥(A.tupleRecords s μ) := FinEnum.ofList l₂ fun a => hl₂.2 a
    exact ((perm_enum_of_isEnum hl₁).map _).trans
      ((N.perm_terms_tupleRep_nil A π s μ).trans ((perm_enum_of_isEnum hl₂).map _).symm)
  have hs := Lists.sizeList_perm (hperm.map (Expr.rename θ))
  have hd : opDepthList ((l₁.map (N.terminalRep A π s (μ default)).termExpr).map
      (Expr.rename θ)) ≤ 2 := by
    rw [opDepthList_rename_map]
    exact opDepthList_map_le _ _ fun ρ _ => BlockProduct.opDepth_termExpr_le _ ρ
  have hW' : sizeList ((l₁.map (N.terminalRep A π s (μ default)).termExpr).map
      (Expr.rename θ)) ≤ W := by
    rw [hs, sizeList_rename_map]
    exact (Nat.le_succ _).trans hW
  rw [toExprL, toExprL, rename_sum, rename_sum]
  exact LRealizes.sum_perm₀ (H := H) (c := c) (hperm.map (Expr.rename θ)) hW' (by omega)

@[blueprint "uni:mt-leaf-reindex"
  (statement := /-- \textbf{The terminal representation and the tuple of length one, with the
    list named} (\texttt{leaf\_reindex}). -/)]
theorem LRealizes.leaf_reindex (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) {l₁ : List ↥(A.records s (μ default))}
    (hl₁ : Uniform.Side.IsEnum l₁) {l₂ : List ↥(A.tupleRecords s μ)}
    (hl₂ : Uniform.Side.IsEnum l₂) {c W : ℕ} {H : Set (Judgement (E ⊕ E))} (hc : 5 ≤ c)
    (hW : (toExprL (N.tupleRep A π s [] μ) l₂).size ≤ W) :
    LRealizes (L.leafReindex.genR id N A π s μ l₁ l₂) H c (600 * (W + 1) ^ 2 * (W + 4))
      ([] ⟹ᶜ [.eq (toExprL (N.terminalRep A π s (μ default)) l₁)
        (toExprL (N.tupleRep A π s [] μ) l₂)]) := by
  have h := LRealizes.leaf_reindex_rename N A π s μ hl₁ hl₂ id (H := H) hc hW
  rwa [rename_id', rename_id'] at h

example : type_of% @leaf_reindex := by
  intro U V E d L _ _ _ _ _ N A π s μ _ _ c W H hc hW
  exact (LRealizes.leaf_reindex N A π s μ (l₁ := enum _) (l₂ := enum _) (isEnum_enum _)
    (isEnum_enum _) (H := H) hc hW).derives

end Reindex

end Certified

end TC0SubExp
