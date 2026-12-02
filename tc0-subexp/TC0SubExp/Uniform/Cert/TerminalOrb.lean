import TC0SubExp.Uniform.Cert.ProdSum
import TC0SubExp.Uniform.Side.TupleTab
import TC0SubExp.Certified.Terminal
import TC0SubExp.Cert.Rename

/-!
# The orbit-labelled decomposition with its list named (stage U5, part MT)

The producing statement of `Certified/TerminalOrb.lean` (`orb_core`) and its corollary
`orb_cert` (`Certified/Terminal.lean`) with the list of flat first-order steps named.

* **The list form.** `L.orbList.gen` is the library's derivation of `orb_core` written for
  lists of expressions: the wire tables `ws`, for every orbit (a position `j < n`) the wire
  tables of its wires `gs[j]`, its variables `Xs[j]`, its sign `sgs[j]`, the list `Ls[j]` of
  the table terms of its tagged coefficients, the global sign `g` and the list `ts` of the terms
  of the right side. The steps are the library's (a permutation and a grouping of the wire
  tables, one truth table per orbit, the signs, general distributivity on the lists `Ls` and a
  permutation to `ts`), with every family indexed by the positions `j < n`.
  `LRealizes.orb_list` is the realized statement under hypotheses on these lists only.
* **No order chosen by a proof.** The library writes the sums of one orbit over
  `(tagIndex D W).toList` and general distributivity over the enumeration of
  `Fintype.piFinset`; here the factor of the orbit `ω` is the list over the explicit
  enumeration `tagIndexList D W` (`Uniform/Side/TupleTab.lean`), general distributivity is the
  list form `LRealizes.prod_sum_list` (the expansion in the order of the choice sequences),
  followed by a permutation to the terms of the statement.
* **The statements on explicit lists.** The statement of `orb_core` mentions two enumerations
  (`enum A.Orbit` inside `coeffExpr`, `enum ↥(A.globalIndex w)` inside `orbSumExpr`). The
  twin `LRealizes.orb_core` is stated for an arbitrary enumeration `os` of the orbits and an
  arbitrary enumerating list `lams` of the global index set (`orbSumExprL A os lams`); the
  library's `orb_core` and `orb_cert` are recovered at `os = enum A.Orbit` and `lams` the
  values of `enum ↥(A.globalIndex w)`.
* **Renaming.** The same generator applied to the data renamed along any map
  `θ : E ⊕ E → V'` realizes the renamed judgement (`LRealizes.orb_core_rename`): renaming is
  substitution, so every hypothesis of the list form survives. With `θ` an erasure of the
  endpoint bits to numbers this is the derivation that the certificate
  (`Uniform/Cert/TerminalOrbCert.lean`) is about.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

universe u v u₁ u₂ u₃

/-! ### Lists of positions -/

section Positions

@[blueprint "uni:mt-getd-map-of-lt"
  (statement := /-- For $j<|l|$: the entry $j$ (with any default) of the image of $l$ under $f$
    is $f(l_j)$. -/)]
theorem getD_map_of_lt {β γ : Type*} (f : β → γ) {l : List β} {j : ℕ} (hj : j < l.length)
    (d : γ) : (l.map f).getD j d = f l[j] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

@[blueprint "uni:mt-getd-mem-of-lt"
  (statement := /-- For $j<|l|$ the entry $j$ of $l$ (with any default) belongs to $l$. -/)]
theorem getD_mem_of_lt {β : Type*} {l : List β} {j : ℕ} (hj : j < l.length) (d : β) :
    l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

/-- A map over a list is a map over its positions (with any default). -/
@[blueprint "uni:mt-map-range-getd"
  (statement := /-- For $|l|=n$: $(f(l_j))_{j<n}=(f(a))_{a\in l}$, with any default for the
    entries. -/)]
theorem map_range_getD {β γ : Type*} (l : List β) (d : β) (f : β → γ) {n : ℕ}
    (hn : l.length = n) : (List.range n).map (fun j => f (l.getD j d)) = l.map f := by
  subst hn
  exact (map_eq_map_range_getD l d f).symm

end Positions

/-! ### The cost of the derivation -/

/-- The cost of the derivation of the orbit-labelled decomposition at the budget `W`: the
costs of its seven steps composed as the library composes them. -/
@[blueprint "uni:mt-orb-cost"
  (statement := /-- The cost of the derivation of the orbit-labelled decomposition at the budget
    $W$: the polynomial obtained by composing the costs of the budget rules used (permutation
    and grouping of a product, congruence of products with one truth table per orbit,
    products of products, closed evaluation, general distributivity and permutation of a sum,
    four transitivities). -/)]
def orbCost (W : ℕ) : ℕ :=
  13 * (13 * (13 * (13 * (600 * (W + 1) ^ 2 * (W + 4) + 9 * (700 * (W + 1) * (W + 4))) +
    8 * (W + 1) ^ 2 * (W * (W + 2) + 1)) + 9000 * (W + 1) ^ 2 * (W + 4)) +
    13 * (2 * W + 4 + 13 * ((W + 1) * (2 * 10 ^ 8 * (W + 2) ^ 4) +
      600 * (W + 1) ^ 2 * (W + 4))))

@[blueprint "uni:mt-orb-cost-poly"
  (statement := /-- The cost $W\mapsto\mathrm{cost}_{\mathrm{orb}}(W)$ is polynomially
    bounded. -/)]
theorem orbCost_polyBdd : Order.PolyBdd orbCost := by
  unfold orbCost
  polyBdd_tac

/-! ### The list form -/

section OrbList

variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
@[blueprint "uni:mt-length-lt-size-choices"
  (statement := /-- If no list of $\mathbf L$ is empty, the number of lists of $\mathbf L$ is
    smaller than the total size of the products of the choice sequences of $\mathbf L$. -/)]
theorem length_lt_sizeList_choices {Ls : List (List (Expr V))} (hne : ∀ B ∈ Ls, B ≠ []) :
    Ls.length < sizeList ((choices Ls).map prod) := by
  have hlen : ∀ r ∈ choices Ls, r.length = Ls.length := by
    induction Ls with
    | nil => intro r hr; simp [choices] at hr; simp [hr]
    | cons A Ls ih =>
      intro r hr
      rw [choices_cons, List.mem_flatMap] at hr
      obtain ⟨r', hr', hr⟩ := hr
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr
      simp [ih (fun B hB => hne B (List.mem_cons_of_mem _ hB)) r' hr']
  obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos (length_choices_pos hne)
  have h1 := size_le_sizeList (List.mem_map_of_mem (f := prod) hr)
  have h2 := length_le_sizeList r
  rw [hlen r hr] at h2
  simp only [Expr.size] at h1
  omega

namespace L

/-- `Certified.orb_core` in list form. -/
@[blueprint "uni:mt-orb-list-pack"
  (statement := /-- The pack of the orbit-labelled decomposition in list form: a list of flat
    steps together with the proof that, under the hypotheses on the lists (a permutation of the
    wire tables onto the concatenation of the wire tables of the orbits, operation depths $0$,
    nonempty factor lists, at most $2^{|X_j|}\le W$ rows per orbit, the variables of orbit $j$
    in $X_j$, the truth-table identity of every orbit, signs of absolute value $\le1$ with
    product $g$, the expansion a permutation of the terms, $8(|a|+|b|)\le W$) and $c\ge5$, it
    realizes $\mathsf{Cert}[c,\mathrm{cost}_{\mathrm{orb}}(W)]\vdash\ \Rightarrow\prod\mathbf
    w=\underline g\cdot\sum\mathbf t$. -/)]
def orbList.pack (ws : List (Expr V)) (gs : List (List (Expr V))) (Xs : List (List V))
    (sgs : List ℤ) (g : ℤ) (Ls : List (List (Expr V))) (ts : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, 5 ≤ c →
      ws.Perm ((List.range gs.length).flatMap fun j => gs.getD j []) →
      (∀ e ∈ ws, e.opDepth = 0) → (∀ B ∈ Ls, ∀ e ∈ B, e.opDepth = 0) →
      Ls.length = gs.length → (∀ B ∈ Ls, B ≠ []) →
      (∀ j < gs.length, 2 ^ (Xs.getD j []).length ≤ W) →
      (∀ j < gs.length, ∀ e ∈ gs.getD j [], e.vars ⊆ Xs.getD j []) →
      (∀ j < gs.length, ∀ e ∈ Ls.getD j [], e.vars ⊆ Xs.getD j []) →
      (∀ j < gs.length, ∀ σ : V → Bool, (prod (gs.getD j [])).eval σ =
        (mul (const (sgs.getD j 1)) (sum (Ls.getD j []))).eval σ) →
      (∀ j < gs.length, (sgs.getD j 1).natAbs ≤ 1) → g.natAbs ≤ 1 →
      ((List.range gs.length).map fun j => sgs.getD j 1).prod = g →
      ((choices Ls).map prod).Perm ts →
      8 * ((prod ws).size + (mul (const g) (sum ts)).size) ≤ W →
      LRealizes ρ H c (orbCost W) ([] ⟹ᶜ [.eq (prod ws) (mul (const g) (sum ts))])} :=
  ⟨_, fun {H c W} hc hperm hdw hdL hLn hne hX hva hvb hval hsg hg hprod hts hW => by
    have hLn' : Ls.length = gs.length := hLn
    have hmapS : (List.range gs.length).map (fun j => sum (Ls.getD j [])) = Ls.map sum :=
      map_range_getD Ls [] sum hLn'
    /- sizes -/
    have hsa : (prod ws).size = sizeList ws + 1 := by simp only [Expr.size]
    have hsb : (mul (const g) (sum ts)).size = (const g : Expr V).size + (sizeList ts + 1) + 1 :=
      by simp only [Expr.size]
    have hsums := sizeList_sums_le_choices hne
    have hlen := length_lt_sizeList_choices hne
    have hst := Lists.sizeList_perm hts
    have hs2 := Lists.sizeList_perm hperm
    have hws : ∀ j < gs.length, sizeList (gs.getD j []) ≤ sizeList ws := fun j hj => by
      rw [hs2]
      exact sizeList_le_sizeList_flatMap (List.range gs.length) (fun j => gs.getD j [])
        (List.mem_range.2 hj)
    have hsgω : ∀ j < gs.length, (const (sgs.getD j 1) : Expr V).size ≤ 3 := fun j hj =>
      Atlas.Atlas.size_const_le (hsg j hj)
    have hsg3 : sizeList ((List.range gs.length).map fun j => (const (sgs.getD j 1) : Expr V)) ≤
        gs.length * 3 := by
      have := Certified.sizeList_map_le (List.range gs.length)
        (fun j => (const (sgs.getD j 1) : Expr V)) 3 fun j hj => hsgω j (List.mem_range.1 hj)
      rwa [List.length_range] at this
    have hsgn : (const g : Expr V).size ≤ 3 := Atlas.Atlas.size_const_le hg
    have hS : ∀ j < gs.length, (sum (Ls.getD j [])).size ≤ sizeList (Ls.map sum) := fun j hj =>
      size_le_sizeList (List.mem_map_of_mem (getD_mem_of_lt (hLn' ▸ hj) []))
    /- operation depths -/
    have dL1 : opDepthList ws ≤ 0 := opDepthList_le_iff.2 fun e he => (hdw e he).le
    have dmem : ∀ j < gs.length, ∀ e ∈ gs.getD j [], e ∈ ws := fun j hj e he =>
      hperm.symm.subset (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, he⟩)
    have dL2 : opDepthList ((List.range gs.length).flatMap fun j => gs.getD j []) ≤ 0 := by
      rw [← Lists.opDepthList_perm hperm]
      exact dL1
    have dW : ∀ j < gs.length, (prod (gs.getD j [])).opDepth ≤ 1 := fun j hj => by
      have : opDepthList (gs.getD j []) ≤ 0 :=
        opDepthList_le_iff.2 fun e he => (hdw e (dmem j hj e he)).le
      simp only [Expr.opDepth]
      omega
    have dS : ∀ j < gs.length, (sum (Ls.getD j [])).opDepth ≤ 1 := fun j hj => by
      have : opDepthList (Ls.getD j []) ≤ 0 := opDepthList_le_iff.2 fun e he =>
        (hdL _ (getD_mem_of_lt (hLn' ▸ hj) []) e he).le
      simp only [Expr.opDepth]
      omega
    have dC : opDepthList ((List.range gs.length).map fun j =>
        (const (sgs.getD j 1) : Expr V)) ≤ 0 :=
      opDepthList_map_le _ _ fun j _ => le_of_eq rfl
    have dSS : opDepthList ((List.range gs.length).map fun j => sum (Ls.getD j [])) ≤ 1 :=
      opDepthList_map_le _ _ fun j hj => dS j (List.mem_range.1 hj)
    have dP : opDepthList ((choices Ls).map prod) ≤ 1 :=
      opDepthList_map_le _ _ fun r hr => by
        have := opDepth_mem_choices (d := 0) (fun B hB e he => (hdL B hB e he).le) r hr
        simp only [Expr.opDepth]
        omega
    have dT : opDepthList ts ≤ 1 := by
      rw [← Lists.opDepthList_perm hts]
      exact dP
    /- (1) regroup the wire tables by orbit -/
    have E1 := LRealizes.prod_perm₀ (H := H) (c := c) hperm (W := W) (by omega) (by omega)
    have E2 := LRealizes.prod_flatMap₀ (H := H) (c := c) (List.range gs.length)
      (fun j => gs.getD j []) (W := W) (by rw [List.length_range]; omega) (by omega)
    /- (2) the truth table of every orbit -/
    have E3 := LRealizes.congr_prod₀ (H := H) (c := c) (List.range gs.length)
      (fun j => prod (gs.getD j []))
      (fun j => mul (const (sgs.getD j 1)) (sum (Ls.getD j [])))
      (fun j => L.ttEq₀.gen (Xs.getD j []) (prod (gs.getD j []))
        (mul (const (sgs.getD j 1)) (sum (Ls.getD j []))))
      (W := W) (by rw [List.length_range]; omega)
      (fun j hj => by
        have hj := List.mem_range.1 hj
        exact LRealizes.tt_eq₀ (Xs.getD j []) _ _ (W := W) (hX j hj)
          (by
            have h1 := hws j hj
            have h2 := hS j hj
            have h3 := hsgω j hj
            simp only [Expr.size] at h2 h3 ⊢
            omega)
          (by
            simp only [Expr.vars]
            simpa using varsList_map_subset (gs.getD j []) id _
              fun e he => hva j hj e he)
          (by
            simp only [Expr.vars, List.nil_append]
            simpa using varsList_map_subset (Ls.getD j []) id _
              fun e he => hvb j hj e he)
          (hval j hj)
          (by
            have h1 := dW j hj
            have h2 := dS j hj
            simp only [Expr.opDepth] at h1 h2 ⊢
            omega))
      (by
        have h1 : opDepthList ((List.range gs.length).map fun j => prod (gs.getD j [])) ≤ 1 :=
          opDepthList_map_le _ _ fun j hj => dW j (List.mem_range.1 hj)
        have h2 : opDepthList ((List.range gs.length).map fun j =>
            mul (const (sgs.getD j 1)) (sum (Ls.getD j []))) ≤ 2 :=
          opDepthList_map_le _ _ fun j hj => by
            have := dS j (List.mem_range.1 hj)
            simp only [Expr.opDepth] at this ⊢
            omega
        omega)
    /- (3) the signs -/
    have E4 := LRealizes.prod_mul_prod₀ (H := H) (c := c) (List.range gs.length)
      (fun j => (const (sgs.getD j 1) : Expr V)) (fun j => sum (Ls.getD j []))
      (W := W) (by rw [hmapS]; omega) (by omega)
    have E5 := LRealizes.closed_eq₀ (H := H) (c := c)
      (prod ((List.range gs.length).map fun j => (const (sgs.getD j 1) : Expr V))) (const g)
      (W := W)
      (by simp only [Expr.size] at hsgn ⊢; omega)
      (by
        simp only [Expr.vars]
        exact Lists.varsList_eq_nil_iff.2 fun e he => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
          rfl)
      rfl
      (fun σ => by
        simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
        rw [← hprod]
        rfl)
      (by simp only [Expr.opDepth]; omega)
    /- (4) general distributivity on the lists of the factors, and the order of the terms -/
    have E6a := LRealizes.prod_sum_list (H := H) (c := c) (d := 0) (by omega) Ls hne
      (fun B hB e he => (hdL B hB e he).le) W (by omega)
    have E6b := LRealizes.sum_perm₀ (H := H) (c := c) hts (W := W) (by omega) (by omega)
    have E6 := E6a.eq_trans₀ E6b
    rw [← hmapS] at E6
    have E7 := LRealizes.congr_mul₀ E5 E6 (by simp only [Expr.opDepth]; omega)
    refine ((((E1.eq_trans₀ E2.eq_symm₀).eq_trans₀ E3).eq_trans₀ E4).eq_trans₀ E7).mono_cost ?_
    have hn' : Ls.length + 1 ≤ W + 1 := by omega
    unfold orbCost
    gcongr⟩

/-- **The generator of the orbit-labelled decomposition**, in list form. -/
@[blueprint "uni:mt-orb-list-gen"
  (statement := /-- The generator of the orbit-labelled decomposition in list form: the first
    component of its pack, a function of the lists $\mathbf w$, $(\mathbf g_j)_j$, $(X_j)_j$,
    $(\varepsilon_j)_j$, $g$, $(\mathbf L_j)_j$, $\mathbf t$ only. -/)]
def orbList.gen (ws : List (Expr V)) (gs : List (List (Expr V))) (Xs : List (List V))
    (sgs : List ℤ) (g : ℤ) (Ls : List (List (Expr V))) (ts : List (Expr V)) :
    List (FStep V) :=
  (orbList.pack ws gs Xs sgs g Ls ts).1

end L

end OrbList

/-! ### Renaming -/

section Rename

variable {V : Type u}

@[blueprint "uni:mt-rename-id"
  (statement := /-- Renaming along the identity is the identity. -/)]
theorem rename_id' (e : Expr V) : e.rename id = e := by
  induction e with
  | const c => rfl
  | tab xs f => simp [Expr.rename]
  | neg a ih => simp only [Expr.rename, ih]
  | add a b iha ihb => rw [Expr.rename, iha, ihb]
  | mul a b iha ihb => rw [Expr.rename, iha, ihb]
  | sum es ih =>
    simp only [Expr.rename, Expr.renameList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))
  | prod es ih =>
    simp only [Expr.rename, Expr.renameList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))

@[blueprint "uni:mt-choices-map"
  (statement := /-- The choice sequences commute with a map of the entries:
    $\mathrm{ch}(f(\mathbf L))=f(\mathrm{ch}(\mathbf L))$. -/)]
theorem choices_map {α β : Type*} (f : α → β) :
    ∀ Ls : List (List α), choices (Ls.map (List.map f)) = (choices Ls).map (List.map f)
  | [] => rfl
  | A :: Ls => by
    simp only [List.map_cons, choices_cons, choices_map f Ls, List.flatMap_map, List.map_flatMap,
      List.map_map]
    rfl

end Rename

end Certified

/-! ### The data of an atlas -/

namespace Atlas

namespace Atlas

open Cert Certified Kernel
open _root_.TC0SubExp.Cert.Expr

variable {U V E : Type*} {G : Bigraph U V E} {d ℓ : ℕ} [Fintype E] [FinEnum E] [DecidableEq E]

/-- The right side of the orbit-labelled decomposition for explicit lists of the orbits and of
the global indices. -/
@[blueprint "uni:mt-orb-sum-expr-l"
  (statement := /-- For a list $o$ of the orbits and a list $\mathbf l$ of global indices: the
    expression $\underline\varepsilon\cdot\sum\bigl(\prod(\mathrm{Tab}_{A_{\omega,
    \lambda_\omega}}(X_\omega))_{\omega\in o}\bigr)_{\lambda\in\mathbf l}$. For the
    enumerations given by the instances it is the right side of Lemma
    \texttt{lem:orb}. -/)]
noncomputable def orbSumExprL (A : Atlas G d ℓ) (os : List A.Orbit) (lams : List A.Index) :
    Expr (E ⊕ E) :=
  .mul (.const A.globalSign)
    (.sum (lams.map fun lam => .prod (os.map fun ω => A.orbitCoeffExpr ω (lam ω))))

@[blueprint "uni:mt-orb-sum-expr-l-enum"
  (statement := /-- At the enumeration of the orbits and the values of the enumeration of the
    global index set given by the instances, the right side over explicit lists is the right
    side of Lemma \texttt{lem:orb}. -/)]
theorem orbSumExprL_enum (A : Atlas G d ℓ) [FinEnum A.Orbit] (w : A.Orbit → ℕ)
    [FinEnum ↥(A.globalIndex w)] :
    A.orbSumExprL (enum A.Orbit) ((enum ↥(A.globalIndex w)).map Subtype.val) =
      A.orbSumExpr w := by
  simp only [orbSumExprL, orbSumExpr, coeffExpr, List.map_map]
  rfl

/-- The wire tables of the wires of every orbit of a list. -/
@[blueprint "uni:mt-orb-gs"
  (statement := /-- For a list of orbits: the lists of the wire tables of the wires of every
    orbit. -/)]
noncomputable def orbGs (A : Atlas G d ℓ) (os : List A.Orbit) : List (List (Expr (E ⊕ E))) :=
  os.map fun ω => (A.orbitWires ω).map Network.wireTab

/-- The table terms of the tagged coefficients of every orbit of a list, over the explicit
enumeration of its index set. -/
@[blueprint "uni:mt-orb-ls"
  (statement := /-- For a list of orbits: the lists
    $(\mathrm{Tab}_{A_{\omega,\beta}}(X_\omega))_{\beta}$ over the explicit enumeration
    $\mathrm{tagIndexList}$ of $\Lambda_\omega$, for every orbit $\omega$. -/)]
noncomputable def orbLs (A : Atlas G d ℓ) (w : A.Orbit → ℕ) (os : List A.Orbit) :
    List (List (Expr (E ⊕ E))) :=
  os.map fun ω => (Uniform.Side.tagIndexList (A.orbitDim ω) (w ω)).map (A.orbitCoeffExpr ω)

/-- The terms of the right side for a list of global indices. -/
@[blueprint "uni:mt-orb-ts"
  (statement := /-- For a list $o$ of orbits and a list $\mathbf l$ of global indices: the
    terms $\prod_{\omega\in o}\mathrm{Tab}_{A_{\omega,\lambda_\omega}}(X_\omega)$,
    $\lambda\in\mathbf l$. -/)]
noncomputable def orbTs (A : Atlas G d ℓ) (os : List A.Orbit) (lams : List A.Index) :
    List (Expr (E ⊕ E)) :=
  lams.map fun lam => .prod (os.map fun ω => A.orbitCoeffExpr ω (lam ω))

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "uni:mt-tag-index-list-ne-nil"
  (statement := /-- The list $\mathrm{tagIndexList}(D,W)$ is not empty (it contains $(0,0)$). -/)]
theorem tagIndexList_ne_nil (D W : ℕ) : Uniform.Side.tagIndexList D W ≠ [] := by
  intro h
  have h1 := (Uniform.Side.isEnumOf_tagIndexList D W).2 (0, fun _ => 0)
  rw [h] at h1
  exact List.not_mem_nil (h1.2 (by simp [tagIndex]))

@[blueprint "uni:mt-eval-orbit-sum-l"
  (statement := /-- The value of
    $\underline{\varepsilon_\omega}\cdot\sum(\mathrm{Tab}_{A_{\omega,\beta}})_{\beta
    \in\mathrm{tagIndexList}}$
    is $\varepsilon_\omega\sum_{\beta\in\Lambda_\omega}A_{\omega,\beta}(\xi)$. -/)]
theorem eval_orbitSumL (A : Atlas G d ℓ) (ω : A.Orbit) (W : ℕ) (σ : E ⊕ E → Bool) :
    (Expr.mul (.const (A.orbitSign ω))
        (.sum ((Uniform.Side.tagIndexList (A.orbitDim ω) W).map (A.orbitCoeffExpr ω)))).eval σ
      = A.orbitSign ω * ∑ β ∈ tagIndex (A.orbitDim ω) W,
          tagCoeff (A.orbitDim ω) (A.rowLabel ω (endU σ)) (A.colLabel ω (endV σ)) β := by
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [(Uniform.Side.isEnumOf_tagIndexList _ W).sum_eq]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun β _ => A.eval_orbitCoeffExpr ω β σ)

/-- The expansion of the products of sums of the orbits is a permutation of the terms. -/
@[blueprint "uni:mt-perm-choices-orb-ls"
  (statement := /-- For an enumeration $o$ of the orbits and an enumerating list $\mathbf l$ of
    the global index set, the products of the choice sequences of the factor lists of the
    orbits are a permutation of the terms over $\mathbf l$. -/)]
theorem perm_choices_orbLs (A : Atlas G d ℓ) {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (w : A.Orbit → ℕ) {lams : List A.Index}
    (hlams : Uniform.Side.IsEnumOf (A.globalIndex w) lams) :
    ((choices (A.orbLs w os)).map prod).Perm (A.orbTs os lams) := by
  have e := map_piList_eq_choices (fun ω => Uniform.Side.tagIndexList (A.orbitDim ω) (w ω))
    (fun _ => (0, fun _ => 0)) A.orbitCoeffExpr hos.1
  rw [orbLs, ← e, List.map_map, orbTs]
  refine List.Perm.map _ ?_
  refine (List.perm_ext_iff_of_nodup (nodup_piList _ _ hos.1
    fun ω _ => (Uniform.Side.isEnumOf_tagIndexList _ _).1) hlams.1).2 fun f => ?_
  rw [mem_piList _ _ hos.1, hlams.2, globalIndex, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, -⟩ ω
    exact ((Uniform.Side.isEnumOf_tagIndexList _ _).2 _).1 (h ω (hos.2 ω))
  · intro h
    exact ⟨fun ω _ => ((Uniform.Side.isEnumOf_tagIndexList _ _).2 _).2 (h ω),
      fun ω hω => absurd (hos.2 ω) hω⟩

end Atlas

end Atlas


/-! ### The generator of the atlas, renamed or not -/

namespace Certified

open Cert CertFO Atlas Kernel
open _root_.TC0SubExp.Cert.Expr

section Semantic

variable {U V E : Type*} {G : Bigraph U V E} {d ℓ : ℕ} [Fintype E] [FinEnum E] [DecidableEq E]

namespace L

/-- **The generator of the orbit-labelled decomposition**, on the data of an atlas renamed
along `θ`: the list form at the wire tables, the wire tables of the orbits, the variables and
signs of the orbits, the factor lists over `tagIndexList` and the terms of the right side, all
renamed. -/
@[blueprint "uni:mt-orb-gen-r"
  (statement := /-- The generator of the orbit-labelled decomposition for an atlas, a list $o$
    of its orbits, a list $\mathbf l$ of global indices and a map $\theta$ of the endpoint bits:
    the generator of the list form applied to the renamed wire tables, the renamed wire tables
    and variables of the orbits of $o$, their signs, the renamed lists of the table terms of
    their tagged coefficients over $\mathrm{tagIndexList}$, and the renamed terms
    $\prod_{\omega\in o}\mathrm{Tab}_{A_{\omega,\lambda_\omega}}$, $\lambda\in\mathbf l$. -/)]
noncomputable def orb.genR {V' : Type v} [DecidableEq V'] (θ : E ⊕ E → V') (A : Atlas G d ℓ)
    (w : A.Orbit → ℕ) (os : List A.Orbit) (lams : List A.Index) : List (FStep V') :=
  orbList.gen (((enum E).map Network.wireTab).map (Expr.rename θ))
    ((A.orbGs os).map (List.map (Expr.rename θ))) ((os.map A.orbitVars).map (List.map θ))
    (os.map A.orbitSign) A.globalSign ((A.orbLs w os).map (List.map (Expr.rename θ)))
    ((A.orbTs os lams).map (Expr.rename θ))

/-- **The generator of the orbit-labelled decomposition** of an atlas. -/
@[blueprint "uni:mt-orb-gen"
  (statement := /-- The generator of the orbit-labelled decomposition for an atlas, a list $o$
    of its orbits and a list $\mathbf l$ of global indices: the generator of the list form at
    the data of the atlas. -/)]
noncomputable def orb.gen (A : Atlas G d ℓ) (w : A.Orbit → ℕ) (os : List A.Orbit)
    (lams : List A.Index) : List (FStep (E ⊕ E)) :=
  orbList.gen ((enum E).map Network.wireTab) (A.orbGs os) (os.map A.orbitVars)
    (os.map A.orbitSign) A.globalSign (A.orbLs w os) (A.orbTs os lams)

@[blueprint "uni:mt-orb-gen-r-id"
  (statement := /-- Renamed along the identity, the generator of the atlas is the generator
    without renaming. -/)]
theorem orb.genR_id (A : Atlas G d ℓ) (w : A.Orbit → ℕ) (os : List A.Orbit)
    (lams : List A.Index) : orb.genR id A w os lams = orb.gen A w os lams := by
  have h : (Expr.rename id : Expr (E ⊕ E) → Expr (E ⊕ E)) = id := funext rename_id'
  simp only [orb.genR, orb.gen, h, List.map_id, List.map_id_fun]

end L

/-- **The orbit-labelled decomposition, renamed, with its list named.** -/
@[blueprint "uni:mt-orb-core-rename"
  (statement := /-- For an atlas with words in $[\ell]^d$, an enumeration $o$ of its orbits,
    cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$, an enumerating list $\mathbf l$ of the global
    index set, every map $\theta$ of the endpoint bits, $c\ge5$ and every budget
    $W\ge\max(2^{2^{d+1}},8(|a|+|b|))$, the generator (renamed along $\theta$) realizes
    $\mathsf{Cert}[c,\mathrm{cost}_{\mathrm{orb}}(W)]\vdash\ \Rightarrow a^\theta=b^\theta$ for
    the two sides $a,b$ of the orbit-labelled decomposition (the right side over $o$ and
    $\mathbf l$). -/)]
theorem LRealizes.orb_core_rename (A : Atlas G d ℓ) {os : List A.Orbit}
    (hos : Uniform.Side.IsEnum os) (w : A.Orbit → ℕ) {lams : List A.Index}
    (hlams : Uniform.Side.IsEnumOf (A.globalIndex w) lams) {V' : Type v} [DecidableEq V']
    (θ : E ⊕ E → V') {H : Set (Judgement V')} {c W : ℕ}
    (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω) (hc : 5 ≤ c) (hT : 2 ^ 2 ^ (d + 1) ≤ W)
    (hW : 8 * ((Network.wireExpr E).size + (A.orbSumExprL os lams).size) ≤ W) :
    LRealizes (L.orb.genR θ A w os lams) H c (orbCost W)
      ([] ⟹ᶜ [.eq ((Network.wireExpr E).rename θ) ((A.orbSumExprL os lams).rename θ)]) := by
  have hlen : ((Atlas.Atlas.orbGs A os).map (List.map (Expr.rename θ))).length = os.length := by
    simp [Atlas.Atlas.orbGs]
  have hG : ∀ j (hj : j < os.length),
      ((Atlas.Atlas.orbGs A os).map (List.map (Expr.rename θ))).getD j [] =
        ((A.orbitWires os[j]).map Network.wireTab).map (Expr.rename θ) := fun j hj => by
    rw [Atlas.Atlas.orbGs, List.map_map, getD_map_of_lt _ hj]
    rfl
  have hXj : ∀ j (hj : j < os.length), ((os.map A.orbitVars).map (List.map θ)).getD j [] =
      (A.orbitVars os[j]).map θ := fun j hj => by
    rw [List.map_map, getD_map_of_lt _ hj]
    rfl
  have hSj : ∀ j (hj : j < os.length), (os.map A.orbitSign).getD j 1 = A.orbitSign os[j] :=
    fun j hj => getD_map_of_lt _ hj _
  have hF : ∀ j (hj : j < os.length),
      ((Atlas.Atlas.orbLs A w os).map (List.map (Expr.rename θ))).getD j [] =
        ((Uniform.Side.tagIndexList (A.orbitDim os[j]) (w os[j])).map
          (A.orbitCoeffExpr os[j])).map (Expr.rename θ) := fun j hj => by
    rw [Atlas.Atlas.orbLs, List.map_map, getD_map_of_lt _ hj]
    rfl
  have key := (L.orbList.pack (((enum E).map Network.wireTab).map (Expr.rename θ))
    ((Atlas.Atlas.orbGs A os).map (List.map (Expr.rename θ)))
    ((os.map A.orbitVars).map (List.map θ))
    (os.map A.orbitSign) A.globalSign
    ((Atlas.Atlas.orbLs A w os).map (List.map (Expr.rename θ)))
    ((Atlas.Atlas.orbTs A os lams).map (Expr.rename θ))).2 (H := H) (c := c) (W := W) hc
    ?perm ?dw ?dL ?ln ?ne ?X ?va ?vb ?val ?sg ?g ?prod ?ts ?W
  case perm =>
    have h := flatMap_eq_flatMap_range_getD
      ((Atlas.Atlas.orbGs A os).map (List.map (Expr.rename θ))) [] id
    simp only [id] at h
    rw [← h]
    have hp := perm_flatMap_filter os (enum E) (fun e => (A.place e).orbit) Network.wireTab
      hos.1 (nodup_enum _) (fun _ _ => hos.2 _)
    refine (hp.map (Expr.rename θ)).symm.trans (List.Perm.of_eq ?_)
    simp only [Atlas.Atlas.orbGs, List.flatMap_map, List.map_flatMap]
    rfl
  case dw =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨e'', -, rfl⟩ := List.mem_map.1 he'
    rw [Expr.opDepth_rename]
    rfl
  case dL =>
    intro B hB e he
    obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hB'
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 he'
    rw [Expr.opDepth_rename]
    rfl
  case ln => simp [Atlas.Atlas.orbLs, Atlas.Atlas.orbGs]
  case ne =>
    intro B hB
    obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hB'
    simpa using Atlas.Atlas.tagIndexList_ne_nil (A.orbitDim ω) (w ω)
  case X =>
    intro j hj
    rw [hlen] at hj
    rw [hXj j hj, List.length_map]
    exact (A.two_pow_length_orbitVars_le _).trans hT
  case va =>
    intro j hj e he
    rw [hlen] at hj
    rw [hG j hj] at he
    rw [hXj j hj]
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨e'', he'', rfl⟩ := List.mem_map.1 he'
    rw [Expr.vars_rename]
    exact List.map_subset θ (A.vars_wireTab_subset _ he'')
  case vb =>
    intro j hj e he
    rw [hlen] at hj
    rw [hF j hj] at he
    rw [hXj j hj]
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 he'
    rw [Expr.vars_rename]
    refine List.map_subset θ ?_
    simp [Atlas.Atlas.orbitCoeffExpr, tabOf, Expr.vars]
  case val =>
    intro j hj σ
    rw [hlen] at hj
    rw [hG j hj, hF j hj, hSj j hj]
    have e1 : prod (((A.orbitWires os[j]).map Network.wireTab).map (Expr.rename θ)) =
        (prod ((A.orbitWires os[j]).map Network.wireTab)).rename θ := by
      simp only [Expr.rename, Expr.renameList_eq_map]
    have e2 : mul (const (A.orbitSign os[j]))
        (sum (((Uniform.Side.tagIndexList (A.orbitDim os[j]) (w os[j])).map
          (A.orbitCoeffExpr os[j])).map (Expr.rename θ))) =
        (mul (const (A.orbitSign os[j])) (sum ((Uniform.Side.tagIndexList (A.orbitDim os[j])
          (w os[j])).map (A.orbitCoeffExpr os[j])))).rename θ := by
      simp only [Expr.rename, Expr.renameList_eq_map]
    rw [e1, e2, Expr.eval_rename, Expr.eval_rename, A.eval_prod_orbitWires,
      Atlas.Atlas.eval_orbitSumL, A.orbitWire_eq_sign_mul_sum _ (hw _)]
  case sg =>
    intro j hj
    rw [hlen] at hj
    rw [hSj j hj, (A.orbitSign_mul_self _).2]
  case g => exact (A.natAbs_globalSign).le
  case prod =>
    have h := map_range_getD (os.map A.orbitSign) 1 id (n := os.length) (by simp)
    simp only [id, List.map_id] at h
    rw [hlen, h]
    exact (hos.prod_eq A.orbitSign).symm
  case ts =>
    rw [choices_map, List.map_map]
    have h := (Atlas.Atlas.perm_choices_orbLs A hos w hlams).map (Expr.rename θ)
    rw [List.map_map] at h
    refine (List.Perm.of_eq ?_).trans h
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, Expr.rename, Expr.renameList_eq_map]
  case W =>
    have e1 : prod (((enum E).map Network.wireTab).map (Expr.rename θ)) =
        (Network.wireExpr E).rename θ := by
      simp only [Network.wireExpr, Expr.rename, Expr.renameList_eq_map]
    have e2 : mul (const A.globalSign) (sum ((Atlas.Atlas.orbTs A os lams).map
        (Expr.rename θ))) = (A.orbSumExprL os lams).rename θ := by
      simp only [Atlas.Atlas.orbSumExprL, Atlas.Atlas.orbTs, Expr.rename, Expr.renameList_eq_map]
    rw [e1, e2, Expr.size_rename, Expr.size_rename]
    exact hW
  have e1 : prod (((enum E).map Network.wireTab).map (Expr.rename θ)) =
      (Network.wireExpr E).rename θ := by
    simp only [Network.wireExpr, Expr.rename, Expr.renameList_eq_map]
  have e2 : mul (const A.globalSign) (sum ((Atlas.Atlas.orbTs A os lams).map
      (Expr.rename θ))) = (A.orbSumExprL os lams).rename θ := by
    simp only [Atlas.Atlas.orbSumExprL, Atlas.Atlas.orbTs, Expr.rename, Expr.renameList_eq_map]
  rw [← e1, ← e2]
  exact key

/-- **The orbit-labelled decomposition with its list named** (`orb_core`), for explicit lists
of the orbits and of the global indices. -/
@[blueprint "uni:mt-orb-core"
  (statement := /-- \textbf{The derivation of the orbit-labelled decomposition, with its list
    named.} There is a polynomially bounded $p$ such that for every atlas with words in
    $[\ell]^d$, every enumeration $o$ of its orbits, cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$,
    every enumerating list $\mathbf l$ of the global index set, $c\ge5$ and every budget
    $W\ge\max(2^{2^{d+1}},8(|a|+|b|))$, the generator at $(o,\mathbf l)$ realizes
    $\mathsf{Cert}[c,p(W)]\vdash\ \Rightarrow a=b$ (the two sides of Lemma
    \texttt{lem:orb}, the right side over $o$ and $\mathbf l$). -/)]
theorem LRealizes.orb_core : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype E] [FinEnum E] [DecidableEq E] (G : Bigraph U V E) (d ℓ : ℕ)
    (A : Atlas.Atlas G d ℓ) (os : List A.Orbit), Uniform.Side.IsEnum os →
    ∀ (w : A.Orbit → ℕ) (lams : List A.Index), Uniform.Side.IsEnumOf (A.globalIndex w) lams →
    ∀ (c W : ℕ) (H : Set (Judgement (E ⊕ E))),
    (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) → 5 ≤ c → 2 ^ 2 ^ (d + 1) ≤ W →
    8 * ((Network.wireExpr E).size + (A.orbSumExprL os lams).size) ≤ W →
    LRealizes (L.orb.gen A w os lams) H c (p W)
      ([] ⟹ᶜ [.eq (Network.wireExpr E) (A.orbSumExprL os lams)]) := by
  refine ⟨orbCost, orbCost_polyBdd, fun U V E _ _ _ G d ℓ A os hos w lams hlams c W H hw hc hT
    hW => ?_⟩
  have h := LRealizes.orb_core_rename A hos w hlams id (H := H) hw hc hT hW
  rw [L.orb.genR_id, rename_id', rename_id'] at h
  exact h

@[blueprint "uni:mt-is-enum-enum"
  (statement := /-- The enumeration of a type with \texttt{FinEnum} is an enumeration (no
    repetition, every element). -/)]
theorem isEnum_enum (α : Type*) [FinEnum α] : Uniform.Side.IsEnum (enum α) :=
  ⟨nodup_enum α, mem_enum⟩

@[blueprint "uni:mt-is-enum-of-enum-val"
  (statement := /-- The values of the enumeration of the subtype of a finite set enumerate the
    set. -/)]
theorem isEnumOf_enum_val {α : Type*} (S : Finset α) [FinEnum ↥S] :
    Uniform.Side.IsEnumOf S ((enum ↥S).map Subtype.val) :=
  ⟨(nodup_enum _).map Subtype.val_injective, fun a => by
    constructor
    · rintro h
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
      exact x.2
    · intro h
      exact List.mem_map.2 ⟨⟨a, h⟩, mem_enum _, rfl⟩⟩

example : type_of% @orb_core.{u₁, u₂, u₃} := by
  obtain ⟨p, hp, h⟩ := LRealizes.orb_core.{u₁, u₂, u₃}
  refine ⟨p, hp, fun U V E _ _ _ G d L A _ w _ c W H hw hc hT hW => ?_⟩
  have h' := h U V E G d L A (enum A.Orbit) (isEnum_enum _) w
    ((enum ↥(A.globalIndex w)).map Subtype.val) (isEnumOf_enum_val _) c W H hw hc hT
    (by rwa [Atlas.Atlas.orbSumExprL_enum])
  rw [Atlas.Atlas.orbSumExprL_enum] at h'
  exact h'.derives

/-- **`lem:orb`, certified, with its list named** (`orb_cert`). -/
@[blueprint "uni:mt-orb-cert"
  (statement := /-- \textbf{Certified orbit-labelled decomposition, with its list named.} There
    is an absolute constant $K$ such that for every atlas with words in $[\ell]^d$, every
    enumeration $o$ of its orbits, all cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$ and every
    enumerating list $\mathbf l$ of the index set, the generator at $(o,\mathbf l)$ realizes
    $\mathsf{Cert}\bigl[c_\ast,\ K\,\bigl(2^{2^{d+1}}(|a|+|b|)\bigr)^K\bigr]\vdash\ \Rightarrow
    a=b$. -/)]
theorem LRealizes.orb_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃) [Fintype E]
    [FinEnum E] [DecidableEq E] (G : Bigraph U V E) (d ℓ : ℕ) (A : Atlas.Atlas G d ℓ)
    (os : List A.Orbit), Uniform.Side.IsEnum os →
    ∀ (w : A.Orbit → ℕ) (lams : List A.Index), Uniform.Side.IsEnumOf (A.globalIndex w) lams →
    (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) →
    LRealizes (L.orb.gen A w os lams) (∅ : Set (Judgement (E ⊕ E))) certDepth
      (K * (2 ^ 2 ^ (d + 1) * ((Network.wireExpr E).size + (A.orbSumExprL os lams).size)) ^ K)
      ([] ⟹ᶜ [.eq (Network.wireExpr E) (A.orbSumExprL os lams)]) := by
  obtain ⟨p, hp, h⟩ := LRealizes.orb_core.{u₁, u₂, u₃}
  obtain ⟨K, hK⟩ := polyBdd_comp hp ((Order.PolyBdd.const 8).mul Order.PolyBdd.id)
  refine ⟨K, fun U V E _ _ _ G d ℓ A os hos w lams hlams hw => ?_⟩
  have hT : 1 ≤ 2 ^ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hs : 1 ≤ (Network.wireExpr E).size + (A.orbSumExprL os lams).size := by
    have := (Network.wireExpr E).size_pos
    omega
  have hX : 1 ≤ 2 ^ 2 ^ (d + 1) * ((Network.wireExpr E).size + (A.orbSumExprL os lams).size) :=
    Nat.mul_pos hT hs
  refine (h U V E G d ℓ A os hos w lams hlams certDepth
    (8 * (2 ^ 2 ^ (d + 1) * ((Network.wireExpr E).size + (A.orbSumExprL os lams).size))) ∅ hw
    (by unfold certDepth; omega) ?_ ?_).mono_cost (hK _ hX)
  · have := Nat.le_mul_of_pos_right (2 ^ 2 ^ (d + 1)) hs
    omega
  · exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ hT)

example : type_of% @orb_cert.{u₁, u₂, u₃} := by
  obtain ⟨K, h⟩ := LRealizes.orb_cert.{u₁, u₂, u₃}
  refine ⟨K, fun U V E _ _ _ G d L A _ w _ hw => ?_⟩
  have h' := h U V E G d L A (enum A.Orbit) (isEnum_enum _) w
    ((enum ↥(A.globalIndex w)).map Subtype.val) (isEnumOf_enum_val _) hw
  rw [Atlas.Atlas.orbSumExprL_enum] at h'
  exact h'.derives

end Semantic

end Certified

end TC0SubExp
