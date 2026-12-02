import TC0SubExp.Certified.Defs
import TC0SubExp.Cert.Sound
import TC0SubExp.Tuple.Rep
import TC0SubExp.BlockProduct.Basis
import TC0SubExp.Kernel.Global.Orb
import TC0SubExp.Kernel.Global.Network

/-!
# The certified layer: values and operation depths of the translated expressions

Theorem module on the definitions of `TC0SubExp.Certified.Defs`. Everything here is proved; it
is the bridge between the semantic layer (functions) and the certified calculus (expressions).

* `Certified.eval_tabOf`: the table term of a function that only depends on the variables of
  the list has the value of the function.
* `Certified.eval_sqSumExpr`: `SqSum_S(e)` has the value `∑_a eval_{σ[S ↦ a]}(e)²`.
* `BlockProduct.eval_toExpr` (**the generic lemma that connects `BlockProduct.eval` with
  `Cert.Expr.eval`**): `[[F]]` has the value `F.eval σ`; `BlockProduct.eval_vecExpr`,
  `BlockProduct.eval_coordExpr` for the reachable vectors and the scaled coordinates.
* `Network.eval_targetExpr`: `[[P]]` has the value `P`; `Network.forall_holds_constraintAtoms`:
  the constraint atoms hold exactly at the solutions.
* `Atlas.Atlas.eval_orbSumExpr`: the right-hand side of `lem:orb`.
* `Network.eval_flatExpr`: the flat expression of a level has the value of the flat sum of the
  tuple functions, hence of the lifted function `H_i` (`Network.eval_flatExpr_eq_sqLift`).
* Operation depths: `[[F]]` has depth `≤ 3`, a flat expression `≤ 4`, `SqSum` adds `2`,
  `[[P]]` has depth `≤ 2`. These are the depths of the expressions of the statements of the
  layer; they do not depend on the number of blocks, terms, tuples or levels.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Cert

/-! ## Enumerations, tables, square sums -/

namespace Certified

universe u

@[blueprint "aux:certified-mem-enum"
  (statement := /-- Every element of a finite type occurs in its enumeration. -/)]
theorem mem_enum {α : Type*} [FinEnum α] (a : α) : a ∈ enum α :=
  FinEnum.mem_toList a

@[blueprint "aux:certified-nodup-enum"
  (statement := /-- The enumeration of a finite type has no repetition. -/)]
theorem nodup_enum (α : Type*) [FinEnum α] : (enum α).Nodup := FinEnum.nodup_toList

@[blueprint "aux:certified-length-enum"
  (statement := /-- The enumeration of a finite type $\alpha$ has $|\alpha|$ entries. -/)]
theorem length_enum (α : Type*) [Fintype α] [FinEnum α] : (enum α).length = Fintype.card α := by
  rw [← FinEnum.card_eq_fintypeCard]
  simp [enum, FinEnum.toList]

@[blueprint "aux:certified-length-filter-enum"
  (statement := /-- The filtered enumeration of a finite type has as many entries as the filter
    has elements. -/)]
theorem length_filter_enum (α : Type*) [Fintype α] [FinEnum α] (p : α → Prop) [DecidablePred p] :
    ((enum α).filter fun a => decide (p a)).length = (Finset.univ.filter p).card := by
  rw [← List.toFinset_card_of_nodup ((nodup_enum α).filter _)]
  congr 1
  ext a
  simp [mem_enum]

/-- The enumeration is a permutation of the list of `Finset.univ`. -/
theorem enum_perm_toList (α : Type*) [Fintype α] [FinEnum α] :
    (enum α).Perm (Finset.univ : Finset α).toList :=
  (List.perm_ext_iff_of_nodup (nodup_enum α) (Finset.nodup_toList _)).2
    fun a => by simp [mem_enum]

@[blueprint "aux:certified-sum-enum"
  (statement := /-- The sum of a list indexed by the enumeration of a finite type is the sum
    over the type. -/)]
theorem sum_map_enum {α M : Type*} [Fintype α] [FinEnum α] [AddCommMonoid M] (f : α → M) :
    ((enum α).map f).sum = ∑ a, f a := by
  rw [((enum_perm_toList α).map f).sum_eq]
  exact Finset.sum_map_toList _ f

@[blueprint "aux:certified-prod-enum"
  (statement := /-- The product of a list indexed by the enumeration of a finite type is the
    product over the type. -/)]
theorem prod_map_enum {α M : Type*} [Fintype α] [FinEnum α] [CommMonoid M] (f : α → M) :
    ((enum α).map f).prod = ∏ a, f a := by
  rw [((enum_perm_toList α).map f).prod_eq]
  exact Finset.prod_map_toList _ f

section Tables

variable {X : Type u} [DecidableEq X]

@[blueprint "aux:certified-assign-of-map"
  (statement := /-- The assignment $\mathbf x\mapsto\sigma(\mathbf x)$ agrees with $\sigma$
    on the variables of the list $\mathbf x$. -/)]
theorem assignOf_map (xs : List X) (σ : X → Bool) {v : X} (hv : v ∈ xs) :
    assignOf xs (xs.map σ) v = σ v := by
  have h : xs.idxOf v < xs.length := List.idxOf_lt_length_iff.2 hv
  simp [assignOf, List.getElem?_map, List.getElem?_eq_getElem h, List.getElem_idxOf h]

/-- The value of the table term of a function that only depends on the listed variables. -/
@[blueprint "lem:certified-eval-tab-of"
  (statement := /-- \emph{Tabulation.} If $\varphi\colon\{0,1\}^X\to\mathbb Z$ only depends
    on the variables of the list $\mathbf x$, then
    $\mathrm{eval}_\sigma(\mathrm{Tab}_\varphi(\mathbf x))=\varphi(\sigma)$ for every
    $\sigma$. -/)]
theorem eval_tabOf (xs : List X) (φ : (X → Bool) → ℤ)
    (hφ : ∀ x y : X → Bool, (∀ v ∈ xs, x v = y v) → φ x = φ y) (σ : X → Bool) :
    (tabOf xs φ).eval σ = φ σ := by
  simp only [tabOf, Expr.eval]
  exact hφ _ _ fun v hv => assignOf_map xs σ hv

omit [DecidableEq X] in
@[blueprint "aux:certified-opdepth-restrict"
  (statement := /-- Restriction does not change the operation depth:
    $\mathrm{od}(e^\rho)=\mathrm{od}(e)$. -/)]
theorem opDepth_restrict (ρ : X → Option Bool) (e : Expr X) :
    (e.restrict ρ).opDepth = e.opDepth := by
  induction e with
  | const c => rfl
  | tab xs f => rfl
  | neg a ih => simp only [Expr.restrict, Expr.opDepth, ih]
  | add a b iha ihb => simp only [Expr.restrict, Expr.opDepth, iha, ihb]
  | mul a b iha ihb => simp only [Expr.restrict, Expr.opDepth, iha, ihb]
  | sum es ih =>
    simp only [Expr.restrict, Expr.opDepth, Expr.restrictList_eq_map]
    congr 1
    induction es with
    | nil => rfl
    | cons e es ihes =>
      simp only [List.map_cons, Expr.opDepthList]
      rw [ih e (by simp), ihes fun e he => ih e (by simp [he])]
  | prod es ih =>
    simp only [Expr.restrict, Expr.opDepth, Expr.restrictList_eq_map]
    congr 1
    induction es with
    | nil => rfl
    | cons e es ihes =>
      simp only [List.map_cons, Expr.opDepthList]
      rw [ih e (by simp), ihes fun e he => ih e (by simp [he])]

/-- The value of a square sum. -/
@[blueprint "lem:certified-eval-sqsum"
  (statement := /-- $\mathrm{eval}_\sigma(\mathrm{SqSum}_S(e))=
    \sum_{a\in\{0,1\}^S}\mathrm{eval}_{(\sigma,a)}(e)^2$, where $(\sigma,a)$ is $a$ on $S$
    and $\sigma$ elsewhere. -/)]
theorem eval_sqSumExpr [FinEnum X] (S : Finset X) (e : Expr X) (σ : X → Bool) :
    (sqSumExpr S e).eval σ = ∑ a : S → Bool, e.eval (Lift.extendBy S σ a) ^ 2 := by
  have h : ∀ a : S → Bool, (e.restrict (Layout.fix S a)).eval σ
      = e.eval (Lift.extendBy S σ a) := fun a => by
    rw [Expr.eval_restrict]
    congr 1
    funext v
    exact BlockProduct.override_fix S a σ v
  simp only [sqSumExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [sum_map_enum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp, Expr.eval, h, sq]

@[blueprint "aux:certified-opdepth-sqsum"
  (statement := /-- $\mathrm{od}(\mathrm{SqSum}_S(e))\le\mathrm{od}(e)+2$. -/)]
theorem opDepth_sqSumExpr_le [FinEnum X] (S : Finset X) (e : Expr X) :
    (sqSumExpr S e).opDepth ≤ e.opDepth + 2 := by
  simp only [sqSumExpr, Expr.opDepth, List.map_map]
  refine Nat.add_le_add_right (Expr.opDepthList_le_iff.2 fun g hg => ?_) 1
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
  simp only [Function.comp, Expr.opDepth, opDepth_restrict, max_self, le_refl]

@[blueprint "aux:certified-size-tab-of"
  (statement := /-- The table term of a function with values in $\{-1,0,1\}$ on a list of
    $q$ variables has size at most $3\cdot2^q$. -/)]
theorem size_tabOf_le (xs : List X) (φ : (X → Bool) → ℤ)
    (hφ : ∀ x, (φ x).natAbs ≤ 1) : (tabOf xs φ).size ≤ 3 * 2 ^ xs.length := by
  have hw : Expr.tabWidth xs.length (fun a => φ (assignOf xs a)) ≤ 1 := by
    unfold Expr.tabWidth
    refine Finset.sup_le fun a _ => ?_
    exact (Nat.size_le_size (hφ _)).trans (le_of_eq Nat.size_one)
  simp only [tabOf, Expr.size]
  calc 2 ^ xs.length * (Expr.tabWidth xs.length (fun a => φ (assignOf xs a)) + 2)
      ≤ 2 ^ xs.length * 3 := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * 2 ^ xs.length := Nat.mul_comm _ _

omit [DecidableEq X] in
@[blueprint "aux:certified-sizelist-map"
  (statement := /-- A list of $m$ expressions of size at most $B$ has total size at most
    $mB$. -/)]
theorem sizeList_map_le {α : Type*} (l : List α) (f : α → Expr X) (B : ℕ)
    (h : ∀ a ∈ l, (f a).size ≤ B) : Expr.sizeList (l.map f) ≤ l.length * B := by
  induction l with
  | nil => simp [Expr.sizeList]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [List.map_cons, Expr.sizeList, List.length_cons, Nat.add_mul, one_mul]
    omega

end Tables

/-! ### Clauses -/

@[blueprint "aux:certified-holds-clause"
  (statement := /-- The judgement of a clause holds under $\sigma$ if and only if $\sigma$
    satisfies the clause. -/)]
theorem holds_clauseJ_iff {n : ℕ} (C : Clause n) (σ : Fin n → Bool) :
    (clauseJ C).Holds σ ↔ C.eval σ = true := by
  rw [Clause.eval_eq_true_iff]
  simp only [Judgement.Holds, clauseJ, List.mem_map]
  constructor
  · intro h
    obtain ⟨Q, ⟨l, hl, rfl⟩, hQ⟩ := h (fun P hP => absurd hP List.not_mem_nil)
    exact ⟨l, hl, hQ⟩
  · rintro ⟨l, hl, hl'⟩ _
    exact ⟨_, ⟨l, hl, rfl⟩, hl'⟩

@[blueprint "aux:certified-holds-cnf"
  (statement := /-- All judgements of the clauses of a CNF $F$ hold under $\sigma$ if and only
    if $\sigma$ satisfies $F$. -/)]
theorem forall_holds_cnfHyps_iff {n : ℕ} (F : CNF n) (σ : Fin n → Bool) :
    (∀ J ∈ cnfHyps F, J.Holds σ) ↔ F.eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h C hC
    exact (Clause.eval_eq_true_iff σ C).1 ((holds_clauseJ_iff C σ).1 (h _ ⟨C, hC, rfl⟩))
  · rintro h J ⟨C, hC, rfl⟩
    exact (holds_clauseJ_iff C σ).2 ((Clause.eval_eq_true_iff σ C).2 (h C hC))

end Certified

/-! ## Block-product representations -/

namespace Layout

variable {X : Type*} [Fintype X] [FinEnum X] {L : ℕ}

omit [Fintype X] in
@[blueprint "aux:certified-mem-block-vars"
  (statement := /-- A variable occurs in the list of the variables of the block $j$ if and
    only if it lies in the block $j$. -/)]
theorem mem_blockVars (blk : X → Fin L) (j : Fin L) (v : X) :
    v ∈ blockVars blk j ↔ blk v = j := by
  simp [blockVars, Certified.mem_enum]

@[blueprint "aux:certified-length-block-vars"
  (statement := /-- The list of the variables of the block $j$ has $|X_j|$ entries. -/)]
theorem length_blockVars (blk : X → Fin L) (j : Fin L) :
    (blockVars blk j).length = Fintype.card {v : X // blk v = j} := by
  rw [Fintype.card_subtype]
  unfold blockVars
  rw [← List.toFinset_card_of_nodup ((Certified.nodup_enum X).filter _)]
  congr 1
  ext v
  simp [Certified.mem_enum]

end Layout

namespace BlockProduct

open Certified

universe u

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type*}

omit [Fintype X] in
@[blueprint "aux:certified-eval-bp-tab"
  (statement := /-- $\mathrm{eval}_\sigma(\mathrm{Tab}_{f_{ij}}(X_j))=f_{ij}(\sigma|_{X_j})$. -/)]
theorem eval_tabExpr (F : BlockProduct blk ι) (i : ι) (j : Fin L) (σ : X → Bool) :
    (F.tabExpr i j).eval σ = F.tab i j (Layout.restr blk j σ) := by
  refine eval_tabOf _ _ (fun x y h => ?_) σ
  rw [Layout.restr_congr blk fun v hv => h v ((Layout.mem_blockVars blk j v).2 hv)]

omit [Fintype X] in
@[blueprint "aux:certified-eval-bp-term"
  (statement := /-- The expression of the term $i$ has the value
    $u_i\prod_{j<L}f_{ij}(\sigma|_{X_j})$. -/)]
theorem eval_termExpr (F : BlockProduct blk ι) (i : ι) (σ : X → Bool) :
    (F.termExpr i).eval σ = F.coeff i * ∏ j : Fin L, F.tab i j (Layout.restr blk j σ) := by
  simp only [termExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [Fin.prod_univ_def]
  congr 2
  exact List.map_congr_left fun j _ => F.eval_tabExpr i j σ

omit [Fintype X] in
/-- **The expression of a representation has the value of the representation.** -/
@[blueprint "lem:certified-eval-bp-expr"
  (statement := /-- \textbf{The expression of a block-product representation computes the
    represented function}: $\mathrm{eval}_\sigma([\![F]\!])=f(\sigma)$ for every assignment
    $\sigma$. This is the lemma that connects the semantic layer (representations with tables
    as functions) with the certified calculus (expressions with table terms). -/)]
theorem eval_toExpr [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (σ : X → Bool) :
    F.toExpr.eval σ = F.eval σ := by
  simp only [toExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [sum_map_enum, F.eval_eq_sum_prod]
  exact Finset.sum_congr rfl fun i _ => F.eval_termExpr i σ

omit [Fintype X] in
@[blueprint "aux:certified-opdepth-bp-term"
  (statement := /-- The expression of a term of a representation has operation depth at
    most $2$. -/)]
theorem opDepth_termExpr_le (F : BlockProduct blk ι) (i : ι) : (F.termExpr i).opDepth ≤ 2 := by
  have h : Expr.opDepthList ((List.finRange L).map fun j => F.tabExpr i j) ≤ 0 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      exact le_of_eq rfl
  simp only [termExpr, Expr.opDepth]
  omega

omit [Fintype X] in
/-- The expression of a representation has operation depth at most `3`, whatever the numbers
of terms and blocks. -/
@[blueprint "lem:certified-opdepth-bp-expr"
  (statement := /-- $\mathrm{od}([\![F]\!])\le3$ for every block-product representation,
    independently of the number of terms, of the number of blocks and of the sizes of the
    tables. -/)]
theorem opDepth_toExpr_le [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) : F.toExpr.opDepth ≤ 3 := by
  have h : Expr.opDepthList ((enum ι).map F.termExpr) ≤ 2 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      exact F.opDepth_termExpr_le i
  simp only [toExpr, Expr.opDepth]
  omega

@[blueprint "aux:certified-size-bp-tab"
  (statement := /-- The table term of the local factor $f_{ij}$ has size at most
    $2^{|X_j|}(B+2)$, $B$ the width of the representation. -/)]
theorem size_tabExpr_le [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (i : ι) (j : Fin L) :
    (F.tabExpr i j).size ≤ 2 ^ Fintype.card {v : X // blk v = j} * (F.width + 2) := by
  have hw : Expr.tabWidth (Layout.blockVars blk j).length
      (fun a => F.tab i j (Layout.restr blk j (assignOf (Layout.blockVars blk j) a)))
        ≤ F.width := by
    unfold Expr.tabWidth
    refine Finset.sup_le fun a _ => ?_
    exact Nat.size_le.2 (F.natAbs_tab_lt i j _)
  simp only [tabExpr, tabOf, Expr.size]
  rw [Layout.length_blockVars] at hw ⊢
  exact Nat.mul_le_mul_left _ (by omega)

@[blueprint "aux:certified-size-bp-term"
  (statement := /-- The expression of a term of a representation of width $B$ has size at
    most $4\,(1+\mathrm{cells})(B+1)$. -/)]
theorem size_termExpr_le [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (i : ι) :
    (F.termExpr i).size ≤ 4 * ((1 + Layout.cells blk) * (F.width + 1)) := by
  have hc : (F.coeff i).natAbs.size ≤ F.width := Nat.size_le.2 (F.natAbs_coeff_lt i)
  have hl : Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j)
      ≤ Layout.cells blk * (F.width + 2) := by
    unfold Layout.cells
    rw [Expr.sizeList_eq_sum, List.map_map, Finset.sum_mul, Fin.sum_univ_def]
    exact List.sum_le_sum fun j _ => F.size_tabExpr_le i j
  simp only [termExpr, Expr.size]
  nlinarith

/-- The size of the expression of a representation is at most four times the explicit size of
the representation, plus one. -/
@[blueprint "lem:certified-size-bp-expr"
  (statement := /-- \textbf{The expression of a representation has the size of the
    representation}: $|[\![F]\!]|\le4\,\mathrm{size}(F)+1$, where
    $\mathrm{size}(F)=s\,(1+\mathrm{cells})(B+1)$ is the explicit size (number of terms,
    table entries and bits). So costs that are polynomial in the sizes of the expressions are
    polynomial in the semantic sizes, and conversely
    ($\mathrm{size}(F)\le|[\![F]\!]|^2$ is not needed). -/)]
theorem size_toExpr_le [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) : F.toExpr.size ≤ 4 * F.size + 1 := by
  have h := sizeList_map_le (enum ι) F.termExpr _ fun i _ => F.size_termExpr_le i
  rw [length_enum] at h
  simp only [toExpr, Expr.size, BlockProduct.size]
  nlinarith

omit [Fintype X] in
@[blueprint "aux:certified-eval-bp-vec"
  (statement := /-- $\mathrm{eval}_\sigma(V_{j,i})=v_j(\sigma)_i$. -/)]
theorem eval_vecExpr (F : BlockProduct blk ι) (j : ℕ) (i : ι) (σ : X → Bool) :
    (F.vecExpr j i).eval σ = F.vec j σ i := by
  simp only [vecExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [F.vec_eq_prod]
  have hnd : ((List.finRange L).filter fun k : Fin L => (k : ℕ) < j).Nodup :=
    (List.nodup_finRange L).filter _
  have hfs : ((List.finRange L).filter fun k : Fin L => (k : ℕ) < j).toFinset
      = Finset.univ.filter fun k : Fin L => (k : ℕ) < j := by
    ext k
    simp
  rw [← hfs, List.prod_toFinset _ hnd]
  congr 1
  exact List.map_congr_left fun k _ => F.eval_tabExpr i k σ

omit [Fintype X] in
@[blueprint "aux:certified-eval-bp-coord"
  (statement := /-- $\mathrm{eval}_\sigma(C_{j,h})=c_{j,h}(\sigma)=(M_jv_j(\sigma))_h$. -/)]
theorem eval_coordExpr [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι) {j : ℕ}
    (B : F.PrefixBasis j) (h : Fin B.rank) (σ : X → Bool) :
    (F.coordExpr B h).eval σ = B.coord σ h := by
  simp only [coordExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [sum_map_enum]
  simp only [PrefixBasis.coord, Matrix.mulVec, dotProduct, Function.comp, Expr.eval,
    F.eval_vecExpr]

end BlockProduct

/-! ## The orbit-labelled decomposition -/

namespace Atlas

namespace Atlas

open Certified Kernel

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E] [FinEnum E] [DecidableEq E]

omit [FinEnum E] in
omit [DecidableEq E] in
@[blueprint "aux:certified-row-label-congr"
  (statement := /-- The row labels of an orbit only depend on the bits $x_e$ of the wires
    placed in the orbit. -/)]
theorem rowLabel_congr_orbit (A : Atlas G d L) (ω : A.Orbit) {x x' : E → Bool}
    (h : ∀ e, (A.place e).orbit = ω → x e = x' e) : A.rowLabel ω x = A.rowLabel ω x' := by
  funext p
  simp only [rowLabel]
  congr 1
  exact propext (exists_congr fun e => and_congr_right fun he => by rw [h e he])

omit [FinEnum E] in
omit [DecidableEq E] in
@[blueprint "aux:certified-col-label-congr"
  (statement := /-- The column labels of an orbit only depend on the bits $y_e$ of the wires
    placed in the orbit. -/)]
theorem colLabel_congr_orbit (A : Atlas G d L) (ω : A.Orbit) {y y' : E → Bool}
    (h : ∀ e, (A.place e).orbit = ω → y e = y' e) : A.colLabel ω y = A.colLabel ω y' := by
  funext p
  simp only [colLabel]
  congr 1
  exact propext (exists_congr fun e => and_congr_right fun he => by rw [h e he])

@[blueprint "aux:certified-eval-orbit-coeff"
  (statement := /-- The table term of an orbit coefficient has the value
    $A_{\omega,\beta}(\xi)$. -/)]
theorem eval_orbitCoeffExpr (A : Atlas G d L) (ω : A.Orbit) (β : ℕ × (Fin (A.orbitDim ω) → ℕ))
    (σ : E ⊕ E → Bool) :
    (A.orbitCoeffExpr ω β).eval σ
      = tagCoeff (A.orbitDim ω) (A.rowLabel ω (endU σ)) (A.colLabel ω (endV σ)) β := by
  refine eval_tabOf _ _ (fun x y h => ?_) σ
  have hx : ∀ e, (A.place e).orbit = ω → endU x e = endU y e := fun e he =>
    h (Sum.inl e) (by simp [orbitVars, he, mem_enum])
  have hy : ∀ e, (A.place e).orbit = ω → endV x e = endV y e := fun e he =>
    h (Sum.inr e) (by simp [orbitVars, he, mem_enum])
  rw [A.rowLabel_congr_orbit ω hx, A.colLabel_congr_orbit ω hy]

@[blueprint "aux:certified-eval-global-coeff"
  (statement := /-- The expression of $A_\lambda$ has the value $A_\lambda(\xi)$. -/)]
theorem eval_coeffExpr (A : Atlas G d L) [FinEnum A.Orbit] (lam : A.Index) (σ : E ⊕ E → Bool) :
    (A.coeffExpr lam).eval σ = A.globalCoeff lam (endU σ) (endV σ) := by
  simp only [coeffExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [prod_map_enum]
  exact Finset.prod_congr rfl fun ω _ => A.eval_orbitCoeffExpr ω (lam ω) σ

@[blueprint "aux:certified-eval-orb-sum"
  (statement := /-- The right-hand side of \texttt{lem:orb} has the value
    $\varepsilon\sum_{\lambda\in\Lambda}A_\lambda(\xi)$. -/)]
theorem eval_orbSumExpr (A : Atlas G d L) [FinEnum A.Orbit] (w : A.Orbit → ℕ)
    [FinEnum (A.globalIndex w)] (σ : E ⊕ E → Bool) :
    (A.orbSumExpr w).eval σ
      = A.globalSign * ∑ lam ∈ A.globalIndex w, A.globalCoeff lam (endU σ) (endV σ) := by
  simp only [orbSumExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [sum_map_enum]
  congr 1
  rw [← Finset.sum_coe_sort (A.globalIndex w)]
  exact Finset.sum_congr rfl fun lam _ => A.eval_coeffExpr lam.1 σ

end Atlas

end Atlas

/-! ## Networks -/

namespace Network

open Certified Kernel Atlas Lift

variable {U V E : Type*} {d L : ℕ}

section Target

variable [Fintype E] [FinEnum E] [DecidableEq E]

omit [Fintype E] in
@[blueprint "aux:certified-eval-pred-u"
  (statement := /-- The table term of the predicate of $u\in U$ has the value $1$ if the
    predicate holds under $\xi$ and $0$ otherwise. -/)]
theorem eval_predUExpr [DecidableEq U] (N : Network U V E) (u : U) (σ : E ⊕ E → Bool) :
    (N.predUExpr u).eval σ = if N.evalU u (endU σ) then 1 else 0 := by
  refine eval_tabOf _ _ (fun x y h => ?_) σ
  have : N.evalU u (endU x) = N.evalU u (endU y) := by
    unfold Network.evalU
    congr 1
    funext e
    exact h (Sum.inl e.1) (by simp [varsU, e.2, mem_enum])
  rw [this]

omit [Fintype E] in
@[blueprint "aux:certified-eval-pred-v"
  (statement := /-- The table term of the predicate of $v\in V$ has the value $1$ if the
    predicate holds under $\xi$ and $0$ otherwise. -/)]
theorem eval_predVExpr [DecidableEq V] (N : Network U V E) (v : V) (σ : E ⊕ E → Bool) :
    (N.predVExpr v).eval σ = if N.evalV v (endV σ) then 1 else 0 := by
  refine eval_tabOf _ _ (fun x y h => ?_) σ
  have : N.evalV v (endV x) = N.evalV v (endV y) := by
    unfold Network.evalV
    congr 1
    funext e
    exact h (Sum.inr e.1) (by simp [varsV, e.2, mem_enum])
  rw [this]

omit [Fintype E] [FinEnum E] in
@[blueprint "aux:certified-eval-wire-tab"
  (statement := /-- The table term of a wire has the value $[x_e=y_e]$. -/)]
theorem eval_wireTab (e : E) (σ : E ⊕ E → Bool) :
    (wireTab e).eval σ = if endU σ e = endV σ e then 1 else 0 := by
  refine eval_tabOf _ _ (fun x y h => ?_) σ
  rw [h (Sum.inl e) (by simp), h (Sum.inr e) (by simp)]

@[blueprint "aux:certified-eval-wire-expr"
  (statement := /-- The expression of $W$ has the value $W(\xi)$. -/)]
theorem eval_wireExpr (σ : E ⊕ E → Bool) :
    (wireExpr E).eval σ = wireEq (endU σ) (endV σ) := by
  simp only [wireExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [prod_map_enum]
  exact Finset.prod_congr rfl fun e _ => eval_wireTab e σ

variable [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [DecidableEq U] [DecidableEq V]

omit [Fintype E] in
@[blueprint "aux:certified-eval-phi-expr"
  (statement := /-- The expression of $\Phi$ has the value $\Phi(\xi)$. -/)]
theorem eval_phiExpr (N : Network U V E) (σ : E ⊕ E → Bool) :
    N.phiExpr.eval σ = N.Phi (endU σ) (endV σ) := by
  simp only [phiExpr, Expr.eval, Expr.evalList_eq_map, List.map_append, List.prod_append,
    List.map_map]
  rw [prod_map_enum, prod_map_enum]
  unfold Network.Phi
  congr 1
  · exact Finset.prod_congr rfl fun u _ => N.eval_predUExpr u σ
  · exact Finset.prod_congr rfl fun v _ => N.eval_predVExpr v σ

/-- **The expression of the target function has the value of the target function.** -/
@[blueprint "lem:certified-eval-target"
  (statement := /-- $\mathrm{eval}_\xi([\![P]\!])=P(\xi)=\Phi(\xi)W(\xi)$ for every
    assignment $\xi$ of the endpoint bits. -/)]
theorem eval_targetExpr (N : Network U V E) (σ : E ⊕ E → Bool) :
    N.targetExpr.eval σ = N.target σ := by
  simp only [targetExpr, Expr.eval]
  rw [N.eval_phiExpr, eval_wireExpr]
  rfl

omit [Fintype U] [Fintype V] in
@[blueprint "aux:certified-opdepth-target"
  (statement := /-- $\mathrm{od}([\![P]\!])\le2$. -/)]
theorem opDepth_targetExpr_le (N : Network U V E) : N.targetExpr.opDepth ≤ 2 := by
  have h1 : Expr.opDepthList ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr) ≤ 0 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
  have h2 : Expr.opDepthList ((enum E).map wireTab) ≤ 0 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
      exact le_of_eq rfl
  simp only [targetExpr, phiExpr, wireExpr, Expr.opDepth]
  omega

/-- The constraint atoms hold exactly where the target function is `1`. -/
@[blueprint "lem:certified-holds-constraints"
  (statement := /-- All constraint atoms of a network hold under $\xi$ if and only if
    $P(\xi)=1$, i.e. if and only if all local predicates hold and the two endpoint bits of
    every wire agree. -/)]
theorem forall_holds_constraintAtoms (N : Network U V E) (σ : E ⊕ E → Bool) :
    (∀ P ∈ N.constraintAtoms, P.Holds σ) ↔ N.target σ = 1 := by
  have hU : ∀ u, (Atom.eq (N.predUExpr u) (.const 1)).Holds σ ↔ N.evalU u (endU σ) = true :=
    fun u => by
      simp only [Atom.Holds, N.eval_predUExpr, Expr.eval]
      split_ifs with h <;> simp [h]
  have hV : ∀ v, (Atom.eq (N.predVExpr v) (.const 1)).Holds σ ↔ N.evalV v (endV σ) = true :=
    fun v => by
      simp only [Atom.Holds, N.eval_predVExpr, Expr.eval]
      split_ifs with h <;> simp [h]
  have hE : ∀ e : E, (Atom.eq (wireTab e) (.const 1)).Holds σ ↔ endU σ e = endV σ e :=
    fun e => by
      simp only [Atom.Holds, eval_wireTab, Expr.eval]
      split_ifs with h <;> simp [h]
  have hall : (∀ P ∈ N.constraintAtoms, P.Holds σ) ↔
      (∀ u, N.evalU u (endU σ) = true) ∧ (∀ v, N.evalV v (endV σ) = true) ∧
        ∀ e, endU σ e = endV σ e := by
    simp only [constraintAtoms, List.mem_append, List.mem_map]
    constructor
    · intro h
      exact ⟨fun u => (hU u).1 (h _ (Or.inl ⟨u, mem_enum u, rfl⟩)),
        fun v => (hV v).1 (h _ (Or.inr (Or.inl ⟨v, mem_enum v, rfl⟩))),
        fun e => (hE e).1 (h _ (Or.inr (Or.inr ⟨e, mem_enum e, rfl⟩)))⟩
    · rintro ⟨h1, h2, h3⟩ P (⟨u, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩)
      · exact (hU u).2 (h1 u)
      · exact (hV v).2 (h2 v)
      · exact (hE e).2 (h3 e)
  rw [hall]
  unfold Network.target Network.P
  rw [N.Phi_eq_ite, TC0SubExp.wireEq_eq_ite]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h3' : endU σ = endV σ := funext h3
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h3', mul_one]
  · intro h
    by_cases hw : endU σ = endV σ
    · by_cases hp : (∀ u, N.evalU u (endU σ) = true) ∧ ∀ v, N.evalV v (endV σ) = true
      · exact ⟨hp.1, hp.2, fun e => congrFun hw e⟩
      · simp [hp] at h
    · simp [hw] at h

end Target

section Levels

variable [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E]

omit [FinEnum U] [FinEnum V] in
/-- The flat expression of a level has the value of the flat sum of the tuple functions. -/
@[blueprint "lem:certified-eval-flat"
  (statement := /-- \textbf{The flat expression of a level computes the flat sum.} For a
    family of adapted permutations, any cutoffs, any descent blocks $D_1,\dots,D_k$ and any
    choice of the directions:
    $$\mathrm{eval}_\xi(\mathrm{Flat})=\sum_{\boldsymbol\lambda\in\Lambda^{2^k}}
      G_{[D_1,\dots,D_k],\boldsymbol\lambda}(\xi),$$
    the flat sum of the tuple functions of the leaves $B_\lambda=\varepsilon\Phi A_\lambda$,
    $\lambda\in\Lambda$. -/)]
theorem eval_flatExpr (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (w : A.Orbit → ℕ) (Bs : List (Finset (E ⊕ E))) [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] (σ : E ⊕ E → Bool) :
    (N.flatExpr A π w Bs dir).eval σ
      = flatSum (fun l : A.globalIndex w => N.leaf A l.1) Bs σ := by
  simp only [flatExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [sum_map_enum]
  unfold flatSum
  refine Finset.sum_congr rfl fun lam _ => ?_
  simp only [Function.comp]
  rw [BlockProduct.eval_toExpr, N.eval_tupleRep A π hπ (dir lam) Bs (fun p => (lam p).1) σ]
  exact (tupleFn_comp (N.leaf A) (fun l : A.globalIndex w => l.1) Bs lam σ).symm

omit [FinEnum U] [FinEnum V] in
/-- The flat expression of a level has the value of the square-lifted target function. -/
@[blueprint "lem:certified-eval-flat-lift"
  (statement := /-- For cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$ the flat expression of
    the blocks $D_1,\dots,D_k$ has the value of the square-lifted function of $P$:
    $\mathrm{eval}_\xi(\mathrm{Flat})=\mathrm{sqLift}(P;D_1,\dots,D_k)(\xi)$; for the blocks
    $B_{i+1},\dots,B_r$ this is $H_i(\xi)$. -/)]
theorem eval_flatExpr_eq_sqLift (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (w : A.Orbit → ℕ) (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω)
    (Bs : List (Finset (E ⊕ E))) [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)]
    (σ : E ⊕ E → Bool) :
    (N.flatExpr A π w Bs dir).eval σ = sqLift N.target Bs σ := by
  rw [N.eval_flatExpr A π hπ w Bs dir σ, flatSum_eq_sqLift]
  congr 1
  funext y
  rw [N.target_eq_sum_leaf A w hw y]
  exact Finset.sum_coe_sort (A.globalIndex w) (fun lam => N.leaf A lam y)

omit [FinEnum U] [FinEnum V] in
@[blueprint "lem:certified-opdepth-flat"
  (statement := /-- $\mathrm{od}(\mathrm{Flat})\le4$ for the flat expression of every level,
    independently of the level, of the number of tuples and of the sizes of the
    representations. -/)]
theorem opDepth_flatExpr_le (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (Bs : List (Finset (E ⊕ E))) [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] :
    (N.flatExpr A π w Bs dir).opDepth ≤ 4 := by
  have h : Expr.opDepthList ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr) ≤ 3 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨lam, -, rfl⟩ := List.mem_map.1 he
      exact BlockProduct.opDepth_toExpr_le _
  simp only [flatExpr, Expr.opDepth]
  omega

end Levels

end Network

end TC0SubExp
