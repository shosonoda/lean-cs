import TC0SubExp.Certified.TerminalOrb
import TC0SubExp.Tuple.Weight

/-!
# The certified layer: the pieces of the terminal expansion

Theorem module: the semantic facts and the expressions used by the derivation of
`Certified.terminal_cert` (`TC0SubExp.Certified.Terminal`); the derivations are in
`TC0SubExp.Certified.TerminalLeaf`.

For a direction `s`, an index `λ` and an orbit `ω` with a record `r` of `ω`:

* `Atlas.orbBlockTerm`: the factor of `ω` in the physical block `(s, g)` as a function of the
  exponent and of the record of `ω` alone (`Atlas.blockTerm` is its value at
  `(λ_ω, ρ_ω)`); it only depends on the bits of `ω` in the block
  (`Atlas.orbBlockTerm_congr`), is bounded by the coefficient bound of the orbit, and
  `A_{ω,β} = ∑_r sgn(r) ∏_g (factor of ω in g)` (`Atlas.tagCoeff_eq_sum_orbBlockTerm`);
* `Atlas.blockTermExpr`: its table on the variables `X_ω ∩ (s, g)`; `Atlas.recTermExpr`: the
  term `sgn(r) · ∏_g Tab` of one record of one orbit;
* `Network.phiBlockExpr`: the product of the predicate tables of the vertices of a block;
* sizes: the tables of an orbit have at most `2 ^ 2 ^ (d + 1)` rows and entries of at most
  `(2 ^ 2 ^ (d + 1))²` bits (`Atlas.size_orbitCoeffExpr_le`, `Atlas.size_blockTermExpr_le`);
  there are at most `N_cells` orbits;
* the representation of the tuple of length one is the terminal representation, term by term
  (`Network.termExpr_tupleRep_nil`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Cert Certified Kernel Lift

universe u₁ u₂ u₃

/-! ### Generalities -/

namespace Certified

@[blueprint "aux:certified-terminal-size-tab-of-natabs"
  (statement := /-- The table term on a list of $q$ variables of a function with values of
    absolute value $\le B$ has size at most $2^q(\beta(B)+2)$, $\beta$ the number of binary
    digits. -/)]
theorem size_tabOf_le_of_natAbs {X : Type*} [DecidableEq X] (xs : List X)
    (φ : (X → Bool) → ℤ) (B : ℕ) (h : ∀ x, (φ x).natAbs ≤ B) :
    (tabOf xs φ).size ≤ 2 ^ xs.length * (Nat.size B + 2) := by
  have hw : Expr.tabWidth xs.length (fun a => φ (assignOf xs a)) ≤ Nat.size B := by
    unfold Expr.tabWidth
    exact Finset.sup_le fun a _ => Nat.size_le_size (h _)
  simp only [tabOf, Expr.size]
  exact Nat.mul_le_mul_left _ (by omega)

@[blueprint "aux:certified-terminal-two-pow-le-size-tab"
  (statement := /-- A table term on $q$ variables has size at least $2^q$. -/)]
theorem two_pow_length_le_size_tabOf {X : Type*} [DecidableEq X] (xs : List X)
    (φ : (X → Bool) → ℤ) : 2 ^ xs.length ≤ (tabOf xs φ).size := by
  simp only [tabOf, Expr.size]
  exact Nat.le_mul_of_pos_right _ (by omega)

@[blueprint "aux:certified-terminal-perm-enum-bijective"
  (statement := /-- For a bijection $\psi\colon\alpha\to\beta$ of finite types, the image of
    the enumeration of $\alpha$ is a permutation of the enumeration of $\beta$. -/)]
theorem perm_map_enum_of_bijective {α β : Type*} [FinEnum α] [FinEnum β] (ψ : α → β)
    (hψ : Function.Bijective ψ) : ((enum α).map ψ).Perm (enum β) := by
  refine (List.perm_ext_iff_of_nodup ((nodup_enum α).map hψ.1) (nodup_enum β)).2 fun b => ?_
  constructor
  · intro _
    exact mem_enum b
  · intro _
    obtain ⟨a, rfl⟩ := hψ.2 b
    exact List.mem_map_of_mem (mem_enum a)

end Certified

namespace Kernel

@[blueprint "aux:certified-terminal-size-orbit-bound"
  (statement := /-- For $D\le d$ the coefficient bound of an orbit with $D$ active directions
    has at most $\bigl(2^{2^{d+1}}\bigr)^2$ binary digits:
    $\mathrm{ob}(D)\le2^{(8D+1)2^D}$ and $(8d+1)2^d+1\le2^{2d+3}\le2^{2\cdot2^{d+1}}$. -/)]
theorem size_orbitBound_le {D d : ℕ} (h : D ≤ d) :
    Nat.size (orbitBound D) ≤ (2 ^ 2 ^ (d + 1)) ^ 2 := by
  have h1 : (8 * D + 1) * 2 ^ D ≤ (8 * d + 1) * 2 ^ d :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) h)
  have h2 : d < 2 ^ d := Nat.lt_two_pow_self
  have h3 : (8 * d + 1) * 2 ^ d + 1 ≤ 2 ^ (2 * d + 3) := by
    have e : 2 ^ (2 * d + 3) = 8 * (2 ^ d * 2 ^ d) := by
      rw [pow_add, two_mul, pow_add]
      ring
    have h4 := Nat.mul_le_mul_right (2 ^ d) (show 8 * d + 8 ≤ 8 * 2 ^ d by omega)
    have h5 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [e]
    nlinarith
  have h4 : 2 * d + 3 ≤ 2 * 2 ^ (d + 1) := by
    have := Nat.lt_two_pow_self (n := d + 1)
    omega
  have h5 : (2 ^ 2 ^ (d + 1)) ^ 2 = 2 ^ (2 * 2 ^ (d + 1)) := by
    rw [← pow_mul, Nat.mul_comm]
  have h6 : 2 ^ (2 * d + 3) ≤ 2 ^ (2 * 2 ^ (d + 1)) := Nat.pow_le_pow_right (by norm_num) h4
  have h7 : (2 : ℕ) ^ (2 * 2 ^ (d + 1)) < 2 ^ 2 ^ (2 * 2 ^ (d + 1)) :=
    Nat.lt_two_pow_self
  refine Nat.size_le.2 ?_
  rw [h5]
  calc orbitBound D ≤ 2 ^ ((8 * D + 1) * 2 ^ D) := orbitBound_le D
    _ < 2 ^ 2 ^ (2 * 2 ^ (d + 1)) := Nat.pow_lt_pow_right (by norm_num) (by omega)

end Kernel

namespace Atlas

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E] [FinEnum E]

/-! ### The factor of one orbit in a physical block -/

/-- The factor of an orbit in a physical block, as a function of the exponent and of the
record of this orbit. -/
@[blueprint "aux:certified-terminal-orb-block-term"
  (statement := /-- For a direction $s$, a letter $g$, an orbit $\omega$, an exponent $\beta$
    and a row-splitting record $r$ of $\omega$: the factor of $\omega$ in the physical block
    $(s,g)$, the scalar of the smaller side of $\omega$ if $g$ is the smaller letter of
    $\sigma_s$ times the scalar of the larger side if $g$ is the larger letter (and $1$ if
    $\omega$ does not meet the block). The factor \texttt{blockTerm} of an index $\lambda$ and
    a record $\rho$ is its value at $(\lambda_\omega,\rho_\omega)$. -/)]
noncomputable def orbBlockTerm (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (ω : A.Orbit) (β : ℕ × (Fin (A.orbitDim ω) → ℕ)) (r : OrbitRec (A.orbitDim ω))
    (x y : E → Bool) : ℤ :=
  (if (ω.signature s).inf = g then
      sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) false (A.rowLabel ω x) (A.colLabel ω y)
        β r (π (A.orbitDim ω))
    else 1) *
  (if (ω.signature s).sup = g then
      sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) true (A.rowLabel ω x) (A.colLabel ω y)
        β r (π (A.orbitDim ω))
    else 1)

omit [FinEnum E] in
@[blueprint "aux:certified-terminal-block-term-eq"
  (statement := /-- The factor of $\omega$ in the block $(s,g)$ for an index $\lambda$ and a
    record $\rho$ is the factor for the exponent $\lambda_\omega$ and the record
    $\rho_\omega$. -/)]
theorem blockTerm_eq_orbBlockTerm (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) (ω : A.Orbit) :
    A.blockTerm π s g lam ρ x y ω = A.orbBlockTerm π s g ω (lam ω) (ρ ω) x y := rfl

omit [FinEnum E] in
@[blueprint "aux:certified-terminal-orb-block-term-le"
  (statement := /-- The factor of an orbit $\omega$ in a physical block is bounded by the
    coefficient bound $\mathrm{ob}(d_\omega)$, for every exponent and every record. -/)]
theorem natAbs_orbBlockTerm_le (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (ω : A.Orbit) (β : ℕ × (Fin (A.orbitDim ω) → ℕ)) (r : OrbitRec (A.orbitDim ω))
    (x y : E → Bool) : (A.orbBlockTerm π s g ω β r x y).natAbs ≤ orbitBound (A.orbitDim ω) := by
  have h := A.natAbs_blockTerm_le π s g
    (Function.update (fun _ => (0, fun _ => 0) : A.Index) ω β)
    (Function.update (fun _ => (∅, fun _ => false, (0, fun _ => 0)) : A.Record) ω r) x y ω
  rwa [blockTerm_eq_orbBlockTerm, Function.update_self, Function.update_self] at h

omit [FinEnum E] in
/-- Locality of the two scalars of one orbit in a physical block (the form for one orbit of
the block locality of the side coefficients of a record). -/
@[blueprint "aux:certified-terminal-side-coeff-block"
  (statement := /-- For a family of adapted permutations, an orbit $\omega$, an exponent
    $\beta$ and a record $r$ of $\omega$ for $\beta$ in direction $s$: if $g$ is the smaller
    ($b=0$), resp. the larger ($b=1$) letter of $\sigma_s$, the scalar of the side $b$ of
    $\omega$ only depends on the endpoint bits of the physical block $(s,g)$. -/)]
theorem sideCoeff_congr_block (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (g : Fin L) (ω : A.Orbit) (β : ℕ × (Fin (A.orbitDim ω) → ℕ))
    (r : OrbitRec (A.orbitDim ω)) (hr : r ∈ orbitRecs (ω.signature.dirIndex s) β)
    {x x' y y' : E → Bool} (hx : ∀ e, A.labU (G.src e) s = g → x e = x' e)
    (hy : ∀ e, A.labV (G.tgt e) s = g → y e = y' e) (b : Bool)
    (hb : (if b then (ω.signature s).sup else (ω.signature s).inf) = g) :
    sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) b (A.rowLabel ω x) (A.colLabel ω y)
        β r (π (A.orbitDim ω))
      = sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) b (A.rowLabel ω x')
        (A.colLabel ω y') β r (π (A.orbitDim ω)) := by
  classical
  cases hdi : ω.signature.dirIndex s with
  | none =>
    have hs : s ∉ ω.signature.active := (Sig.dirIndex_eq_none_iff _ _).mp hdi
    have hw : ∀ p : Pos (A.orbitDim ω), ω.signature.srcWord p s = g := by
      intro p
      obtain ⟨h1, h2⟩ := Sig.srcWord_of_notMem ω.signature p hs
      rw [h1]
      cases b
      · simpa using hb
      · rw [h2]
        simpa using hb
    have hrow : A.rowLabel ω x = A.rowLabel ω x' :=
      funext fun p => A.rowLabel_congr s g hx ω p (hw p)
    have hcol : A.colLabel ω y = A.colLabel ω y' :=
      funext fun p => A.colLabel_congr s g hy ω p (hw p)
    rw [hrow, hcol]
  | some i =>
    rw [hdi] at hr
    have hdir : ω.signature.dir i = s := (Sig.dirIndex_eq_some_iff _ _ _).mp hdi
    have hbal : r.1 ∈ balancedSets i := by
      simp only [orbitRecs, Finset.mem_filter, Finset.mem_product] at hr
      exact hr.1.1.1
    have hw : ∀ p : Pos (A.orbitDim ω), side i p = b → ω.signature.srcWord p s = g := by
      intro p hp
      have h := Sig.srcWord_dir ω.signature p i
      rw [hdir, hp] at h
      rw [h]
      exact hb
    exact sideCoeff_congr (A.orbitDim ω) i b β r (π (A.orbitDim ω))
      (hπ _ i _ hbal) (fun p hp => A.rowLabel_congr s g hx ω p (hw p hp))
      (fun p hp => A.colLabel_congr s g hy ω p (hw p hp))

omit [FinEnum E] in
/-- **The factor of an orbit in a block only depends on the bits of the orbit in the
block.** -/
@[blueprint "aux:certified-terminal-orb-block-term-congr"
  (statement := /-- \textbf{Locality of the factor of an orbit in a block.} For a family of
    adapted permutations and a record $r$ of $\omega$ for $\beta$ in direction $s$, the
    factor of $\omega$ in the physical block $(s,g)$ only depends on the bits $x_e$, $y_e$ of
    the wires $e$ placed in $\omega$ whose $U$-endpoint, resp. $V$-endpoint, has $s$-th
    letter $g$: the labels of $\omega$ only depend on the bits of $\omega$, and the two
    scalars only on the bits of the block. -/)]
theorem orbBlockTerm_congr (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (g : Fin L) (ω : A.Orbit) (β : ℕ × (Fin (A.orbitDim ω) → ℕ))
    (r : OrbitRec (A.orbitDim ω)) (hr : r ∈ orbitRecs (ω.signature.dirIndex s) β)
    {x x' y y' : E → Bool}
    (hx : ∀ e, (A.place e).orbit = ω → A.labU (G.src e) s = g → x e = x' e)
    (hy : ∀ e, (A.place e).orbit = ω → A.labV (G.tgt e) s = g → y e = y' e) :
    A.orbBlockTerm π s g ω β r x y = A.orbBlockTerm π s g ω β r x' y' := by
  classical
  have hrow : A.rowLabel ω x
      = A.rowLabel ω (fun e => if (A.place e).orbit = ω then x e else x' e) :=
    A.rowLabel_congr_orbit ω fun e he => by simp [he]
  have hcol : A.colLabel ω y
      = A.colLabel ω (fun e => if (A.place e).orbit = ω then y e else y' e) :=
    A.colLabel_congr_orbit ω fun e he => by simp [he]
  have hx' : ∀ e, A.labU (G.src e) s = g →
      (fun e => if (A.place e).orbit = ω then x e else x' e) e = x' e := fun e hg => by
    by_cases he : (A.place e).orbit = ω
    · simp [he, hx e he hg]
    · simp [he]
  have hy' : ∀ e, A.labV (G.tgt e) s = g →
      (fun e => if (A.place e).orbit = ω then y e else y' e) e = y' e := fun e hg => by
    by_cases he : (A.place e).orbit = ω
    · simp [he, hy e he hg]
    · simp [he]
  unfold orbBlockTerm
  rw [hrow, hcol]
  congr 1
  · split_ifs with h1
    · exact A.sideCoeff_congr_block π hπ s g ω β r hr hx' hy' false (by simpa using h1)
    · rfl
  · split_ifs with h1
    · exact A.sideCoeff_congr_block π hπ s g ω β r hr hx' hy' true (by simpa using h1)
    · rfl

omit [FinEnum E] in
/-- The row splitting of the coefficient of one orbit, with the scalars grouped by blocks. -/
@[blueprint "aux:certified-terminal-tag-coeff-sum"
  (statement := /-- \textbf{The orbit-local row-splitting identity.} For a family of adapted
    permutations, every direction $s$, orbit $\omega$ and exponent $\beta$:
    $$A_{\omega,\beta}(X)=\sum_{r\in\mathrm{Rec}_\omega(s,\beta)}\operatorname{sgn}(r)
      \prod_{g\in[L]}(\text{factor of }\omega\text{ in the block }(s,g)),$$
    the row splitting of the tagged determinant of $\omega$; the product over the letters
    is the product of the two scalars of $\omega$. -/)]
theorem tagCoeff_eq_sum_orbBlockTerm (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (ω : A.Orbit) (β : ℕ × (Fin (A.orbitDim ω) → ℕ)) (x y : E → Bool) :
    tagCoeff (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y) β
      = ∑ r ∈ orbitRecs (ω.signature.dirIndex s) β,
          orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) r *
            ∏ g : Fin L, A.orbBlockTerm π s g ω β r x y := by
  classical
  rw [tagCoeff_eq_sum_orbitRecs (A.orbitDim ω) (ω.signature.dirIndex s) _ _ β
    (π (A.orbitDim ω)) (hπ (A.orbitDim ω))]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold orbBlockTerm
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
  simp [mul_assoc]

omit [Fintype E] [FinEnum E] in
@[blueprint "aux:certified-terminal-tag-coeff-zero"
  (statement := /-- If an orbit has no record for the exponent $\beta$ in direction $s$, its
    coefficient $A_{\omega,\beta}$ vanishes for all labels. -/)]
theorem tagCoeff_eq_zero_of_recs_empty (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (ω : A.Orbit) (β : ℕ × (Fin (A.orbitDim ω) → ℕ))
    (h : orbitRecs (ω.signature.dirIndex s) β = ∅) (x y : Pos (A.orbitDim ω) → Bool) :
    tagCoeff (A.orbitDim ω) x y β = 0 := by
  rw [tagCoeff_eq_sum_orbitRecs (A.orbitDim ω) (ω.signature.dirIndex s) x y β
    (π (A.orbitDim ω)) (hπ (A.orbitDim ω)), h, Finset.sum_empty]

omit [Fintype E] [FinEnum E] in
@[blueprint "aux:certified-terminal-card-orbit-le"
  (statement := /-- An atlas has at most $N_{\mathrm{cells}}$ orbits (every orbit has at
    least one cell). -/)]
theorem card_orbit_le_numCells (A : Atlas G d L) : Fintype.card A.Orbit ≤ A.numCells := by
  rw [← A.sum_two_pow_orbitDim, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun ω _ => Nat.one_le_two_pow

/-! ### The tables of one orbit in the physical blocks -/

section Tables

variable [DecidableEq E]

/-- The variables of an orbit in a physical block. -/
@[blueprint "aux:certified-terminal-block-term-vars"
  (statement := /-- The list $X_\omega\cap(s,g)$ of the endpoint bits of the orbit $\omega$
    that lie in the physical block of the direction $s$ and the letter $g$. -/)]
noncomputable def blockTermVars (A : Atlas G d L) (s : Fin d) (ω : A.Orbit) (g : Fin L) :
    List (E ⊕ E) :=
  (A.orbitVars ω).filter fun v => A.physLayout s v = g

/-- The table of the factor of an orbit in a physical block. -/
@[blueprint "aux:certified-terminal-block-term-expr"
  (statement := /-- The table term $h_{\omega,r,g}$ of the factor of the orbit $\omega$ in
    the physical block $(s,g)$, for the exponent $\lambda_\omega$ and a record $r$ of
    $\omega$, on the variables $X_\omega\cap(s,g)$. -/)]
noncomputable def blockTermExpr (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)) (g : Fin L) : Expr (E ⊕ E) :=
  tabOf (A.blockTermVars s ω g) fun ξ => A.orbBlockTerm π s g ω (lam ω) r (endU ξ) (endV ξ)

/-- The term of one record of one orbit. -/
@[blueprint "aux:certified-terminal-rec-term-expr"
  (statement := /-- The term of a record $r$ of the orbit $\omega$:
    $\underline{\operatorname{sgn}(r)}\cdot\prod\bigl(h_{\omega,r,g}\bigr)_{g\in[L]}$, of
    operation depth $2$. -/)]
noncomputable def recTermExpr (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)) : Expr (E ⊕ E) :=
  .mul (.const (orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) r))
    (.prod ((List.finRange L).map fun g => A.blockTermExpr π s lam ω r g))

@[blueprint "aux:certified-terminal-eval-block-term"
  (statement := /-- For a family of adapted permutations and a record $r$ of $\omega$ for
    $\lambda_\omega$, the table $h_{\omega,r,g}$ has the value of the factor of $\omega$ in
    the block $(s,g)$. -/)]
theorem eval_blockTermExpr (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω))
    (hr : r ∈ orbitRecs (ω.signature.dirIndex s) (lam ω)) (g : Fin L) (σ : E ⊕ E → Bool) :
    (A.blockTermExpr π s lam ω r g).eval σ
      = A.orbBlockTerm π s g ω (lam ω) r (endU σ) (endV σ) := by
  refine eval_tabOf _ _ (fun x y h => ?_) σ
  refine A.orbBlockTerm_congr π hπ s g ω (lam ω) r hr (fun e he hg => ?_) (fun e he hg => ?_)
  · exact h (Sum.inl e) (by simp [blockTermVars, orbitVars, he, physLayout, hg, mem_enum])
  · exact h (Sum.inr e) (by simp [blockTermVars, orbitVars, he, physLayout, hg, mem_enum])

@[blueprint "aux:certified-terminal-vars-block-term"
  (statement := /-- The variables of the table $h_{\omega,r,g}$ are in $X_\omega$ and in the
    physical block $(s,g)$. -/)]
theorem vars_blockTermExpr (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)) (g : Fin L) :
    (A.blockTermExpr π s lam ω r g).vars ⊆ A.orbitVars ω ∧
      (A.blockTermExpr π s lam ω r g).vars ⊆ Layout.blockVars (A.physLayout s) g := by
  have e : (A.blockTermExpr π s lam ω r g).vars = A.blockTermVars s ω g := rfl
  rw [e]
  refine ⟨fun v hv => (List.mem_filter.1 hv).1, fun v hv => ?_⟩
  have := (List.mem_filter.1 hv).2
  simp only [decide_eq_true_eq] at this
  exact (Layout.mem_blockVars _ _ _).2 this

@[blueprint "aux:certified-terminal-eval-rec-sum"
  (statement := /-- For a family of adapted permutations the sum of the terms of the records
    of $\omega$ has the value of the coefficient of the orbit:
    $\mathrm{eval}_\xi\bigl(\sum(\underline{\operatorname{sgn}(r)}\cdot
    \prod(h_{\omega,r,g})_g)_{r}\bigr)=A_{\omega,\lambda_\omega}(\xi)$. -/)]
theorem eval_recSum (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ω : A.Orbit) (σ : E ⊕ E → Bool) :
    (Expr.sum ((orbitRecs (ω.signature.dirIndex s) (lam ω)).toList.map
        (A.recTermExpr π s lam ω))).eval σ
      = tagCoeff (A.orbitDim ω) (A.rowLabel ω (endU σ)) (A.colLabel ω (endV σ)) (lam ω) := by
  rw [A.tagCoeff_eq_sum_orbBlockTerm π hπ s ω]
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Function.comp, recTermExpr, Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [Fin.prod_univ_def]
  congr 2
  exact List.map_congr_left fun g _ => A.eval_blockTermExpr π hπ s lam ω r hr g σ

@[blueprint "aux:certified-terminal-vars-rec-term"
  (statement := /-- The variables of the term of a record of $\omega$ are in $X_\omega$. -/)]
theorem vars_recTermExpr_subset (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)) :
    (A.recTermExpr π s lam ω r).vars ⊆ A.orbitVars ω := by
  simp only [recTermExpr, Expr.vars, List.nil_append]
  exact varsList_map_subset _ _ _ fun g _ => (A.vars_blockTermExpr π s lam ω r g).1

/-! ### Sizes of the tables of an orbit -/

@[blueprint "aux:certified-terminal-size-orbit-coeff"
  (statement := /-- With $T=2^{2^{d+1}}$: the table term of an orbit coefficient has size at
    most $T(T^2+2)$ (at most $T$ rows; entries bounded by the coefficient bound of the
    orbit, of at most $T^2$ binary digits). -/)]
theorem size_orbitCoeffExpr_le (A : Atlas G d L) (ω : A.Orbit)
    (β : ℕ × (Fin (A.orbitDim ω) → ℕ)) :
    (A.orbitCoeffExpr ω β).size ≤ 2 ^ 2 ^ (d + 1) * ((2 ^ 2 ^ (d + 1)) ^ 2 + 2) := by
  have h := size_tabOf_le_of_natAbs (A.orbitVars ω)
    (fun ξ => tagCoeff (A.orbitDim ω) (A.rowLabel ω (endU ξ)) (A.colLabel ω (endV ξ)) β)
    (orbitBound (A.orbitDim ω)) (fun _ => natAbs_tagCoeff_le _ _ _)
  have h2 := size_orbitBound_le (A.orbitDim_le ω)
  exact h.trans (Nat.mul_le_mul (A.two_pow_length_orbitVars_le ω) (by omega))

@[blueprint "aux:certified-terminal-size-block-term"
  (statement := /-- With $T=2^{2^{d+1}}$: the table $h_{\omega,r,g}$ has size at most
    $T(T^2+2)$, for every record $r$. -/)]
theorem size_blockTermExpr_le (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)) (g : Fin L) :
    (A.blockTermExpr π s lam ω r g).size ≤ 2 ^ 2 ^ (d + 1) * ((2 ^ 2 ^ (d + 1)) ^ 2 + 2) := by
  have h := size_tabOf_le_of_natAbs (A.blockTermVars s ω g)
    (fun ξ => A.orbBlockTerm π s g ω (lam ω) r (endU ξ) (endV ξ))
    (orbitBound (A.orbitDim ω)) (fun _ => A.natAbs_orbBlockTerm_le π s g ω _ r _ _)
  have h2 := size_orbitBound_le (A.orbitDim_le ω)
  have h3 : 2 ^ (A.blockTermVars s ω g).length ≤ 2 ^ 2 ^ (d + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (List.length_filter_le _ _)).trans
      (A.two_pow_length_orbitVars_le ω)
  exact h.trans (Nat.mul_le_mul h3 (by omega))

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "aux:certified-terminal-size-rec-sign"
  (statement := /-- The sign of a record of an orbit is $\pm1$; its constant has size at
    most $3$. -/)]
theorem size_const_orbitRecSign_le {X : Type*} {D : ℕ} (o : Option (Fin D))
    (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (r : OrbitRec D) :
    (Expr.const (orbitRecSign o π r) : Expr X).size ≤ 3 := by
  refine size_const_le ?_
  unfold orbitRecSign
  cases o with
  | none => simp
  | some i => simp

end Tables

end Atlas

end Atlas

/-! ### The predicates of a physical block, and the tuple of length one -/

namespace Network

variable {U V E : Type*} {d L : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
    [FinEnum E] [DecidableEq E]

section Phi

variable [DecidableEq U] [DecidableEq V]

/-- The product of the predicate tables of the vertices of a physical block. -/
@[blueprint "aux:certified-terminal-phi-block-expr"
  (statement := /-- The expression of $\Phi_{s,g}$: the product of the table terms of the
    local predicates of the vertices whose word has $s$-th letter $g$ (first those of $U$,
    then those of $V$). -/)]
noncomputable def phiBlockExpr (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (s : Fin d) (g : Fin L) : Expr (E ⊕ E) :=
  .prod (((enum U).filter fun u => A.labU u s = g).map N.predUExpr ++
    ((enum V).filter fun v => A.labV v s = g).map N.predVExpr)

omit [Fintype E] in
@[blueprint "aux:certified-terminal-eval-phi-block"
  (statement := /-- The expression of $\Phi_{s,g}$ has the value $\Phi_{s,g}(\xi)$. -/)]
theorem eval_phiBlockExpr (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) (s : Fin d)
    (g : Fin L) (σ : E ⊕ E → Bool) :
    (N.phiBlockExpr A s g).eval σ = N.blockPhi A s g (endU σ) (endV σ) := by
  have hU : (((enum U).filter fun u => A.labU u s = g).toFinset)
      = Finset.univ.filter fun u => A.labU u s = g := by
    ext u
    simp [mem_enum]
  have hV : (((enum V).filter fun v => A.labV v s = g).toFinset)
      = Finset.univ.filter fun v => A.labV v s = g := by
    ext v
    simp [mem_enum]
  simp only [phiBlockExpr, Expr.eval, Expr.evalList_eq_map, List.map_append, List.prod_append,
    List.map_map]
  rw [← List.prod_toFinset _ ((nodup_enum U).filter _),
    ← List.prod_toFinset _ ((nodup_enum V).filter _), hU, hV]
  unfold Network.blockPhi
  congr 1
  · exact Finset.prod_congr rfl fun u _ => N.eval_predUExpr u σ
  · exact Finset.prod_congr rfl fun v _ => N.eval_predVExpr v σ

omit [Fintype U] [Fintype V] [Fintype E] in
@[blueprint "aux:certified-terminal-vars-phi-block"
  (statement := /-- The variables of the expression of $\Phi_{s,g}$ lie in the physical
    block $(s,g)$: the endpoint bits at a vertex lie in the blocks of the letters of its
    word. -/)]
theorem vars_phiBlockExpr_subset (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (s : Fin d) (g : Fin L) :
    (N.phiBlockExpr A s g).vars ⊆ Layout.blockVars (A.physLayout s) g := by
  simp only [phiBlockExpr, Expr.vars]
  refine varsList_append_subset _ _ _ (varsList_map_subset _ _ _ fun u hu => ?_)
    (varsList_map_subset _ _ _ fun v hv => ?_)
  · have hg := (List.mem_filter.1 hu).2
    simp only [decide_eq_true_eq] at hg
    intro x hx
    have hx' : x ∈ N.varsU u := hx
    simp only [varsU, List.mem_map, List.mem_filter, mem_enum, decide_eq_true_eq,
      true_and] at hx'
    obtain ⟨e, he, rfl⟩ := hx'
    refine (Layout.mem_blockVars _ _ _).2 ?_
    rw [A.physLayout_inl, he]
    exact hg
  · have hg := (List.mem_filter.1 hv).2
    simp only [decide_eq_true_eq] at hg
    intro x hx
    have hx' : x ∈ N.varsV v := hx
    simp only [varsV, List.mem_map, List.mem_filter, mem_enum, decide_eq_true_eq,
      true_and] at hx'
    obtain ⟨e, he, rfl⟩ := hx'
    refine (Layout.mem_blockVars _ _ _).2 ?_
    rw [A.physLayout_inr, he]
    exact hg

omit [Fintype U] [Fintype V] [Fintype E] in
@[blueprint "aux:certified-terminal-perm-phi-blocks"
  (statement := /-- The concatenation over the letters $g$ of the lists of the predicate
    tables of the vertices of the blocks $(s,g)$ is a permutation of the list of all
    predicate tables. -/)]
theorem perm_phiBlocks (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) (s : Fin d) :
    ((List.finRange L).flatMap fun g =>
        ((enum U).filter fun u => A.labU u s = g).map N.predUExpr ++
          ((enum V).filter fun v => A.labV v s = g).map N.predVExpr).Perm
      ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr) :=
  (List.flatMap_append_perm (List.finRange L)
      (fun g => ((enum U).filter fun u => A.labU u s = g).map N.predUExpr)
      (fun g => ((enum V).filter fun v => A.labV v s = g).map N.predVExpr)).symm.trans
    ((perm_flatMap_filter (List.finRange L) (enum U) (fun u => A.labU u s) N.predUExpr
        (List.nodup_finRange L) (nodup_enum U) (fun _ _ => List.mem_finRange _)).append
      (perm_flatMap_filter (List.finRange L) (enum V) (fun v => A.labV v s) N.predVExpr
        (List.nodup_finRange L) (nodup_enum V) (fun _ _ => List.mem_finRange _)))

end Phi

/-! ### The tuple of length one -/

omit [FinEnum U] [FinEnum V] [FinEnum E] in
@[blueprint "aux:certified-terminal-tuple-block-nil"
  (statement := /-- For no descent block the block-local sum of the tuple $(\lambda)$ and
    the family $(\rho)$ is the block factor $f_{\lambda,\rho,g}$ of the leaf: there is no
    summed variable and one copy. -/)]
theorem tupleBlock_nil (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) (ρ : Leaf 0 → A.Record) (g : Fin L) (ξ : E ⊕ E → Bool) :
    N.tupleBlock A π s [] μ ρ g ξ = N.blockLeaf A π s (μ default) (ρ default) g ξ := by
  have : Unique (Leaf ([] : List (Finset (E ⊕ E))).length) := Leaf.instUnique
  unfold Network.tupleBlock Atlas.Atlas.summedAssign
  rw [Finset.sum_eq_single (fun v => isEmptyElim v)
    (fun y _ hne => absurd (funext fun v => isEmptyElim v) hne)
    (fun h => absurd (Fintype.mem_piFinset.2 fun v => isEmptyElim v) h), Fintype.prod_unique]
  rfl

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-terminal-term-tuple-nil"
  (statement := /-- For no descent block the term of the family $(\rho)$ of the
    representation of the tuple $(\lambda)$ is, as an expression, the term of the record
    $\rho$ of the terminal representation of $\lambda$: the same coefficient
    $\varepsilon\operatorname{sgn}(\rho)$ and the same tables. -/)]
theorem termExpr_tupleRep_nil (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) (ρ' : ↥(A.tupleRecords s μ))
    (hρ : ρ'.1 default ∈ A.records s (μ default)) :
    (N.tupleRep A π s [] μ).termExpr ρ'
      = (N.terminalRep A π s (μ default)).termExpr ⟨ρ'.1 default, hρ⟩ := by
  have : Unique (Leaf ([] : List (Finset (E ⊕ E))).length) := Leaf.instUnique
  unfold BlockProduct.termExpr
  congr 1
  · congr 1
    change ∏ p : Leaf ([] : List (Finset (E ⊕ E))).length,
        (A.globalSign * A.recordSign π s (ρ'.1 p))
      = A.globalSign * A.recordSign π s (ρ'.1 default)
    exact Fintype.prod_unique _
  · congr 1
    refine List.map_congr_left fun g _ => ?_
    unfold BlockProduct.tabExpr
    congr 1
    funext x
    exact N.tupleBlock_nil A π s μ ρ'.1 g _

omit [FinEnum U] [FinEnum V] in
@[blueprint "aux:certified-terminal-perm-terms-nil"
  (statement := /-- For no descent block the list of the terms of the representation of the
    tuple $(\lambda)$ is a permutation of the list of the terms of the terminal
    representation of $\lambda$ (the families $(\rho)$ of one record correspond to the
    records $\rho$). -/)]
theorem perm_terms_tupleRep_nil (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (μ : Tuple A.Index 0) [FinEnum ↥(A.records s (μ default))] [FinEnum ↥(A.tupleRecords s μ)] :
    ((enum ↥(A.records s (μ default))).map (N.terminalRep A π s (μ default)).termExpr).Perm
      ((enum ↥(A.tupleRecords s μ)).map (N.tupleRep A π s [] μ).termExpr) := by
  have hmem : ∀ ρ' : ↥(A.tupleRecords s μ), ρ'.1 default ∈ A.records s (μ default) :=
    fun ρ' => Fintype.mem_piFinset.1 ρ'.2 default
  have hbij : Function.Bijective (fun ρ' : ↥(A.tupleRecords s μ) =>
      (⟨ρ'.1 default, hmem ρ'⟩ : ↥(A.records s (μ default)))) := by
    constructor
    · intro ρ₁ ρ₂ h
      have h' : ρ₁.1 default = ρ₂.1 default := congrArg Subtype.val h
      refine Subtype.ext (funext fun p => ?_)
      rw [Subsingleton.elim p default]
      exact h'
    · intro ρ
      refine ⟨⟨fun _ => ρ.1, Fintype.mem_piFinset.2 fun p => ?_⟩, rfl⟩
      rw [Subsingleton.elim p default]
      exact ρ.2
  have h := (perm_map_enum_of_bijective _ hbij).map (N.terminalRep A π s (μ default)).termExpr
  rw [List.map_map] at h
  refine h.symm.trans (List.Perm.of_eq (List.map_congr_left fun ρ' _ => ?_))
  exact (N.termExpr_tupleRep_nil A π s μ ρ' (hmem ρ')).symm

end Network

end TC0SubExp
