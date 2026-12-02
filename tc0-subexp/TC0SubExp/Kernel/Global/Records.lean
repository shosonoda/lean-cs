import TC0SubExp.Kernel.Global.Reads
import TC0SubExp.Kernel.Global.Split

/-!
# K7, part 3: records and block weights over an atlas

`Atlas.globalCoeff_eq_sum_records`, the sum over the blocks
(`Atlas.sum_prod_eq_prod_sum_blockAssign`), the number of records
(`Atlas.sum_card_records_le`), the size of the blocks (`Atlas.blockBits_le`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

/-! ## 7. K7: the block-product form of the number of solutions -/

namespace Atlas

open Kernel

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E]

@[blueprint "aux:global-records-side-coeff-block"
  (statement := /-- \textbf{Locality of the two scalars of an orbit.} For a family of adapted
    permutations, a record $\rho$ of $\lambda$ in direction $s$, an orbit $\omega$ and a side
    $b\in\{0,1\}$: if $g$ is the smaller ($b=0$), resp. the larger ($b=1$) letter of
    $\sigma_s$, the scalar of the side $b$ of $\omega$ only depends on the endpoint bits of
    the physical block $(s,g)$. (If $s$ is active this is the locality of the side
    coefficients; if not, all the rows and columns of $\omega$ lie in the block $(s,g)$.) -/)]
lemma sideCoeff_congr_of_block (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (g : Fin L) (lam : A.Index) (ρ : A.Record) (hρ : ρ ∈ A.records s lam)
    {x x' y y' : E → Bool} (hx : ∀ e, A.labU (G.src e) s = g → x e = x' e)
    (hy : ∀ e, A.labV (G.tgt e) s = g → y e = y' e) (ω : A.Orbit) (b : Bool)
    (hb : (if b then (ω.signature s).sup else (ω.signature s).inf) = g) :
    sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) b (A.rowLabel ω x) (A.colLabel ω y)
        (lam ω) (ρ ω) (π (A.orbitDim ω))
      = sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) b (A.rowLabel ω x')
        (A.colLabel ω y') (lam ω) (ρ ω) (π (A.orbitDim ω)) := by
  classical
  have hρω : ρ ω ∈ orbitRecs (ω.signature.dirIndex s) (lam ω) := Fintype.mem_piFinset.mp hρ ω
  cases hdi : ω.signature.dirIndex s with
  | none =>
    /-- Step 1 ($s$ not active): every position of $\omega$ has the letter $g$ in direction
    $s$, so all the labels of $\omega$ are read in the block $(s,g)$. -/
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
    /-- Step 2 ($s$ active with local index $i$): the positions of the side $b$ have the
    letter $g$ in direction $s$; apply the locality of the side coefficients. -/
    rw [hdi] at hρω
    have hdir : ω.signature.dir i = s := (Sig.dirIndex_eq_some_iff _ _ _).mp hdi
    have hbal : (ρ ω).1 ∈ balancedSets i := by
      simp only [orbitRecs, Finset.mem_filter, Finset.mem_product] at hρω
      exact hρω.1.1.1
    have hw : ∀ p : Pos (A.orbitDim ω), side i p = b → ω.signature.srcWord p s = g := by
      intro p hp
      have h := Sig.srcWord_dir ω.signature p i
      rw [hdir, hp] at h
      rw [h]
      exact hb
    exact sideCoeff_congr (A.orbitDim ω) i b (lam ω) (ρ ω) (π (A.orbitDim ω))
      (hπ _ i _ hbal) (fun p hp => A.rowLabel_congr s g hx ω p (hw p hp))
      (fun p hp => A.colLabel_congr s g hy ω p (hw p hp))

@[blueprint "aux:global-block-weight-local"
  (statement := /-- \textbf{Locality of the block weights.} For a family of adapted
    permutations and a record $\rho$ of $\lambda$ in direction $s$, the weight of the
    physical block $(s,g)$ only depends on the endpoint bits of this block: the bits $x_e$
    of the wires whose $U$-endpoint has $s$-th letter $g$ and the bits $y_e$ of the wires
    whose $V$-endpoint has $s$-th letter $g$. (Tested: T3.4.) -/)]
theorem blockWeight_congr (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (g : Fin L) (lam : A.Index) (ρ : A.Record) (hρ : ρ ∈ A.records s lam)
    {x x' y y' : E → Bool} (hx : ∀ e, A.labU (G.src e) s = g → x e = x' e)
    (hy : ∀ e, A.labV (G.tgt e) s = g → y e = y' e) :
    A.blockWeight π s g lam ρ x y = A.blockWeight π s g lam ρ x' y' := by
  classical
  unfold blockWeight
  refine Finset.prod_congr rfl fun ω _ => ?_
  unfold blockTerm
  congr 1
  · split_ifs with h1
    · exact sideCoeff_congr_of_block A π hπ s g lam ρ hρ hx hy ω false (by simpa using h1)
    · rfl
  · split_ifs with h1
    · exact sideCoeff_congr_of_block A π hπ s g lam ρ hρ hx hy ω true (by simpa using h1)
    · rfl

@[blueprint "aux:global-records-prod-block-term"
  (statement := /-- For one orbit $\omega$, the product over the letters $g\in[L]$ of the
    factors of $\omega$ in the blocks $(s,g)$ is the product of its two scalars: the factor is
    $1$ unless $g$ is the smaller or the larger letter of $\sigma_s$. -/)]
lemma prod_blockTerm (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) (x y : E → Bool) (ω : A.Orbit) :
    ∏ g : Fin L, A.blockTerm π s g lam ρ x y ω
      = sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) false (A.rowLabel ω x)
          (A.colLabel ω y) (lam ω) (ρ ω) (π (A.orbitDim ω)) *
        sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) true (A.rowLabel ω x)
          (A.colLabel ω y) (lam ω) (ρ ω) (π (A.orbitDim ω)) := by
  classical
  unfold blockTerm
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
  simp

@[blueprint "aux:global-records-prod-block-weight"
  (statement := /-- The product over the letters $g\in[L]$ of the block weights is the
    product over the orbits of the products of their two scalars (exchange the two products).
    -/)]
lemma prod_blockWeight (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) (x y : E → Bool) :
    ∏ g : Fin L, A.blockWeight π s g lam ρ x y
      = ∏ ω : A.Orbit,
          (sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) false (A.rowLabel ω x)
              (A.colLabel ω y) (lam ω) (ρ ω) (π (A.orbitDim ω)) *
            sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) true (A.rowLabel ω x)
              (A.colLabel ω y) (lam ω) (ρ ω) (π (A.orbitDim ω))) := by
  unfold blockWeight
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun ω _ => prod_blockTerm A π s lam ρ x y ω

@[blueprint "aux:global-coeff-product"
  (statement := /-- \textbf{Block-product form of a coefficient function.} For a family of
    adapted permutations, every direction $s$, every index $\lambda$ and every assignment
    $X$,
    $$A_\lambda(X)=\sum_{\rho}\operatorname{sgn}(\rho)\prod_{g\in[L]}
      \mathrm{wt}_{s,g}(\lambda,\rho;X),$$
    the sum over the records $\rho$ of $\lambda$ in direction $s$ and the product over the
    physical blocks of $s$ (the row splitting of every orbit in which $s$ is active,
    multiplied over the orbits). (Tested: T3.3.) -/)]
theorem globalCoeff_eq_sum_records (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (x y : E → Bool) :
    A.globalCoeff lam x y
      = ∑ ρ ∈ A.records s lam, A.recordSign π s ρ * ∏ g : Fin L, A.blockWeight π s g lam ρ x y := by
  classical
  unfold globalCoeff
  /-- Step 1: the row splitting of the coefficient of every orbit. -/
  have h1 : ∀ ω : A.Orbit,
      tagCoeff (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y) (lam ω)
        = ∑ r ∈ orbitRecs (ω.signature.dirIndex s) (lam ω),
            orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) r *
              (sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) false (A.rowLabel ω x)
                  (A.colLabel ω y) (lam ω) r (π (A.orbitDim ω)) *
                sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) true (A.rowLabel ω x)
                  (A.colLabel ω y) (lam ω) r (π (A.orbitDim ω))) := by
    intro ω
    rw [tagCoeff_eq_sum_orbitRecs (A.orbitDim ω) (ω.signature.dirIndex s) _ _ (lam ω)
      (π (A.orbitDim ω)) (hπ (A.orbitDim ω))]
    exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
  /-- Step 2: the product over the orbits of the sums is the sum over the records. -/
  have h2 := Finset.prod_univ_sum (fun ω : A.Orbit => orbitRecs (ω.signature.dirIndex s) (lam ω))
    (fun (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω)) =>
      orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)) r *
        (sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) false (A.rowLabel ω x)
            (A.colLabel ω y) (lam ω) r (π (A.orbitDim ω)) *
          sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) true (A.rowLabel ω x)
            (A.colLabel ω y) (lam ω) r (π (A.orbitDim ω))))
  rw [Finset.prod_congr rfl fun ω _ => h1 ω, h2]
  /-- Step 3: for each record, separate the signs and regroup the scalars by blocks. -/
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.prod_mul_distrib, prod_blockWeight]
  rfl

@[blueprint "aux:global-records-sum-prod-colour"
  (statement := /-- \textbf{Sums over assignments factor over colour classes.} Let
    $c_U,c_V:E\to I$ be two colourings of a finite set $E$ by a finite set $I$, and let
    $h_g(x,y)$, $g\in I$, be integers that only depend on the restrictions of
    $x,y\in\{0,1\}^E$ to $c_U^{-1}(g)$, resp. $c_V^{-1}(g)$. Then
    $$\sum_{x,y}\prod_{g\in I}h_g(x,y)=\prod_{g\in I}\ \sum_{(x,y)\in B_g}h_g(x,y),$$
    where $B_g$ is the set of the pairs $(x,y)$ with $x_e=0$ unless $c_U(e)=g$ and $y_e=0$
    unless $c_V(e)=g$. (The bijection: $(x,y)\mapsto$ the family of its restrictions,
    extended by $0$; its inverse reads $x_e$ in the component $g=c_U(e)$ and $y_e$ in the
    component $g=c_V(e)$.) -/)]
lemma sum_prod_eq_prod_sum_colour {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (cU cV : α → ι) (h : ι → (α → Bool) → (α → Bool) → ℤ)
    (hloc : ∀ g (x x' y y' : α → Bool), (∀ e, cU e = g → x e = x' e) →
      (∀ e, cV e = g → y e = y' e) → h g x y = h g x' y') :
    ∑ x : α → Bool, ∑ y : α → Bool, ∏ g, h g x y
      = ∏ g, ∑ X ∈ (Fintype.piFinset fun e =>
            if cU e = g then (Finset.univ : Finset Bool) else {false}) ×ˢ
          (Fintype.piFinset fun e =>
            if cV e = g then (Finset.univ : Finset Bool) else {false}), h g X.1 X.2 := by
  classical
  rw [Finset.prod_univ_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_bij'
    (fun X _ g => ((fun e => if cU e = g then X.1 e else false),
      (fun e => if cV e = g then X.2 e else false)))
    (fun F _ => ((fun e => (F (cU e)).1 e), (fun e => (F (cV e)).2 e))) ?_ ?_ ?_ ?_ ?_
  · intro X _
    /-- Step 1: the restrictions of $(x,y)$ lie in the sets $B_g$. -/
    rw [Fintype.mem_piFinset]
    intro g
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor <;> intro e <;> dsimp only <;> split_ifs <;> simp
  · intro F _
    exact Finset.mem_univ _
  · intro X _
    /-- Step 2: gluing the restrictions gives back $(x,y)$. -/
    ext e <;> simp
  · intro F hF
    /-- Step 3: a family of $B_g$-assignments is the family of the restrictions of its
    gluing, because its component $g$ vanishes outside the colour class of $g$. -/
    rw [Fintype.mem_piFinset] at hF
    funext g
    have hg := hF g
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hg
    ext e
    · by_cases he : cU e = g
      · subst he
        simp
      · have h1 := hg.1 e
        simp only [he, ↓reduceIte, Finset.mem_singleton] at h1
        simp [he, h1]
    · by_cases he : cV e = g
      · subst he
        simp
      · have h1 := hg.2 e
        simp only [he, ↓reduceIte, Finset.mem_singleton] at h1
        simp [he, h1]
  · intro X _
    /-- Step 4: $h_g$ does not see the difference between $(x,y)$ and its restriction. -/
    refine Finset.prod_congr rfl fun g _ => ?_
    exact hloc g _ _ _ _ (fun e he => by simp [he]) (fun e he => by simp [he])

@[blueprint "aux:global-sum-prod-blocks"
  (statement := /-- \textbf{Sums over assignments factor over the blocks.} Fix a direction
    $s$. If for every letter $g$ the function $h_g(X)$ only depends on the endpoint bits of
    the physical block $(s,g)$, then
    $$\sum_{X}\prod_{g\in[L]}h_g(X)=\prod_{g\in[L]}\ \sum_{X_g}h_g(X_g),$$
    the inner sums over the assignments of the bits of one block: every endpoint bit lies in
    exactly one block of the direction $s$. (Tested: T3.6.) -/)]
theorem sum_prod_eq_prod_sum_blockAssign [DecidableEq E] (A : Atlas G d L) (s : Fin d)
    (h : Fin L → (E → Bool) → (E → Bool) → ℤ)
    (hloc : ∀ g (x x' y y' : E → Bool), (∀ e, A.labU (G.src e) s = g → x e = x' e) →
      (∀ e, A.labV (G.tgt e) s = g → y e = y' e) → h g x y = h g x' y') :
    ∑ x : E → Bool, ∑ y : E → Bool, ∏ g, h g x y
      = ∏ g, ∑ X ∈ A.blockAssign s g, h g X.1 X.2 := by
  exact sum_prod_eq_prod_sum_colour (fun e => A.labU (G.src e) s) (fun e => A.labV (G.tgt e) s)
    h hloc

@[blueprint "aux:global-records-card-pi-ite"
  (statement := /-- For a predicate $p$ on a finite set, the Boolean functions that vanish
    outside $\{e:\ p(e)\}$ are counted by $\prod_e(2\text{ if }p(e),\ 1\text{ otherwise})
    =2^{\#\{e:\ p(e)\}}$. -/)]
lemma prod_card_ite_univ_singleton {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ∏ e, (if p e then (Finset.univ : Finset Bool) else {false}).card
      = 2 ^ (Finset.univ.filter p).card := by
  have h : ∀ e, (if p e then (Finset.univ : Finset Bool) else {false}).card
      = if p e then 2 else 1 := by
    intro e
    split_ifs <;> simp
  simp only [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

@[blueprint "aux:global-card-block-assign"
  (statement := /-- A physical block with $b$ endpoint bits has $2^b$ assignments.
    (Tested: T3.6, T4.2.) -/)]
theorem card_blockAssign [DecidableEq E] (A : Atlas G d L) (s : Fin d) (g : Fin L) :
    (A.blockAssign s g).card = 2 ^ ((A.blockBitsU s g).card + (A.blockBitsV s g).card) := by
  unfold blockAssign blockBitsU blockBitsV
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, pow_add,
    prod_card_ite_univ_singleton, prod_card_ite_univ_singleton]

@[blueprint "aux:global-block-bits"
  (statement := /-- \textbf{Size of the blocks.} In an atlas bounded with the constant $c$,
    every physical block has at most $2(M+cK^2)/L$ endpoint bits ($K=L^d$).
    (Tested: T4.2.) -/)]
theorem blockBits_le (A : Atlas G d L) {c : ℕ} (h : A.Bounded c) (s : Fin d) (g : Fin L) :
    L * ((A.blockBitsU s g).card + (A.blockBitsV s g).card)
      ≤ 2 * (Fintype.card E + c * (L ^ d) ^ 2) := by
  classical
  have hU := A.card_src_letter_le_blockRows s g
  have hV := A.card_tgt_letter_le_blockCols s g
  have hb := h.blockRows_le s g
  have hb' := h.blockCols_le s g
  have h1 : L * (A.blockBitsU s g).card ≤ Fintype.card E + c * (L ^ d) ^ 2 :=
    le_trans (Nat.mul_le_mul_left L hU) hb
  have h2 : L * (A.blockBitsV s g).card ≤ Fintype.card E + c * (L ^ d) ^ 2 :=
    le_trans (Nat.mul_le_mul_left L hV) hb'
  rw [Nat.left_distrib]
  omega

omit [Fintype E] in
@[blueprint "aux:global-card-records"
  (statement := /-- The number of the records of an index in a direction is the product of
    the numbers of the records of the orbits. (Tested: T4.2.) -/)]
theorem card_records (A : Atlas G d L) (s : Fin d) (lam : A.Index) :
    (A.records s lam).card = ∏ ω, (orbitRecs (ω.signature.dirIndex s) (lam ω)).card := by
  classical
  unfold records
  rw [Fintype.card_piFinset]

@[blueprint "aux:global-records-choose-mul"
  (statement := /-- $\binom ma\binom nb\le\binom{m+n}{a+b}$ (one term of Vandermonde's
    identity). -/)]
lemma choose_mul_choose_le (m n a b : ℕ) :
    m.choose a * n.choose b ≤ (m + n).choose (a + b) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) (a := (a, b)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)

@[blueprint "aux:global-records-prod-choose"
  (statement := /-- For finitely many pairs $(n_i,k_i)$ of natural numbers,
    $$\prod_i\binom{n_i}{k_i}\le\binom{\sum_in_i}{\sum_ik_i}:$$
    a choice of $k_i$ elements in each of disjoint sets of sizes $n_i$ is a choice of
    $\sum_ik_i$ elements in their union. -/)]
lemma prod_choose_le_choose_sum {ι : Type*} (S : Finset ι) (n k : ι → ℕ) :
    ∏ i ∈ S, (n i).choose (k i) ≤ (∑ i ∈ S, n i).choose (∑ i ∈ S, k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.mul_le_mul_left _ ih) (choose_mul_choose_le _ _ _ _)

omit [Fintype E] in
@[blueprint "aux:global-records-card-orbit-recs-dir"
  (statement := /-- For $\lambda\in\Lambda$ (cutoffs $w_\omega$), every orbit $\omega$ and
    every direction $s$, with $r:=r_s(\lambda)_\omega$ the read of $\omega$ in direction $s$,
    the orbit has at most
    $$\binom{2^{d_\omega}}{r}\,2^{r}\,(w_\omega+1)(2^{d_\omega}+1)^{d_\omega}$$
    records in direction $s$ (if $s$ is not active: $r=0$ and there is one record). -/)]
lemma card_orbitRecs_dirIndex_le (A : Atlas G d L) (w : A.Orbit → ℕ) (s : Fin d)
    (lam : A.Index) (hlam : lam ∈ A.globalIndex w) (ω : A.Orbit) :
    (orbitRecs (ω.signature.dirIndex s) (lam ω)).card
      ≤ (2 ^ A.orbitDim ω).choose
            (∑ i : Fin (A.orbitDim ω), if ω.signature.dir i = s then (lam ω).2 i else 0)
        * 2 ^ (∑ i : Fin (A.orbitDim ω), if ω.signature.dir i = s then (lam ω).2 i else 0)
        * ((w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω) := by
  classical
  have hmem : lam ω ∈ tagIndex (A.orbitDim ω) (w ω) := Fintype.mem_piFinset.mp hlam ω
  cases hdi : ω.signature.dirIndex s with
  | none =>
    /-- Step 1 ($s$ not active): the read is $0$ and there is one record. -/
    have h0 : (∑ i : Fin (A.orbitDim ω),
        if ω.signature.dir i = s then (lam ω).2 i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : ¬ ω.signature.dir i = s := by
        intro hi
        have h := (Sig.dirIndex_eq_some_iff ω.signature s i).mpr hi
        rw [hdi] at h
        cases h
      simp [hne]
    rw [h0, card_orbitRecs_none]
    have hpos : 0 < (w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω := by positivity
    simp only [Nat.choose_zero_right, pow_zero, one_mul]
    exact hpos
  | some i =>
    /-- Step 2 ($s$ active with local index $i$): the read is $\alpha_i$. -/
    have h1 : (∑ j : Fin (A.orbitDim ω),
        if ω.signature.dir j = s then (lam ω).2 j else 0) = (lam ω).2 i := by
      rw [Finset.sum_eq_single i]
      · simp [(Sig.dirIndex_eq_some_iff ω.signature s i).mp hdi]
      · intro j _ hji
        have hne : ¬ ω.signature.dir j = s := by
          intro hj
          have h := (Sig.dirIndex_eq_some_iff ω.signature s j).mpr hj
          rw [hdi] at h
          exact hji (Option.some.inj h).symm
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [h1]
    exact card_orbitRecs_some_le i (w ω) (lam ω) hmem

omit [Fintype E] in
@[blueprint "aux:global-card-records-le"
  (statement := /-- \textbf{Number of records.} Let $\lambda\in\Lambda$ (cutoffs $w_\omega$)
    and let $s$ be a direction with $r_s(\lambda)\le J$. Then $\lambda$ has at most
    $$\Bigl(\sum_{j\le J}\binom Nj2^j\Bigr)\cdot
      \prod_\omega(w_\omega+1)(2^{d_\omega}+1)^{d_\omega}$$
    records in direction $s$: the crossing rows form a set of $r_s(\lambda)$ of the $N$
    cells, each with a pin, and every orbit has at most $|\Lambda_\omega|$-many allocations.
    (Tested: T4.2.) -/)]
theorem card_records_le (A : Atlas G d L) (w : A.Orbit → ℕ) (s : Fin d) (lam : A.Index)
    (hlam : lam ∈ A.globalIndex w) (J : ℕ) (hJ : A.readVec lam s ≤ J) :
    (A.records s lam).card
      ≤ (∑ j ∈ Finset.range (J + 1), A.numCells.choose j * 2 ^ j)
        * ∏ ω, ((w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω) := by
  classical
  rw [card_records]
  /-- Step 1: bound the number of the records of every orbit; $a_\omega$ is the read of
  the orbit $\omega$ in direction $s$, so that $r_s(\lambda)=\sum_\omega a_\omega$. -/
  let a : A.Orbit → ℕ := fun ω =>
    ∑ i : Fin (A.orbitDim ω), if ω.signature.dir i = s then (lam ω).2 i else 0
  have hread : ∑ ω, a ω = A.readVec lam s := rfl
  have h1 : ∏ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).card
      ≤ ∏ ω : A.Orbit, ((2 ^ A.orbitDim ω).choose (a ω) * 2 ^ a ω
          * ((w ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)) :=
    Finset.prod_le_prod fun ω _ => card_orbitRecs_dirIndex_le A w s lam hlam ω
  refine le_trans h1 ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hread]
  refine Nat.mul_le_mul_right _ ?_
  /-- Step 2: the product of the binomial coefficients is at most one binomial coefficient
  of the number of cells. -/
  have h2 := prod_choose_le_choose_sum Finset.univ (fun ω : A.Orbit => 2 ^ A.orbitDim ω) a
  rw [sum_two_pow_orbitDim, hread] at h2
  /-- Step 3: it is one term of the binomial sum, because the read is at most $J$. -/
  have h3 : A.numCells.choose (A.readVec lam s) * 2 ^ A.readVec lam s
      ≤ ∑ j ∈ Finset.range (J + 1), A.numCells.choose j * 2 ^ j :=
    Finset.single_le_sum (f := fun j => A.numCells.choose j * 2 ^ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hJ))
  exact le_trans (Nat.mul_le_mul_right _ h2) h3

@[blueprint "aux:global-records-budget-factor"
  (statement := /-- For $D\le d$:
    $(\mathrm{bud}(D)+1)(2^D+1)^D\le 2^{d^2+3d}$, from $\mathrm{bud}(D)\le D2^D$,
    $D2^D+1\le 4^D$ and $(2^D+1)^D\le 2^{(D+1)D}$. -/)]
lemma degBudget_succ_mul_le {D d : ℕ} (h : D ≤ d) :
    (degBudget D + 1) * (2 ^ D + 1) ^ D ≤ 2 ^ (d ^ 2 + 3 * d) := by
  have hb := degBudget_le_mul_two_pow D
  have h1 : D + 1 ≤ 2 ^ D := Nat.lt_two_pow_self
  have h1' : (D + 1) * 2 ^ D ≤ 2 ^ D * 2 ^ D := Nat.mul_le_mul_right _ h1
  have h2 : degBudget D + 1 ≤ 2 ^ D * 2 ^ D := by nlinarith
  have h3 : 2 ^ D + 1 ≤ 2 ^ (D + 1) := by
    rw [pow_succ]
    omega
  have h4 : (2 ^ D + 1) ^ D ≤ (2 ^ (D + 1)) ^ D := Nat.pow_le_pow_left h3 D
  calc (degBudget D + 1) * (2 ^ D + 1) ^ D
      ≤ (2 ^ D * 2 ^ D) * (2 ^ (D + 1)) ^ D := Nat.mul_le_mul h2 h4
    _ = 2 ^ (D ^ 2 + 3 * D) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (d ^ 2 + 3 * d) :=
        Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 3 h))

omit [Fintype E] in
@[blueprint "aux:global-number-of-terms"
  (statement := /-- \textbf{Number of terms.} For the sharp cutoffs and a choice of
    directions $s(\lambda)$ with $r_{s(\lambda)}(\lambda)\le J$ for all $\lambda\in\Lambda$,
    the number of the pairs $(\lambda,\rho)$, $\rho$ a record of $\lambda$ in direction
    $s(\lambda)$, is at most
    $$2^{\,2\,\#\text{orbits}\,(d^2+3d)}\cdot\sum_{j\le J}\binom Nj2^j .$$
    (Tested: T4.2.) -/)]
theorem sum_card_records_le (A : Atlas G d L) (dir : A.Index → Fin d) (J : ℕ)
    (hJ : ∀ lam ∈ A.globalIndex A.sharpCut, A.readVec lam (dir lam) ≤ J) :
    ∑ lam ∈ A.globalIndex A.sharpCut, (A.records (dir lam) lam).card
      ≤ 2 ^ (2 * A.numOrbits * (d ^ 2 + 3 * d))
        * ∑ j ∈ Finset.range (J + 1), A.numCells.choose j * 2 ^ j := by
  classical
  /-- Step 1: the allocation factor of every orbit is at most $2^{d^2+3d}$. -/
  have hP : ∏ ω : A.Orbit, ((A.sharpCut ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)
      ≤ 2 ^ (A.numOrbits * (d ^ 2 + 3 * d)) := by
    calc ∏ ω : A.Orbit, ((A.sharpCut ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω)
        ≤ ∏ _ω : A.Orbit, 2 ^ (d ^ 2 + 3 * d) :=
          Finset.prod_le_prod fun ω _ => degBudget_succ_mul_le (orbitDim_le A ω)
      _ = 2 ^ (A.numOrbits * (d ^ 2 + 3 * d)) := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
          rfl
  /-- Step 2: every index has at most
  $\bigl(\sum_{j\le J}\binom Nj2^j\bigr)\cdot 2^{\#\text{orbits}\,(d^2+3d)}$ records. -/
  have hterm : ∀ lam ∈ A.globalIndex A.sharpCut, (A.records (dir lam) lam).card
      ≤ (∑ j ∈ Finset.range (J + 1), A.numCells.choose j * 2 ^ j)
        * 2 ^ (A.numOrbits * (d ^ 2 + 3 * d)) := fun lam hlam =>
    le_trans (card_records_le A A.sharpCut (dir lam) lam hlam J (hJ lam hlam))
      (Nat.mul_le_mul_left _ hP)
  /-- Step 3: multiply by the number of indices. -/
  calc ∑ lam ∈ A.globalIndex A.sharpCut, (A.records (dir lam) lam).card
      ≤ (A.globalIndex A.sharpCut).card • ((∑ j ∈ Finset.range (J + 1),
          A.numCells.choose j * 2 ^ j) * 2 ^ (A.numOrbits * (d ^ 2 + 3 * d))) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 2 ^ (A.numOrbits * (d ^ 2 + 3 * d)) * ((∑ j ∈ Finset.range (J + 1),
          A.numCells.choose j * 2 ^ j) * 2 ^ (A.numOrbits * (d ^ 2 + 3 * d))) := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_globalIndex_sharp_le A)
    _ = 2 ^ (2 * A.numOrbits * (d ^ 2 + 3 * d))
        * ∑ j ∈ Finset.range (J + 1), A.numCells.choose j * 2 ^ j := by
        ring

end Atlas

end Atlas

end TC0SubExp
