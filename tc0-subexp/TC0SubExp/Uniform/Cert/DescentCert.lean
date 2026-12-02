import TC0SubExp.Uniform.Cert.Descent
import TC0SubExp.Uniform.Cert.LiteralsCert

/-!
# Certificates of the generators of the descent (stage U5, part M2)

The generators of the descent in list form (`Uniform/Cert/Descent.lean`) over the variables
`ℕ` are polynomial-time functions of first-order data, in every `PolyTimeCertFOModel`.

* A block is a list `xs` of variables without repetition, all below a bound `n` (unary) of the
  variables; the partial assignments `fixL xs m` and `fixA xs a` enter through their views
  `fixLV n xs m`, `fixAV n xs ys bs` (`PView`, the convention of `Uniform/Cert/RestrictCert.lean`).
* The number `2 ^ |xs|` of the terms of a square sum is an argument `N` with `N = 2 ^ |xs|`
  (unary: the certificates are polynomial in the input and `N`, the factor `2 ^ |S|` of the
  costs); the restrictions are `restrictN k` under `opDepth ≤ k` for a constant `k`.
* The chain takes the numbers `N_i` of all blocks as one list with
  `Ns = Ls.map (2 ^ |·|)`; its certificate is through the closed form of the generator (a
  `flatMap` over the levels, `descentChain.gen_eq`).

The certificates of the level, the chain and the descent use
`L.eqOfForallRestrict.gen_polyTime` of `Uniform/Cert/LiteralsCert.lean`, which rests on
`L.restrictEqAux.gen_polyTime` and `L.casesListSharp.gen_polyTime` (reported holes when this
file was written, proved since).
-/

namespace TC0SubExp

namespace Cert

open CertFO Certified

attribute [lcert_unfold] L.descentHypEq.gen L.descentHypEq.pack L.descent.gen

/-! ### Views of the partial assignments of a block -/

section Views

/-- The view of the partial assignment that fixes `v ∈ xs` to `f v`, over the variables
`< n`. -/
@[blueprint "uni:desc-blockpv"
  (statement := /-- For $n$, a list $x$ of numbers and a function $f$: the view of the
    partial assignment that fixes $v\in x$ to $f(v)$ and leaves the other variables $<n$
    free. -/)]
def blockPV (n : ℕ) (xs : List ℕ) (f : ℕ → Bool) : PView :=
  (List.range n).map fun v => bif xs.any (fun x => decide (x = v)) then (true, f v)
    else (false, false)

theorem blockPV_get {n : ℕ} {xs : List ℕ} (hxn : ∀ v ∈ xs, v < n) (f : ℕ → Bool) (v : ℕ) :
    (blockPV n xs f).get v = if v ∈ xs then some (f v) else none := by
  unfold PView.get blockPV
  by_cases hv : v < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
    by_cases hm : v ∈ xs
    · have : (xs.any fun x => decide (x = v)) = true := List.any_eq_true.2 ⟨v, hm, by simp⟩
      simp [hm]
    · have : (xs.any fun x => decide (x = v)) = false := by
        simpa using fun x (hx : x ∈ xs) (e : x = v) => hm (e ▸ hx)
      simp [hm]
  · have hm : v ∉ xs := fun h => hv (hxn v h)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hv)]
    simp [hm]

theorem fixL_eq_get {n : ℕ} {xs : List ℕ} (hxn : ∀ v ∈ xs, v < n) (m v : ℕ) :
    fixL xs m v = (blockPV n xs fun v => m.testBit (xs.length - 1 - xs.idxOf v)).get v := by
  rw [blockPV_get hxn]
  rfl

theorem fixA_eq_get {n : ℕ} {xs : List ℕ} (hxn : ∀ v ∈ xs, v < n) (a : ℕ → Bool) (v : ℕ) :
    fixA xs a v = (blockPV n xs a).get v := by
  rw [blockPV_get hxn]
  rfl

/-- The first-order image of a square sum over a block, from the image `E` of the
expression. -/
@[blueprint "uni:desc-sqsumlf"
  (statement := /-- For $n$, $N$, a list $x$, a bound $k$ and a first-order expression $E$:
    $\sum\bigl(E^{r_m}_k\cdot E^{r_m}_k\bigr)_{m<N}$, $r_m$ the view of $x\mapsto m$
    (restrictions at depth $k$). -/)]
def sqSumLF (n N : ℕ) (xs : List ℕ) (k : ℕ) (E : FExpr ℕ) : FExpr ℕ :=
  .sum ((List.range N).map fun m =>
    .mul (restrictN k (blockPV n xs fun v => m.testBit (xs.length - 1 - xs.idxOf v)) E)
      (restrictN k (blockPV n xs fun v => m.testBit (xs.length - 1 - xs.idxOf v)) E))

/-- The first-order images of the restrictions of a square sum. -/
theorem map_ofExpr_restrict_fixL {n N k : ℕ} {xs : List ℕ} (hxn : ∀ v ∈ xs, v < n)
    (hN : N = 2 ^ xs.length) {e : Expr ℕ} (hk : e.opDepth ≤ k) :
    ((List.range (2 ^ xs.length)).map fun m => e.restrict (fixL xs m)).map ofExpr =
      (List.range N).map fun m =>
        restrictN k (blockPV n xs fun v => m.testBit (xs.length - 1 - xs.idxOf v)) (ofExpr e) := by
  rw [List.map_map, hN]
  exact List.map_congr_left fun m _ =>
    ofExpr_restrict_eq_restrictN (fun v => fixL_eq_get hxn m v) e hk

/-- **The image of a square sum over a block.** -/
@[blueprint "uni:desc-img-sqsuml"
  (statement := /-- For a list $x$ of numbers below $n$, $N=2^{|x|}$ and an expression $e$
    over $\mathbb N$ with $\mathrm{od}(e)\le k$: the first-order form of
    $\mathrm{SqSum}_x(e)$ is $\mathrm{sqSumLF}(n,N,x,k,E)$, $E$ the first-order form of
    $e$. -/)]
theorem ofExpr_sqSumL {n N k : ℕ} {xs : List ℕ} (hxn : ∀ v ∈ xs, v < n)
    (hN : N = 2 ^ xs.length) {e : Expr ℕ} (hk : e.opDepth ≤ k) :
    ofExpr (sqSumL xs e) = sqSumLF n N xs k (ofExpr e) := by
  simp only [sqSumL, sqSumLF, ofExpr, ofExprList_eq_map, List.map_map, hN]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, ofExpr,
    ofExpr_restrict_eq_restrictN (fun v => fixL_eq_get hxn m v) e hk]

/-- **The closed form of the generator of the levels**: the levels one after the other, then
the last zero as a hypothesis line. -/
@[blueprint "uni:desc-chain-gen-eq"
  (statement := /-- For $|h|=r+1$ with $r$ the number of blocks, the generator of the levels
    is the concatenation over $i<r$ of the generators of the level $i$ (from the hypothesis
    lines $h_i=\underline0$ and $h_i=\mathrm{SqSum}_{x_{i+1}}(h_{i+1})$), followed by the
    hypothesis line $h_r=\underline0$. -/)]
theorem L.descentChain.gen_eq {V : Type} [DecidableEq V] : ∀ (Ls : List (List V))
    (hs : List (Expr V)), hs.length = Ls.length + 1 →
    L.descentChain.gen Ls hs = ((List.range Ls.length).flatMap fun i =>
      L.descentLevel.gen (Ls.getD i []) (hs.getD i (.const 0)) (hs.getD (i + 1) (.const 0))
        (L.descentHypEq.gen (hs.getD i (.const 0)) (.const 0))
        (L.descentHypEq.gen (hs.getD i (.const 0))
          (sqSumL (Ls.getD i []) (hs.getD (i + 1) (.const 0))))) ++
      L.descentHypEq.gen (hs.getD Ls.length (.const 0)) (.const 0)
  | [], hs, hlen => by
    obtain ⟨h, rfl⟩ := List.length_eq_one_iff.1 hlen
    rfl
  | _ :: _, [], hlen => by simp at hlen
  | _ :: _, [_], hlen => by simp at hlen
  | xs :: Ls, h :: h' :: hs, hlen => by
    rw [L.descentChain.gen, L.descentChain.gen_eq Ls (h' :: hs) (by simpa using hlen)]
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.getD_cons_zero, List.getD_cons_succ, List.append_assoc]

theorem getD_mem_or {β : Type*} (l : List β) (i : ℕ) (d : β) :
    l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[i]? with _ | b
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

theorem getLastD_eq_getD {β : Type*} (l : List β) (d : β) :
    l.getLastD d = l.getD (l.length - 1) d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

end Views

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:desc-blockpv-polytime"
  (statement := /-- The view of a block assignment is polynomial-time ($n$ in unary), for a
    polynomial-time function of the values. -/)]
theorem blockPV_polyTime {n : α → ℕ} {xs : α → List ℕ} {f : α → ℕ → Bool} (hn : PolyTime n)
    (hxs : PolyTime xs) (hf : PolyTime fun p : α × ℕ => f p.1 p.2) :
    PolyTime fun x => blockPV (n x) (xs x) (f x) := by
  unfold blockPV
  fun_prop

theorem testBitIdx_polyTime {xs : α → List ℕ} {m : α → ℕ} (hxs : PolyTime xs)
    (hm : PolyTime m) :
    PolyTime fun p : α × ℕ => (m p.1).testBit ((xs p.1).length - 1 - (xs p.1).idxOf p.2) := by
  have := idxOf_polyTime (a := fun p : α × ℕ => p.2) (l := fun p => xs p.1) (by fun_prop)
    (by fun_prop)
  fun_prop

@[fun_prop, blueprint "uni:desc-sqsumlf-polytime"
  (statement := /-- For a constant $k$, $\mathrm{sqSumLF}(n,N,x,k,E)$ is polynomial-time ($n$
    and $N$ in unary). -/)]
theorem sqSumLF_polyTime (k : ℕ) {n N : α → ℕ} {xs : α → List ℕ} {E : α → FExpr ℕ}
    (hn : PolyTime n) (hN : PolyTime N) (hxs : PolyTime xs) (hE : PolyTime E) :
    PolyTime fun x => sqSumLF (n x) (N x) (xs x) k (E x) := by
  have h := blockPV_polyTime (α := α × ℕ) (n := fun p => n p.1) (xs := fun p => xs p.1)
    (f := fun p v => p.2.testBit ((xs p.1).length - 1 - (xs p.1).idxOf v)) (by fun_prop)
    (by fun_prop) (testBitIdx_polyTime (α := α × ℕ) (xs := fun p => xs p.1)
      (m := fun p => p.2) (by fun_prop) (by fun_prop))
  unfold sqSumLF
  fun_prop

/-! ### One level -/

@[blueprint "uni:desc-hypeq-gen-polytime"
  (statement := /-- The generator of a hypothesis line is polynomial-time in the first-order
    images of the two sides. -/)]
theorem L.descentHypEq.gen_polyTime {W : Type} [HasCode W] [DecidableEq W] {a b : α → Expr W}
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.descentHypEq.gen (a x) (b x) := by
  lcertL [L.descentHypEq.gen]

/-- The image of a square sum over a block is polynomial-time. -/
theorem img_sqSumL_polyTime (k : ℕ) {xs : α → List ℕ} {e : α → Expr ℕ} {n N : α → ℕ}
    (hxs : PolyTime xs) (hn : PolyTime n) (hxn : ∀ x, ∀ v ∈ xs x, v < n x) (hN : PolyTime N)
    (hNe : ∀ x, N x = 2 ^ (xs x).length) (he : PolyTime fun x => ofExpr (e x))
    (hk : ∀ x, (e x).opDepth ≤ k) : PolyTime fun x => ofExpr (sqSumL (xs x) (e x)) :=
  (show PolyTime fun x => sqSumLF (n x) (N x) (xs x) k (ofExpr (e x)) by fun_prop).congr
    fun x => (ofExpr_sqSumL (hxn x) (hNe x) (hk x)).symm

@[blueprint "uni:desc-level-gen-polytime"
  (statement := /-- Over the variables $\mathbb N$, for every constant $k$: the generator of one
    level of the descent is polynomial-time in a block $x$ without repetition of variables
    below $n$ ($n$ in unary), the number $N=2^{|x|}$ in unary, the first-order images of $h$
    and of $h'$ ($\mathrm{od}(h')\le k$), and the two lists of the premises. (Through the
    certificate of the case split of `Uniform/Cert/LiteralsCert.lean`.) -/)]
theorem L.descentLevel.gen_polyTime (k : ℕ) {xs : α → List ℕ} {h h' : α → Expr ℕ}
    {π₁ π₂ : α → List (FStep ℕ)} {n N : α → ℕ} (hxs : PolyTime xs) (hnd : ∀ x, (xs x).Nodup)
    (hn : PolyTime n) (hxn : ∀ x, ∀ v ∈ xs x, v < n x) (hN : PolyTime N)
    (hNe : ∀ x, N x = 2 ^ (xs x).length) (hh : PolyTime fun x => ofExpr (h x))
    (hh' : PolyTime fun x => ofExpr (h' x)) (hk : ∀ x, (h' x).opDepth ≤ k)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => L.descentLevel.gen (xs x) (h x) (h' x) (π₁ x) (π₂ x) := by
  /- The premise `SqSum = 0` (symmetry and transitivity). -/
  have hQ := img_sqSumL_polyTime k hxs hn hxn hN hNe hh' hk
  have he2 : PolyTime fun x => L.eqTrans.gen [] (sqSumL (xs x) (h' x)) (h x) (.const 0)
      (L.eqSymm.gen [] (h x) (sqSumL (xs x) (h' x)) (π₂ x)) (π₁ x) := by
    lcertL [L.eqTrans.gen, L.eqSymm.gen]
  /- The terms of the square sum. -/
  have hgs : PolyTime fun x =>
      ((List.range (2 ^ (xs x).length)).map fun m => (h' x).restrict (fixL (xs x) m)).map
        ofExpr := by
    have h1 : PolyTime fun x => (List.range (N x)).map fun m =>
        restrictN k (blockPV (n x) (xs x) fun v => m.testBit ((xs x).length - 1 - (xs x).idxOf v))
          (ofExpr (h' x)) := by
      have h2 := blockPV_polyTime (α := α × ℕ) (n := fun p => n p.1) (xs := fun p => xs p.1)
        (f := fun p v => p.2.testBit ((xs p.1).length - 1 - (xs p.1).idxOf v)) (by fun_prop)
        (by fun_prop) (testBitIdx_polyTime (α := α × ℕ) (xs := fun p => xs p.1)
          (m := fun p => p.2) (by fun_prop) (by fun_prop))
      have h3 := polyTime_fst (β := ℕ) hh'
      fun_prop
    exact h1.congr fun x => (map_ofExpr_restrict_fixL (hxn x) (hNe x) (hk x)).symm
  /- The views of the cases. -/
  have hr : PolyTime fun p : α × List Bool =>
      blockPV (n p.1) (xs p.1) (Literals.assignOfLits (xs p.1) p.2) := by
    refine blockPV_polyTime (by fun_prop) (by fun_prop) ?_
    exact polyTime_assignOfLits (Y := fun q : (α × List Bool) × ℕ => xs q.1.1)
      (bs := fun q => q.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
  have hρ : ∀ (p : α × List Bool) v, fixA (xs p.1) (Literals.assignOfLits (xs p.1) p.2) v =
      (blockPV (n p.1) (xs p.1) (Literals.assignOfLits (xs p.1) p.2)).get v :=
    fun p v => fixA_eq_get (hxn p.1) _ v
  have hπ : PolyTime fun p : α × List Bool => Example.L.eqZeroOfSumSq.gen
      ((List.range (2 ^ (xs p.1).length)).map fun m => (h' p.1).restrict (fixL (xs p.1) m))
      (L.eqTrans.gen [] (sqSumL (xs p.1) (h' p.1)) (h p.1) (.const 0)
        (L.eqSymm.gen [] (h p.1) (sqSumL (xs p.1) (h' p.1)) (π₂ p.1)) (π₁ p.1))
      ((h' p.1).restrict (fixA (xs p.1) (Literals.assignOfLits (xs p.1) p.2))) :=
    Example.L.eqZeroOfSumSq.gen_polyTime (polyTime_fst hgs) (polyTime_fst he2)
      (img_restrict_polyTime k (ρ := fun p => fixA (xs p.1) (Literals.assignOfLits (xs p.1) p.2))
        hr hρ (polyTime_fst hh') fun p => hk p.1)
  simp only [L.descentLevel.gen, L.descentLevel.pack]
  exact L.eqOfForallRestrict.gen_polyTime k (X := xs) (Y := xs) (Γ := fun _ => [])
    (e := h') (d := fun _ => .const 0) (ρ := fun x => fixA (xs x))
    (π := fun x a => Example.L.eqZeroOfSumSq.gen
      ((List.range (2 ^ (xs x).length)).map fun m => (h' x).restrict (fixL (xs x) m))
      (L.eqTrans.gen [] (sqSumL (xs x) (h' x)) (h x) (.const 0)
        (L.eqSymm.gen [] (h x) (sqSumL (xs x) (h' x)) (π₂ x)) (π₁ x))
      ((h' x).restrict (fixA (xs x) a)))
    (r := fun x bs => blockPV (n x) (xs x) (Literals.assignOfLits (xs x) bs)) hxs hxs
    (fun x => (hnd x).dedup.symm) (by simp only [List.map_nil]; fun_prop) hh'
    (by simp only [ofExpr]; fun_prop) hk hr (fun x bs v => hρ (x, bs) v) hπ hN
    (fun x => (hNe x).ge)

/-! ### The levels and the descent -/

theorem flatMap_range_polyTime {β : Type} [HasCode β] {r : α → ℕ} {F : α → ℕ → List β}
    (hr : PolyTime r) (hF : PolyTime fun p : α × ℕ => F p.1 p.2) :
    PolyTime fun x => (List.range (r x)).flatMap (F x) := by
  fun_prop

theorem img_getD_expr {hs : α → List (Expr ℕ)} {i : α → ℕ} (d : Expr ℕ)
    (hhs : PolyTime fun x => (hs x).map ofExpr) (hi : PolyTime i) :
    PolyTime fun x => ofExpr ((hs x).getD (i x) d) := by
  simpa [ofExpr_getD] using (by fun_prop :
    PolyTime fun x => ((hs x).map ofExpr).getD (i x) (ofExpr d))

@[blueprint "uni:desc-chain-gen-polytime"
  (statement := /-- Over $\mathbb N$, for every constant $k$: the generator of the levels of the
    descent is polynomial-time in the blocks $x_1,\dots,x_r$ (lists without repetition of
    variables below $n$, $n$ in unary), the list of the numbers $N_i=2^{|x_i|}$ in unary, and
    the first-order images of $h_0,\dots,h_r$ (operation depth $\le k$, $|h|=r+1$). -/)]
theorem L.descentChain.gen_polyTime (k : ℕ) {Ls : α → List (List ℕ)} {hs : α → List (Expr ℕ)}
    {n : α → ℕ} {Ns : α → List ℕ} (hLs : PolyTime Ls) (hnd : ∀ x, ∀ xs ∈ Ls x, xs.Nodup)
    (hn : PolyTime n) (hxn : ∀ x, ∀ xs ∈ Ls x, ∀ v ∈ xs, v < n x) (hNs : PolyTime Ns)
    (hNe : ∀ x, Ns x = (Ls x).map fun l => 2 ^ l.length)
    (hhs : PolyTime fun x => (hs x).map ofExpr) (hk : ∀ x, ∀ h ∈ hs x, h.opDepth ≤ k)
    (hlen : ∀ x, (hs x).length = (Ls x).length + 1) :
    PolyTime fun x => L.descentChain.gen (Ls x) (hs x) := by
  have hhs' := polyTime_fst (β := ℕ) hhs
  have hgh : ∀ (p : α × ℕ) (j : ℕ), ((hs p.1).getD j (.const 0)).opDepth ≤ k := fun p j => by
    rcases getD_mem_or (hs p.1) j (.const 0) with h | h
    · exact hk p.1 _ h
    · rw [h]; exact Nat.zero_le k
  have hgl : ∀ p : α × ℕ, (Ls p.1).getD p.2 [] ∈ Ls p.1 ∨ (Ls p.1).getD p.2 [] = [] :=
    fun p => getD_mem_or _ _ _
  have hxs : PolyTime fun p : α × ℕ => (Ls p.1).getD p.2 [] := by fun_prop
  have hNi : PolyTime fun p : α × ℕ => (Ns p.1).getD p.2 1 := by fun_prop
  have hNie : ∀ p : α × ℕ, (Ns p.1).getD p.2 1 = 2 ^ ((Ls p.1).getD p.2 []).length := fun p => by
    rw [hNe, show (1 : ℕ) = (fun l : List ℕ => 2 ^ l.length) [] from rfl, List.getD_map]
  have hxn' : ∀ (p : α × ℕ), ∀ v ∈ (Ls p.1).getD p.2 [], v < n p.1 := fun p v hv => by
    rcases hgl p with h | h
    · exact hxn p.1 _ h v hv
    · rw [h] at hv; simp at hv
  have hnd' : ∀ p : α × ℕ, ((Ls p.1).getD p.2 []).Nodup := fun p => by
    rcases hgl p with h | h
    · exact hnd p.1 _ h
    · rw [h]; exact List.nodup_nil
  have hi := img_getD_expr (i := fun p : α × ℕ => p.2) (.const 0) hhs' (by fun_prop)
  have hi' := img_getD_expr (i := fun p : α × ℕ => p.2 + 1) (.const 0) hhs' (by fun_prop)
  have hQ := img_sqSumL_polyTime k hxs (polyTime_fst hn) hxn' hNi hNie hi' fun p => hgh p _
  have h0 : PolyTime fun _ : α × ℕ => ofExpr (Expr.const 0 : Expr ℕ) := by
    simp only [ofExpr]; fun_prop
  have hlev := L.descentLevel.gen_polyTime k hxs hnd' (polyTime_fst hn) hxn' hNi hNie hi hi'
    (fun p => hgh p _) (L.descentHypEq.gen_polyTime hi h0) (L.descentHypEq.gen_polyTime hi hQ)
  have hfm := flatMap_range_polyTime (r := fun x => (Ls x).length)
    (F := fun x i => L.descentLevel.gen ((Ls x).getD i []) ((hs x).getD i (.const 0))
      ((hs x).getD (i + 1) (.const 0)) (L.descentHypEq.gen ((hs x).getD i (.const 0)) (.const 0))
      (L.descentHypEq.gen ((hs x).getD i (.const 0))
        (sqSumL ((Ls x).getD i []) ((hs x).getD (i + 1) (.const 0))))) (by fun_prop) hlev
  have hlast := L.descentHypEq.gen_polyTime
    (img_getD_expr (i := fun x => (Ls x).length) (.const 0) hhs (by fun_prop))
    (show PolyTime fun _ : α => ofExpr (Expr.const 0 : Expr ℕ) by simp only [ofExpr]; fun_prop)
  exact (PolyTime.append hfm hlast).congr fun x => (L.descentChain.gen_eq _ _ (hlen x)).symm

@[blueprint "uni:desc-gen-polytime"
  (statement := /-- Over $\mathbb N$, for every constant $k$: the generator of the descent is
    polynomial-time in the data of the levels (as for the levels) and the first-order image
    of $P$. -/)]
theorem L.descent.gen_polyTime (k : ℕ) {Ls : α → List (List ℕ)} {hs : α → List (Expr ℕ)}
    {P : α → Expr ℕ} {n : α → ℕ} {Ns : α → List ℕ} (hLs : PolyTime Ls)
    (hnd : ∀ x, ∀ xs ∈ Ls x, xs.Nodup) (hn : PolyTime n)
    (hxn : ∀ x, ∀ xs ∈ Ls x, ∀ v ∈ xs, v < n x) (hNs : PolyTime Ns)
    (hNe : ∀ x, Ns x = (Ls x).map fun l => 2 ^ l.length)
    (hhs : PolyTime fun x => (hs x).map ofExpr) (hk : ∀ x, ∀ h ∈ hs x, h.opDepth ≤ k)
    (hlen : ∀ x, (hs x).length = (Ls x).length + 1) (hP : PolyTime fun x => ofExpr (P x)) :
    PolyTime fun x => L.descent.gen (Ls x) (hs x) (P x) := by
  have hc := L.descentChain.gen_polyTime k hLs hnd hn hxn hNs hNe hhs hk hlen
  have hl : PolyTime fun x => ofExpr ((hs x).getLastD (.const 0)) := by
    simpa only [getLastD_eq_getD] using
      img_getD_expr (i := fun x => (hs x).length - 1) (.const 0) hhs (by
        simpa using (by fun_prop : PolyTime fun x => ((hs x).map ofExpr).length - 1))
  lcertL [L.descent.gen]

end Certs

end Cert

end TC0SubExp
