import TC0SubExp.Uniform.Cert.LiftCert

/-!
# Certificates of the lifting step, part B: the sum over the parents and the end form

* `LiftU.P.assembly.gen_polyTime`: the certificate of the sum over the parents, for any
  variable type erased along an injective numbering `θ`, any index types `P`, `Q`. The parent
  derivations enter **as data** (`hps`: the list of the erased premises in the enumeration of
  `P`); the images of `p`, `g` and of the halves `g (e λ).1`, `g (e λ).2` in the enumerations
  are equation hypotheses (`hp`, `hg`, `hpair`). Method: the five boxes of the list layer
  (`sum_comm`, two `sum_perm`, `sum_flatMap`, `Example.sum_mul_sum`) are transported along `θ`
  (`gen_map`) to their certificates over `ℕ`; maps over the enumerations are read at positions
  (`map_eq_range_dite`, `getElem_of_map_eq`), `sum_comm` over positions (`sumComm_gen_pos`).
-/

namespace TC0SubExp

namespace Certified

namespace LiftU

open Cert CertFO Uniform.Side Kernel Atlas Lift

/-! ## Positional forms -/

section Pos

@[blueprint "uni:liftb-map-range"
  (statement := /-- A map over a list is the map over the positions $k<|l|$ of the entry at
    $k$ (a test on $k<|l|$, never false). -/)]
theorem map_eq_range_dite {γ β : Type*} [Inhabited β] (l : List γ) (f : γ → β) :
    l.map f = (List.range l.length).map fun k => if h : k < l.length then f l[k] else default := by
  conv_lhs => rw [← map_finRange_getElem_lift l]
  rw [List.map_map, map_finRange_eq_range]
  rfl

@[blueprint "uni:liftb-get-of-map"
  (statement := /-- The entry at $k$ of a list given by an image equation. -/)]
theorem getElem_of_map_eq {γ β : Type*} [Inhabited β] {l : List γ} {f : γ → β} {L : List β}
    (h : l.map f = L) (k : ℕ) (hk : k < l.length) : f l[k] = L.getD k default := by
  subst h
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

@[blueprint "uni:liftb-sum-comm-pos"
  (statement := /-- The rule \texttt{sum\_comm} over a list of any type is the rule over the
    positions $0,\dots,|l|-1$ with the entries read at the positions. -/)]
theorem sumComm_gen_pos {V : Type} [DecidableEq V] {γ κ : Type} (Γ : List (Atom V)) (l : List γ)
    (ms : List κ) (a : γ → κ → Expr V) :
    L.sumComm.gen Γ l ms a = L.sumComm.gen Γ (List.range l.length) ms
      (fun k j => if h : k < l.length then a l[k] j else .const 0) := by
  conv_lhs => rw [← map_finRange_getElem_lift l, ← List.map_id ms]
  rw [L.sumComm.gen_reindex, ← map_val_finRange, ← List.map_id ms, L.sumComm.gen_reindex,
    List.map_id]
  congr 1
  funext k j
  simp [k.2]

end Pos

/-! ## The assignments of a set of variables through a layout view -/

section SetView

variable {X : Type} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ}
  {ℓ : LView}

@[blueprint "uni:liftb-fix-fun-at-move-set"
  (statement := /-- The assignment number $m$ of $S$ is the assignment number $m$ of the moved
    set read through $\theta'$ (pointwise). -/)]
theorem fix_funAt_moveSet (hL : LayoutIs blk θ ℓ) (S : Finset X) (m : ℕ) (y : X) :
    Layout.fix S (funAt _ m) y = Layout.fix (moveSet hL S) (funAt _ m) (layoutFin hL y) := by
  simp only [Layout.fix]
  by_cases hy : y ∈ S
  · have hy' := (mem_moveSet hL S y).2 hy
    simp only [hy, hy', ↓reduceDIte, funAt, length_enum_moveSet]
    convert congrArg (fun t => some (m.testBit ((enum ↥S).length - 1 - t)))
      (idxOf_enum_moveSet hL S y hy).symm using 5 <;> exact lawful_beq_subsingleton _ _
  · have hy' : layoutFin hL y ∉ moveSet hL S := fun h => hy ((mem_moveSet hL S y).1 h)
    simp only [hy, hy', ↓reduceDIte]

@[blueprint "uni:liftb-fix-get"
  (statement := /-- \textbf{The views of the assignments of a set.} If $s$ is the view of the
    moved set, the assignment number $m$ of $S$ is read at $\theta$ from
    $\mathrm{fixPV}(n,s,m)$. -/)]
theorem fix_funAt_get (hL : LayoutIs blk θ ℓ) (S : Finset X) {s : List ℕ}
    (hs : finsetView ℓ.2.length (moveSet hL S) = s) (m : ℕ) (y : X) :
    Layout.fix S (funAt _ m) y = (fixPV ℓ.2.length s m).get (θ y) := by
  rw [fix_funAt_moveSet hL, fix_enum_get _ hs]
  rfl

@[blueprint "uni:liftb-two-pow-card"
  (statement := /-- The number of assignments of $S$ is $2^{|s|}$ for the view $s$ of the moved
    set. -/)]
theorem two_pow_length_enum_eq (hL : LayoutIs blk θ ℓ) (S : Finset X) {s : List ℕ}
    (hs : finsetView ℓ.2.length (moveSet hL S) = s) :
    2 ^ (enum S).length = 2 ^ s.length := by
  rw [← length_enum_moveSet hL S, length_enum_finset _ hs]

end SetView

section AsmCert

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

set_option maxHeartbeats 1000000 in
-- five boxes and the unfolded chain of the sum over the parents
@[blueprint "uni:liftb-assembly-gen-poly-time"
  (statement := /-- \textbf{The sum over the parents, certified.} For expressions $p_\lambda$,
    $g_\mu$ over any variable type erased along an injective numbering $\theta$, any finite
    index types with enumerations and a bijection $e:P\simeq Q\times Q$: the erased generator
    of \texttt{assembly} is polynomial-time in the images of $(p_\lambda)_\lambda$,
    $(g_\mu)_\mu$ and $(g_{\lambda_L},g_{\lambda_R})_\lambda$ in the enumerations, the erased
    premises $(\pi_\lambda)_\lambda$ (as data), $N=2^{|S|}$ in unary and the views
    $r(m)$ of the assignments of $S$ (operation depth of the $g_\mu$ at most $3$). -/)]
theorem P.assembly.gen_polyTime {X : α → Type} [∀ x, FinEnum (X x)] [∀ x, DecidableEq (X x)]
    {θ : (x : α) → X x → ℕ} (hθ : ∀ x, Function.Injective (θ x)) {P Q : α → Type}
    [∀ x, FinEnum (P x)] [∀ x, Fintype (Q x)] [∀ x, FinEnum (Q x)]
    {e : (x : α) → P x ≃ Q x × Q x} {S : (x : α) → Finset (X x)}
    {p : (x : α) → P x → Expr (X x)} {g : (x : α) → Q x → Expr (X x)}
    {πp : (x : α) → P x → List (FStep (X x))}
    {pF : α → List (FExpr ℕ)} (hp : ∀ x, (enum (P x)).map (fun lam => (ofExpr (p x lam)).map (θ x))
        = pF x)
    {gF : α → List (FExpr ℕ)} (hg : ∀ x, (enum (Q x)).map (fun mu => (ofExpr (g x mu)).map (θ x)) =
        gF x)
    {gpF : α → List (FExpr ℕ × FExpr ℕ)}
    (hpair : ∀ x, (enum (P x)).map (fun lam => ((ofExpr (g x (e x lam).1)).map (θ x),
      (ofExpr (g x (e x lam).2)).map (θ x))) = gpF x)
    {ps : α → List (List (FStep ℕ))}
    (hps : ∀ x, (enum (P x)).map (fun lam => (πp x lam).map (FStep.map (θ x))) = ps x)
    {N : α → ℕ} (hN : ∀ x, 2 ^ (enum (S x)).length = N x)
    {r : α → ℕ → PView}
    (hr : ∀ x m y, Layout.fix (S x) (funAt _ m) y = (r x m).get (θ x y))
    (hdg : ∀ x mu, (g x mu).opDepth ≤ 3)
    (hpFp : PolyTime pF) (hgFp : PolyTime gF) (hgpFp : PolyTime gpF) (hpsp : PolyTime ps)
    (hNp : PolyTime N) (hrp : PolyTime fun q : α × ℕ => r q.1 q.2) :
    PolyTime fun x => (LiftU.P.assembly.gen (e x) (S x) (p x) (g x) (πp x)).map (FStep.map (θ x))
        := by
  -- positional images
  have ip : ∀ x k (h : k < (enum (P x)).length),
      FExpr.map (θ x) (ofExpr (p x (enum (P x))[k])) = (pF x).getD k default :=
    fun x k h => getElem_of_map_eq (hp x) k h
  have ig : ∀ x k (h : k < (enum (Q x)).length),
      FExpr.map (θ x) (ofExpr (g x (enum (Q x))[k])) = (gF x).getD k default :=
    fun x k h => getElem_of_map_eq (hg x) k h
  have ig1 : ∀ x k (h : k < (enum (P x)).length),
      FExpr.map (θ x) (ofExpr (g x (e x (enum (P x))[k]).1)) = ((gpF x).getD k default).1 :=
    fun x k h => congrArg Prod.fst (getElem_of_map_eq (hpair x) k h)
  have ig2 : ∀ x k (h : k < (enum (P x)).length),
      FExpr.map (θ x) (ofExpr (g x (e x (enum (P x))[k]).2)) = ((gpF x).getD k default).2 :=
    fun x k h => congrArg Prod.snd (getElem_of_map_eq (hpair x) k h)
  have ips : ∀ x k (h : k < (enum (P x)).length),
      (πp x (enum (P x))[k]).map (FStep.map (θ x)) = (ps x).getD k default :=
    fun x k h => getElem_of_map_eq (hps x) k h
  have iR : ∀ x m mu, FExpr.map (θ x) (ofExpr ((g x mu).restrict
      (Layout.fix (S x) (funAt _ m)))) = restrictN 3 (r x m) (FExpr.map (θ x) (ofExpr (g x mu))) :=
    fun x m mu => (restrictN_ofExpr (hr x m) _ 3 (hdg x mu)).symm
  have hlP : ∀ x, (enum (P x)).length = (pF x).length := fun x => by rw [← hp, List.length_map]
  have hlQ : ∀ x, (enum (Q x)).length = (gF x).length := fun x => by rw [← hg, List.length_map]
  have hlPp : PolyTime fun x => (enum (P x)).length :=
    (show PolyTime fun x => (pF x).length by fun_prop).congr fun x => (hlP x).symm
  have hpF₁ := polyTime_fst (β := ℕ) hpFp
  have hgF₁ := polyTime_fst (β := ℕ) hgFp
  have hgpF₁ := polyTime_fst (β := ℕ) hgpFp
  have hgpF₂ := polyTime_fst (β := ℕ × ℕ) hgpFp
  have hlP₁ := polyTime_fst (β := ℕ) hlPp
  have mP : ∀ x {β : Type} [Inhabited β] (f : P x → β), (enum (P x)).map f =
      (List.range (enum (P x)).length).map fun k =>
        if h : k < (enum (P x)).length then f (enum (P x))[k] else default :=
    fun _ _ _ f => map_eq_range_dite _ f
  have mQ : ∀ x {β : Type} [Inhabited β] (f : Q x → β), (enum (Q x)).map f =
      (List.range (enum (Q x)).length).map fun k =>
        if h : k < (enum (Q x)).length then f (enum (Q x))[k] else default :=
    fun _ _ _ f => map_eq_range_dite _ f
  -- the simp set of the positional images
  -- (box 1) the interchange of the two sums
  have cC : PolyTime fun x => List.map (FStep.map (θ x)) (Cert.L.sumComm.gen []
      (enum (P x)) ((List.range (N x)).map (funAt ↥(S x))) fun lam a =>
        (Expr.restrict (Layout.fix (S x) a) (g x (e x lam).1)).mul
          (Expr.restrict (Layout.fix (S x) a) (g x (e x lam).2))) := by
    have h0 := Cert.L.sumComm.gen_polyTime (α := α) (W := ℕ) (Γ := fun _ => [])
      (l₁ := fun x => List.range (enum (P x)).length) (l₂ := fun x => List.range (N x))
      (a := fun x k j => Expr.rename (θ x) (if h : k < (enum (P x)).length then
        (Expr.restrict (Layout.fix (S x) (funAt _ j)) (g x (e x (enum (P x))[k]).1)).mul
          (Expr.restrict (Layout.fix (S x) (funAt _ j)) (g x (e x (enum (P x))[k]).2))
        else .const 0)) (by simp only [List.map_nil]; fun_prop) (by fun_prop) (by fun_prop) (by
        simp only [apply_dite (Expr.rename (θ _)), apply_dite ofExpr, ofExpr_rename]
        simp only [ofExpr, FExpr.map, iR, ig1, ig2, dite_eq_ite, hlP]
        fun_prop)
    refine h0.congr fun x => ?_
    symm
    conv_lhs => rw [sumComm_gen_pos, ← List.map_id (List.range (enum (P x)).length),
      Cert.L.sumComm.gen_reindex, Cert.L.sumComm.gen_map (hθ x)]
    rfl
  -- (box 2) the reindexing along the bijection (`sum_enum_equiv`)
  have cE : PolyTime fun q : α × ℕ => List.map (FStep.map (θ q.1)) (Cert.L.sumPerm.gen []
        ((enum (P q.1)).map fun lam => (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 (e
            q.1 lam).1)).mul
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 (e q.1 lam).2)))
        ((enum (Q q.1 × Q q.1)).map fun q' => (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g
            q.1 q'.1)).mul
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 q'.2)))) := by
    refine (Cert.L.sumPerm.gen_polyTime (α := α × ℕ) (W := ℕ) (Γ := fun _ => [])
      (as := fun q => ((enum (P q.1)).map fun lam => (Expr.restrict (Layout.fix (S q.1) (funAt _
          q.2)) (g q.1 (e q.1 lam).1)).mul
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 (e q.1 lam).2))).map
              (Expr.rename (θ q.1)))
      (bs := fun q => ((enum (Q q.1 × Q q.1)).map fun q' => (Expr.restrict (Layout.fix (S q.1)
          (funAt _ q.2)) (g q.1 q'.1)).mul
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 q'.2))).map (Expr.rename (θ
              q.1)))
      (by simp only [List.map_nil]; fun_prop) (by
        simp only [List.map_map, Function.comp_def, ofExpr_rename, ofExpr, FExpr.map]
        simp only [iR, mP, ig1, ig2, dite_eq_ite]
        try simp only [hlP]
        fun_prop) (by
        simp only [List.map_map, Function.comp_def, ofExpr_rename, ofExpr, FExpr.map,
          enum_prod, SProd.sprod, List.product, List.map_flatMap]
        simp only [iR, List.flatMap_def, mQ, ig, dite_eq_ite]
        try simp only [hlQ]
        fun_prop)).congr fun q => ?_
    rw [Cert.L.sumPerm.gen, Cert.L.sumPerm.gen, Lists.L.bigPerm.gen_map (hθ q.1)]
    rfl
  -- (box 3) the double sum flattened (`sum_enum_prod`, first part)
  have cF : PolyTime fun q : α × ℕ => List.map (FStep.map (θ q.1)) (Cert.L.sumFlatMap.gen []
        (enum (Q q.1)) (fun a => (enum (Q q.1)).map fun b => (Expr.restrict (Layout.fix (S q.1)
            (funAt _ q.2)) (g q.1 a)).mul
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 b)))) := by
    refine (Lists.L.bigFlatten.gen_polyTime (α := α × ℕ) (W := ℕ) .plus (Γ := fun _ => [])
      (ls := fun q => ((enum (Q q.1)).map (fun a => (enum (Q q.1)).map fun b => (Expr.restrict
          (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 a)).mul
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 b)))).map (List.map (Expr.rename
              (θ q.1))))
      (by simp only [List.map_nil]; fun_prop) (by
        simp only [List.map_map, Function.comp_def, ofExpr_rename, ofExpr, FExpr.map]
        simp only [iR, mQ, ig, dite_eq_ite]
        try simp only [hlQ]
        fun_prop)).congr fun q => ?_
    rw [show ∀ (l : List (Q q.1)) (f : Q q.1 → List (Expr (X q.1))),
      Cert.L.sumFlatMap.gen [] l f = Lists.L.bigFlatten.gen .plus [] (l.map f) from
        fun _ _ => rfl, Lists.L.bigFlatten.gen_map]
    rfl
  -- (box 4) the permutation of the flattened sum (`sum_enum_prod`, second part)
  have cP : PolyTime fun q : α × ℕ => List.map (FStep.map (θ q.1)) (Cert.L.sumPerm.gen []
        ((enum (Q q.1)).flatMap fun a => (enum (Q q.1)).map fun b =>
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 a)).mul (Expr.restrict
              (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 b)))
        ((enum (Q q.1 × Q q.1)).map fun q' => (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g
            q.1 q'.1)).mul
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 q'.2)))) := by
    refine (Cert.L.sumPerm.gen_polyTime (α := α × ℕ) (W := ℕ) (Γ := fun _ => [])
      (as := fun q => ((enum (Q q.1)).flatMap fun a => (enum (Q q.1)).map fun b =>
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 a)).mul (Expr.restrict
              (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 b))).map (Expr.rename (θ q.1)))
      (bs := fun q => ((enum (Q q.1 × Q q.1)).map fun q' => (Expr.restrict (Layout.fix (S q.1)
          (funAt _ q.2)) (g q.1 q'.1)).mul
          (Expr.restrict (Layout.fix (S q.1) (funAt _ q.2)) (g q.1 q'.2))).map (Expr.rename (θ
              q.1)))
      (by simp only [List.map_nil]; fun_prop) (by
        simp only [List.map_map, Function.comp_def, ofExpr_rename, ofExpr, FExpr.map,
          List.map_flatMap]
        simp only [iR, List.flatMap_def, mQ, ig, dite_eq_ite]
        try simp only [hlQ]
        fun_prop) (by
        simp only [List.map_map, Function.comp_def, ofExpr_rename, ofExpr, FExpr.map,
          enum_prod, SProd.sprod, List.product, List.map_flatMap]
        simp only [iR, List.flatMap_def, mQ, ig, dite_eq_ite]
        try simp only [hlQ]
        fun_prop)).congr fun q => ?_
    rw [Cert.L.sumPerm.gen, Cert.L.sumPerm.gen, Lists.L.bigPerm.gen_map (hθ q.1)]
    rfl
  -- (box 5) the rectangular distributivity (`Example.sum_mul_sum`)
  have cM : PolyTime fun q : α × ℕ => List.map (FStep.map (θ q.1))
      (Cert.Example.L.sumMulSum.gen ((enum (Q q.1)).map fun mu => Expr.restrict (Layout.fix (S q.1)
          (funAt _ q.2)) (g q.1 mu)) ((enum (Q q.1)).map fun mu => Expr.restrict (Layout.fix (S
              q.1) (funAt _ q.2)) (g q.1 mu))) := by
    refine (Cert.Example.L.sumMulSum.gen_polyTime (α := α × ℕ) (W := ℕ)
      (as := fun q => ((enum (Q q.1)).map fun mu => Expr.restrict (Layout.fix (S q.1) (funAt _
          q.2)) (g q.1 mu)).map (Expr.rename (θ q.1)))
      (bs := fun q => ((enum (Q q.1)).map fun mu => Expr.restrict (Layout.fix (S q.1) (funAt _
          q.2)) (g q.1 mu)).map (Expr.rename (θ q.1))) (by
        simp only [List.map_map, Function.comp_def, ofExpr_rename]
        simp only [iR, mQ, ig, dite_eq_ite]
        try simp only [hlQ]
        fun_prop) (by
        simp only [List.map_map, Function.comp_def, ofExpr_rename]
        simp only [iR, mQ, ig, dite_eq_ite]
        try simp only [hlQ]
        fun_prop)).congr fun q => ?_
    rw [Cert.Example.L.sumMulSum.gen_map]
  obtain ⟨BC, hBC, eBC⟩ := BlockProduct.polyTime_abstract cC
  obtain ⟨BE, hBE, eBE⟩ := BlockProduct.polyTime_abstract cE
  obtain ⟨BF, hBF, eBF⟩ := BlockProduct.polyTime_abstract cF
  obtain ⟨BP, hBP, eBP⟩ := BlockProduct.polyTime_abstract cP
  obtain ⟨BM, hBM, eBM⟩ := BlockProduct.polyTime_abstract cM
  clear cC cE cF cP cM
  have eBE' : ∀ x m, List.map (FStep.map (θ x)) (Cert.L.sumPerm.gen [] ((enum (P x)).map fun lam =>
      (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x (e x lam).1)).mul
          (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x (e x lam).2)))
      ((enum (Q x × Q x)).map fun q' => (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x
          q'.1)).mul
          (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x q'.2)))) = BE (x, m) := fun x m => eBE
              (x, m)
  have eBF' : ∀ x m, List.map (FStep.map (θ x)) (Cert.L.sumFlatMap.gen [] (enum (Q x))
      (fun a => (enum (Q x)).map fun b => (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x a)).mul
          (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x b)))) = BF (x, m) := fun x m => eBF
              (x, m)
  have eBP' : ∀ x m, List.map (FStep.map (θ x)) (Cert.L.sumPerm.gen [] ((enum (Q x)).flatMap fun a
      => (enum (Q x)).map fun b =>
          (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x a)).mul (Expr.restrict (Layout.fix (S
              x) (funAt _ m)) (g x b)))
      ((enum (Q x × Q x)).map fun q' => (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x
          q'.1)).mul
          (Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x q'.2)))) = BP (x, m) := fun x m => eBP
              (x, m)
  have eBM' : ∀ x m, List.map (FStep.map (θ x)) (Cert.Example.L.sumMulSum.gen ((enum (Q x)).map fun
      mu => Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x mu))
      ((enum (Q x)).map fun mu => Expr.restrict (Layout.fix (S x) (funAt _ m)) (g x mu))) = BM (x,
          m) := fun x m => eBM (x, m)
  clear eBE eBF eBP eBM
  erase_simp [LiftU.P.assembly.gen, LiftU.P.assemblyStep.gen, Certified.L.sumEnumEquiv.gen,
    Certified.L.sumEnumEquiv.pack, Certified.L.sumEnumProd.gen, Certified.L.sumEnumProd.pack,
    Certified.L.sumFlatMapPerm.gen, Certified.L.sumFlatMapPerm.pack, enum_pi_bool, hN, eBC,
    eBE', eBF', eBP', eBM']
  simp only [List.map_map, Function.comp_def, enum_prod, SProd.sprod, List.product,
    List.map_flatMap]
  simp only [iR, List.flatMap_def, mP, mQ, ip, ig, ig1, ig2, ips, dite_eq_ite]
  simp only [ofExpr, FExpr.map, iR, ig, dite_eq_ite]
  try simp only [hlP, hlQ]
  fun_prop

end AsmCert

/-! ## The lifting step at a network -/

section LiftCertS

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:liftb-lift-gen-poly-time"
  (statement := /-- \textbf{The lifting step, certified, with the parents as data.} For
    networks with atlases, adapted families, cut-offs, descent blocks $D_1::B$ and directions
    (any enumeration instances), and a family of layout views $\ell(x,s)$ of the physical
    layouts along one injective numbering $\theta(x)$ of the endpoint bits: the generator of
    \texttt{lem:lift} erased along $\theta$ is polynomial-time in the images of the parent and
    child tuple representations and of the two halves of every parent (in the enumerations),
    the erased parent generators (one list over the parents, as data), $N=2^{|D_1|}$ in unary
    and the views $r(m)$ of the assignments of $D_1$. -/)]
theorem P.lift.gen_polyTime {U V E : α → Type} [∀ x, Fintype (U x)] [∀ x, FinEnum (U x)]
    [∀ x, Fintype (V x)] [∀ x, FinEnum (V x)] [∀ x, Fintype (E x)] [∀ x, FinEnum (E x)]
    [∀ x, DecidableEq (E x)] {N : (x : α) → Network (U x) (V x) (E x)} {d L : α → ℕ}
    {A : (x : α) → Atlas.Atlas (N x).toBigraph (d x) (L x)}
    {π : α → (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)}
    {w : (x : α) → (A x).Orbit → ℕ} {S : (x : α) → Finset (E x ⊕ E x)}
    {Bs : (x : α) → List (Finset (E x ⊕ E x))}
    [∀ x, FinEnum (Tuple ((A x).globalIndex (w x)) (S x :: Bs x).length)]
    [∀ x, FinEnum (Tuple ((A x).globalIndex (w x)) (Bs x).length)]
    {dir : (x : α) → Tuple ((A x).globalIndex (w x)) (S x :: Bs x).length → Fin (d x)}
    [∀ x lam, FinEnum ((A x).tupleRecords (dir x lam) fun p => (lam p).1)]
    [∀ x lam, FinEnum ((A x).tupleRecords (dir x lam) fun p => (Tuple.left lam p).1)]
    [∀ x lam, FinEnum ((A x).tupleRecords (dir x lam) fun p => (Tuple.right lam p).1)]
    {dir' : (x : α) → Tuple ((A x).globalIndex (w x)) (Bs x).length → Fin (d x)}
    [∀ x mu, FinEnum ((A x).tupleRecords (dir' x mu) fun p => (mu p).1)]
    {θ : (x : α) → E x ⊕ E x → ℕ} (hθ : ∀ x, Function.Injective (θ x))
    {ℓ : (x : α) → Fin (d x) → LView} (hL : ∀ x s, LayoutIs ((A x).physLayout s) (θ x) (ℓ x s))
    {pF : α → List (FExpr ℕ)}
    (hp : ∀ x, (enum (Tuple ((A x).globalIndex (w x)) (S x :: Bs x).length)).map (fun lam =>
      (ofExpr ((N x).tupleRep (A x) (π x) (dir x lam) (S x :: Bs x)
        (fun p => (lam p).1)).toExpr).map (θ x)) = pF x)
    {gF : α → List (FExpr ℕ)}
    (hg : ∀ x, (enum (Tuple ((A x).globalIndex (w x)) (Bs x).length)).map (fun mu =>
      (ofExpr ((N x).tupleRep (A x) (π x) (dir' x mu) (Bs x)
        (fun p => (mu p).1)).toExpr).map (θ x)) = gF x)
    {gpF : α → List (FExpr ℕ × FExpr ℕ)}
    (hpair : ∀ x, (enum (Tuple ((A x).globalIndex (w x)) (S x :: Bs x).length)).map (fun lam =>
      ((ofExpr ((N x).tupleRep (A x) (π x) (dir' x (Tuple.left lam)) (Bs x)
          (fun p => (Tuple.left lam p).1)).toExpr).map (θ x),
        (ofExpr ((N x).tupleRep (A x) (π x) (dir' x (Tuple.right lam)) (Bs x)
          (fun p => (Tuple.right lam p).1)).toExpr).map (θ x))) = gpF x)
    {ps : α → List (List (FStep ℕ))}
    (hps : ∀ x, (enum (Tuple ((A x).globalIndex (w x)) (S x :: Bs x).length)).map (fun lam =>
      (P.parent.gen (hL x (dir x lam)) (hL x (dir' x (Tuple.left lam)))
        (hL x (dir' x (Tuple.right lam)))
        ((N x).tupleRep (A x) (π x) (dir x lam) (S x :: Bs x) (fun p => (lam p).1))
        ((N x).tupleRep (A x) (π x) (dir x lam) (Bs x) (fun p => (Tuple.left lam p).1))
        ((N x).tupleRep (A x) (π x) (dir x lam) (Bs x) (fun p => (Tuple.right lam p).1))
        ((N x).tupleRep (A x) (π x) (dir' x (Tuple.left lam)) (Bs x)
          (fun p => (Tuple.left lam p).1))
        ((N x).tupleRep (A x) (π x) (dir' x (Tuple.right lam)) (Bs x)
          (fun p => (Tuple.right lam p).1)) (S x)).map (FStep.map (θ x))) = ps x)
    {Nn : α → ℕ} (hN : ∀ x, 2 ^ (enum (S x)).length = Nn x)
    {r : α → ℕ → PView}
    (hr : ∀ x m y, Layout.fix (S x) (funAt _ m) y = (r x m).get (θ x y))
    (hpFp : PolyTime pF) (hgFp : PolyTime gF) (hgpFp : PolyTime gpF) (hpsp : PolyTime ps)
    (hNp : PolyTime Nn) (hrp : PolyTime fun q : α × ℕ => r q.1 q.2) :
    PolyTime fun x => (P.lift.gen (N x) (A x) (π x) (w x) (S x) (Bs x) (dir x) (dir' x) (θ x)
      (ℓ x) (hL x)).map (FStep.map (θ x)) :=
  P.assembly.gen_polyTime hθ (e := fun x => Tuple.splitEquiv ((A x).globalIndex (w x)) _)
    hp hg hpair hps hN hr (fun _ _ => BlockProduct.opDepth_toExpr_le _) hpFp hgFp hgpFp hpsp
    hNp hrp

end LiftCertS

end LiftU

end Certified

end TC0SubExp
