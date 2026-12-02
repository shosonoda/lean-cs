import TC0SubExp.Uniform.Cert.Network
import TC0SubExp.Uniform.Cert.LiteralsCert
import TC0SubExp.Uniform.Cert.RenameCert
import TC0SubExp.Uniform.Cert.ViewNet2
import TC0SubExp.Uniform.Cert.Erase

/-!
# Certificates of the generators of the network layer (stage U5, part M2)

The generators of `Uniform/Cert/Network.lean` are polynomial-time functions of first-order data
in every `PolyTimeCertFOModel`.

* General statements (`network_tt` … `network_refute_prod`): the images of the data, one
  `lcertL` each (`Uniform/Cert/ListsACert.lean`); the case split over the succedent is a box:
  a recursion on first-order data (`casesSuccF`, bridge `L.casesSucc.gen_eq`), its closed form
  over the suffixes of the list of cases, its naturality under renaming.
* `network_refute_cert` for a network over `Fin` types: the erasure `sumVal` of the endpoint
  bits, the view `NetView` of the network (`Uniform/Cert/ViewNet.lean`) and the erasure of the
  given list.
* The network of a CNF: everything is a function of the raw CNF `R` (the clauses with the
  variables as numbers), of a unary bound `N` on the numbers of entries of the tables
  (`2 ^ |C| ≤ N` for every clause, `2 ^ d ≤ N` for the number `d` of occurrences of every
  variable) and of the erasure of the given list, the occurrences `(j, p)` as pairs of
  numbers (`occVal`). Each generator has a first-order form (`…F`) with an image equation and
  a `fun_prop` certificate.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO

universe u v

attribute [lcert_unfold] L.networkTt.gen L.networkTtAtom.gen L.networkTtAtom.pack
  L.networkRefuteMul.gen L.networkRefuteMul.pack L.networkRefuteProd.gen
  L.networkRefuteProd.pack

/-! ### The case split over the succedent on first-order data -/

section CasesSuccF

variable {V : Type u}

/-- The generator of the case split over the succedent on first-order data. -/
@[blueprint "uni:cases-succ-f"
  (statement := /-- The generator of the elimination of a disjunction on first-order data: for
    a pair $(Q,\pi_Q)$ in front of the list $z$ and the accumulator $\rho$, continue with $z$
    and $\rho$, $\pi_Q$, the structural step from $Q,\Gamma\Rightarrow\Delta$ to
    $Q,\Gamma\Rightarrow z,\Delta$ and the cut on $Q$ with conclusion
    $\Gamma\Rightarrow z,\Delta$. -/)]
def casesSuccF (Γ Δ : List (FAtom V)) :
    List (FAtom V × List (FStep V)) → List (FStep V) → List (FStep V)
  | [], π => π
  | z :: zs, π => casesSuccF Γ Δ zs
      (π ++ (z.2 ++ [.struct ⟨z.1 :: Γ, Δ⟩ ⟨z.1 :: Γ, zs.map Prod.fst ++ Δ⟩]) ++
        [.cut z.1 ⟨Γ, zs.map Prod.fst ++ Δ⟩])

/-- The chunk of `casesSuccF` at a suffix of the list of cases. -/
@[blueprint "uni:net-cases-succ-chunk"
  (statement := /-- The chunk of the first-order case split at a suffix of the list of cases. -/)]
def casesSuccChunk (Γ Δ : List (FAtom V)) : List (FAtom V × List (FStep V)) → List (FStep V)
  | [] => []
  | z :: zs => z.2 ++ [.struct ⟨z.1 :: Γ, Δ⟩ ⟨z.1 :: Γ, zs.map Prod.fst ++ Δ⟩] ++
      [.cut z.1 ⟨Γ, zs.map Prod.fst ++ Δ⟩]

@[blueprint "uni:cases-succ-f-eq"
  (statement := /-- The closed form of the first-order case split: the accumulator followed by
    the chunks of the suffixes of the list of cases, the longest first. -/)]
theorem casesSuccF_eq (Γ Δ : List (FAtom V)) :
    ∀ (zs : List (FAtom V × List (FStep V))) (π : List (FStep V)),
      casesSuccF Γ Δ zs π = π ++ zs.tails.flatMap (casesSuccChunk Γ Δ)
  | [], π => by simp [casesSuccF, casesSuccChunk]
  | z :: zs, π => by
    rw [casesSuccF, casesSuccF_eq Γ Δ zs]
    simp [casesSuccChunk, List.append_assoc]

@[blueprint "uni:cases-succ-f-map"
  (statement := /-- The first-order case split commutes with the renaming of the
    variables. -/)]
theorem casesSuccF_map {W : Type v} (f : V → W) (Γ Δ : List (FAtom V)) :
    ∀ (zs : List (FAtom V × List (FStep V))) (π : List (FStep V)),
      (casesSuccF Γ Δ zs π).map (FStep.map f) =
        casesSuccF (Γ.map (FAtom.map f)) (Δ.map (FAtom.map f))
          (zs.map fun z => (z.1.map f, z.2.map (FStep.map f))) (π.map (FStep.map f))
  | [], π => rfl
  | z :: zs, π => by
    rw [casesSuccF, casesSuccF_map f Γ Δ zs]
    simp [casesSuccF, FStep.map, FJudgement.map, List.map_map, Function.comp_def]

variable [DecidableEq V]

@[blueprint "uni:cases-succ-gen-eq"
  (statement := /-- The generator of the elimination of a disjunction is the first-order case
    split on the first-order images. -/)]
theorem L.casesSucc.gen_eq (Γ Δ : List (Atom V)) :
    ∀ (zs : List (Atom V × List (FStep V))) (π : List (FStep V)),
      L.casesSucc.gen Γ Δ zs π =
        casesSuccF (Γ.map ofAtom) (Δ.map ofAtom) (zs.map fun z => (ofAtom z.1, z.2)) π
  | [], π => rfl
  | z :: zs, π => by
    have e : L.casesSucc.gen Γ Δ (z :: zs) π = L.casesSucc.gen Γ Δ zs
        (π ++ (z.2 ++ [.struct (ofJ (z.1 :: Γ ⟹ᶜ Δ))
          (ofJ (z.1 :: Γ ⟹ᶜ zs.map Prod.fst ++ Δ))]) ++
          [.cut (ofAtom z.1) (ofJ (Γ ⟹ᶜ zs.map Prod.fst ++ Δ))]) := by
      simp only [L.casesSucc.gen, L.casesSucc.pack]
    rw [e, L.casesSucc.gen_eq Γ Δ zs, List.map_cons, casesSuccF]
    simp only [ofJ, List.map_append, List.map_cons, List.map_map, Function.comp_def]

end CasesSuccF

/-! ### Naturality of the refutation of the factors -/

section Naturality

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

@[blueprint "uni:network-refute-prod-gen-map"
  (statement := /-- The generator of the refutation of the factors of a product of two
    products commutes with the renaming of the variables. -/)]
theorem L.networkRefuteProd.gen_map (f : V → W) (es₁ es₂ : List (Expr V))
    (π : List (FStep V)) :
    (L.networkRefuteProd.gen es₁ es₂ π).map (FStep.map f) =
      L.networkRefuteProd.gen (es₁.map (Expr.rename f)) (es₂.map (Expr.rename f))
        (π.map (FStep.map f)) := by
  erase_simp [L.networkRefuteProd.gen, L.networkRefuteProd.pack, L.networkRefuteMul.gen,
    L.networkRefuteMul.pack, L.networkProdOne.gen, L.networkProdOne.pack, L.prodOne.gen,
    Lists.L.bigUnit.gen, Lists.L.bigUnit.pack, lcert_unfold, L.atomId.gen, L.atomId.pack,
    L.atomIdCtx.gen, L.atomIdCtx.pack, L.networkTt.gen, ofExpr_rename, Expr.rename,
    Expr.renameList_eq_map, id]

end Naturality

/-! ### Certificates of the general statements -/

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

@[blueprint "uni:net-cases-succ-chunk-poly-time"
  (statement := /-- The chunk of the first-order case split is polynomial-time. -/)]
theorem casesSuccChunk_polyTime {Γ Δ : α → List (FAtom W)} (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) :
    PolyTime fun p : α × List (FAtom W × List (FStep W)) =>
      casesSuccChunk (Γ p.1) (Δ p.1) p.2 :=
  PolyTime.listCases (F := fun (p : α × List (FAtom W × List (FStep W))) =>
      casesSuccChunk (Γ p.1) (Δ p.1)) (d := fun _ => [])
    (f := fun p (z : FAtom W × List (FStep W)) zs =>
      z.2 ++ [.struct ⟨z.1 :: Γ p.1, Δ p.1⟩ ⟨z.1 :: Γ p.1, zs.map Prod.fst ++ Δ p.1⟩] ++
        [.cut z.1 ⟨Γ p.1, zs.map Prod.fst ++ Δ p.1⟩])
    (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop) (by fun_prop) (by fun_prop)

/-- The certificate of the first-order case split. -/
@[fun_prop, blueprint "uni:cases-succ-f-poly-time"
  (statement := /-- The first-order case split is polynomial-time. -/)]
theorem casesSuccF_polyTime {Γ Δ : α → List (FAtom W)}
    {zs : α → List (FAtom W × List (FStep W))} {π : α → List (FStep W)} (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) (hzs : PolyTime zs) (hπ : PolyTime π) :
    PolyTime fun x => casesSuccF (Γ x) (Δ x) (zs x) (π x) := by
  have h1 := casesSuccChunk_polyTime hΓ hΔ
  have h : PolyTime fun x => π x ++ (zs x).tails.flatMap (casesSuccChunk (Γ x) (Δ x)) := by
    fun_prop
  exact h.congr fun x => (casesSuccF_eq _ _ _ _).symm

@[blueprint "uni:network-tt-gen-poly-time"
  (statement := /-- The generator of a truth table is polynomial-time in the list of variables
    and the first-order images of the two sides. -/)]
theorem L.networkTt.gen_polyTime {Y : α → List W} {Γ Δ : α → List (Atom W)}
    (hY : PolyTime Y)
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom) :
    PolyTime fun x => L.networkTt.gen (Y x) (Γ x) (Δ x) := by
  lcertL [L.networkTt.gen]

variable [DecidableEq W]

@[blueprint "uni:network-tt-atom-gen-poly-time"
  (statement := /-- The generator of a valid atom is polynomial-time in the list of variables
    and the first-order image of the atom. -/)]
theorem L.networkTtAtom.gen_polyTime {Y : α → List W} {P : α → Atom W} (hY : PolyTime Y)
    (hP : PolyTime fun x => ofAtom (P x)) :
    PolyTime fun x => L.networkTtAtom.gen (Y x) (P x) := by
  simp only [L.networkTtAtom.gen, L.networkTtAtom.pack, L.networkTt.gen, List.map_cons,
    List.map_nil]
  fun_prop

@[blueprint "uni:cases-succ-gen-poly-time"
  (statement := /-- The generator of the elimination of a disjunction is polynomial-time in the
    first-order images of its data. -/)]
theorem L.casesSucc.gen_polyTime {Γ Δ : α → List (Atom W)}
    {zs : α → List (Atom W × List (FStep W))} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hzs : PolyTime fun x => (zs x).map fun z => (ofAtom z.1, z.2)) (hπ : PolyTime π) :
    PolyTime fun x => L.casesSucc.gen (Γ x) (Δ x) (zs x) (π x) := by
  simp only [L.casesSucc.gen_eq]
  fun_prop

@[blueprint "uni:network-prod-one-gen-poly-time"
  (statement := /-- The generator of a product of ones from the atoms is polynomial-time in the
    first-order images of the context and of the entries. -/)]
theorem L.networkProdOne.gen_polyTime {Γ : α → List (Atom W)} {es : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hes : PolyTime fun x => (es x).map ofExpr) :
    PolyTime fun x => L.networkProdOne.gen (Γ x) (es x) := by
  have hΓ' := polyTime_fst (β := FExpr W) hΓ
  have h1 := map_ofExpr_polyTime (F := fun _ _ => (FExpr.const 1 : FExpr W)) hes (by fun_prop)
  have h2 := map_ofExpr_polyTime (F := fun _ e => FAtom.eq e (FExpr.const 1)) hes (by fun_prop)
  have h3 := map_ofExpr_polyTime (F := fun x e => (FAtom.eq e (FExpr.const 1),
    [FStep.ax (FAxiom.symm e (FExpr.const 1))] ++
      [FStep.struct ⟨[FAtom.eq e (FExpr.const 1)], [FAtom.eq (FExpr.const 1) e]⟩
        ⟨[FAtom.eq e (FExpr.const 1)],
          [FAtom.eq (FExpr.const 1) e, FAtom.eq e (FExpr.const 1)]⟩] ++
      ([FStep.ax (FAxiom.symm (FExpr.const 1) e)] ++
        [FStep.struct ⟨[FAtom.eq (FExpr.const 1) e], [FAtom.eq e (FExpr.const 1)]⟩
          ⟨[FAtom.eq (FExpr.const 1) e, FAtom.eq e (FExpr.const 1)],
            [FAtom.eq e (FExpr.const 1)]⟩]) ++
      [FStep.cut (FAtom.eq (FExpr.const 1) e)
        ⟨[FAtom.eq e (FExpr.const 1)], [FAtom.eq e (FExpr.const 1)]⟩] ++
      [FStep.struct ⟨[FAtom.eq e (FExpr.const 1)], [FAtom.eq e (FExpr.const 1)]⟩
        ⟨(Γ x).map ofAtom, [FAtom.eq e (FExpr.const 1)]⟩])) hes (by fun_prop)
  lcertL [L.networkProdOne.gen, L.networkProdOne.pack, L.prodOne.gen, Lists.L.bigUnit.gen,
    Lists.L.bigUnit.pack,
    L.atomId.gen, L.atomId.pack, id]

@[blueprint "uni:network-refute-mul-gen-poly-time"
  (statement := /-- The generator of $1\cdot1\ne0$ is polynomial-time in the first-order
    images of its data. -/)]
theorem L.networkRefuteMul.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    {π π₁ π₂ : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hπ : PolyTime π) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => L.networkRefuteMul.gen (Γ x) (a x) (b x) (π x) (π₁ x) (π₂ x) := by
  lcertL [L.networkRefuteMul.gen]

omit [DecidableEq W] in
/-- The images of the atoms `e = 1` of a list of expressions. -/
@[blueprint "uni:net-map-of-atom-eq-one-poly-time"
  (statement := /-- The first-order images of the atoms $e=\underline1$ of a list are
    polynomial-time in the images of the list. -/)]
theorem map_ofAtom_eq_one_polyTime {es : α → List (Expr W)}
    (hes : PolyTime fun x => (es x).map ofExpr) :
    PolyTime fun x => ((es x).map fun e => Atom.eq e (Expr.const 1)).map ofAtom := by
  simp only [List.map_map, Function.comp_def, ofAtom, ofExpr]
  exact map_ofExpr_polyTime (F := fun _ e => FAtom.eq e (FExpr.const 1)) hes (by fun_prop)

@[blueprint "uni:network-refute-prod-gen-poly-time"
  (statement := /-- The generator of the refutation of the factors of a product of two
    products is polynomial-time in the first-order images of the two lists and the given
    list. -/)]
theorem L.networkRefuteProd.gen_polyTime {es₁ es₂ : α → List (Expr W)}
    {π : α → List (FStep W)}
    (h₁ : PolyTime fun x => (es₁ x).map ofExpr) (h₂ : PolyTime fun x => (es₂ x).map ofExpr)
    (hπ : PolyTime π) :
    PolyTime fun x => L.networkRefuteProd.gen (es₁ x) (es₂ x) (π x) := by
  have h12 : PolyTime fun x => (es₁ x ++ es₂ x).map ofExpr := by
    simp only [List.map_append]; fun_prop
  have hΓ := map_ofAtom_eq_one_polyTime h12
  have p₁ := L.networkProdOne.gen_polyTime hΓ h₁
  have p₂ := L.networkProdOne.gen_polyTime hΓ h₂
  have hp₁ : PolyTime fun x => ofExpr (Expr.prod (es₁ x)) := by
    simp only [ofExpr, ofExprList_eq_map]; fun_prop
  have hp₂ : PolyTime fun x => ofExpr (Expr.prod (es₂ x)) := by
    simp only [ofExpr, ofExprList_eq_map]; fun_prop
  exact L.networkRefuteMul.gen_polyTime hΓ hp₁ hp₂ hπ p₁ p₂

end Certs

/-! ### The refutation of the constraints of a network over `Fin` types -/

section NetworkFin

variable {nU nV nE : ℕ} {N : Network (Fin nU) (Fin nV) (Fin nE)} {w : NetView}

@[blueprint "uni:network-img-vertex-tables"
  (statement := /-- The erased first-order forms of the tables of the vertices of a network
    are the table terms of its view. -/)]
theorem img_vertexTables (hw : NetIs N w) :
    (((enum (Fin nU)).map N.predUExpr ++ (enum (Fin nV)).map N.predVExpr).map
      (Expr.rename sumVal)).map ofExpr =
      (List.range nU).map (predUF w) ++ (List.range nV).map (predVF w) := by
  simp only [List.map_append, List.map_map, Function.comp_def, ofExpr_rename, enum_fin]
  rw [← map_val_finRange nU, ← map_val_finRange nV, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun u _ => img_predUExpr hw u
  · exact List.map_congr_left fun v _ => img_predVExpr hw v

@[blueprint "uni:network-img-wire-tables"
  (statement := /-- The erased first-order forms of the tables of the wires. -/)]
theorem img_wireTables :
    (((enum (Fin nE)).map Network.wireTab).map (Expr.rename sumVal)).map ofExpr =
      (List.range nE).map wireTabF := by
  simp only [List.map_map, Function.comp_def, ofExpr_rename, enum_fin]
  rw [← map_val_finRange nE, List.map_map]
  exact List.map_congr_left fun e _ => img_wireTab e

end NetworkFin

section NetworkCert

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

/-- **The certificate of `network_refute_cert`** for networks over `Fin` types. -/
@[blueprint "uni:network-refute-gen-poly-time"
  (statement := /-- For networks $N(x)$ over $\{0,\dots,n_U(x)-1\}$,
    $\{0,\dots,n_V(x)-1\}$, $\{0,\dots,n_E(x)-1\}$ with views $w(x)$ and lists $\pi(x)$
    whose erasures (the endpoint bits as numbered bits) are $\pi_N(x)$: if $n_U,n_V,n_E,w,
    \pi_N$ are polynomial-time, then the erasure of the generator of the refutation of the
    constraints of $N(x)$ from $\pi(x)$ is polynomial-time. -/)]
theorem L.networkRefute.gen_polyTime {nU nV nE : α → ℕ}
    (N : (x : α) → Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x))) {w : α → NetView}
    (hw : ∀ x, NetIs (N x) (w x)) {π : (x : α) → List (FStep (Fin (nE x) ⊕ Fin (nE x)))}
    {πN : α → List (FStep (ℕ ⊕ ℕ))} (hπ : ∀ x, (π x).map (FStep.map sumVal) = πN x)
    (hU : PolyTime nU) (hV : PolyTime nV) (hE : PolyTime nE) (hwp : PolyTime w)
    (hπp : PolyTime πN) :
    PolyTime fun x => (L.networkRefute.gen (N x) (π x)).map (FStep.map sumVal) := by
  have h₁ : PolyTime fun x => ((((enum (Fin (nU x))).map (N x).predUExpr ++
      (enum (Fin (nV x))).map (N x).predVExpr).map (Expr.rename sumVal)).map ofExpr) :=
    (show PolyTime fun x => (List.range (nU x)).map (predUF (w x)) ++
      (List.range (nV x)).map (predVF (w x)) by fun_prop).congr
      fun x => (img_vertexTables (hw x)).symm
  have h₂ : PolyTime fun x => ((((enum (Fin (nE x))).map Network.wireTab).map
      (Expr.rename sumVal)).map ofExpr) :=
    (show PolyTime fun x => (List.range (nE x)).map wireTabF by fun_prop).congr
      fun x => img_wireTables.symm
  refine (L.networkRefuteProd.gen_polyTime h₁ h₂ hπp).congr fun x => ?_
  rw [L.networkRefute.gen, L.networkRefuteProd.gen_map, hπ]

end NetworkCert

/-! ### The network of a CNF: first-order forms -/

section CNFForms

/-- The number `2 ^ d` from a unary bound `N ≥ 2 ^ d`: the number of `k < N` of at most `d`
binary digits. -/
@[blueprint "uni:network-pow2n"
  (statement := /-- The number of $k<N$ with at most $d$ binary digits; for $2^d\le N$ it is
    $2^d$ (a power of two from a unary bound). -/)]
def pow2N (N d : ℕ) : ℕ := ((List.range N).filter fun k => decide (k.size < d + 1)).length

theorem filter_range_lt (M : ℕ) : ∀ N : ℕ,
    (List.range N).filter (fun k => decide (k < M)) = List.range (min N M)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, filter_range_lt M n]
    by_cases h : n < M
    · rw [min_eq_left h.le, min_eq_left h, List.range_succ]
      simp [h]
    · have h1 : min n M = M := min_eq_right (by omega)
      have h2 : min (n + 1) M = M := min_eq_right (by omega)
      rw [h1, h2]
      simp [h]

@[blueprint "uni:network-pow2n-eq"
  (statement := /-- For $2^d\le N$ the count is $2^d$. -/)]
theorem pow2N_eq {N d : ℕ} (h : 2 ^ d ≤ N) : pow2N N d = 2 ^ d := by
  have e : (List.range N).filter (fun k => decide (k.size < d + 1)) =
      (List.range N).filter (fun k => decide (k < 2 ^ d)) :=
    List.filter_congr fun k _ => by
      simp only [Nat.lt_succ_iff, Nat.size_le]
  rw [pow2N, e, filter_range_lt, min_eq_right h, List.length_range]

/-- The literals of a raw clause. -/
@[blueprint "uni:net-lits-f"
  (statement := /-- The first-order literals of a raw clause. -/)]
def litsF (C : List (ℕ × Bool)) : List (FAtom ℕ) := C.map fun l => FAtom.lit l.1 l.2

/-- The first-order atom of a clause vertex, with a bound `N` on the number of entries. -/
@[blueprint "uni:network-clause-atom-f"
  (statement := /-- The first-order constraint atom of the clause vertex of a raw clause $C$:
    the table of the signed OR on the variables of $C$, with $2^{|C|}$ entries obtained from a
    unary bound $N$. -/)]
def clauseAtomF (N : ℕ) (C : List (ℕ × Bool)) : FAtom ℕ :=
  .eq (.tab (C.map Prod.fst) (clauseValsN (pow2N N C.length) C)) (.const 1)

/-- The first-order generator of a clause vertex. -/
@[blueprint "uni:network-clause-gen-f"
  (statement := /-- The first-order generator of the atom of a clause vertex: the hypothesis
    of the clause, its weakening by the atom, and the first-order case split with one truth
    table per literal. -/)]
def clauseGenF (N : ℕ) (C : List (ℕ × Bool)) : List (FStep ℕ) :=
  casesSuccF [] [clauseAtomF N C]
    (C.map fun l => (FAtom.lit l.1 l.2,
      [.ax (.tt (C.map Prod.fst) [FAtom.lit l.1 l.2] [clauseAtomF N C])]))
    [.hyp ⟨[], litsF C⟩, .struct ⟨[], litsF C⟩ ⟨[], litsF C ++ [clauseAtomF N C]⟩]

/-- The first-order atom of a variable vertex, with a bound `N` on the number of entries. -/
@[blueprint "uni:net-var-atom-b"
  (statement := /-- The first-order atom of a variable vertex with $2^d$ entries from a unary
    bound. -/)]
def varAtomB (N : ℕ) (R : List (List (ℕ × Bool))) (i : ℕ) : FAtom ℕ :=
  varAtomF (pow2N N (occCount R i)) R i

/-- The first-order generator of a variable vertex. -/
@[blueprint "uni:net-var-gen-f"
  (statement := /-- The first-order generator of a variable vertex. -/)]
def varGenF (N : ℕ) (R : List (List (ℕ × Bool))) (i : ℕ) : List (FStep ℕ) :=
  [.ax (.tt [i] [] [varAtomB N R i])]

/-- The variable at the position `p` of the clause `j` of a raw CNF. -/
@[blueprint "uni:net-occ-var-n"
  (statement := /-- The variable at a position of a clause of a raw CNF. -/)]
def occVarN (R : List (List (ℕ × Bool))) (j p : ℕ) : ℕ := ((R.getD j []).getD p (0, false)).1

/-- The first-order atom of a wire whose two ends carry the variable `v`. -/
@[blueprint "uni:net-wire-atom-f"
  (statement := /-- The first-order atom of a wire whose ends carry one variable. -/)]
def wireAtomF (v : ℕ) : FAtom ℕ := .eq (.tab [v, v] [1, 0, 0, 1]) (.const 1)

/-- The first-order generator of a wire. -/
@[blueprint "uni:net-wire-gen-f"
  (statement := /-- The first-order generator of a wire. -/)]
def wireGenF (v : ℕ) : List (FStep ℕ) := [.ax (.tt [v] [] [wireAtomF v])]

/-- The first-order pairs of the renamed constraint atoms and their lists. -/
@[blueprint "uni:network-pairs-f"
  (statement := /-- The first-order renamed constraint atoms of the network of a raw CNF $R$
    on $m$ variables with their lists: the variable vertices $i<m$, the clause vertices, and
    the wires (the occurrences $(j,p)$ in order). -/)]
def pairsF (N : ℕ) (R : List (List (ℕ × Bool))) (m : ℕ) :
    List (FAtom ℕ × List (FStep ℕ)) :=
  (List.range m).map (fun i => (varAtomB N R i, varGenF N R i)) ++
    ((List.range R.length).map (fun j => (clauseAtomF N (R.getD j []),
      clauseGenF N (R.getD j []))) ++
    (List.range R.length).flatMap fun j => (List.range (R.getD j []).length).map fun p =>
      (wireAtomF (occVarN R j p), wireGenF (occVarN R j p)))

/-- The variable of an occurrence code. -/
@[blueprint "uni:net-end-var-n"
  (statement := /-- The variable of an occurrence code of a raw CNF. -/)]
def endVarN (R : List (List (ℕ × Bool))) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ :=
  Sum.elim (fun q => occVarN R q.1 q.2) (fun q => occVarN R q.1 q.2)

/-- The code of an endpoint bit of the network of a CNF: its occurrence as a pair of
numbers. -/
@[blueprint "uni:network-occ-val"
  (statement := /-- The erasure of the endpoint bits $x_e$, $y_e$ of the network of a CNF: the
    occurrence $e=(j,p)$ as a pair of numbers. -/)]
def occVal {m : ℕ} (F : CNF m) : F.Occ ⊕ F.Occ → (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  Sum.map (fun e => ((e.1 : ℕ), (e.2 : ℕ))) (fun e => ((e.1 : ℕ), (e.2 : ℕ)))

end CNFForms

/-! ### Renaming twice -/

section MapMap

variable {V : Type u} {W : Type v} {Z : Type*} (f : V → W) (g : W → Z)

@[blueprint "uni:net--f-expr-map-map"
  (statement := /-- Renaming a first-order expression twice is renaming along the composition. -/)]
theorem FExpr.map_map (e : FExpr V) : (e.map f).map g = e.map (g ∘ f) := by
  induction e with
  | const c => rfl
  | tab xs vals => simp [FExpr.map]
  | neg a ih => simp only [FExpr.map, ih]
  | add a b iha ihb => simp only [FExpr.map, iha, ihb]
  | mul a b iha ihb => simp only [FExpr.map, iha, ihb]
  | sum es ih =>
    simp only [FExpr.map, FExpr.mapList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)
  | prod es ih =>
    simp only [FExpr.map, FExpr.mapList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)

@[blueprint "uni:net--f-atom-map-map"
  (statement := /-- Renaming a first-order atom twice is renaming along the composition. -/)]
theorem FAtom.map_map (P : FAtom V) : (P.map f).map g = P.map (g ∘ f) := by
  cases P <;> simp [FAtom.map, FExpr.map_map]

theorem FStep.map_map (st : FStep V) : (st.map f).map g = st.map (g ∘ f) := by
  have hJ : ∀ J : FJudgement V, (J.map f).map g = J.map (g ∘ f) := fun J => by
    simp [FJudgement.map, List.map_map, Function.comp_def, FAtom.map_map]
  have hl : ∀ l : List (FExpr V), (l.map (FExpr.map f)).map (FExpr.map g) =
      l.map (FExpr.map (g ∘ f)) := fun l => by
    simp [List.map_map, Function.comp_def, FExpr.map_map]
  have ha : ∀ l : List (FAtom V), (l.map (FAtom.map f)).map (FAtom.map g) =
      l.map (FAtom.map (g ∘ f)) := fun l => by
    simp [List.map_map, Function.comp_def, FAtom.map_map]
  cases st with
  | hyp J => simp only [FStep.map, hJ]
  | struct J₀ J => simp only [FStep.map, hJ]
  | cut P J => simp only [FStep.map, hJ, FAtom.map_map]
  | ax a =>
    cases a <;> simp only [FStep.map, FAxiom.map, FExpr.map_map, hl, ha, List.map_map]

end MapMap

/-! ### The network of a CNF: image equations -/

section CNFImages

variable {m : ℕ} {F : CNF m} {R : List (List (ℕ × Bool))}

@[blueprint "uni:net-get-d-eq-of-raw"
  (statement := /-- The raw clause $j$ is the clause $j$ with the variables as numbers. -/)]
theorem getD_eq_of_raw (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (j : Fin F.length) : R.getD j [] = (F.get j).map fun l => ((l.1 : ℕ), l.2) := by
  rw [← hR]
  simp [List.getD_eq_getElem?_getD]

@[blueprint "uni:net-length-of-raw"
  (statement := /-- A CNF and its raw form have the same number of clauses. -/)]
theorem length_of_raw (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) :
    F.length = R.length := by
  rw [← hR, List.length_map]

theorem getD_mem_of_raw (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (j : Fin F.length) : R.getD j [] ∈ R := by
  have hj : (j : ℕ) < R.length := (length_of_raw hR) ▸ j.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

@[blueprint "uni:network-img-var-gen"
  (statement := /-- The erasure of the generator of a variable vertex is its first-order
    generator. -/)]
theorem img_varGen (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) {N : ℕ}
    (i : Fin m) (hN : 2 ^ occCount R i ≤ N) :
    (L.networkVarAtom.gen F i).map (FStep.map Fin.val) = varGenF N R i := by
  have h := img_varAtom_cnf F hR i (pow2N_eq hN)
  have e : L.networkVarAtom.gen F i = [.ax (.tt [i] []
      [ofAtom ((Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename (endVar F))])] := rfl
  rw [e]
  simp only [List.map_cons, List.map_nil, FStep.map, FAxiom.map, h, varGenF, varAtomB]

@[blueprint "uni:network-img-wire-atom"
  (statement := /-- The erasure of the renamed atom of the wire at the occurrence $(j,p)$ of a
    CNF is the first-order atom of a wire on the variable at $(j,p)$ of the raw CNF. -/)]
theorem img_wireAtom (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (e : F.Occ) :
    (ofAtom ((Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F))).map Fin.val =
      wireAtomF (occVarN R e.1 e.2) := by
  subst hR
  simp [Atom.rename, ofAtom, ofExpr_rename, ofExpr_wireTab, FAtom.map, FExpr.map, endVar,
    occLit_val, wireAtomF, occVarN, ofExpr, Expr.rename]

@[blueprint "uni:network-img-wire-gen"
  (statement := /-- The erasure of the generator of a wire is its first-order generator. -/)]
theorem img_wireGen (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (e : F.Occ) :
    (L.networkWireAtom.gen F e).map (FStep.map Fin.val) = wireGenF (occVarN R e.1 e.2) := by
  have e1 : L.networkWireAtom.gen F e = [.ax (.tt [(F.occLit e).1] []
      [ofAtom ((Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F))])] := rfl
  have hv : ((F.occLit e).1 : ℕ) = occVarN R e.1 e.2 := by
    subst hR
    rw [occLit_val]
    rfl
  rw [e1]
  simp only [List.map_cons, List.map_nil, FStep.map, FAxiom.map, img_wireAtom hR e, wireGenF,
    hv]

@[blueprint "uni:network-img-clause-atom"
  (statement := /-- The erasure of the renamed atom of the clause vertex $j$ is the
    first-order atom of the raw clause $R_j$. -/)]
theorem img_clauseAtom (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (j : Fin F.length) {N : ℕ} (hN : 2 ^ (R.getD j []).length ≤ N) :
    (ofAtom ((Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F))).map Fin.val =
      clauseAtomF N (R.getD j []) := by
  have h := img_predVExpr_cnf F hR j
  simp only [Atom.rename, ofAtom, FAtom.map, h, clauseAtomF, pow2N_eq hN]
  rfl

@[blueprint "uni:net-img-vars-v"
  (statement := /-- The erased variables of the bits at a clause vertex are the variables of
    the raw clause. -/)]
theorem img_varsV (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (j : Fin F.length) :
    ((F.toNetwork.varsV j).map (endVar F)).map Fin.val = (R.getD j []).map Prod.fst := by
  rw [getD_eq_of_raw hR j, varsV_toNetwork, List.map_map, List.map_map, List.map_map,
    ← map_finRange_getElem (F.get j)]
  rfl

@[blueprint "uni:network-img-clause-gen"
  (statement := /-- The erasure of the generator of the clause vertex $j$ is the first-order
    generator of the raw clause $R_j$. -/)]
theorem img_clauseGen (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (j : Fin F.length) {N : ℕ} (hN : 2 ^ (R.getD j []).length ≤ N) :
    (L.networkClauseAtom.gen F j).map (FStep.map Fin.val) = clauseGenF N (R.getD j []) := by
  have hP := img_clauseAtom hR j hN
  have hY := img_varsV hR j
  have hC := getD_eq_of_raw hR j
  simp only [L.networkClauseAtom.gen, L.networkClauseAtom.cases, L.clauseAtom,
    L.casesSucc.gen_eq, casesSuccF_map, clauseGenF, L.networkTt.gen, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, FStep.map, FAxiom.map, FJudgement.map,
    ofJ, clauseJ, CertFO.ofAtom.eq_1, CertFO.FAtom.map.eq_1, hP, hY, List.map_append, litsF,
    hC]

@[blueprint "uni:network-img-pairs"
  (statement := /-- The erasure of the renamed constraint atoms of the network of a CNF with
    their lists is the first-order list of pairs of the raw CNF, given a unary bound $N$ on
    the numbers of entries of the tables. -/)]
theorem img_pairs (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) {N : ℕ}
    (hNC : ∀ C ∈ R, 2 ^ C.length ≤ N) (hNV : ∀ i < m, 2 ^ occCount R i ≤ N) :
    (L.networkCnfAtom.pairs F).map (fun z => ((ofAtom z.1).map Fin.val,
      z.2.map (FStep.map Fin.val))) = pairsF N R m := by
  have hlen := length_of_raw hR
  simp only [L.networkCnfAtom.pairs, pairsF, List.map_append, List.map_map, Function.comp_def,
    enum_fin, enum_sigma, List.map_flatMap]
  congr 1
  · rw [← map_val_finRange m, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, img_varGen hR i (hNV i i.2),
      img_varAtom_cnf F hR i (pow2N_eq (hNV i i.2)), varAtomB]
  congr 1
  · rw [← hlen, ← map_val_finRange F.length, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    have hN := hNC _ (getD_mem_of_raw hR j)
    simp only [Function.comp_apply, img_clauseAtom hR j hN, img_clauseGen hR j hN]
  · rw [← hlen, ← map_val_finRange F.length, List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    rw [getD_eq_of_raw hR j, List.length_map, ← map_val_finRange, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, img_wireAtom hR ⟨j, p⟩, img_wireGen hR ⟨j, p⟩]

@[blueprint "uni:net-val-end-var"
  (statement := /-- The variable of an endpoint bit, as a number, is the variable of its
    occurrence code. -/)]
theorem val_endVar (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (b : F.Occ ⊕ F.Occ) : ((endVar F b : Fin m) : ℕ) = endVarN R (occVal F b) := by
  subst hR
  rcases b with e | e <;>
    simp [endVar, endVarN, occVal, occVarN, occLit_val]

@[blueprint "uni:network-img-cnf-of-network"
  (statement := /-- The erasure of the generator of the passage from the network to the CNF:
    the first-order cut of the list of pairs of the raw CNF, after the erased given list
    renamed along the variable of each occurrence code. -/)]
theorem img_cnfOfNetwork (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    {N : ℕ} (hNC : ∀ C ∈ R, 2 ^ C.length ≤ N) (hNV : ∀ i < m, 2 ^ occCount R i ≤ N)
    (π : List (FStep (F.Occ ⊕ F.Occ))) :
    (L.cnfOfNetwork.gen F π).map (FStep.map Fin.val) =
      cutListF [] [] (pairsF N R m) ((π.map (FStep.map (occVal F))).map
        (FStep.map (endVarN R))) := by
  rw [L.cnfOfNetwork.gen, L.cutList.gen_eq, cutListF_map, L.renameClosed.gen, L.rename.gen_eq]
  simp only [List.map_nil, List.map_map, Function.comp_def]
  rw [← img_pairs hR hNC hNV]
  simp only [Function.comp_def, FStep.map_map, val_endVar hR]

end CNFImages

/-! ### The network of a CNF: certificates -/

section CNFCerts

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:network-pow2n-poly-time"
  (statement := /-- The power of two from a unary bound is polynomial-time. -/)]
theorem pow2N_polyTime {N d : α → ℕ} (hN : PolyTime N) (hd : PolyTime d) :
    PolyTime fun x => pow2N (N x) (d x) := by
  have hs : PolyTime fun q : α × ℕ => decide (((q.2 : ℤ)).natAbs.size < d q.1 + 1) := by
    fun_prop
  have hs' : PolyTime fun q : α × ℕ => decide (q.2.size < d q.1 + 1) :=
    hs.congr fun q => by simp
  unfold pow2N
  have := PolyTime.filter (p := fun x k => decide (k.size < d x + 1)) hs'
    (by fun_prop : PolyTime fun x => List.range (N x))
  fun_prop

@[fun_prop] theorem clauseAtomF_polyTime {N : α → ℕ} {C : α → List (ℕ × Bool)}
    (hN : PolyTime N) (hC : PolyTime C) : PolyTime fun x => clauseAtomF (N x) (C x) := by
  unfold clauseAtomF
  fun_prop

@[fun_prop, blueprint "uni:network-clause-gen-f-poly-time"
  (statement := /-- The first-order generator of a clause vertex is polynomial-time in the
    unary bound and the raw clause. -/)]
theorem clauseGenF_polyTime {N : α → ℕ} {C : α → List (ℕ × Bool)}
    (hN : PolyTime N) (hC : PolyTime C) : PolyTime fun x => clauseGenF (N x) (C x) := by
  unfold clauseGenF litsF
  fun_prop

@[fun_prop] theorem varAtomB_polyTime {N : α → ℕ} {R : α → List (List (ℕ × Bool))}
    {i : α → ℕ} (hN : PolyTime N) (hR : PolyTime R) (hi : PolyTime i) :
    PolyTime fun x => varAtomB (N x) (R x) (i x) := by
  unfold varAtomB
  fun_prop

@[fun_prop] theorem varGenF_polyTime {N : α → ℕ} {R : α → List (List (ℕ × Bool))}
    {i : α → ℕ} (hN : PolyTime N) (hR : PolyTime R) (hi : PolyTime i) :
    PolyTime fun x => varGenF (N x) (R x) (i x) := by
  unfold varGenF
  fun_prop

@[fun_prop] theorem occVarN_polyTime {R : α → List (List (ℕ × Bool))} {j p : α → ℕ}
    (hR : PolyTime R) (hj : PolyTime j) (hp : PolyTime p) :
    PolyTime fun x => occVarN (R x) (j x) (p x) := by
  unfold occVarN
  fun_prop

@[fun_prop] theorem wireAtomF_polyTime {v : α → ℕ} (hv : PolyTime v) :
    PolyTime fun x => wireAtomF (v x) := by
  unfold wireAtomF
  fun_prop

@[fun_prop] theorem wireGenF_polyTime {v : α → ℕ} (hv : PolyTime v) :
    PolyTime fun x => wireGenF (v x) := by
  unfold wireGenF
  fun_prop

@[fun_prop, blueprint "uni:network-pairs-f-poly-time"
  (statement := /-- The first-order pairs of the network of a raw CNF are polynomial-time in
    the unary bound, the raw CNF and the number of variables. -/)]
theorem pairsF_polyTime {N : α → ℕ} {R : α → List (List (ℕ × Bool))} {m : α → ℕ}
    (hN : PolyTime N) (hR : PolyTime R) (hm : PolyTime m) :
    PolyTime fun x => pairsF (N x) (R x) (m x) := by
  unfold pairsF
  fun_prop

@[blueprint "uni:net-end-var-n-poly-time"
  (statement := /-- The variable of an occurrence code is polynomial-time in the raw CNF and
    the code. -/)]
theorem endVarN_polyTime {R : α → List (List (ℕ × Bool))} (hR : PolyTime R) :
    PolyTime fun q : α × ((ℕ × ℕ) ⊕ (ℕ × ℕ)) => endVarN (R q.1) q.2 :=
  PolyTime.sumSplit (F := fun x b => endVarN (R x) b)
    (by simp only [endVarN, Sum.elim_inl]; fun_prop)
    (by simp only [endVarN, Sum.elim_inr]; fun_prop)

variable {m : α → ℕ} {F : (x : α) → CNF (m x)} {R : α → List (List (ℕ × Bool))}

@[blueprint "uni:network-var-atom-gen-poly-time"
  (statement := /-- The erasure of the generator of the variable vertex $i(x)$ of a CNF
    $F(x)$ is polynomial-time in the raw CNF, the number of the variable and a unary bound
    $N\ge2^d$ ($d$ the number of occurrences of the variable). -/)]
theorem L.networkVarAtom.gen_polyTime
    (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x)
    {i : (x : α) → Fin (m x)} {iN N : α → ℕ} (hi : ∀ x, (i x : ℕ) = iN x)
    (hN : ∀ x, 2 ^ occCount (R x) (iN x) ≤ N x) (hRp : PolyTime R) (hip : PolyTime iN)
    (hNp : PolyTime N) :
    PolyTime fun x => (L.networkVarAtom.gen (F x) (i x)).map (FStep.map Fin.val) :=
  (show PolyTime fun x => varGenF (N x) (R x) (iN x) by fun_prop).congr fun x => by
    rw [img_varGen (N := N x) (hR x) (i x) (by rw [hi]; exact hN x), hi]

@[blueprint "uni:network-wire-atom-gen-poly-time"
  (statement := /-- The erasure of the generator of the wire at the occurrence
    $(j(x),p(x))$ of a CNF is polynomial-time in the raw CNF and the two numbers. -/)]
theorem L.networkWireAtom.gen_polyTime
    (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x)
    {e : (x : α) → (F x).Occ} {jN pN : α → ℕ} (hj : ∀ x, ((e x).1 : ℕ) = jN x)
    (hp : ∀ x, ((e x).2 : ℕ) = pN x) (hRp : PolyTime R) (hjp : PolyTime jN)
    (hpp : PolyTime pN) :
    PolyTime fun x => (L.networkWireAtom.gen (F x) (e x)).map (FStep.map Fin.val) :=
  (show PolyTime fun x => wireGenF (occVarN (R x) (jN x) (pN x)) by fun_prop).congr
    fun x => by rw [img_wireGen (hR x) (e x), hj, hp]

@[blueprint "uni:network-clause-atom-gen-poly-time"
  (statement := /-- The erasure of the generator of the clause vertex $j(x)$ of a CNF is
    polynomial-time in the raw CNF, the number of the clause and a unary bound
    $N\ge2^{|C|}$ for the clause $C$. -/)]
theorem L.networkClauseAtom.gen_polyTime
    (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x)
    {j : (x : α) → Fin (F x).length} {jN N : α → ℕ} (hj : ∀ x, (j x : ℕ) = jN x)
    (hN : ∀ x, 2 ^ ((R x).getD (jN x) []).length ≤ N x) (hRp : PolyTime R)
    (hjp : PolyTime jN) (hNp : PolyTime N) :
    PolyTime fun x => (L.networkClauseAtom.gen (F x) (j x)).map (FStep.map Fin.val) :=
  (show PolyTime fun x => clauseGenF (N x) ((R x).getD (jN x) []) by fun_prop).congr
    fun x => by rw [img_clauseGen (N := N x) (hR x) (j x) (by rw [hj]; exact hN x), hj]

@[blueprint "uni:network-cnf-atom-pairs-poly-time"
  (statement := /-- The erasure of the renamed constraint atoms of the network of a CNF with
    their lists is polynomial-time in the raw CNF, the number of variables and a unary bound
    $N$ on the numbers of entries of the tables. -/)]
theorem L.networkCnfAtom.pairs_polyTime
    (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x) {N : α → ℕ}
    (hNC : ∀ x, ∀ C ∈ R x, 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < m x, 2 ^ occCount (R x) i ≤ N x) (hm : PolyTime m) (hRp : PolyTime R)
    (hNp : PolyTime N) :
    PolyTime fun x => (L.networkCnfAtom.pairs (F x)).map (fun z => ((ofAtom z.1).map Fin.val,
      z.2.map (FStep.map Fin.val))) :=
  (show PolyTime fun x => pairsF (N x) (R x) (m x) by fun_prop).congr fun x =>
    (img_pairs (hR x) (hNC x) (hNV x)).symm

/-- **The certificate of `cnf_of_network_cert`**: the entry of the certificate layer from the
input formula. -/
@[blueprint "uni:cnf-of-network-gen-poly-time"
  (statement := /-- For every constant $k$: let $F(x)$ be CNFs on $m(x)$ variables with raw
    clauses $R(x)$ (the variables as numbers), $N(x)$ a unary bound with $2^{|C|}\le N(x)$ for
    every clause $C$ and $2^d\le N(x)$ for the number $d$ of occurrences of every variable, and
    $\pi(x)$ lists over the endpoint bits whose erasures $\pi_N(x)$ (the occurrences as pairs of
    numbers) have operation depth at most $k$. If $m,R,N,\pi_N$ are polynomial-time, then the
    erasure of the generator of the passage from the network to the CNF is
    polynomial-time. -/)]
theorem L.cnfOfNetwork.gen_polyTime (k : ℕ)
    (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x) {N : α → ℕ}
    (hNC : ∀ x, ∀ C ∈ R x, 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < m x, 2 ^ occCount (R x) i ≤ N x)
    {π : (x : α) → List (FStep ((F x).Occ ⊕ (F x).Occ))}
    {πN : α → List (FStep ((ℕ × ℕ) ⊕ (ℕ × ℕ)))}
    (hπ : ∀ x, (π x).map (FStep.map (occVal (F x))) = πN x)
    (hk : ∀ x, FCert.depth (πN x) ≤ k) (hm : PolyTime m) (hRp : PolyTime R)
    (hNp : PolyTime N) (hπp : PolyTime πN) :
    PolyTime fun x => (L.cnfOfNetwork.gen (F x) (π x)).map (FStep.map Fin.val) := by
  have hr := L.rename.gen_polyTime k (θ := fun x => endVarN (R x)) (endVarN_polyTime hRp)
    hπp hk
  have h : PolyTime fun x => cutListF [] [] (pairsF (N x) (R x) (m x))
      (L.rename.gen (endVarN (R x)) (πN x)) := by fun_prop
  refine h.congr fun x => ?_
  rw [img_cnfOfNetwork (hR x) (hNC x) (hNV x), hπ, L.rename.gen_eq]

end CNFCerts

end Certified

end TC0SubExp
