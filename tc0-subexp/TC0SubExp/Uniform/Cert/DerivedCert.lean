import TC0SubExp.Uniform.Cert.Derived
import TC0SubExp.Uniform.Pilot.CertFOModel

/-!
# Certificates of the generators of the derived rules (stage U5, pilot P1)

The generators of `Uniform/Cert/Derived.lean` are polynomial-time functions of first-order data
in every `PolyTimeCertFOModel`. The library data enter through their first-order images:
an expression `a x` through `PolyTime fun x => ofExpr (a x)`, a context `Γ x` through
`PolyTime fun x => (Γ x).map ofAtom`, a family indexed by numbers through the images of its
entries as a function of the pair (datum, index).

* The only recursion is the cut of a list. Its generator is bridged once to a recursion on
  first-order data (`L.cutList.gen_eq`: `cutListF` on the images), whose closed form is a
  concatenation over the suffixes of the list (`cutListF_eq`); `cutListF_polyTime` follows by
  `fun_prop`. `chain_list` is a concatenation (`L.chainList.gen_eq`).
* Every other certificate is one call of `lcert [X.gen, X.pack]`: unfold the generator and its
  pack, the generators of the tool layer and the first-order images of the data
  (`ofJ`, `ofAtom`, `ofExpr`, `ofAxiom` on constructors are definitional), then `fun_prop`.
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

universe u

/-! ### The cut of a list on first-order data -/

section CutListF

variable {V : Type u}

/-- The generator of the cut of a list on first-order data: the recursion of
`L.cutList.pack` with the atoms and judgements in first-order form. -/
@[blueprint "uni:cutlist-f"
  (statement := /-- The generator of the cut of a list on first-order data: for a pair
    $(P,\pi)$ in front of the list $z$ and the accumulator $\rho$, continue with $z$ and
    $\pi$, the structural step from $\Gamma\Rightarrow P$ to $z,\Gamma\Rightarrow P,\Delta$,
    $\rho$, and the cut on $P$ with conclusion $z,\Gamma\Rightarrow\Delta$. -/)]
def cutListF (Γ Δ : List (FAtom V)) :
    List (FAtom V × List (FStep V)) → List (FStep V) → List (FStep V)
  | [], π => π
  | z :: zs, π => cutListF Γ Δ zs
      ((z.2 ++ [.struct ⟨Γ, [z.1]⟩ ⟨zs.map Prod.fst ++ Γ, z.1 :: Δ⟩]) ++ π ++
        [.cut z.1 ⟨zs.map Prod.fst ++ Γ, Δ⟩])

/-- The chunk of `cutListF` before the main list, at a suffix of the list of pairs. -/
def cutListPre (Γ Δ : List (FAtom V)) : List (FAtom V × List (FStep V)) → List (FStep V)
  | [] => []
  | z :: zs => z.2 ++ [.struct ⟨Γ, [z.1]⟩ ⟨zs.map Prod.fst ++ Γ, z.1 :: Δ⟩]

/-- The chunk of `cutListF` after the main list, at a suffix of the list of pairs. -/
def cutListPost (Γ Δ : List (FAtom V)) : List (FAtom V × List (FStep V)) → List (FStep V)
  | [] => []
  | z :: zs => [.cut z.1 ⟨zs.map Prod.fst ++ Γ, Δ⟩]

/-- The closed form of `cutListF`: the chunks before the main list over the suffixes, the
shortest first, the main list, and the cuts over the suffixes, the longest first. -/
theorem cutListF_eq (Γ Δ : List (FAtom V)) :
    ∀ (zs : List (FAtom V × List (FStep V))) (π : List (FStep V)),
      cutListF Γ Δ zs π =
        zs.tails.reverse.flatMap (cutListPre Γ Δ) ++ π ++ zs.tails.flatMap (cutListPost Γ Δ)
  | [], π => by simp [cutListF, cutListPre, cutListPost]
  | z :: zs, π => by
    rw [cutListF, cutListF_eq Γ Δ zs]
    simp [cutListPre, cutListPost, List.append_assoc]

variable [DecidableEq V]

/-- The bridge: the generator of the cut of a list is `cutListF` on the first-order images. -/
theorem L.cutList.gen_eq (Γ Δ : List (Atom V)) :
    ∀ (zs : List (Atom V × List (FStep V))) (π : List (FStep V)),
      L.cutList.gen Γ Δ zs π =
        cutListF (Γ.map ofAtom) (Δ.map ofAtom) (zs.map fun z => (ofAtom z.1, z.2)) π
  | [], π => rfl
  | z :: zs, π => by
    have e : L.cutList.gen Γ Δ (z :: zs) π = L.cutList.gen Γ Δ zs
        ((z.2 ++ [.struct (ofJ (Γ ⟹ᶜ [z.1])) (ofJ (zs.map Prod.fst ++ Γ ⟹ᶜ z.1 :: Δ))]) ++ π ++
          [.cut (ofAtom z.1) (ofJ (zs.map Prod.fst ++ Γ ⟹ᶜ Δ))]) := by
      simp only [L.cutList.gen, L.cutList.pack]
    rw [e, L.cutList.gen_eq Γ Δ zs, List.map_cons, cutListF]
    simp only [ofJ, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def]

omit [DecidableEq V] in
/-- The pairs of a list congruence: the atoms `a j = b j` with the lists `π j`. -/
theorem zip_zipWith_map {ι : Type*} (l : List ι) (a b : ι → Expr V) (π : ι → List (FStep V)) :
    (List.zipWith Atom.eq (l.map a) (l.map b)).zip (l.map π) =
      l.map fun j => (Atom.eq (a j) (b j), π j) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons, ih]

end CutListF

/-! ### Certificates -/

section CertsF

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

theorem cutListPre_polyTime {Γ Δ : α → List (FAtom W)} (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun p : α × List (FAtom W × List (FStep W)) => cutListPre (Γ p.1) (Δ p.1) p.2 :=
  PolyTime.listCases (F := fun (p : α × List (FAtom W × List (FStep W))) =>
      cutListPre (Γ p.1) (Δ p.1)) (d := fun _ => [])
    (f := fun p (z : FAtom W × List (FStep W)) zs =>
      z.2 ++ [.struct ⟨Γ p.1, [z.1]⟩ ⟨zs.map Prod.fst ++ Γ p.1, z.1 :: Δ p.1⟩])
    (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop) (by fun_prop) (by fun_prop)

theorem cutListPost_polyTime {Γ Δ : α → List (FAtom W)} (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun p : α × List (FAtom W × List (FStep W)) => cutListPost (Γ p.1) (Δ p.1) p.2 :=
  PolyTime.listCases (F := fun (p : α × List (FAtom W × List (FStep W))) =>
      cutListPost (Γ p.1) (Δ p.1)) (d := fun _ => [])
    (f := fun p (z : FAtom W × List (FStep W)) zs => [.cut z.1 ⟨zs.map Prod.fst ++ Γ p.1, Δ p.1⟩])
    (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop) (by fun_prop) (by fun_prop)

/-- The certificate of the cut of a list on first-order data. -/
@[fun_prop, blueprint "uni:cutlist-f-poly-time"
  (statement := /-- The generator of the cut of a list on first-order data is
    polynomial-time. -/)]
theorem cutListF_polyTime {Γ Δ : α → List (FAtom W)} {zs : α → List (FAtom W × List (FStep W))}
    {π : α → List (FStep W)} (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hzs : PolyTime zs)
    (hπ : PolyTime π) : PolyTime fun x => cutListF (Γ x) (Δ x) (zs x) (π x) := by
  have h1 := cutListPre_polyTime hΓ hΔ
  have h2 := cutListPost_polyTime hΓ hΔ
  have h : PolyTime fun x => (zs x).tails.reverse.flatMap (cutListPre (Γ x) (Δ x)) ++ π x ++
      (zs x).tails.flatMap (cutListPost (Γ x) (Δ x)) := by fun_prop
  exact h.congr fun x => (cutListF_eq _ _ _ _).symm

end CertsF

/-- `lcert [X.gen, X.pack]` proves the certificate of a generator of `Uniform/Cert/Derived`:
it unfolds the generator and its pack, the generators of the tool layer (modus ponens for an
axiom, modus ponens, the bridge of the cut of a list) and the first-order images of the data,
and closes the goal by `fun_prop`. -/
macro "lcert" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ts,*, L.axMp.gen, L.axMp.pack, L.mpList.gen, L.mpList.pack,
      L.axCtx.gen, L.axCtx.pack, L.cutList.gen_eq, ofJ, ofAtom, ofExpr, ofAxiom,
      ofExprList_eq_map, List.map_cons, List.map_nil, List.map_append, List.map_map,
      Function.comp_def, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right,
      List.nil_append, zip_zipWith_map]; fun_prop))

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-! #### The tool layer -/

@[blueprint "uni:chainlist-gen-poly-time"
  (statement := /-- The generator of the chain rule for a list is polynomial-time in the lists
    of the family and the main list. -/)]
theorem L.chainList.gen_polyTime {J : α → Judgement W}
    {zs : α → List (Judgement W × List (FStep W))} {π : α → List (FStep W)}
    (hzs : PolyTime fun x => (zs x).map Prod.snd) (hπ : PolyTime π) :
    PolyTime fun x => L.chainList.gen (J x) (zs x) (π x) := by
  have h : PolyTime fun x => ((zs x).map Prod.snd).flatMap id ++ π x := by fun_prop
  refine h.congr fun x => ?_
  rw [L.chainList.gen_eq, List.flatMap_map]
  rfl

@[blueprint "uni:cutlist-gen-poly-time"
  (statement := /-- The generator of the cut of a list is polynomial-time in the first-order
    images of its data. -/)]
theorem L.cutList.gen_polyTime {Γ Δ : α → List (Atom W)}
    {zs : α → List (Atom W × List (FStep W))} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hzs : PolyTime fun x => (zs x).map fun z => (ofAtom z.1, z.2)) (hπ : PolyTime π) :
    PolyTime fun x => L.cutList.gen (Γ x) (Δ x) (zs x) (π x) := by
  simp only [L.cutList.gen_eq]; fun_prop

@[blueprint "uni:mplist-gen-poly-time"
  (statement := /-- The generator of modus ponens is polynomial-time in the first-order images
    of its data. -/)]
theorem L.mpList.gen_polyTime {Γ Δ : α → List (Atom W)}
    {zs : α → List (Atom W × List (FStep W))} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hzs : PolyTime fun x => (zs x).map fun z => (ofAtom z.1, z.2)) (hπ : PolyTime π) :
    PolyTime fun x => L.mpList.gen (Γ x) (Δ x) (zs x) (π x) := by
  have h : PolyTime fun x => cutListF ((Γ x).map ofAtom) ((Δ x).map ofAtom)
      ((zs x).map fun z => (ofAtom z.1, z.2))
      (π x ++ [.struct ⟨((zs x).map fun z => (ofAtom z.1, z.2)).map Prod.fst, (Δ x).map ofAtom⟩
        ⟨((zs x).map fun z => (ofAtom z.1, z.2)).map Prod.fst ++ (Γ x).map ofAtom,
          (Δ x).map ofAtom⟩]) := by fun_prop
  refine h.congr fun x => ?_
  simp only [L.mpList.gen, L.mpList.pack, L.cutList.gen_eq, ofJ, List.map_map, List.map_append,
    Function.comp_def]

@[blueprint "uni:axmp-gen-poly-time"
  (statement := /-- The generator of modus ponens for an axiom is polynomial-time in the
    first-order images of its data. -/)]
theorem L.axMp.gen_polyTime {a : α → Axiom W} {Γ Δ : α → List (Atom W)}
    {zs : α → List (Atom W × List (FStep W))} (ha : PolyTime fun x => ofAxiom (a x))
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hzs : PolyTime fun x => (zs x).map fun z => (ofAtom z.1, z.2)) :
    PolyTime fun x => L.axMp.gen (a x) (Γ x) (Δ x) (zs x) :=
  L.mpList.gen_polyTime (π := fun x => [.ax (ofAxiom (a x))]) hΓ hΔ hzs (by fun_prop)

@[blueprint "uni:axctx-gen-poly-time"
  (statement := /-- The generator of an axiom under a context is polynomial-time in the
    first-order images of its data. -/)]
theorem L.axCtx.gen_polyTime {a : α → Axiom W} {Γ Δ : α → List (Atom W)}
    (ha : PolyTime fun x => ofAxiom (a x)) (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hΔ : PolyTime fun x => (Δ x).map ofAtom) :
    PolyTime fun x => L.axCtx.gen (a x) (Γ x) (Δ x) :=
  (L.axMp.gen_polyTime (zs := fun _ => []) ha hΓ hΔ (by fun_prop)).congr fun _ => rfl

/-! #### Equality -/

@[blueprint "uni:eqrefl-gen-poly-time"
  (statement := /-- The generator of reflexivity is polynomial-time in the first-order images
    of its data. -/)]
theorem L.eqRefl.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.eqRefl.gen (Γ x) (a x) := by
  lcert [L.eqRefl.gen, L.eqRefl.pack]

@[blueprint "uni:eqsymm-gen-poly-time"
  (statement := /-- The generator of symmetry is polynomial-time in the first-order images
    of its data. -/)]
theorem L.eqSymm.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    {π : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hπ : PolyTime π) :
    PolyTime fun x => L.eqSymm.gen (Γ x) (a x) (b x) (π x) := by
  lcert [L.eqSymm.gen, L.eqSymm.pack]

@[blueprint "uni:eqtrans-gen-poly-time"
  (statement := /-- The generator of transitivity is polynomial-time in the first-order images
    of its data. -/)]
theorem L.eqTrans.gen_polyTime {Γ : α → List (Atom W)} {a b d : α → Expr W}
    {π₁ π₂ : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hd : PolyTime fun x => ofExpr (d x)) (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.eqTrans.gen (Γ x) (a x) (b x) (d x) (π₁ x) (π₂ x) := by
  lcert [L.eqTrans.gen, L.eqTrans.pack]

@[blueprint "uni:congrneg-gen-poly-time"
  (statement := /-- The generator of congruence for negation is polynomial-time in the
    first-order images of its data. -/)]
theorem L.congrNeg.gen_polyTime {Γ : α → List (Atom W)} {a a' : α → Expr W}
    {π : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (ha' : PolyTime fun x => ofExpr (a' x))
    (hπ : PolyTime π) :
    PolyTime fun x => L.congrNeg.gen (Γ x) (a x) (a' x) (π x) := by
  lcert [L.congrNeg.gen, L.congrNeg.pack]

@[blueprint "uni:congradd-gen-poly-time"
  (statement := /-- The generator of congruence for sums is polynomial-time in the
    first-order images of its data. -/)]
theorem L.congrAdd.gen_polyTime {Γ : α → List (Atom W)} {a a' b b' : α → Expr W}
    {π₁ π₂ : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (ha' : PolyTime fun x => ofExpr (a' x))
    (hb : PolyTime fun x => ofExpr (b x)) (hb' : PolyTime fun x => ofExpr (b' x))
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.congrAdd.gen (Γ x) (a x) (a' x) (b x) (b' x) (π₁ x) (π₂ x) := by
  lcert [L.congrAdd.gen, L.congrAdd.pack]

@[blueprint "uni:congrmul-gen-poly-time"
  (statement := /-- The generator of congruence for products is polynomial-time in the
    first-order images of its data. -/)]
theorem L.congrMul.gen_polyTime {Γ : α → List (Atom W)} {a a' b b' : α → Expr W}
    {π₁ π₂ : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (ha' : PolyTime fun x => ofExpr (a' x))
    (hb : PolyTime fun x => ofExpr (b x)) (hb' : PolyTime fun x => ofExpr (b' x))
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.congrMul.gen (Γ x) (a x) (a' x) (b x) (b' x) (π₁ x) (π₂ x) := by
  lcert [L.congrMul.gen, L.congrMul.pack]

@[blueprint "uni:congrsum-gen-poly-time"
  (statement := /-- The generator of congruence of iterated sums is polynomial-time in the
    index list and the first-order images of the entries and of their lists, as functions of
    the datum and the index. -/)]
theorem L.congrSumMap.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ}
    {a b : α → ℕ → Expr W} {π : α → ℕ → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => L.congrSumMap.gen (Γ x) (l x) (a x) (b x) (π x) := by
  lcert [L.congrSumMap.gen, L.congrSumMap.pack]

@[blueprint "uni:congrprod-gen-poly-time"
  (statement := /-- The generator of congruence of iterated products is polynomial-time in the
    index list and the first-order images of the entries and of their lists. -/)]
theorem L.congrProdMap.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ}
    {a b : α → ℕ → Expr W} {π : α → ℕ → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => L.congrProdMap.gen (Γ x) (l x) (a x) (b x) (π x) := by
  lcert [L.congrProdMap.gen, L.congrProdMap.pack]

@[blueprint "uni:tteq-gen-poly-time"
  (statement := /-- The generator of a truth-table equality is polynomial-time in the list of
    variables and the first-order images of the two sides. -/)]
theorem L.ttEq.gen_polyTime {X : α → List W} {a b : α → Expr W} (hX : PolyTime X)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.ttEq.gen (X x) (a x) (b x) := by
  lcert [L.ttEq.gen, L.ttEq.pack]

/-! #### Order and integrality -/

@[blueprint "uni:nonnegofeq-gen-poly-time"
  (statement := /-- The generator of the transport of nonnegativity is polynomial-time in the
    first-order images of its data. -/)]
theorem L.nonnegOfEq.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    {π₁ π₂ : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.nonnegOfEq.gen (Γ x) (a x) (b x) (π₁ x) (π₂ x) := by
  lcert [L.nonnegOfEq.gen, L.nonnegOfEq.pack]

@[blueprint "uni:addnonneg-gen-poly-time"
  (statement := /-- The generator of the sum of nonnegative expressions is polynomial-time in
    the first-order images of its data. -/)]
theorem L.addNonneg.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    {π₁ π₂ : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.addNonneg.gen (Γ x) (a x) (b x) (π₁ x) (π₂ x) := by
  lcert [L.addNonneg.gen, L.addNonneg.pack]

@[blueprint "uni:eqzeroofadd-gen-poly-time"
  (statement := /-- The generator of the zero summand of a zero sum is polynomial-time in the
    first-order images of its data. -/)]
theorem L.eqZeroOfAddEqZero.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    {π₁ π₂ π₃ : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) (h₃ : PolyTime π₃) :
    PolyTime fun x => L.eqZeroOfAddEqZero.gen (Γ x) (a x) (b x) (π₁ x) (π₂ x) (π₃ x) := by
  lcert [L.eqZeroOfAddEqZero.gen, L.eqZeroOfAddEqZero.pack]

@[blueprint "uni:muleqzero-gen-poly-time"
  (statement := /-- The generator of the absence of zero divisors is polynomial-time in the
    first-order images of its data. -/)]
theorem L.mulEqZero.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    {π : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hπ : PolyTime π) :
    PolyTime fun x => L.mulEqZero.gen (Γ x) (a x) (b x) (π x) := by
  lcert [L.mulEqZero.gen, L.mulEqZero.pack]

@[blueprint "uni:eqzeroofmulself-gen-poly-time"
  (statement := /-- The generator of the zero square is polynomial-time in the first-order
    images of its data. -/)]
theorem L.eqZeroOfMulSelf.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    {π : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hπ : PolyTime π) :
    PolyTime fun x => L.eqZeroOfMulSelf.gen (Γ x) (a x) (π x) := by
  lcert [L.eqZeroOfMulSelf.gen, L.eqZeroOfMulSelf.pack, L.mulEqZero.gen, L.mulEqZero.pack]

@[blueprint "uni:cancelconst-gen-poly-time"
  (statement := /-- The generator of the cancellation of a nonzero constant is polynomial-time
    in the constant and the first-order images of its data. -/)]
theorem L.eqZeroOfConstMul.gen_polyTime {Γ : α → List (Atom W)} {k : α → ℤ} {a : α → Expr W}
    {π : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hk : PolyTime k)
    (ha : PolyTime fun x => ofExpr (a x)) (hπ : PolyTime π) :
    PolyTime fun x => L.eqZeroOfConstMul.gen (Γ x) (k x) (a x) (π x) := by
  lcert [L.eqZeroOfConstMul.gen, L.eqZeroOfConstMul.pack, L.mulEqZero.gen, L.mulEqZero.pack]

/-! #### Case split -/

@[blueprint "uni:caseslit-gen-poly-time"
  (statement := /-- The generator of the case split on a bit is polynomial-time in the
    variable and the first-order images of its data. -/)]
theorem L.casesLit.gen_polyTime {Γ Δ : α → List (Atom W)} {v : α → W}
    {π₁ π₀ : α → List (FStep W)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hΔ : PolyTime fun x => (Δ x).map ofAtom) (hv : PolyTime v) (h₁ : PolyTime π₁)
    (h₀ : PolyTime π₀) :
    PolyTime fun x => L.casesLit.gen (Γ x) (Δ x) (v x) (π₁ x) (π₀ x) := by
  lcert [L.casesLit.gen, L.casesLit.pack]

end Certs

end Cert

end TC0SubExp
