import TC0SubExp.Uniform.Cert.RepAlgebraA
import TC0SubExp.Uniform.Cert.LiteralsCert
import TC0SubExp.Uniform.Cert.ViewOps
import TC0SubExp.Uniform.Cert.CommonFlatCert

/-!
# Certificates of the generators of the representation algebra, part A (stage U5, parts M2)

The generators of `Uniform/Cert/RepAlgebraA.lean`.

* **Sums over enumerations** (namespace `Certified`): expression level. The generators are
  rules of `Cert/Lists.lean` on the lists of the entries in the enumerations; their
  certificates are relative to the first-order images of these lists (for any index types:
  the caller reads the enumerations through `enum_fin`, `enum_sum`, `enum_prod`,
  `enum_sigma`).
* **Erased callees** (namespace `Cert`): the boxes of the list layer called on variables
  `Fin n` (`X.gen_polyTime_erase`: the transport lemma along `Fin.val` and the certificate over
  `ℕ`), and the transport of the congruence under literals (`L.restrictEqAux.gen_map`).
* **The rules for representations** (namespace `BlockProduct`): certificates of the erased
  lists as functions of the layout view `ℓ`, the views of the terms (`TermIs`, over any index
  type with the list of the views in the enumeration, or over `Fin m` with the views as a
  function of the position), the views of the partial assignments and the erased context.
-/

namespace TC0SubExp

open Cert CertFO

namespace Certified

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

@[blueprint "uni:rep-sum-map-perm-gen-poly-time"
  (statement := /-- The generator of \texttt{sum\_map\_perm} is polynomial-time in the
    first-order images of the context and of the two lists of entries. -/)]
theorem L.sumMapPerm.gen_polyTime {γ : α → Type*} {Γ : α → List (Atom W)}
    {l₁ l₂ : (x : α) → List (γ x)} {f : (x : α) → γ x → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (h₁ : PolyTime fun x => ((l₁ x).map (f x)).map ofExpr)
    (h₂ : PolyTime fun x => ((l₂ x).map (f x)).map ofExpr) :
    PolyTime fun x => L.sumMapPerm.gen (Γ x) (l₁ x) (l₂ x) (f x) :=
  Cert.L.sumPerm.gen_polyTime hΓ h₁ h₂

@[blueprint "uni:rep-sum-enum-equiv-gen-poly-time"
  (statement := /-- The generator of \texttt{sum\_enum\_equiv} is polynomial-time in the
    first-order images of the context, of the entries $f(e(a))$ in the enumeration of
    $\alpha$ and of the entries $f(b)$ in the enumeration of $\beta$. -/)]
theorem L.sumEnumEquiv.gen_polyTime {A B : α → Type*} [∀ x, FinEnum (A x)]
    [∀ x, Fintype (B x)] [∀ x, FinEnum (B x)] {Γ : α → List (Atom W)} {e : (x : α) → A x ≃ B x}
    {f : (x : α) → B x → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (h₁ : PolyTime fun x => ((enum (A x)).map fun a => f x (e x a)).map ofExpr)
    (h₂ : PolyTime fun x => ((enum (B x)).map (f x)).map ofExpr) :
    PolyTime fun x => L.sumEnumEquiv.gen (Γ x) (e x) (f x) :=
  Cert.L.sumPerm.gen_polyTime hΓ h₁ h₂

@[blueprint "uni:rep-sum-enum-sum-gen-poly-time"
  (statement := /-- The generator of \texttt{sum\_enum\_sum} is polynomial-time in the
    first-order images of the context and of the entries in the enumerations of
    $\alpha\sqcup\beta$, $\alpha$ and $\beta$. -/)]
theorem L.sumEnumSum.gen_polyTime {A B : α → Type*} [∀ x, Fintype (A x)] [∀ x, FinEnum (A x)]
    [∀ x, Fintype (B x)] [∀ x, FinEnum (B x)] {Γ : α → List (Atom W)}
    {f : (x : α) → A x ⊕ B x → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (h₀ : PolyTime fun x => (enum (A x ⊕ B x)).map fun y => ofExpr (f x y))
    (h₁ : PolyTime fun x => (enum (A x)).map fun a => ofExpr (f x (.inl a)))
    (h₂ : PolyTime fun x => (enum (B x)).map fun b => ofExpr (f x (.inr b))) :
    PolyTime fun x => L.sumEnumSum.gen (Γ x) (f x) := by
  have p1 := Cert.L.sumPerm.gen_polyTime (Γ := Γ) (as := fun x => (enum (A x ⊕ B x)).map (f x))
    (bs := fun x => (enum (A x)).map (fun a => f x (.inl a)) ++
      (enum (B x)).map (fun b => f x (.inr b))) hΓ
    (by simpa [List.map_map, Function.comp_def] using h₀)
    (by simpa [List.map_map, Function.comp_def] using (by fun_prop : PolyTime fun x =>
      (enum (A x)).map (fun a => ofExpr (f x (.inl a))) ++
        (enum (B x)).map (fun b => ofExpr (f x (.inr b)))))
  have p2 := Cert.L.sumAppend.gen_polyTime (Γ := Γ)
    (as := fun x => (enum (A x)).map (fun a => f x (.inl a)))
    (bs := fun x => (enum (B x)).map (fun b => f x (.inr b))) hΓ
    (by simpa [List.map_map, Function.comp_def] using h₁)
    (by simpa [List.map_map, Function.comp_def] using h₂)
  lcertL [L.sumEnumSum.gen, L.sumEnumSum.pack]

@[blueprint "uni:rep-sum-flatmap-perm-gen-poly-time"
  (statement := /-- The generator of \texttt{sum\_flatMap\_perm} is polynomial-time in the
    first-order images of the context, of the lists $g(k)$ ($k\in l$) and of the list
    $\mathbf b$. -/)]
theorem L.sumFlatMapPerm.gen_polyTime {γ : α → Type*} {Γ : α → List (Atom W)}
    {l : (x : α) → List (γ x)} {g : (x : α) → γ x → List (Expr W)} {bs : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hg : PolyTime fun x => (l x).map fun k => (g x k).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.sumFlatMapPerm.gen (Γ x) (l x) (g x) (bs x) := by
  have hf : PolyTime fun x => ((l x).flatMap (g x)).map ofExpr := by
    simpa [List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def] using
      (by fun_prop : PolyTime fun x => ((l x).map fun k => (g x k).map ofExpr).flatten)
  have p1 : PolyTime fun x => Cert.L.sumFlatMap.gen (Γ x) (l x) (g x) :=
    (Lists.L.bigFlatten.gen_polyTime .plus (ls := fun x => (l x).map (g x)) hΓ
      (by simpa [List.map_map, Function.comp_def] using hg)).congr fun _ => rfl
  have p2 := Cert.L.sumPerm.gen_polyTime (Γ := Γ) (as := fun x => (l x).flatMap (g x)) hΓ hf hbs
  have hs : PolyTime fun x => ofExpr (Expr.sum ((l x).map fun k => Expr.sum (g x k))) :=
    (show PolyTime fun x => FExpr.sum (((l x).map fun k => (g x k).map ofExpr).map FExpr.sum)
      by fun_prop).congr fun x => by
      simp [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def]
  have hs' : PolyTime fun x => ofExpr (Expr.sum ((l x).flatMap (g x))) := by
    simpa [ofExpr, ofExprList_eq_map] using (by fun_prop : PolyTime fun x =>
      FExpr.sum (((l x).flatMap (g x)).map ofExpr))
  have hs'' : PolyTime fun x => ofExpr (Expr.sum (bs x)) := by
    simpa [ofExpr, ofExprList_eq_map] using (by fun_prop : PolyTime fun x =>
      FExpr.sum ((bs x).map ofExpr))
  exact Cert.L.eqTrans.gen_polyTime hΓ hs hs' hs'' p1 p2

@[blueprint "uni:rep-sum-enum-prod-gen-poly-time"
  (statement := /-- The generator of \texttt{sum\_enum\_prod} is polynomial-time in the
    first-order images of the context, of the rows $(f(a,b))_b$ ($a$ in the enumeration of
    $\alpha$) and of the entries in the enumeration of $\alpha\times\beta$. -/)]
theorem L.sumEnumProd.gen_polyTime {A B : α → Type*} [∀ x, Fintype (A x)] [∀ x, FinEnum (A x)]
    [∀ x, Fintype (B x)] [∀ x, FinEnum (B x)] {Γ : α → List (Atom W)}
    {f : (x : α) → A x × B x → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hg : PolyTime fun x => (enum (A x)).map fun a => ((enum (B x)).map fun b => f x (a, b)).map
      ofExpr)
    (h₀ : PolyTime fun x => ((enum (A x × B x)).map (f x)).map ofExpr) :
    PolyTime fun x => L.sumEnumProd.gen (Γ x) (f x) :=
  (L.sumFlatMapPerm.gen_polyTime (l := fun x => enum (A x))
    (g := fun x a => (enum (B x)).map fun b => f x (a, b))
    (bs := fun x => (enum (A x × B x)).map (f x)) hΓ
    hg h₀).congr fun x => by
    simp only [L.sumEnumProd.gen, L.sumEnumProd.pack]

@[blueprint "uni:rep-sum-enum-sigma-gen-poly-time"
  (statement := /-- The generator of \texttt{sum\_enum\_sigma} is polynomial-time in the
    first-order images of the context, of the rows $(f(k,i))_i$ ($k$ in the enumeration of
    $\kappa$) and of the entries in the enumeration of $\Sigma_k\iota_k$. -/)]
theorem L.sumEnumSigma.gen_polyTime {K : α → Type*} {I : (x : α) → K x → Type*}
    [∀ x, Fintype (K x)] [∀ x, FinEnum (K x)] [∀ x k, Fintype (I x k)] [∀ x k, FinEnum (I x k)]
    {Γ : α → List (Atom W)} {f : (x : α) → (Σ k, I x k) → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hg : PolyTime fun x => (enum (K x)).map fun k => ((enum (I x k)).map fun i => f x ⟨k, i⟩).map
      ofExpr)
    (h₀ : PolyTime fun x => ((enum (Σ k, I x k)).map (f x)).map ofExpr) :
    PolyTime fun x => L.sumEnumSigma.gen (Γ x) (f x) :=
  (L.sumFlatMapPerm.gen_polyTime (l := fun x => enum (K x))
    (g := fun x k => (enum (I x k)).map fun i => f x ⟨k, i⟩)
    (bs := fun x => (enum (Σ k, I x k)).map (f x)) hΓ
    hg h₀).congr fun x => by
    simp only [L.sumEnumSigma.gen, L.sumEnumSigma.pack]

@[blueprint "uni:rep-medial-gen-poly-time"
  (statement := /-- The generator of the interchange law is polynomial-time in the first-order
    images of the context and of the four expressions. -/)]
theorem L.mulMulMulComm.gen_polyTime {Γ : α → List (Atom W)} {a b d e : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hd : PolyTime fun x => ofExpr (d x))
    (he : PolyTime fun x => ofExpr (e x)) :
    PolyTime fun x => L.mulMulMulComm.gen (Γ x) (a x) (b x) (d x) (e x) := by
  have h := Lists.L.opRightComm.gen_polyTime .times hΓ ha hb hd
  lcertL [L.mulMulMulComm.gen, L.mulMulMulComm.pack]

end Certs

end Certified

/-! ### Transport of the congruence under literals along a renaming -/

namespace Cert

section Transport

variable {V W : Type} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
@[blueprint "uni:rep-tab-restrict-ctx-lits-map"
  (statement := /-- The literals of a partial assignment $\rho$ on the renamed list
    $\theta(\mathbf x)$ are the renamed literals of $\rho\circ\theta$ on $\mathbf x$. -/)]
theorem L.tabRestrictCtx.lits_map (f : V → W) (ρ : W → Option Bool) (xs : List V) :
    L.tabRestrictCtx.lits (xs.map f) ρ =
      (L.tabRestrictCtx.lits xs (ρ ∘ f)).map (Atom.rename f) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [L.tabRestrictCtx.lits, List.map_cons, List.filterMap_cons, Function.comp_apply]
      at ih ⊢
    cases ρ (f v) <;> simp [ih, Atom.rename]

@[blueprint "uni:rep-restrict-eq-aux-gen-map"
  (statement := /-- The generator of the congruence under literals commutes with the renaming of
    the variables: on the renamed expression with the assignment $\rho$ it is the renaming of
    the generator on the expression with the assignment $\rho\circ\theta$. -/)]
theorem L.restrictEqAux.gen_map (f : V → W) (Γ : List (Atom V)) (ρ : W → Option Bool)
    (e : Expr V) :
    (L.restrictEqAux.gen Γ (fun v => ρ (f v)) e).map (FStep.map f) =
      L.restrictEqAux.gen (Γ.map (Atom.rename f)) ρ (e.rename f) := by
  induction e with
  | const c =>
    erase_simp [L.restrictEqAux.gen, Expr.rename, ofAtom_rename]
  | tab xs g =>
    erase_simp [L.restrictEqAux.gen, L.tabRestrictCtx.gen, L.tabRestrictCtx.pack, Expr.rename,
      Expr.restrict, ofAtom_rename, L.tabRestrictCtx.lits_map, List.length_map,
      Expr.overrideList_map_left]
  | neg a ih =>
    erase_simp [L.restrictEqAux.gen, Expr.rename, Expr.restrict_rename, ofExpr_rename,
      ofAtom_rename, ih]
  | add a b iha ihb =>
    erase_simp [L.restrictEqAux.gen, Expr.rename, Expr.restrict_rename, ofExpr_rename,
      ofAtom_rename, iha, ihb]
  | mul a b iha ihb =>
    erase_simp [L.restrictEqAux.gen, Expr.rename, Expr.restrict_rename, ofExpr_rename,
      ofAtom_rename, iha, ihb]
  | sum es ih =>
    erase_simp [L.restrictEqAux.gen, L.restrictEqAux.pairs_eq, Expr.rename,
      Expr.renameList_eq_map, Expr.restrict_rename, ofExpr_rename, ofAtom_rename]
    congr 1
    exact List.map_congr_left fun e he => by rw [ih e he]
  | prod es ih =>
    erase_simp [L.restrictEqAux.gen, L.restrictEqAux.pairs_eq, Expr.rename,
      Expr.renameList_eq_map, Expr.restrict_rename, ofExpr_rename, ofAtom_rename]
    congr 1
    exact List.map_congr_left fun e he => by rw [ih e he]

end Transport

section Erased

variable [PolyTimeCertFOModel] {α : Type} [HasCode α] {n : α → ℕ}

@[blueprint "uni:rep-sum-perm-gen-erase"
  (statement := /-- The erased generator of \texttt{sum\_perm} on variables
    $\{0,\dots,n-1\}$ is polynomial-time in the erased first-order images of its data (the
    generator commutes with the renaming into $\mathbb N$). -/)]
theorem L.sumPerm.gen_polyTime_erase {Γ : (x : α) → List (Atom (Fin (n x)))}
    {as bs : (x : α) → List (Expr (Fin (n x)))}
    (hΓ : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val)
    (has : PolyTime fun x => (as x).map fun e => (ofExpr e).map Fin.val)
    (hbs : PolyTime fun x => (bs x).map fun e => (ofExpr e).map Fin.val) :
    PolyTime fun x => (L.sumPerm.gen (Γ x) (as x) (bs x)).map (FStep.map Fin.val) :=
  (L.sumPerm.gen_polyTime (Γ := fun x => (Γ x).map (Atom.rename Fin.val))
    (as := fun x => (as x).map (Expr.rename Fin.val))
    (bs := fun x => (bs x).map (Expr.rename Fin.val))
    (by simpa [Function.comp_def] using hΓ) (by simpa [Function.comp_def] using has)
    (by simpa [Function.comp_def] using hbs)).congr fun x => by
    rw [L.sumPerm.gen, L.sumPerm.gen, Lists.L.bigPerm.gen_map Fin.val_injective]

@[blueprint "uni:rep-sum-append-gen-erase"
  (statement := /-- The erased generator of \texttt{sum\_append} on variables
    $\{0,\dots,n-1\}$ is polynomial-time in the erased first-order images of its data. -/)]
theorem L.sumAppend.gen_polyTime_erase {Γ : (x : α) → List (Atom (Fin (n x)))}
    {as bs : (x : α) → List (Expr (Fin (n x)))}
    (hΓ : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val)
    (has : PolyTime fun x => (as x).map fun e => (ofExpr e).map Fin.val)
    (hbs : PolyTime fun x => (bs x).map fun e => (ofExpr e).map Fin.val) :
    PolyTime fun x => (L.sumAppend.gen (Γ x) (as x) (bs x)).map (FStep.map Fin.val) :=
  (L.sumAppend.gen_polyTime (Γ := fun x => (Γ x).map (Atom.rename Fin.val))
    (as := fun x => (as x).map (Expr.rename Fin.val))
    (bs := fun x => (bs x).map (Expr.rename Fin.val))
    (by simpa [Function.comp_def] using hΓ) (by simpa [Function.comp_def] using has)
    (by simpa [Function.comp_def] using hbs)).congr fun x => by
    rw [L.sumAppend.gen, L.sumAppend.gen, Lists.L.bigAppend.gen_map]

@[blueprint "uni:rep-big-perm-gen-erase"
  (statement := /-- The erased generator of \texttt{big\_perm} on variables
    $\{0,\dots,n-1\}$ is polynomial-time in the erased first-order images of its data. -/)]
theorem Lists.L.bigPerm.gen_polyTime_erase (k : Lists.Kind)
    {Γ : (x : α) → List (Atom (Fin (n x)))} {as bs : (x : α) → List (Expr (Fin (n x)))}
    (hΓ : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val)
    (has : PolyTime fun x => (as x).map fun e => (ofExpr e).map Fin.val)
    (hbs : PolyTime fun x => (bs x).map fun e => (ofExpr e).map Fin.val) :
    PolyTime fun x => (Lists.L.bigPerm.gen k (Γ x) (as x) (bs x)).map (FStep.map Fin.val) :=
  (Lists.L.bigPerm.gen_polyTime k (Γ := fun x => (Γ x).map (Atom.rename Fin.val))
    (as := fun x => (as x).map (Expr.rename Fin.val))
    (bs := fun x => (bs x).map (Expr.rename Fin.val))
    (by simpa [Function.comp_def] using hΓ) (by simpa [Function.comp_def] using has)
    (by simpa [Function.comp_def] using hbs)).congr fun x => by
    rw [Lists.L.bigPerm.gen_map Fin.val_injective]

@[blueprint "uni:rep-big-append-gen-erase"
  (statement := /-- The erased generator of \texttt{big\_append} on variables
    $\{0,\dots,n-1\}$ is polynomial-time in the erased first-order images of its data. -/)]
theorem Lists.L.bigAppend.gen_polyTime_erase (k : Lists.Kind)
    {Γ : (x : α) → List (Atom (Fin (n x)))} {as bs : (x : α) → List (Expr (Fin (n x)))}
    (hΓ : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val)
    (has : PolyTime fun x => (as x).map fun e => (ofExpr e).map Fin.val)
    (hbs : PolyTime fun x => (bs x).map fun e => (ofExpr e).map Fin.val) :
    PolyTime fun x => (Lists.L.bigAppend.gen k (Γ x) (as x) (bs x)).map (FStep.map Fin.val) :=
  (Lists.L.bigAppend.gen_polyTime k (Γ := fun x => (Γ x).map (Atom.rename Fin.val))
    (as := fun x => (as x).map (Expr.rename Fin.val))
    (bs := fun x => (bs x).map (Expr.rename Fin.val))
    (by simpa [Function.comp_def] using hΓ) (by simpa [Function.comp_def] using has)
    (by simpa [Function.comp_def] using hbs)).congr fun x => by
    rw [Lists.L.bigAppend.gen_map]

@[blueprint "uni:rep-big-flatten-gen-erase"
  (statement := /-- The erased generator of \texttt{big\_flatten} on variables
    $\{0,\dots,n-1\}$ is polynomial-time in the erased first-order images of its data. -/)]
theorem Lists.L.bigFlatten.gen_polyTime_erase (k : Lists.Kind)
    {Γ : (x : α) → List (Atom (Fin (n x)))} {ls : (x : α) → List (List (Expr (Fin (n x))))}
    (hΓ : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val)
    (hls : PolyTime fun x => (ls x).map (List.map fun e => (ofExpr e).map Fin.val)) :
    PolyTime fun x => (Lists.L.bigFlatten.gen k (Γ x) (ls x)).map (FStep.map Fin.val) :=
  (Lists.L.bigFlatten.gen_polyTime k (Γ := fun x => (Γ x).map (Atom.rename Fin.val))
    (ls := fun x => (ls x).map (List.map (Expr.rename Fin.val)))
    (by simpa [Function.comp_def] using hΓ)
    (by simpa [Function.comp_def] using hls)).congr fun x => by
    rw [Lists.L.bigFlatten.gen_map]

@[blueprint "uni:rep-mul-sum-gen-erase"
  (statement := /-- The erased generator of $a\cdot\sum\mathbf b=\sum a\cdot b$ on variables
    $\{0,\dots,n-1\}$ is polynomial-time in the erased first-order images of its data. -/)]
theorem Example.L.mulSum.gen_polyTime_erase {a : (x : α) → Expr (Fin (n x))}
    {bs : (x : α) → List (Expr (Fin (n x)))}
    (ha : PolyTime fun x => (ofExpr (a x)).map Fin.val)
    (hbs : PolyTime fun x => (bs x).map fun e => (ofExpr e).map Fin.val) :
    PolyTime fun x => (Example.L.mulSum.gen (a x) (bs x)).map (FStep.map Fin.val) :=
  (Example.L.mulSum.gen_polyTime (a := fun x => (a x).rename Fin.val)
    (bs := fun x => (bs x).map (Expr.rename Fin.val))
    (by simpa using ha) (by simpa [Function.comp_def] using hbs)).congr fun x => by
    rw [Example.L.mulSum.gen_map]

@[blueprint "uni:rep-sum-mul-gen-erase"
  (statement := /-- The erased generator of $(\sum\mathbf a)\cdot b=\sum a\cdot b$ on variables
    $\{0,\dots,n-1\}$ is polynomial-time in the erased first-order images of its data. -/)]
theorem Example.L.sumMul.gen_polyTime_erase {as : (x : α) → List (Expr (Fin (n x)))}
    {b : (x : α) → Expr (Fin (n x))}
    (has : PolyTime fun x => (as x).map fun e => (ofExpr e).map Fin.val)
    (hb : PolyTime fun x => (ofExpr (b x)).map Fin.val) :
    PolyTime fun x => (Example.L.sumMul.gen (as x) (b x)).map (FStep.map Fin.val) :=
  (Example.L.sumMul.gen_polyTime (as := fun x => (as x).map (Expr.rename Fin.val))
    (b := fun x => (b x).rename Fin.val)
    (by simpa [Function.comp_def] using has) (by simpa using hb)).congr fun x => by
    rw [Example.L.sumMul.gen_map]

@[blueprint "uni:rep-restrict-eq-gen-erase"
  (statement := /-- For every constant $k$: the erased generator of the congruence under literals
    on variables $\{0,\dots,n-1\}$, on expressions of operation depth at most $k$, is
    polynomial-time in the erased images of the context and of the expression and the view $r$
    of the partial assignment. -/)]
theorem L.restrictEq.gen_polyTime_erase (k : ℕ) {Γ : (x : α) → List (Atom (Fin (n x)))}
    {e : (x : α) → Expr (Fin (n x))} {ρ : (x : α) → Fin (n x) → Option Bool} {r : α → PView}
    (hρ : ∀ x v, ρ x v = (r x).get v.1)
    (hΓ : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val)
    (he : PolyTime fun x => (ofExpr (e x)).map Fin.val) (hr : PolyTime r)
    (hk : ∀ x, (e x).opDepth ≤ k) :
    PolyTime fun x => (L.restrictEq.gen (Γ x) (e x) (ρ x)).map (FStep.map Fin.val) :=
  (L.restrictEq.gen_polyTime k (Γ := fun x => (Γ x).map (Atom.rename Fin.val))
    (ρ := fun x => (r x).get) (e := fun x => (e x).rename Fin.val)
    (by simpa [Function.comp_def] using hΓ) hr (fun _ _ => rfl) (by simpa using he)
    (fun x => by rw [Expr.opDepth_rename]; exact hk x)).congr fun x => by
    have hρ' : ρ x = fun v => (r x).get v.1 := funext (hρ x)
    rw [hρ', L.restrictEq.gen, L.restrictEq.gen, L.restrictEqAux.gen_map]

end Erased

end Cert

namespace BlockProduct

open Certified

@[blueprint "uni:rep-map-fin-range-img"
  (statement := /-- A map over $\{0,\dots,m-1\}$ of a function that agrees with a function of
    the value of the index is the map of that function over $(0,\dots,m-1)$. -/)]
theorem map_finRange_of_eq {γ : Type*} {m : ℕ} {g : Fin m → γ} (G : ℕ → γ)
    (h : ∀ i : Fin m, g i = G i) : (List.finRange m).map g = (List.range m).map G := by
  rw [← map_finRange_val m G]
  exact List.map_congr_left fun i _ => h i

section Views

variable {ℓ : LView} {h : ℓ.OK} {ι : Type*} [FinEnum ι]

@[blueprint "uni:rep-img-map-term-expr"
  (statement := /-- If every term $i$ of $F$ has the view $v(i)$ and $(v(i))_i$ in the
    enumeration is the list $vs$, the erased forms of the expressions of the terms, in the
    enumeration, are the expressions of the entries of $vs$. -/)]
theorem img_map_termExpr {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)}
    (hv : ∀ i, TermIs ℓ h F i (v i)) {vs : List (ℤ × List (List ℤ))}
    (hvs : (enum ι).map v = vs) :
    (enum ι).map (fun i => FExpr.map Fin.val (ofExpr (F.termExpr i))) = vs.map (termOf ℓ) := by
  rw [← hvs, List.map_map]
  exact List.map_congr_left fun i _ => img_termExpr_termIs (hv i)

@[blueprint "uni:rep-img-map-term-expr'"
  (statement := /-- The same, for the erasure of the list of the expressions of the terms. -/)]
theorem img_map_termExpr' {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)}
    (hv : ∀ i, TermIs ℓ h F i (v i)) {vs : List (ℤ × List (List ℤ))}
    (hvs : (enum ι).map v = vs) :
    ((enum ι).map F.termExpr).map (fun e => FExpr.map Fin.val (ofExpr e)) =
      vs.map (termOf ℓ) := by
  rw [List.map_map]
  exact img_map_termExpr hv hvs

@[blueprint "uni:rep-img-map-fin-range-term-expr"
  (statement := /-- For a representation over $\{0,\dots,m-1\}$ whose term $i$ has the view
    $v(i)$, the erased forms of the expressions of its terms, in order, are the expressions of
    $v(0),\dots,v(m-1)$. -/)]
theorem img_map_finRange_termExpr {m : ℕ} {F : BlockProduct (ℓ.blk h) (Fin m)}
    {v : ℕ → ℤ × List (List ℤ)} (hv : ∀ i : Fin m, TermIs ℓ h F i (v i)) :
    ((List.finRange m).map F.termExpr).map (fun e => FExpr.map Fin.val (ofExpr e)) =
      (List.range m).map fun k => termOf ℓ (v k) := by
  rw [List.map_map, ← map_finRange_val m (fun k => termOf ℓ (v k))]
  exact List.map_congr_left fun i _ => img_termExpr_termIs (hv i)

end Views

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:rep-add-gen-poly-time"
  (statement := /-- The erased generator of the rule for the sum $[\![F+G]\!]=[\![F]\!]+[\![G]\!]
    is polynomial-time in the layout view, the lists of the views of the terms of $F$ and of $G$ (in
    the enumerations of their index types) and the erased context, given that every term has its
    view (\texttt{TermIs}). -/)]
theorem P.toExprAdd.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι κ : α → Type*}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)]
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (κ x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {w : (x : α) → κ x → ℤ × List (List ℤ)} (hw : ∀ x i, TermIs (ℓ x) (hℓ x) (G x) i (w x i))
    {vs ws : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    (hws : ∀ x, (enum (κ x)).map (w x) = ws x)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hwsp : PolyTime ws) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprAdd.gen (Γ x) (F x) (G x)).map (FStep.map Fin.val) := by
  erase_simp [P.toExprAdd.gen, P.toExprAdd.pack, Certified.L.sumEnumSum.gen,
    Certified.L.sumEnumSum.pack, enum_sum, termExpr_add_inl, termExpr_add_inr,
    img_map_termExpr (hv _) (hvs _), img_map_termExpr (hw _) (hws _), hΓ]
  have hT := fun x => (img_map_termExpr' (hv x) (hvs x)).symm
  have hU := fun x => (img_map_termExpr' (hw x) (hws x)).symm
  have h1 := Cert.L.sumPerm.gen_polyTime_erase (Γ := Γ)
    (as := fun x => (enum (ι x)).map (F x).termExpr ++ (enum (κ x)).map (G x).termExpr)
    (bs := fun x => (enum (ι x)).map (F x).termExpr ++ (enum (κ x)).map (G x).termExpr)
    (hΓp.congr fun x => (hΓ x).symm)
    ((show PolyTime fun x => (vs x).map (termOf (ℓ x)) ++ (ws x).map (termOf (ℓ x)) by
      fun_prop).congr fun x => by rw [List.map_append, hT, hU])
    ((show PolyTime fun x => (vs x).map (termOf (ℓ x)) ++ (ws x).map (termOf (ℓ x)) by
      fun_prop).congr fun x => by rw [List.map_append, hT, hU])
  have h2 := Cert.L.sumAppend.gen_polyTime_erase (Γ := Γ)
    (as := fun x => (enum (ι x)).map (F x).termExpr)
    (bs := fun x => (enum (κ x)).map (G x).termExpr)
    (hΓp.congr fun x => (hΓ x).symm)
    ((show PolyTime fun x => (vs x).map (termOf (ℓ x)) by fun_prop).congr fun x => hT x)
    ((show PolyTime fun x => (ws x).map (termOf (ℓ x)) by fun_prop).congr fun x => hU x)
  fun_prop

@[blueprint "uni:rep-term-restrict-gen-poly-time"
  (statement := /-- The erased generator of the rule for the restriction of a term is
    polynomial-time in the layout view, the view of the term, the view $r$ of the partial assignment
    and the erased context, given that every term has its view (\texttt{TermIs}). -/)]
theorem P.termExprRestrict.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)} {i : (x : α) → ι x}
    {a : α → ℤ × List (List ℤ)} (hF : ∀ x, TermIs (ℓ x) (hℓ x) (F x) (i x) (a x))
    {ρ : (x : α) → Fin (ℓ x).2.length → Option Bool} {r : α → PView}
    (hr : ∀ x v, ρ x v = (r x).get v.1)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hap : PolyTime a) (hrp : PolyTime r) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.termExprRestrict.gen (Γ x) (F x) (ρ x) (i x)).map
      (FStep.map Fin.val) := by
  erase_simp [P.termExprRestrict.gen, P.termExprRestrict.pack, Example.L.prodCongrTt.gen,
    Example.L.prodCongrTt.pack, Lists.L.weaken.gen, Lists.L.weaken.pack, ofExpr_restrict_tabExpr,
    fun x => img_tabExpr_termIs (hF x), fun x => img_tabExpr_termIs (termIs_restrict (hF x) (hr x)),
    LView.map_blockVars, hΓ, fun x => (hF x).1]
  simp only [map_finRange_eq_range, dite_eq_ite]
  fun_prop

@[blueprint "uni:rep-restrict-gen-poly-time"
  (statement := /-- The erased generator of the rule for the restriction
    $[\![F]\!]^\rho=[\![F^\rho]\!]$ is polynomial-time in the layout view, the views of the terms
    (as a function of their positions), the view $r$ of the partial assignment and the erased
    context, given that every term has its view (\texttt{TermIs}). -/)]
theorem P.toExprRestrict.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ρ : (x : α) → Fin (ℓ x).2.length → Option Bool} {r : α → PView}
    (hr : ∀ x v, ρ x v = (r x).get v.1)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hvp : PolyTime fun q : α × ℕ => v q.1 q.2)
    (hrp : PolyTime r) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprRestrict.gen (Γ x) (F x) (ρ x)).map (FStep.map Fin.val) := by
  erase_simp [P.toExprRestrict.gen, P.toExprRestrict.pack, P.termExprRestrict.gen,
    P.termExprRestrict.pack, Example.L.prodCongrTt.gen, Example.L.prodCongrTt.pack,
    Lists.L.weaken.gen, Lists.L.weaken.pack, ofExpr_restrict_tabExpr, ofExpr_restrict_termExpr,
    enum_fin, fun x i => img_tabExpr_termIs (hF x i),
    fun x i => img_tabExpr_termIs (termIs_restrict (hF x i) (hr x)),
    fun x i => img_termExpr_termIs (hF x i),
    fun x i => img_termExpr_termIs (termIs_restrict (hF x i) (hr x)),
    LView.map_blockVars, hΓ, fun x i => (hF x i).1]
  simp only [map_finRange_eq_range, dite_eq_ite]
  fun_prop

@[blueprint "uni:rep-term-smul-gen-poly-time"
  (statement := /-- The erased generator of the rule for the term of a scalar multiple is
    polynomial-time in the layout view, the scalar, the view of the term and the erased context,
    given that every term has its view (\texttt{TermIs}). -/)]
theorem P.termExprSmul.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))} {k : α → ℤ}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)} {i : (x : α) → ι x}
    {a : α → ℤ × List (List ℤ)} (hF : ∀ x, TermIs (ℓ x) (hℓ x) (F x) (i x) (a x))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hkp : PolyTime k) (hap : PolyTime a) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.termExprSmul.gen (Γ x) (k x) (F x) (i x)).map (FStep.map Fin.val) := by
  erase_simp [P.termExprSmul.gen, P.termExprSmul.pack, lcert_unfold,
    fun x => img_tabExpr_termIs (hF x), LView.map_blockVars, hΓ, fun x => (hF x).1,
    BlockProduct.smul]
  simp only [map_finRange_eq_range, dite_eq_ite]
  fun_prop

@[blueprint "uni:rep-smul-gen-poly-time"
  (statement := /-- The erased generator of the rule for the scalar multiple is polynomial-time in
    the layout view, the scalar, the views of the terms and the erased context, given that every
    term has its view (\texttt{TermIs}). -/)]
theorem P.toExprSmul.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))} {k : α → ℤ}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hkp : PolyTime k)
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSmul.gen (Γ x) (k x) (F x)).map (FStep.map Fin.val) := by
  erase_simp [P.toExprSmul.gen, P.toExprSmul.pack, P.termExprSmul.gen, P.termExprSmul.pack,
    lcert_unfold, enum_fin, fun x i => img_tabExpr_termIs (hF x i),
    fun x i => img_termExpr_termIs (hF x i),
    fun x i => img_termExpr_termIs (termIs_smul (hF x i) (k x)),
    LView.map_blockVars, hΓ, fun x i => (hF x i).1]
  have h1 := Example.L.mulSum.gen_polyTime_erase (a := fun x => Expr.const (k x))
    (bs := fun x => (List.finRange (m x)).map (F x).termExpr)
    (by simp only [ofExpr, FExpr.map]; fun_prop)
    ((show PolyTime fun x => (List.range (m x)).map fun j => termOf (ℓ x) (v x j) by
      fun_prop).congr fun x => (img_map_finRange_termExpr (hF x)).symm)
  simp only [map_finRange_eq_range, dite_eq_ite] at h1 ⊢
  fun_prop

@[blueprint "uni:rep-term-neg-gen-poly-time"
  (statement := /-- The erased generator of the rule for the term of a negative is polynomial-time
    in the layout view, the view of the term and the erased context, given that every term has its
    view (\texttt{TermIs}). -/)]
theorem P.termExprNeg.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)} {i : (x : α) → ι x}
    {a : α → ℤ × List (List ℤ)} (hF : ∀ x, TermIs (ℓ x) (hℓ x) (F x) (i x) (a x))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hap : PolyTime a) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.termExprNeg.gen (Γ x) (F x) (i x)).map (FStep.map Fin.val) := by
  erase_simp [P.termExprNeg.gen, P.termExprNeg.pack, lcert_unfold,
    fun x => img_tabExpr_termIs (hF x), LView.map_blockVars, hΓ, fun x => (hF x).1,
    BlockProduct.neg, BlockProduct.smul]
  simp only [map_finRange_eq_range, dite_eq_ite]
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the unfolded generator of `sum_neg` (through `big_op`) is a large term
@[blueprint "uni:rep-neg-gen-poly-time"
  (statement := /-- The erased generator of the rule for the negative is polynomial-time in the
    layout view, the views of the terms and the erased context, given that every term has its view
    (\texttt{TermIs}). -/)]
theorem P.toExprNeg.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m)
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprNeg.gen (Γ x) (F x)).map (FStep.map Fin.val) := by
  erase_simp [P.toExprNeg.gen, P.toExprNeg.pack, P.termExprNeg.gen, P.termExprNeg.pack,
    lcert_unfold, Lists.L.bigOp.gen, Lists.L.bigOp.pack, enum_fin, List.map_flatten,
    fun x i => img_tabExpr_termIs (hF x i), fun x i => img_termExpr_termIs (hF x i),
    fun x i => img_termExpr_termIs (termIs_neg (hF x i)),
    LView.map_blockVars, hΓ, fun x i => (hF x i).1]
  have hΓ' : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val :=
    hΓp.congr fun x => (hΓ x).symm
  have h1 := Lists.L.bigFlatten.gen_polyTime_erase .plus hΓ'
    (ls := fun x => (List.finRange (m x)).map fun i => [(F x).termExpr i, ((F x).termExpr i).neg])
    ((show PolyTime fun x => (List.range (m x)).map fun k =>
        [termOf (ℓ x) (v x k), (termOf (ℓ x) (v x k)).neg] by fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_finRange_of_eq _ fun i => by
        simp [ofExpr, FExpr.map, img_termExpr_termIs (hF x i)]).symm)
  have h2 := Lists.L.bigPerm.gen_polyTime_erase .plus hΓ'
    (as := fun x => ((List.finRange (m x)).map fun i =>
      [(F x).termExpr i, ((F x).termExpr i).neg]).flatten)
    (bs := fun x => (List.finRange (m x)).map (F x).termExpr ++
      (List.finRange (m x)).map fun i => ((F x).termExpr i).neg)
    ((show PolyTime fun x => ((List.range (m x)).map fun k =>
        [termOf (ℓ x) (v x k), (termOf (ℓ x) (v x k)).neg]).flatten by fun_prop).congr fun x => by
      rw [List.map_flatten, List.map_map]
      exact congrArg List.flatten (map_finRange_of_eq _ fun i => by
        simp [ofExpr, FExpr.map, img_termExpr_termIs (hF x i)]).symm)
    ((show PolyTime fun x => (List.range (m x)).map (fun k => termOf (ℓ x) (v x k)) ++
        (List.range (m x)).map fun k => (termOf (ℓ x) (v x k)).neg by fun_prop).congr fun x => by
      rw [List.map_append, List.map_map, List.map_map]
      exact congrArg₂ (· ++ ·) (map_finRange_of_eq _ fun i => by
        simp [img_termExpr_termIs (hF x i)]).symm (map_finRange_of_eq _ fun i => by
        simp [ofExpr, FExpr.map, img_termExpr_termIs (hF x i)]).symm)
  have h3 := Lists.L.bigAppend.gen_polyTime_erase .plus hΓ'
    (as := fun x => (List.finRange (m x)).map (F x).termExpr)
    (bs := fun x => (List.finRange (m x)).map fun i => ((F x).termExpr i).neg)
    ((show PolyTime fun x => (List.range (m x)).map (fun k => termOf (ℓ x) (v x k)) by
      fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_finRange_of_eq _ fun i => by simp [img_termExpr_termIs (hF x i)]).symm)
    ((show PolyTime fun x => (List.range (m x)).map (fun k => (termOf (ℓ x) (v x k)).neg) by
      fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_finRange_of_eq _ fun i => by
        simp [ofExpr, FExpr.map, img_termExpr_termIs (hF x i)]).symm)
  simp only [map_finRange_eq_range, dite_eq_ite] at h1 h2 h3 ⊢
  have hΓ₂ := polyTime_fst (β := ℕ) hΓp
  have hℓ₂ := polyTime_fst (β := ℕ) hℓp
  have hm₂ := polyTime_fst (β := ℕ) hmp
  have hℓ₃ := polyTime_fst (β := ℕ) hℓ₂
  have hv₂ := polyTime_fst (β := ℕ) hvp
  fun_prop

@[blueprint "uni:rep-sub-gen-poly-time"
  (statement := /-- The erased generator of the rule for the difference is polynomial-time in the
    layout view, the views of the terms of $F$ and of $G$ and the erased context, given that every
    term has its view (\texttt{TermIs}). -/)]
theorem P.toExprSub.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m m' : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m' x))}
    {v w : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    (hG : ∀ x (i : Fin (m' x)), TermIs (ℓ x) (hℓ x) (G x) i (w x i))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hm'p : PolyTime m')
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2) (hwp : PolyTime fun q : α × ℕ => w q.1 q.2)
    (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSub.gen (Γ x) (F x) (G x)).map (FStep.map Fin.val) := by
  have hvs : ∀ x, (enum (Fin (m x))).map (fun i : Fin (m x) => v x i) =
      (List.range (m x)).map (v x) :=
    fun x => by rw [enum_fin]; exact map_finRange_of_eq (v x) fun i => rfl
  have hws : ∀ x, (enum (Fin (m' x))).map (fun i : Fin (m' x) => TView.smulTerm (-1) (w x i)) =
      (List.range (m' x)).map fun k => TView.smulTerm (-1) (w x k) :=
    fun x => by rw [enum_fin]; exact map_finRange_of_eq _ fun i => rfl
  have h1 := P.toExprAdd.gen_polyTime hℓ (Γ := Γ) (F := F) (G := fun x => (G x).neg)
    (v := fun x (i : Fin (m x)) => v x i)
    (w := fun x (i : Fin (m' x)) => TView.smulTerm (-1) (w x i)) (fun x i => hF x i)
    (fun x i => termIs_neg (hG x i)) hvs hws hΓ hℓp (by fun_prop) (by fun_prop) hΓp
  have h2 := P.toExprNeg.gen_polyTime hℓ hG hΓ hℓp hm'p hwp hΓp
  have e1 := fun x => img_toExpr_termIs (F := (F x).add (G x).neg)
    (v := Sum.elim (fun i : Fin (m x) => v x i) fun i : Fin (m' x) => TView.smulTerm (-1) (w x i))
    fun i => i.rec (fun i => termIs_add_inl _ (hF x i)) fun i => termIs_add_inr _
      (termIs_neg (hG x i))
  have e2 := fun x => img_toExpr_termIs (fun i => termIs_neg (hG x i))
  erase_simp [P.toExprSub.gen, P.toExprSub.pack, enum_fin, enum_sum, e1, e2,
    fun x => img_toExpr_termIs (hF x), fun x => img_toExpr_termIs (hG x), hΓ, Sum.elim_inl,
    Sum.elim_inr]
  simp only [map_finRange_eq_range, dite_eq_ite]
  fun_prop

set_option maxHeartbeats 1000000 in
-- the unfolded generator of `sum_enum_sigma` is a large term
@[blueprint "uni:rep-sigma-gen-poly-time"
  (statement := /-- The erased generator of the rule for the finite sum
    $[\![\sum_kF_k]\!]=\sum_k[\![F_k]\!]$ is polynomial-time in the layout view, the views of the
    terms of the $F_k$ (as a function of $k$ and the position) and the erased context, given that
    every term has its view (\texttt{TermIs}). -/)]
theorem P.toExprSigma.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {M : α → ℕ}
    {n : α → ℕ → ℕ} {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → (k : Fin (M x)) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (n x k))}
    {v : α → ℕ → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (k : Fin (M x)) (i : Fin (n x k)), TermIs (ℓ x) (hℓ x) (F x k) i (v x k i))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hMp : PolyTime M) (hnp : PolyTime fun q : α × ℕ => n q.1 q.2)
    (hvp : PolyTime fun q : α × ℕ × ℕ => v q.1 q.2.1 q.2.2) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSigma.gen (Γ x) (F x)).map (FStep.map Fin.val) := by
  have hΓ' : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val :=
    hΓp.congr fun x => (hΓ x).symm
  -- the erased images of the lists of terms
  have eL : ∀ x, ((List.finRange (M x)).map fun k : Fin (M x) =>
      (List.finRange (n x k)).map (F x k).termExpr).map
        (List.map fun e => FExpr.map Fin.val (ofExpr e)) =
      (List.range (M x)).map fun k => (List.range (n x k)).map fun j => termOf (ℓ x) (v x k j) :=
    fun x => by
      rw [List.map_map]
      exact map_finRange_of_eq _ fun k => by
        simp only [Function.comp_apply, List.map_map, Function.comp_def]
        exact map_finRange_of_eq _ fun i => img_termExpr_termIs (hF x k i)
  have eA : ∀ x, ((List.finRange (M x)).flatMap fun k : Fin (M x) =>
      (List.finRange (n x k)).map (F x k).termExpr).map (fun e => FExpr.map Fin.val (ofExpr e)) =
      ((List.range (M x)).map fun k =>
        (List.range (n x k)).map fun j => termOf (ℓ x) (v x k j)).flatten := fun x => by
    rw [List.flatMap_def, List.map_flatten, eL]
  have eB : ∀ x, ((List.finRange (M x)).flatMap fun k : Fin (M x) =>
      (List.finRange (n x k)).map (Sigma.mk k)).map
        (fun p => FExpr.map Fin.val (ofExpr ((BlockProduct.sigma (F x)).termExpr p))) =
      ((List.range (M x)).map fun k =>
        (List.range (n x k)).map fun j => termOf (ℓ x) (v x k j)).flatten := fun x => by
    rw [← eA x]
    simp only [List.map_flatMap, List.map_map, Function.comp_def, termExpr_sigma]
  have h1 := Lists.L.bigFlatten.gen_polyTime_erase .plus hΓ'
    (ls := fun x => (List.finRange (M x)).map fun k : Fin (M x) =>
      (List.finRange (n x k)).map (F x k).termExpr)
    ((show PolyTime fun x => (List.range (M x)).map fun k =>
        (List.range (n x k)).map fun j => termOf (ℓ x) (v x k j) by fun_prop).congr
      fun x => (eL x).symm)
  have h2 := Cert.L.sumPerm.gen_polyTime_erase hΓ'
    (as := fun x => (List.finRange (M x)).flatMap fun k : Fin (M x) =>
      (List.finRange (n x k)).map (F x k).termExpr)
    (bs := fun x => ((List.finRange (M x)).flatMap fun k : Fin (M x) =>
      (List.finRange (n x k)).map (Sigma.mk k)).map (BlockProduct.sigma (F x)).termExpr)
    ((show PolyTime fun x => ((List.range (M x)).map fun k =>
        (List.range (n x k)).map fun j => termOf (ℓ x) (v x k j)).flatten by fun_prop).congr
      fun x => (eA x).symm)
    ((show PolyTime fun x => ((List.range (M x)).map fun k =>
        (List.range (n x k)).map fun j => termOf (ℓ x) (v x k j)).flatten by fun_prop).congr
      fun x => by rw [List.map_map]; exact (eB x).symm)
  erase_simp [P.toExprSigma.gen, P.toExprSigma.pack, Certified.L.sumEnumSigma.gen,
    Certified.L.sumEnumSigma.pack, Certified.L.sumFlatMapPerm.gen,
    Certified.L.sumFlatMapPerm.pack, Cert.L.sumFlatMap.gen, Lists.L.bigFlatMap.gen,
    Lists.L.bigFlatMap.pack, enum_fin, enum_sigma, termExpr_sigma, eA, eB,
    fun x => img_toExpr_sigma (ℓ x) (hℓ x) (v := fun k i => v x k i) (hF x),
    fun x k i => img_termExpr_termIs (hF x k i), fun x k => img_toExpr_termIs (hF x k), hΓ]
  simp only [map_finRange_eq_range, dite_eq_ite, List.flatMap_def] at h1 h2 ⊢
  fun_prop

@[blueprint "uni:rep-restrict-lits-gen-poly-time"
  (statement := /-- The erased generator of the rule for the restriction under the literals is
    polynomial-time in the layout view, the views of the terms, the view $r$ of the partial
    assignment and the erased context, given that every term has its view (\texttt{TermIs}). -/)]
theorem P.toExprRestrictLits.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ρ : (x : α) → Fin (ℓ x).2.length → Option Bool} {r : α → PView}
    (hr : ∀ x v, ρ x v = (r x).get v.1)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hvp : PolyTime fun q : α × ℕ => v q.1 q.2)
    (hrp : PolyTime r) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprRestrictLits.gen (Γ x) (F x) (ρ x)).map (FStep.map Fin.val) := by
  have e1 := fun x => img_toExpr_termIs (hF x)
  have h1 := Cert.L.restrictEq.gen_polyTime_erase 3 (e := fun x => (F x).toExpr) hr
    (hΓp.congr fun x => (hΓ x).symm)
    ((show PolyTime fun x => toF (ℓ x) ((List.range (m x)).map (v x)) by fun_prop).congr
      fun x => by rw [e1, enum_fin]; exact congrArg _ (map_finRange_of_eq _ fun i => rfl).symm)
    hrp fun x => (F x).opDepth_toExpr_le
  have h2 := P.toExprRestrict.gen_polyTime hℓ hF hr hΓ hℓp hmp hvp hrp hΓp
  erase_simp [P.toExprRestrictLits.gen, P.toExprRestrictLits.pack, enum_fin, e1,
    ofExpr_restrict_toExpr, fun x => img_toExpr_termIs fun i => termIs_restrict (hF x i) (hr x),
    hΓ]
  simp only [map_finRange_eq_range, dite_eq_ite]
  fun_prop

end Certs

end BlockProduct

end TC0SubExp
