import TC0SubExp.Uniform.Cert.Literals
import TC0SubExp.Uniform.Cert.ExamplesCert
import TC0SubExp.Uniform.Pilot.TautFlatCert

/-!
# Tools for the certificates of the recursive generators of `Literals` (stage U5, part M2)

* `CertFO.fullN k E`: the first-order expression `E` with every operation below depth `k` and
  every table with a full list of values kept, the rest replaced by the constant `0`. On the
  first-order form of an expression of operation depth at most `k` it is the identity, and its
  translation back to an expression has the same first-order form (`ofExpr_toExpr_fullN`): so
  a recursion over expressions can be run on `toExpr (fullN k E)`, a polynomial-time input.
-/

namespace TC0SubExp

namespace CertFO

open Cert

universe u

/-- The first-order expression with the operations at depth at most `k` and the full tables
kept, everything else replaced by the constant `0`. -/
@[blueprint "uni:literalscertb-fulln"
  (statement := /-- For a bound $k$ and a first-order expression $E$, the \emph{full part}
    $E|_k$: a constant is kept; a table term is kept if its list of values has $2^q$ entries
    ($q$ the number of its variables), and replaced by the constant $0$ otherwise; an operation
    at bound $0$ gives the constant $0$; at bound $k+1$ the operation is applied to the full
    parts at bound $k$ of its arguments. -/)]
def fullN {V : Type u} : ℕ → FExpr V → FExpr V
  | _, .const c => .const c
  | _, .tab xs vals => if vals.length = 2 ^ xs.length then .tab xs vals else .const 0
  | 0, .neg _ => .const 0
  | 0, .add _ _ => .const 0
  | 0, .mul _ _ => .const 0
  | 0, .sum _ => .const 0
  | 0, .prod _ => .const 0
  | k + 1, .neg a => .neg (fullN k a)
  | k + 1, .add a b => .add (fullN k a) (fullN k b)
  | k + 1, .mul a b => .mul (fullN k a) (fullN k b)
  | k + 1, .sum es => .sum (es.map (fullN k))
  | k + 1, .prod es => .prod (es.map (fullN k))

section Eq

variable {V : Type u}

@[blueprint "uni:lcb-length-tabulate"
  (statement := /-- The tabulation of a function on $q$ variables has $2^q$ entries. -/)]
theorem length_tabulate (q : ℕ) (f : List Bool → ℤ) : (tabulate q f).length = 2 ^ q := by
  simp [tabulate, Cert.EncSize.length_assignments]

@[blueprint "uni:literalscertb-fulln-ofexpr"
  (statement := /-- On the first-order form of an expression of operation depth at most $k$,
    the full part at bound $k$ is the identity. -/)]
theorem fullN_ofExpr : ∀ (e : Expr V) (k : ℕ), e.opDepth ≤ k → fullN k (ofExpr e) = ofExpr e := by
  intro e
  induction e using Expr.induction with
  | const c => intro k _; cases k <;> rfl
  | tab xs g =>
    intro k _
    cases k <;> simp [ofExpr, fullN, length_tabulate]
  | neg a ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth] at hk
    simp only [ofExpr, fullN, ih k (by omega)]
  | add a b iha ihb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth] at hk
    simp only [ofExpr, fullN, iha k (by omega), ihb k (by omega)]
  | mul a b iha ihb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth] at hk
    simp only [ofExpr, fullN, iha k (by omega), ihb k (by omega)]
  | sum es ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth, Nat.add_le_add_iff_right, Expr.opDepthList_le_iff] at hk
    simp only [ofExpr, fullN, ofExprList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he k (hk e he)
  | prod es ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth, Nat.add_le_add_iff_right, Expr.opDepthList_le_iff] at hk
    simp only [ofExpr, fullN, ofExprList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he k (hk e he)

@[blueprint "uni:literalscertb-ofexpr-toexpr-fulln"
  (statement := /-- The translation of the full part at bound $k$ of any first-order
    expression has the full part as its first-order form. -/)]
theorem ofExpr_toExpr_fullN : ∀ (k : ℕ) (E : FExpr V), ofExpr (fullN k E).toExpr = fullN k E
  | _, .const c => by cases ‹ℕ› <;> rfl
  | k, .tab xs vals => by
    cases k <;>
    · by_cases h : vals.length = 2 ^ xs.length
      · simp only [fullN, h, ↓reduceIte, FExpr.toExpr, ofExpr, tabulate_tabFun h]
      · simp only [fullN, h, ↓reduceIte, FExpr.toExpr, ofExpr]
  | 0, .neg _ => rfl
  | 0, .add _ _ => rfl
  | 0, .mul _ _ => rfl
  | 0, .sum _ => rfl
  | 0, .prod _ => rfl
  | k + 1, .neg a => by simp only [fullN, FExpr.toExpr, ofExpr, ofExpr_toExpr_fullN k a]
  | k + 1, .add a b => by
    simp only [fullN, FExpr.toExpr, ofExpr, ofExpr_toExpr_fullN k a, ofExpr_toExpr_fullN k b]
  | k + 1, .mul a b => by
    simp only [fullN, FExpr.toExpr, ofExpr, ofExpr_toExpr_fullN k a, ofExpr_toExpr_fullN k b]
  | k + 1, .sum es => by
    simp only [fullN, FExpr.toExpr, ofExpr, FExpr.toExprList_eq_map, ofExprList_eq_map,
      List.map_map]
    congr 1
    exact List.map_congr_left fun E _ => ofExpr_toExpr_fullN k E
  | k + 1, .prod es => by
    simp only [fullN, FExpr.toExpr, ofExpr, FExpr.toExprList_eq_map, ofExprList_eq_map,
      List.map_map]
    congr 1
    exact List.map_congr_left fun E _ => ofExpr_toExpr_fullN k E

@[blueprint "uni:literalscertb-opdepth-toexpr-fulln"
  (statement := /-- The translation of the full part at bound $k$ has operation depth at most
    $k$. -/)]
theorem opDepth_toExpr_fullN : ∀ (k : ℕ) (E : FExpr V), (fullN k E).toExpr.opDepth ≤ k
  | _, .const c => by cases ‹ℕ› <;> simp [fullN, FExpr.toExpr, Expr.opDepth]
  | k, .tab xs vals => by
    cases k <;>
    · by_cases h : vals.length = 2 ^ xs.length <;> simp [fullN, h, FExpr.toExpr, Expr.opDepth]
  | 0, .neg _ => le_rfl
  | 0, .add _ _ => le_rfl
  | 0, .mul _ _ => le_rfl
  | 0, .sum _ => le_rfl
  | 0, .prod _ => le_rfl
  | k + 1, .neg a => by
    simpa [fullN, FExpr.toExpr, Expr.opDepth] using opDepth_toExpr_fullN k a
  | k + 1, .add a b => by
    simpa [fullN, FExpr.toExpr, Expr.opDepth] using
      ⟨opDepth_toExpr_fullN k a, opDepth_toExpr_fullN k b⟩
  | k + 1, .mul a b => by
    simpa [fullN, FExpr.toExpr, Expr.opDepth] using
      ⟨opDepth_toExpr_fullN k a, opDepth_toExpr_fullN k b⟩
  | k + 1, .sum es => by
    simp only [fullN, FExpr.toExpr, FExpr.toExprList_eq_map, Expr.opDepth, List.map_map,
      Nat.add_le_add_iff_right, Expr.opDepthList_le_iff, List.mem_map]
    rintro _ ⟨E, _, rfl⟩
    exact opDepth_toExpr_fullN k E
  | k + 1, .prod es => by
    simp only [fullN, FExpr.toExpr, FExpr.toExprList_eq_map, Expr.opDepth, List.map_map,
      Nat.add_le_add_iff_right, Expr.opDepthList_le_iff, List.mem_map]
    rintro _ ⟨E, _, rfl⟩
    exact opDepth_toExpr_fullN k E

end Eq

section Cert

variable [PolyTimeCertFOModel]

/-- The test of a full list of values. -/
@[blueprint "uni:lcb-decide-full-polytime"
  (statement := /-- The test that a list of values has $2^q$ entries ($q$ the number of variables)
    is polynomial-time (through $\min(|z|+1,2^q)$). -/)]
theorem decide_full_polyTime {α W : Type} [HasCode α] [HasCode W] {xs : α → List W}
    {vals : α → List ℤ} (hxs : PolyTime xs) (hvals : PolyTime vals) :
    PolyTime fun x => decide ((vals x).length = 2 ^ (xs x).length) := by
  have h : PolyTime fun x =>
      decide (min ((vals x).length + 1) (2 ^ (xs x).length) = (vals x).length) := by
    have := PTK.SumLawsCountCert.pow2Min_polyTime (N := fun x => (vals x).length + 1)
      (k := fun x => (xs x).length) (by fun_prop) (by fun_prop)
    exact PTK.LawCalcIndCert.decide_natEq_polyTime this (by fun_prop)
  refine h.congr fun x => ?_
  congr 1
  apply propext
  constructor
  · intro h'
    rcases Nat.le_total ((vals x).length + 1) (2 ^ (xs x).length) with hle | hle
    · rw [min_eq_left hle] at h'; omega
    · rw [min_eq_right hle] at h'; exact h'.symm
  · intro h'
    rw [h', min_eq_right (Nat.le_succ _)]

/-- **The full part at a constant bound is polynomial-time.** -/
@[blueprint "uni:literalscertb-fulln-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$ the full
    part at bound $k$ is a polynomial-time function of the first-order expression. -/)]
theorem fullN_polyTime {W : Type} [HasCode W] (k : ℕ) : ∀ {α : Type} [HasCode α]
    {e : α → FExpr W}, PolyTime e → PolyTime fun x => fullN k (e x) := by
  induction k with
  | zero =>
    intro α _ e he
    exact PolyTime.fexprCases (F := fun _ e => fullN 0 e)
      (f1 := fun _ c => .const c)
      (f2 := fun _ xs vals => if vals.length = 2 ^ xs.length then .tab xs vals else .const 0)
      (f3 := fun _ _ => .const 0) (f4 := fun _ _ _ => .const 0) (f5 := fun _ _ _ => .const 0)
      (f6 := fun _ _ => .const 0) (f7 := fun _ _ => .const 0)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) he (by fun_prop)
      (PolyTime.ite (decide_full_polyTime (by fun_prop) (by fun_prop)) (by fun_prop)
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  | succ k ih =>
    intro α _ e he
    have h1 := ih (α := α × FExpr W) (e := fun q => q.2) (by fun_prop)
    have h2 := ih (α := α × (FExpr W × FExpr W)) (e := fun q => q.2.1) (by fun_prop)
    have h3 := ih (α := α × (FExpr W × FExpr W)) (e := fun q => q.2.2) (by fun_prop)
    have h4 := ih (α := (α × List (FExpr W)) × FExpr W) (e := fun q => q.2) (by fun_prop)
    have h5 : PolyTime fun q : α × List (FExpr W) => q.2.map (fullN k) :=
      PolyTime.map (f := fun (_ : α × List (FExpr W)) e => fullN k e) h4 (by fun_prop)
    exact PolyTime.fexprCases (F := fun _ e => fullN (k + 1) e)
      (f1 := fun _ c => .const c)
      (f2 := fun _ xs vals => if vals.length = 2 ^ xs.length then .tab xs vals else .const 0)
      (f3 := fun _ a => .neg (fullN k a))
      (f4 := fun _ a b => .add (fullN k a) (fullN k b))
      (f5 := fun _ a b => .mul (fullN k a) (fullN k b))
      (f6 := fun _ es => .sum (es.map (fullN k)))
      (f7 := fun _ es => .prod (es.map (fullN k)))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) he (by fun_prop)
      (PolyTime.ite (decide_full_polyTime (by fun_prop) (by fun_prop)) (by fun_prop)
        (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `fullN` with an operand (the form used by `fun_prop`). -/
@[fun_prop, blueprint "uni:lcb-fulln-polytime"
  (statement := /-- The full part at a constant bound, with a polynomial-time operand, is
    polynomial-time. -/)]
theorem fullN_polyTime' {α W : Type} [HasCode α] [HasCode W] (k : ℕ) {e : α → FExpr W}
    (he : PolyTime e) : PolyTime fun x => fullN k (e x) :=
  fullN_polyTime k he

end Cert

end CertFO

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

/-! ### Restrictions over the variables `ℕ` -/

section Restrict

@[blueprint "uni:lcb-fexpr-map-id"
  (statement := /-- Renaming a first-order expression by the identity changes nothing. -/)]
theorem FExpr_map_id {V : Type*} (e : FExpr V) : e.map id = e := by
  induction e with
  | const c => rfl
  | tab xs vals => simp [FExpr.map]
  | neg a ih => simp only [FExpr.map, ih]
  | add a b iha ihb => simp only [FExpr.map, iha, ihb]
  | mul a b iha ihb => simp only [FExpr.map, iha, ihb]
  | sum es ih =>
    simp only [FExpr.map, FExpr.mapList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))
  | prod es ih =>
    simp only [FExpr.map, FExpr.mapList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))

/-- The first-order form of a restriction over `ℕ` is the restriction at depth `k`. -/
@[blueprint "uni:lcb-ofexpr-restrict-eq-restrictn"
  (statement := /-- Over $\mathbb N$, for $\mathrm{od}(e)\le k$ and $\rho(v)=r(v)$: the first-order
    form of $e^\rho$ is the restriction at depth $k$ by $r$ of the first-order form of $e$. -/)]
theorem ofExpr_restrict_eq_restrictN {ρ : ℕ → Option Bool} {r : PView}
    (hρ : ∀ v, ρ v = r.get v) (e : Expr ℕ) {k : ℕ} (hk : e.opDepth ≤ k) :
    ofExpr (e.restrict ρ) = restrictN k r (ofExpr e) := by
  have h := restrictN_ofExpr (f := id) (ρ := ρ) (r := r) hρ e k hk
  rwa [FExpr_map_id, FExpr_map_id, eq_comm] at h

@[blueprint "uni:lcb-ofexpr-tab-restrict"
  (statement := /-- The first-order form of the restriction of a table term by $\rho$
    ($\rho(v)=r(v)$) is the table term with the list of values restricted by $r$. -/)]
theorem ofExpr_tab_restrict {ρ : ℕ → Option Bool} {r : PView} (hρ : ∀ v, ρ v = r.get v)
    (xs : List ℕ) (f : List Bool → ℤ) :
    ofExpr ((tab xs f).restrict ρ) = .tab xs (restrictVals r xs (tabulate xs.length f)) := by
  have h := restrictVals_tabulate (f := id) (ρ := ρ) (r := r) hρ xs f
  rw [List.map_id] at h
  rw [h]
  simp [ofExpr, Expr.restrict]

@[blueprint "uni:lcb-map-ofatom-lits"
  (statement := /-- The first-order images of the literals of $\rho$ on $\mathbf x$ ($\rho(v)=r(v)$)
    are read from the view $r$. -/)]
theorem map_ofAtom_lits {ρ : ℕ → Option Bool} {r : PView} (hρ : ∀ v, ρ v = r.get v) :
    ∀ xs : List ℕ, (L.tabRestrictCtx.lits xs ρ).map ofAtom = xs.flatMap fun v =>
      if (r.getD v (false, false)).1 then [FAtom.lit v (r.getD v (false, false)).2] else []
  | [] => rfl
  | v :: xs => by
    have ih := map_ofAtom_lits hρ xs
    simp only [L.tabRestrictCtx.lits] at ih ⊢
    rw [List.filterMap_cons, List.flatMap_cons, hρ, PView.get]
    split_ifs with h <;> simp [ih, ofAtom]

end Restrict

/-! ### The generator of the congruence under literals depends on first-order forms only -/

section Invariance

variable {V : Type*} [DecidableEq V]

@[blueprint "uni:lcb-l-congrneg-gen-congr"
  (statement := /-- The generator of congruence for negation depends on the first-order forms of the
    two sides only. -/)]
theorem L.congrNeg.gen_congr (Γ : List (Atom V)) {a a' b b' : Expr V} (π : List (FStep V))
    (ha : ofExpr a = ofExpr b) (ha' : ofExpr a' = ofExpr b') :
    L.congrNeg.gen Γ a a' π = L.congrNeg.gen Γ b b' π := by
  simp only [L.congrNeg.gen, L.congrNeg.pack, lcert_unfold, ofJ, ofAtom, ofExpr, ofAxiom,
    List.map_cons, List.map_nil, List.map_append, List.zip_cons_cons, List.zip_nil_left, ha, ha']

@[blueprint "uni:lcb-l-congradd-gen-congr"
  (statement := /-- The generator of congruence for sums depends on the first-order forms of the
    four sides only. -/)]
theorem L.congrAdd.gen_congr (Γ : List (Atom V)) {a a' b b' c c' d d' : Expr V}
    (π₁ π₂ : List (FStep V)) (ha : ofExpr a = ofExpr c) (ha' : ofExpr a' = ofExpr c')
    (hb : ofExpr b = ofExpr d) (hb' : ofExpr b' = ofExpr d') :
    L.congrAdd.gen Γ a a' b b' π₁ π₂ = L.congrAdd.gen Γ c c' d d' π₁ π₂ := by
  simp only [L.congrAdd.gen, L.congrAdd.pack, lcert_unfold, ofJ, ofAtom, ofExpr, ofAxiom,
    List.map_cons, List.map_nil, List.map_append, List.zip_cons_cons, List.zip_nil_left, ha, ha',
    hb, hb']

@[blueprint "uni:lcb-l-congrmul-gen-congr"
  (statement := /-- The generator of congruence for products depends on the first-order forms of the
    four sides only. -/)]
theorem L.congrMul.gen_congr (Γ : List (Atom V)) {a a' b b' c c' d d' : Expr V}
    (π₁ π₂ : List (FStep V)) (ha : ofExpr a = ofExpr c) (ha' : ofExpr a' = ofExpr c')
    (hb : ofExpr b = ofExpr d) (hb' : ofExpr b' = ofExpr d') :
    L.congrMul.gen Γ a a' b b' π₁ π₂ = L.congrMul.gen Γ c c' d d' π₁ π₂ := by
  simp only [L.congrMul.gen, L.congrMul.pack, lcert_unfold, ofJ, ofAtom, ofExpr, ofAxiom,
    List.map_cons, List.map_nil, List.map_append, List.zip_cons_cons, List.zip_nil_left, ha, ha',
    hb, hb']

@[blueprint "uni:lcb-l-congrsummap-gen-map"
  (statement := /-- The generator of congruence of iterated sums over the image of an index list
    under a map is the generator over the index list with the composed families. -/)]
theorem L.congrSumMap.gen_map {ι κ : Type*} (Γ : List (Atom V)) (l : List κ) (g : κ → ι)
    (a b : ι → Expr V) (π : ι → List (FStep V)) :
    L.congrSumMap.gen Γ (l.map g) a b π =
      L.congrSumMap.gen Γ l (fun i => a (g i)) (fun i => b (g i)) (fun i => π (g i)) := by
  simp only [L.congrSumMap.gen, L.congrSumMap.pack, List.map_map,
    Function.comp_def]

@[blueprint "uni:lcb-l-congrprodmap-gen-map"
  (statement := /-- The generator of congruence of iterated products over the image of an index list
    under a map is the generator over the index list with the composed families. -/)]
theorem L.congrProdMap.gen_map {ι κ : Type*} (Γ : List (Atom V)) (l : List κ) (g : κ → ι)
    (a b : ι → Expr V) (π : ι → List (FStep V)) :
    L.congrProdMap.gen Γ (l.map g) a b π =
      L.congrProdMap.gen Γ l (fun i => a (g i)) (fun i => b (g i)) (fun i => π (g i)) := by
  simp only [L.congrProdMap.gen, L.congrProdMap.pack, List.map_map,
    Function.comp_def]

@[blueprint "uni:lcb-l-congrsummap-gen-congr"
  (statement := /-- The generator of congruence of iterated sums depends, on the indices of the
    list, on the first-order forms of the entries and on the lists of the premises only. -/)]
theorem L.congrSumMap.gen_congr {ι : Type*} (Γ : List (Atom V)) (l : List ι)
    {a b a' b' : ι → Expr V} {π π' : ι → List (FStep V)}
    (ha : ∀ i ∈ l, ofExpr (a i) = ofExpr (a' i)) (hb : ∀ i ∈ l, ofExpr (b i) = ofExpr (b' i))
    (hπ : ∀ i ∈ l, π i = π' i) :
    L.congrSumMap.gen Γ l a b π = L.congrSumMap.gen Γ l a' b' π' := by
  rw [← List.attach_map_subtype_val l, L.congrSumMap.gen_map, L.congrSumMap.gen_map]
  have ha1 : ∀ i : {x // x ∈ l}, ofExpr (a i.1) = ofExpr (a' i.1) := fun i => ha i.1 i.2
  have hb1 : ∀ i : {x // x ∈ l}, ofExpr (b i.1) = ofExpr (b' i.1) := fun i => hb i.1 i.2
  have hπ1 : (fun i : {x // x ∈ l} => π i.1) = fun i => π' i.1 := funext fun i => hπ i.1 i.2
  rw [hπ1]
  simp only [L.congrSumMap.gen, L.congrSumMap.pack, lcert_unfold, ofJ, ofAtom, ofExpr,
    ofAxiom, List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
    zip_zipWith_map, ofExprList_eq_map, ha1, hb1]

@[blueprint "uni:lcb-l-congrprodmap-gen-congr"
  (statement := /-- The generator of congruence of iterated products depends, on the indices of the
    list, on the first-order forms of the entries and on the lists of the premises only. -/)]
theorem L.congrProdMap.gen_congr {ι : Type*} (Γ : List (Atom V)) (l : List ι)
    {a b a' b' : ι → Expr V} {π π' : ι → List (FStep V)}
    (ha : ∀ i ∈ l, ofExpr (a i) = ofExpr (a' i)) (hb : ∀ i ∈ l, ofExpr (b i) = ofExpr (b' i))
    (hπ : ∀ i ∈ l, π i = π' i) :
    L.congrProdMap.gen Γ l a b π = L.congrProdMap.gen Γ l a' b' π' := by
  rw [← List.attach_map_subtype_val l, L.congrProdMap.gen_map, L.congrProdMap.gen_map]
  have ha1 : ∀ i : {x // x ∈ l}, ofExpr (a i.1) = ofExpr (a' i.1) := fun i => ha i.1 i.2
  have hb1 : ∀ i : {x // x ∈ l}, ofExpr (b i.1) = ofExpr (b' i.1) := fun i => hb i.1 i.2
  have hπ1 : (fun i : {x // x ∈ l} => π i.1) = fun i => π' i.1 := funext fun i => hπ i.1 i.2
  rw [hπ1]
  simp only [L.congrProdMap.gen, L.congrProdMap.pack, lcert_unfold, ofJ, ofAtom, ofExpr,
    ofAxiom, List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
    zip_zipWith_map, ofExprList_eq_map, ha1, hb1]

@[blueprint "uni:lcb-l-tabrestrictctx-gen-congr"
  (statement := /-- The generator of the restriction of a table under a context depends on the
    tabulation of the table only. -/)]
theorem L.tabRestrictCtx.gen_congr (Γ : List (Atom V)) (xs : List V) {f f' : List Bool → ℤ}
    (ρ : V → Option Bool) (h : tabulate xs.length f = tabulate xs.length f') :
    L.tabRestrictCtx.gen Γ xs f ρ = L.tabRestrictCtx.gen Γ xs f' ρ := by
  simp only [L.tabRestrictCtx.gen, L.tabRestrictCtx.pack, lcert_unfold, ofJ, ofAtom,
    List.map_cons, List.map_nil, ofExpr_restrict, ofExpr, h]

omit [DecidableEq V] in
@[blueprint "uni:lcb-ofexpr-restrict-nf"
  (statement := /-- The restriction of the normal form of an expression has the first-order form of
    the restriction of the expression. -/)]
theorem ofExpr_restrict_nf (ρ : V → Option Bool) (e : Expr V) :
    ofExpr ((ofExpr e).toExpr.restrict ρ) = ofExpr (e.restrict ρ) := by
  rw [ofExpr_restrict, ofExpr_restrict, ofExpr_toExpr_ofExpr]

/-- **The generator of the congruence under literals depends on the first-order form of the
expression only.** -/
@[blueprint "uni:lcb-l-restricteqaux-gen-nf"
  (statement := /-- The generator of the congruence under literals is the same on an expression and
    on its normal form (the translation of its first-order form). -/)]
theorem L.restrictEqAux.gen_nf (Γ : List (Atom V)) (ρ : V → Option Bool) (e : Expr V) :
    L.restrictEqAux.gen Γ ρ (ofExpr e).toExpr = L.restrictEqAux.gen Γ ρ e := by
  induction e using Expr.induction with
  | const c => rfl
  | tab xs g =>
    simp only [ofExpr, FExpr.toExpr, L.restrictEqAux.gen]
    exact L.tabRestrictCtx.gen_congr Γ xs ρ (tabulate_tabFun (length_tabulate _ _))
  | neg a ih =>
    simp only [ofExpr, FExpr.toExpr, L.restrictEqAux.gen, ih]
    exact L.congrNeg.gen_congr Γ _ (ofExpr_toExpr_ofExpr a) (ofExpr_restrict_nf ρ a)
  | add a b iha ihb =>
    simp only [ofExpr, FExpr.toExpr, L.restrictEqAux.gen, iha, ihb]
    exact L.congrAdd.gen_congr Γ _ _ (ofExpr_toExpr_ofExpr a) (ofExpr_restrict_nf ρ a)
      (ofExpr_toExpr_ofExpr b) (ofExpr_restrict_nf ρ b)
  | mul a b iha ihb =>
    simp only [ofExpr, FExpr.toExpr, L.restrictEqAux.gen, iha, ihb]
    exact L.congrMul.gen_congr Γ _ _ (ofExpr_toExpr_ofExpr a) (ofExpr_restrict_nf ρ a)
      (ofExpr_toExpr_ofExpr b) (ofExpr_restrict_nf ρ b)
  | sum es ih =>
    simp only [ofExpr, FExpr.toExpr, L.restrictEqAux.gen, ofExprList_eq_map,
      FExpr.toExprList_eq_map, List.map_map, L.restrictEqAux.pairs_eq, Function.comp_def]
    rw [L.congrSumMap.gen_map, L.congrSumMap.gen_map]
    exact L.congrSumMap.gen_congr Γ es (fun e _ => ofExpr_toExpr_ofExpr e)
      (fun e _ => ofExpr_restrict_nf ρ e) ih
  | prod es ih =>
    simp only [ofExpr, FExpr.toExpr, L.restrictEqAux.gen, ofExprList_eq_map,
      FExpr.toExprList_eq_map, List.map_map, L.restrictEqAux.pairs_eq, Function.comp_def]
    rw [L.congrProdMap.gen_map, L.congrProdMap.gen_map]
    exact L.congrProdMap.gen_congr Γ es (fun e _ => ofExpr_toExpr_ofExpr e)
      (fun e _ => ofExpr_restrict_nf ρ e) ih

end Invariance

/-! ### The generator of the congruence under literals at a depth bound (variables `ℕ`) -/

section Bounded

/-- The generator of the congruence under literals on the translation of the full part at
bound `k` of a first-order expression. -/
@[blueprint "uni:literalscertb-restricteqaux-genn"
  (statement := /-- For a bound $k$, the generator of the congruence under literals at bound
    $k$ of a first-order expression $E$: the generator of the library's recursion applied to
    the translation of the full part $E|_k$. On the first-order form of an expression of
    operation depth at most $k$ it is the generator of that expression. -/)]
def L.restrictEqAux.genN (k : ℕ) (Γ : List (Atom ℕ)) (ρ : ℕ → Option Bool) (E : FExpr ℕ) :
    List (FStep ℕ) :=
  L.restrictEqAux.gen Γ ρ (fullN k E).toExpr

@[blueprint "uni:lcb-l-restricteqaux-gen-eq-genn"
  (statement := /-- On an expression of operation depth at most $k$, the generator of the congruence
    under literals is its generator at bound $k$ applied to the first-order form. -/)]
theorem L.restrictEqAux.gen_eq_genN (k : ℕ) (Γ : List (Atom ℕ)) (ρ : ℕ → Option Bool)
    (e : Expr ℕ) (hk : e.opDepth ≤ k) :
    L.restrictEqAux.gen Γ ρ e = L.restrictEqAux.genN k Γ ρ (ofExpr e) := by
  rw [L.restrictEqAux.genN, fullN_ofExpr e k hk, L.restrictEqAux.gen_nf]

/-- The two steps of the restriction of a table under a context, on the list of values. -/
@[blueprint "uni:lcb-tabstepsf"
  (statement := /-- The two steps of the restriction of a table term under a context, written on the
    list of values: one raw truth-table axiom with the literals of the view $r$ and one structural
    step to the context. -/)]
def tabStepsF (G : List (FAtom ℕ)) (xs : List ℕ) (vals : List ℤ) (r : PView) :
    List (FStep ℕ) :=
  [FStep.ax (FAxiom.tt xs (xs.flatMap fun v => if (r.getD v (false, false)).1 then
      [FAtom.lit v (r.getD v (false, false)).2] else [])
      [FAtom.eq (FExpr.tab xs vals) (FExpr.tab xs (restrictVals r xs vals))]),
    FStep.struct ⟨xs.flatMap fun v => if (r.getD v (false, false)).1 then
      [FAtom.lit v (r.getD v (false, false)).2] else [],
      [FAtom.eq (FExpr.tab xs vals) (FExpr.tab xs (restrictVals r xs vals))]⟩
      ⟨G, [FAtom.eq (FExpr.tab xs vals) (FExpr.tab xs (restrictVals r xs vals))]⟩]

@[blueprint "uni:lcb-l-tabrestrictctx-gen-eq-tabstepsf"
  (statement := /-- Over $\mathbb N$ ($\rho(v)=r(v)$): the generator of the restriction of a table
    under a context is the pair of steps on the tabulation. -/)]
theorem L.tabRestrictCtx.gen_eq_tabStepsF {ρ : ℕ → Option Bool} {r : PView}
    (hρ : ∀ v, ρ v = r.get v) (Γ : List (Atom ℕ)) (xs : List ℕ) (f : List Bool → ℤ) :
    L.tabRestrictCtx.gen Γ xs f ρ = tabStepsF (Γ.map ofAtom) xs (tabulate xs.length f) r := by
  simp only [L.tabRestrictCtx.gen, L.tabRestrictCtx.pack, lcert_unfold, ofJ, ofAtom,
    List.map_cons, List.map_nil, ofExpr_tab_restrict hρ, map_ofAtom_lits hρ, ofExpr, tabStepsF,
    List.cons_append, List.nil_append]

@[blueprint "uni:lcb-l-restricteqaux-genn-const"
  (statement := /-- The generator at bound $k$ on a constant is reflexivity. -/)]
theorem L.restrictEqAux.genN_const (k : ℕ) (Γ : List (Atom ℕ)) (ρ : ℕ → Option Bool) (c : ℤ) :
    L.restrictEqAux.genN k Γ ρ (.const c) = L.eqRefl.gen Γ (.const c) := by
  cases k <;> rfl

@[blueprint "uni:lcb-l-restricteqaux-genn-tab"
  (statement := /-- The generator at bound $k$ on a table term: the steps on its list of values if
    the list is full, reflexivity of the constant $0$ otherwise. -/)]
theorem L.restrictEqAux.genN_tab {ρ : ℕ → Option Bool} {r : PView} (hρ : ∀ v, ρ v = r.get v)
    (k : ℕ) (Γ : List (Atom ℕ)) (xs : List ℕ) (vals : List ℤ) :
    L.restrictEqAux.genN k Γ ρ (.tab xs vals) =
      if vals.length = 2 ^ xs.length then tabStepsF (Γ.map ofAtom) xs vals r
      else L.eqRefl.gen Γ (.const 0) := by
  by_cases h : vals.length = 2 ^ xs.length
  · simp only [L.restrictEqAux.genN, fullN, h, ↓reduceIte, FExpr.toExpr, L.restrictEqAux.gen,
      L.tabRestrictCtx.gen_eq_tabStepsF hρ, tabulate_tabFun h]
  · simp only [L.restrictEqAux.genN, fullN, h, ↓reduceIte, FExpr.toExpr, L.restrictEqAux.gen]

@[blueprint "uni:lcb-l-restricteqaux-genn-succ-sum"
  (statement := /-- The generator at bound $k+1$ on an iterated sum: congruence of iterated sums
    over the positions of the list, with the generators at bound $k$ of the entries. -/)]
theorem L.restrictEqAux.genN_succ_sum (k : ℕ) (Γ : List (Atom ℕ)) (ρ : ℕ → Option Bool)
    (es : List (FExpr ℕ)) :
    L.restrictEqAux.genN (k + 1) Γ ρ (.sum es) = L.congrSumMap.gen Γ (List.range es.length)
      (fun i => (fullN k (es.getD i (.const 0))).toExpr)
      (fun i => (fullN k (es.getD i (.const 0))).toExpr.restrict ρ)
      (fun i => L.restrictEqAux.genN k Γ ρ (es.getD i (.const 0))) := by
  have hes : es = (List.range es.length).map fun i => es.getD i (.const 0) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]
  simp only [L.restrictEqAux.genN, fullN, FExpr.toExpr, FExpr.toExprList_eq_map, List.map_map,
    L.restrictEqAux.gen, L.restrictEqAux.pairs_eq, L.congrSumMap.gen_map]
  conv_lhs => rw [hes]
  rw [L.congrSumMap.gen_map]
  rfl

@[blueprint "uni:lcb-l-restricteqaux-genn-succ-prod"
  (statement := /-- The generator at bound $k+1$ on an iterated product: congruence of iterated
    products over the positions of the list, with the generators at bound $k$ of the entries. -/)]
theorem L.restrictEqAux.genN_succ_prod (k : ℕ) (Γ : List (Atom ℕ)) (ρ : ℕ → Option Bool)
    (es : List (FExpr ℕ)) :
    L.restrictEqAux.genN (k + 1) Γ ρ (.prod es) = L.congrProdMap.gen Γ (List.range es.length)
      (fun i => (fullN k (es.getD i (.const 0))).toExpr)
      (fun i => (fullN k (es.getD i (.const 0))).toExpr.restrict ρ)
      (fun i => L.restrictEqAux.genN k Γ ρ (es.getD i (.const 0))) := by
  have hes : es = (List.range es.length).map fun i => es.getD i (.const 0) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]
  simp only [L.restrictEqAux.genN, fullN, FExpr.toExpr, FExpr.toExprList_eq_map, List.map_map,
    L.restrictEqAux.gen, L.restrictEqAux.pairs_eq, L.congrProdMap.gen_map]
  conv_lhs => rw [hes]
  rw [L.congrProdMap.gen_map]
  rfl

end Bounded

section BoundedCert

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:lcb-img-fulln-polytime"
  (statement := /-- The first-order form of the translation of the full part at bound $k$ of a
    polynomial-time expression is polynomial-time. -/)]
theorem img_fullN_polyTime (k : ℕ) {G : α → FExpr ℕ} (hG : PolyTime G) :
    PolyTime fun x => ofExpr (fullN k (G x)).toExpr :=
  (fullN_polyTime' k hG).congr fun x => (ofExpr_toExpr_fullN k (G x)).symm

@[blueprint "uni:lcb-img-fulln-restrict-polytime"
  (statement := /-- The first-order form of the restriction by $\rho$ ($\rho(v)=r(v)$, $r$
    polynomial-time) of the translation of the full part at bound $k$ is polynomial-time. -/)]
theorem img_fullN_restrict_polyTime (k : ℕ) {ρ : α → ℕ → Option Bool} {r : α → PView}
    (hr : PolyTime r) (hρ : ∀ x v, ρ x v = (r x).get v) {G : α → FExpr ℕ} (hG : PolyTime G) :
    PolyTime fun x => ofExpr ((fullN k (G x)).toExpr.restrict (ρ x)) :=
  (show PolyTime fun x => restrictN k (r x) (fullN k (G x)) by fun_prop).congr fun x => by
    rw [ofExpr_restrict_eq_restrictN (hρ x) _ (opDepth_toExpr_fullN k (G x)),
      ofExpr_toExpr_fullN]

@[blueprint "uni:lcb-tabstepsf-polytime"
  (statement := /-- The steps of the restriction of a table term on its list of values are
    polynomial-time in their data. -/)]
theorem tabStepsF_polyTime {β : Type} [HasCode β] {G : β → List (FAtom ℕ)} {xs : β → List ℕ}
    {vals : β → List ℤ} {r : β → PView} (hG : PolyTime G) (hxs : PolyTime xs)
    (hvals : PolyTime vals) (hr : PolyTime r) :
    PolyTime fun x => tabStepsF (G x) (xs x) (vals x) (r x) := by
  unfold tabStepsF
  fun_prop

/-- **The generator of the congruence under literals at a constant bound is polynomial-time**
on every first-order expression. -/
@[blueprint "uni:literalscertb-restricteqaux-genn-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$: the
    generator of the congruence under literals at bound $k$ is a polynomial-time function of
    the first-order image of the context, the view $r$ of the partial assignment
    ($\rho(v)=r(v)$) and the first-order expression. -/)]
theorem L.restrictEqAux.genN_polyTime (k : ℕ) : ∀ {α : Type} [HasCode α]
    {Γ : α → List (Atom ℕ)} {ρ : α → ℕ → Option Bool} {r : α → PView} {E : α → FExpr ℕ},
    PolyTime (fun x => (Γ x).map ofAtom) → PolyTime r → (∀ x v, ρ x v = (r x).get v) →
      PolyTime E → PolyTime fun x => L.restrictEqAux.genN k (Γ x) (ρ x) (E x) := by
  induction k with
  | zero =>
    intro α _ Γ ρ r E hΓ hr hρ hE
    have hR : ∀ {β : Type} [HasCode β], PolyTime fun q : α × β =>
        L.eqRefl.gen (Γ q.1) (.const 0) := fun {β} _ =>
      L.eqRefl.gen_polyTime (polyTime_fst hΓ) (by simp only [ofExpr]; fun_prop)
    exact PolyTime.fexprCases (F := fun x E => L.restrictEqAux.genN 0 (Γ x) (ρ x) E)
      (f1 := fun x c => L.eqRefl.gen (Γ x) (.const c))
      (f2 := fun x xs vals => if vals.length = 2 ^ xs.length then
        tabStepsF ((Γ x).map ofAtom) xs vals (r x) else L.eqRefl.gen (Γ x) (.const 0))
      (f3 := fun x _ => L.eqRefl.gen (Γ x) (.const 0))
      (f4 := fun x _ _ => L.eqRefl.gen (Γ x) (.const 0))
      (f5 := fun x _ _ => L.eqRefl.gen (Γ x) (.const 0))
      (f6 := fun x _ => L.eqRefl.gen (Γ x) (.const 0))
      (f7 := fun x _ => L.eqRefl.gen (Γ x) (.const 0))
      (fun x c => L.restrictEqAux.genN_const 0 (Γ x) (ρ x) c)
      (fun x xs vals => L.restrictEqAux.genN_tab (hρ x) 0 (Γ x) xs vals)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hE
      (L.eqRefl.gen_polyTime (polyTime_fst hΓ) (by simp only [ofExpr]; fun_prop))
      (PolyTime.ite (decide_full_polyTime (by fun_prop) (by fun_prop))
        (tabStepsF_polyTime (polyTime_fst hΓ) (by fun_prop) (by fun_prop)
          (polyTime_fst hr)) hR)
      hR hR hR hR hR
  | succ k ih =>
    intro α _ Γ ρ r E hΓ hr hρ hE
    -- the images and the recursive calls on one argument, on two, and at a position of a list
    have hA {β : Type} [HasCode β] {G : α × β → FExpr ℕ} (hG : PolyTime G) :=
      img_fullN_polyTime k hG
    have hB {β : Type} [HasCode β] {G : α × β → FExpr ℕ} (hG : PolyTime G) :=
      img_fullN_restrict_polyTime k (ρ := fun q : α × β => ρ q.1) (polyTime_fst hr)
        (fun q v => hρ q.1 v) hG
    have hI {β : Type} [HasCode β] {G : α × β → FExpr ℕ} (hG : PolyTime G) :=
      ih (Γ := fun q : α × β => Γ q.1) (ρ := fun q => ρ q.1) (r := fun q => r q.1)
        (polyTime_fst hΓ) (polyTime_fst hr) (fun q v => hρ q.1 v) hG
    have hS : PolyTime fun q : α × List (FExpr ℕ) => L.congrSumMap.gen (Γ q.1)
        (List.range q.2.length) (fun i => (fullN k (q.2.getD i (.const 0))).toExpr)
        (fun i => (fullN k (q.2.getD i (.const 0))).toExpr.restrict (ρ q.1))
        (fun i => L.restrictEqAux.genN k (Γ q.1) (ρ q.1) (q.2.getD i (.const 0))) := by
      have h1 := polyTime_fst (β := List (FExpr ℕ)) hΓ
      have h2 := polyTime_fst (β := List (FExpr ℕ)) hr
      have hg : PolyTime fun p : (α × List (FExpr ℕ)) × ℕ => p.1.2.getD p.2 (.const 0) := by
        fun_prop
      exact L.congrSumMap.gen_polyTime h1 (by fun_prop)
        (img_fullN_polyTime k hg)
        (img_fullN_restrict_polyTime k (ρ := fun p : (α × List (FExpr ℕ)) × ℕ => ρ p.1.1)
          (polyTime_fst h2) (fun p v => hρ p.1.1 v) hg)
        (ih (Γ := fun p : (α × List (FExpr ℕ)) × ℕ => Γ p.1.1) (ρ := fun p => ρ p.1.1)
          (r := fun p => r p.1.1) (polyTime_fst h1) (polyTime_fst h2) (fun p v => hρ p.1.1 v) hg)
    have hP : PolyTime fun q : α × List (FExpr ℕ) => L.congrProdMap.gen (Γ q.1)
        (List.range q.2.length) (fun i => (fullN k (q.2.getD i (.const 0))).toExpr)
        (fun i => (fullN k (q.2.getD i (.const 0))).toExpr.restrict (ρ q.1))
        (fun i => L.restrictEqAux.genN k (Γ q.1) (ρ q.1) (q.2.getD i (.const 0))) := by
      have h1 := polyTime_fst (β := List (FExpr ℕ)) hΓ
      have h2 := polyTime_fst (β := List (FExpr ℕ)) hr
      have hg : PolyTime fun p : (α × List (FExpr ℕ)) × ℕ => p.1.2.getD p.2 (.const 0) := by
        fun_prop
      exact L.congrProdMap.gen_polyTime h1 (by fun_prop)
        (img_fullN_polyTime k hg)
        (img_fullN_restrict_polyTime k (ρ := fun p : (α × List (FExpr ℕ)) × ℕ => ρ p.1.1)
          (polyTime_fst h2) (fun p v => hρ p.1.1 v) hg)
        (ih (Γ := fun p : (α × List (FExpr ℕ)) × ℕ => Γ p.1.1) (ρ := fun p => ρ p.1.1)
          (r := fun p => r p.1.1) (polyTime_fst h1) (polyTime_fst h2) (fun p v => hρ p.1.1 v) hg)
    exact PolyTime.fexprCases (F := fun x E => L.restrictEqAux.genN (k + 1) (Γ x) (ρ x) E)
      (f1 := fun x c => L.eqRefl.gen (Γ x) (.const c))
      (f2 := fun x xs vals => if vals.length = 2 ^ xs.length then
        tabStepsF ((Γ x).map ofAtom) xs vals (r x) else L.eqRefl.gen (Γ x) (.const 0))
      (f3 := fun x a => L.congrNeg.gen (Γ x) (fullN k a).toExpr
        ((fullN k a).toExpr.restrict (ρ x)) (L.restrictEqAux.genN k (Γ x) (ρ x) a))
      (f4 := fun x a b => L.congrAdd.gen (Γ x) (fullN k a).toExpr
        ((fullN k a).toExpr.restrict (ρ x)) (fullN k b).toExpr
        ((fullN k b).toExpr.restrict (ρ x)) (L.restrictEqAux.genN k (Γ x) (ρ x) a)
        (L.restrictEqAux.genN k (Γ x) (ρ x) b))
      (f5 := fun x a b => L.congrMul.gen (Γ x) (fullN k a).toExpr
        ((fullN k a).toExpr.restrict (ρ x)) (fullN k b).toExpr
        ((fullN k b).toExpr.restrict (ρ x)) (L.restrictEqAux.genN k (Γ x) (ρ x) a)
        (L.restrictEqAux.genN k (Γ x) (ρ x) b))
      (f6 := fun x es => L.congrSumMap.gen (Γ x)
        (List.range es.length) (fun i => (fullN k (es.getD i (.const 0))).toExpr)
        (fun i => (fullN k (es.getD i (.const 0))).toExpr.restrict (ρ x))
        (fun i => L.restrictEqAux.genN k (Γ x) (ρ x) (es.getD i (.const 0))))
      (f7 := fun x es => L.congrProdMap.gen (Γ x)
        (List.range es.length) (fun i => (fullN k (es.getD i (.const 0))).toExpr)
        (fun i => (fullN k (es.getD i (.const 0))).toExpr.restrict (ρ x))
        (fun i => L.restrictEqAux.genN k (Γ x) (ρ x) (es.getD i (.const 0))))
      (fun x c => L.restrictEqAux.genN_const (k + 1) (Γ x) (ρ x) c)
      (fun x xs vals => L.restrictEqAux.genN_tab (hρ x) (k + 1) (Γ x) xs vals)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun x es => L.restrictEqAux.genN_succ_sum k (Γ x) (ρ x) es)
      (fun x es => L.restrictEqAux.genN_succ_prod k (Γ x) (ρ x) es) hE
      (L.eqRefl.gen_polyTime (polyTime_fst hΓ) (by simp only [ofExpr]; fun_prop))
      (PolyTime.ite (decide_full_polyTime (by fun_prop) (by fun_prop))
        (tabStepsF_polyTime (polyTime_fst hΓ) (by fun_prop) (by fun_prop)
          (polyTime_fst hr))
        (L.eqRefl.gen_polyTime (polyTime_fst hΓ) (by simp only [ofExpr]; fun_prop)))
      (L.congrNeg.gen_polyTime (polyTime_fst hΓ) (hA (by fun_prop)) (hB (by fun_prop))
        (hI (by fun_prop)))
      (L.congrAdd.gen_polyTime (polyTime_fst hΓ) (hA (by fun_prop)) (hB (by fun_prop))
        (hA (by fun_prop)) (hB (by fun_prop)) (hI (by fun_prop)) (hI (by fun_prop)))
      (L.congrMul.gen_polyTime (polyTime_fst hΓ) (hA (by fun_prop)) (hB (by fun_prop))
        (hA (by fun_prop)) (hB (by fun_prop)) (hI (by fun_prop)) (hI (by fun_prop)))
      hS hP

end BoundedCert

/-! ### The case split over a list of variables in closed form -/

section CasesClosed

variable {V : Type*}

/-- The steps of the case split on `v` before the first case. -/
@[blueprint "uni:lcb-casesa"
  (statement := /-- The two steps of the case split on $v$ under $\Gamma\Rightarrow\Delta$ before
    the first case: the excluded middle and its weakening. -/)]
def casesA (G D : List (FAtom V)) (v : V) : List (FStep V) :=
  [FStep.ax (FAxiom.tt [v] [] [FAtom.lit v true, FAtom.lit v false]),
    FStep.struct ⟨[], [FAtom.lit v true, FAtom.lit v false]⟩
      ⟨G, FAtom.lit v true :: FAtom.lit v false :: D⟩]

/-- The steps of the case split on `v` between the two cases. -/
@[blueprint "uni:lcb-casesb"
  (statement := /-- The two steps of the case split on $v$ between the two cases: a weakening of the
    first case and the first cut. -/)]
def casesB (G D : List (FAtom V)) (v : V) : List (FStep V) :=
  [FStep.struct ⟨FAtom.lit v true :: G, D⟩ ⟨FAtom.lit v true :: G, FAtom.lit v false :: D⟩,
    FStep.cut (FAtom.lit v true) ⟨G, FAtom.lit v false :: D⟩]

/-- The step of the case split on `v` after the second case. -/
@[blueprint "uni:lcb-casesc"
  (statement := /-- The step of the case split on $v$ after the second case: the second cut. -/)]
def casesC (G D : List (FAtom V)) (v : V) : List (FStep V) :=
  [FStep.cut (FAtom.lit v false) ⟨G, D⟩]

/-- The context of the node on the variable followed by `rest` that contains the leaf `k`,
the bit of the node being `t`. -/
@[blueprint "uni:lcb-nodectx"
  (statement := /-- The context of the node of the case tree on a variable followed by $\mathbf r$
    above the leaf $k$, its bit being $t$: the literals of $\mathbf r$ for $k$ from the bit $t+1$,
    then $\Gamma$. -/)]
def nodeCtx (G0 : List (FAtom V)) (rest : List V) (k t : ℕ) : List (FAtom V) :=
  (PTK.pairsAt k (t + 1) rest).map (fun p => FAtom.lit p.1 p.2) ++ G0

/-- `k` has the bits `s, …, s + i - 1` clear. -/
@[blueprint "uni:lcb-allzeros"
  (statement := /-- $\mathrm{zeros}(k,s,i)$: the bits $s,\dots,s+i-1$ of $k$ are $0$. -/)]
def allZeros (k s i : ℕ) : Bool := (List.range i).all fun j => !k.testBit (s + j)

@[blueprint "uni:lcb-allzeros-succ"
  (statement := /-- $\mathrm{zeros}(k,s,i+1)=\neg\mathrm{bit}_s(k)\wedge\mathrm{zeros}(k,s+1,i)$.
    -/)]
theorem allZeros_succ (k s i : ℕ) :
    allZeros k s (i + 1) = (!k.testBit s && allZeros k (s + 1) i) := by
  simp only [allZeros, List.range_succ_eq_map, List.all_cons, List.all_map, Nat.add_zero]
  congr 1
  refine List.all_congr rfl fun j => ?_
  simp only [Function.comp_apply]
  rw [Nat.add_right_comm, Nat.add_assoc]

/-- The steps of the node on `x` written before the leaf `k`: the opening steps if the leaf is
the first one of the first case, the middle steps if it is the first one of the second. -/
@[blueprint "uni:lcb-preitem"
  (statement := /-- The steps of the node on $x$ written before the leaf $k$: the middle steps if
    $\mathrm{bit}_t(k)=1$, the opening steps otherwise. -/)]
def preItem (G0 D : List (FAtom V)) (x : V) (rest : List V) (k t : ℕ) : List (FStep V) :=
  bif k.testBit t then casesB (nodeCtx G0 rest k t) D x else casesA (nodeCtx G0 rest k t) D x

/-- The steps written before the leaf `k`, outer nodes first. -/
@[blueprint "uni:lcb-prel"
  (statement := /-- The steps written before the leaf $k$ of the case tree on $(x_0,\dots,x_{n-1})$
    from the bit $s$: over $i=n-1,\dots,0$ with $\mathrm{zeros}(k,s,i)$, the steps of the node on
    $x_i$. -/)]
def preL (G0 D : List (FAtom V)) (l : List V) (k s : ℕ) : List (FStep V) :=
  (List.range l.length).reverse.flatMap fun i =>
    bif allZeros k s i then listChunkAt (fun x rest => preItem G0 D x rest k (s + i))
      (l.drop i) else []

/-- The steps written after the leaf `k`, inner nodes first. -/
@[blueprint "uni:lcb-postl"
  (statement := /-- The steps written after the leaf $k$ of the case tree from the bit $s$: over
    $i=0,\dots,n-1$ with $\mathrm{ones}(k,s,i+1)$, the closing step of the node on $x_i$. -/)]
def postL (G0 D : List (FAtom V)) (l : List V) (k s : ℕ) : List (FStep V) :=
  (List.range l.length).flatMap fun i =>
    bif PTK.allOnes k s (i + 1) then
      listChunkAt (fun x rest => casesC (nodeCtx G0 rest k (s + i)) D x) (l.drop i)
    else []

@[blueprint "uni:lcb-prel-cons"
  (statement := /-- The steps before the leaf $k$ for $(x,\mathbf x)$ from the bit $s$: those for
    $\mathbf x$ from the bit $s+1$ if $\mathrm{bit}_s(k)=0$, then the steps of the node on $x$. -/)]
theorem preL_cons (G0 D : List (FAtom V)) (x : V) (l : List V) (k s : ℕ) :
    preL G0 D (x :: l) k s =
      (bif k.testBit s then [] else preL G0 D l k (s + 1)) ++ preItem G0 D x l k s := by
  simp only [preL, List.length_cons, List.range_succ_eq_map, List.reverse_cons,
    List.flatMap_append, ← List.map_reverse, List.flatMap_map, allZeros_succ, List.drop_succ_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.drop_zero, listChunkAt,
    Nat.add_zero]
  congr 1
  · cases k.testBit s with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.true_and, Bool.cond_false]
      refine List.flatMap_congr fun j _ => ?_
      rw [Nat.add_right_comm, Nat.add_assoc]

@[blueprint "uni:lcb-postl-cons"
  (statement := /-- The steps after the leaf $k$ for $(x,\mathbf x)$ from the bit $s$: if
    $\mathrm{bit}_s(k)=1$, the closing step of the node on $x$, then those for $\mathbf x$ from the
    bit $s+1$. -/)]
theorem postL_cons (G0 D : List (FAtom V)) (x : V) (l : List V) (k s : ℕ) :
    postL G0 D (x :: l) k s = bif k.testBit s then
      casesC (nodeCtx G0 l k s) D x ++ postL G0 D l k (s + 1) else [] := by
  simp only [postL, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map, PTK.allOnes_succ, PTK.allOnes_zero, Bool.and_true, List.drop_zero,
    listChunkAt, Nat.add_zero, List.drop_succ_cons]
  cases k.testBit s with
  | false => simp
  | true =>
    simp only [Bool.true_and, Bool.cond_true]
    congr 1
    refine List.flatMap_congr fun j _ => ?_
    rw [show s + j.succ = s + 1 + j by omega, show s + (1 + 1) = s + 1 + 1 by omega]

@[blueprint "uni:lcb-nodectx-shift"
  (statement := /-- The context of a node for $m$ at the bit $t+1$ is the context for $\lfloor
    m/2\rfloor$ at the bit $t$. -/)]
theorem nodeCtx_shift (G0 : List (FAtom V)) (rest : List V) (m t : ℕ) :
    nodeCtx G0 rest m (t + 1) = nodeCtx G0 rest (m / 2) t := by
  simp only [nodeCtx, PTK.pairsAt_shift]

@[blueprint "uni:lcb-allzeros-shift"
  (statement := /-- $\mathrm{zeros}(m,s+1,i)=\mathrm{zeros}(\lfloor m/2\rfloor,s,i)$. -/)]
theorem allZeros_shift (m s i : ℕ) : allZeros m (s + 1) i = allZeros (m / 2) s i := by
  simp only [allZeros]
  refine List.all_congr rfl fun j => ?_
  rw [Nat.add_right_comm, Nat.testBit_succ]

@[blueprint "uni:lcb-prel-shift"
  (statement := /-- The steps before the leaf $m$ from the bit $s+1$ are those before the leaf
    $\lfloor m/2\rfloor$ from the bit $s$. -/)]
theorem preL_shift (G0 D : List (FAtom V)) (l : List V) (m s : ℕ) :
    preL G0 D l m (s + 1) = preL G0 D l (m / 2) s := by
  simp only [preL, allZeros_shift]
  refine List.flatMap_congr fun i _ => ?_
  congr 1
  simp only [preItem, Nat.add_right_comm s 1 i, Nat.testBit_succ, nodeCtx_shift]

@[blueprint "uni:lcb-postl-shift"
  (statement := /-- The steps after the leaf $m$ from the bit $s+1$ are those after the leaf
    $\lfloor m/2\rfloor$ from the bit $s$. -/)]
theorem postL_shift (G0 D : List (FAtom V)) (l : List V) (m s : ℕ) :
    postL G0 D l m (s + 1) = postL G0 D l (m / 2) s := by
  simp only [postL]
  refine List.flatMap_congr fun i _ => ?_
  have e1 : PTK.allOnes m (s + 1) (i + 1) = PTK.allOnes (m / 2) s (i + 1) := by
    simp only [PTK.allOnes]
    refine List.all_congr rfl fun j => ?_
    rw [Nat.add_right_comm, Nat.testBit_succ]
  simp only [e1, Nat.add_right_comm s 1 i, nodeCtx_shift]

section Gen

variable [DecidableEq V]

/-- The case tree with leaves that see their context: a case split on the head, the two
halves by recursion under the extended contexts; the leaf at the list of values `bs` (in the
order of the reversed list) with the context `Γ'` is `ψ Γ' bs`. -/
@[blueprint "uni:lcb-l-caseslistsharp-geng"
  (statement := /-- The case tree whose leaves see their context: a case split on the head of the
    list, the two halves by recursion under the context extended by the literal. -/)]
def L.casesListSharp.genG (Δ : List (Atom V)) :
    List V → List (Atom V) → (List (Atom V) → List Bool → List (FStep V)) → List (FStep V)
  | [], Γ, ψ => ψ Γ []
  | v :: r, Γ, ψ => L.casesLit.gen Γ Δ v
      (L.casesListSharp.genG Δ r (Atom.lit v true :: Γ) fun Γ' bs => ψ Γ' (bs ++ [true]))
      (L.casesListSharp.genG Δ r (Atom.lit v false :: Γ) fun Γ' bs => ψ Γ' (bs ++ [false]))

@[blueprint "uni:lcb-l-caseslistsharp-genr-eq-geng"
  (statement := /-- The generator of the case split on the reversed list is the case tree whose
    leaves ignore their context. -/)]
theorem L.casesListSharp.genR_eq_genG (Δ : List (Atom V)) :
    ∀ (r : List V) (Γ : List (Atom V)) (π : List Bool → List (FStep V)),
      L.casesListSharp.genR Δ r Γ π = L.casesListSharp.genG Δ r Γ fun _ bs => π bs
  | [], _, _ => rfl
  | v :: r, Γ, π => by
    simp only [L.casesListSharp.genR, L.casesListSharp.genG,
      L.casesListSharp.genR_eq_genG Δ r]

/-- A new innermost variable: every leaf becomes a case split on it. -/
@[blueprint "uni:lcb-l-caseslistsharp-geng-snoc"
  (statement := /-- A new innermost variable $w$ replaces every leaf of the case tree by a case
    split on $w$ under the context of the leaf. -/)]
theorem L.casesListSharp.genG_snoc (Δ : List (Atom V)) (w : V) :
    ∀ (r : List V) (Γ : List (Atom V)) (ψ : List (Atom V) → List Bool → List (FStep V)),
      L.casesListSharp.genG Δ (r ++ [w]) Γ ψ = L.casesListSharp.genG Δ r Γ fun Γ' bs =>
        L.casesLit.gen Γ' Δ w (ψ (Atom.lit w true :: Γ') (true :: bs))
          (ψ (Atom.lit w false :: Γ') (false :: bs))
  | [], _, _ => rfl
  | v :: r, Γ, ψ => by
    simp only [List.cons_append, L.casesListSharp.genG, L.casesListSharp.genG_snoc Δ w r]

@[blueprint "uni:lcb-l-caseslit-gen-eq-abc"
  (statement := /-- The generator of the case split on a literal is: the opening steps, the first
    case, the middle steps, the second case, the closing step. -/)]
theorem L.casesLit.gen_eq_abc (Γ Δ : List (Atom V)) (v : V) (π₁ π₀ : List (FStep V)) :
    L.casesLit.gen Γ Δ v π₁ π₀ = casesA (Γ.map ofAtom) (Δ.map ofAtom) v ++ π₁ ++
      casesB (Γ.map ofAtom) (Δ.map ofAtom) v ++ π₀ ++ casesC (Γ.map ofAtom) (Δ.map ofAtom) v := by
  simp only [L.casesLit.gen, L.casesLit.pack, lcert_unfold, ofJ, ofAtom, List.map_cons,
    List.map_nil, List.nil_append, List.append_assoc, List.cons_append, casesA, casesB, casesC]

/-- **The case tree in closed form**: a concatenation over the `2 ^ |X|` leaves, each with the
steps of the nodes that it opens before it and those that it closes after it. -/
@[blueprint "uni:lcb-l-caseslistsharp-geng-closed"
  (statement := /-- The case tree on the reversed list $X$ in closed form: a concatenation over the
    leaves $k<2^{|X|}$ of the steps before the leaf, the leaf under the literals of $X$ for $k$ and
    the values $\mathrm{bits}(k,0,|X|)$, and the steps after the leaf. -/)]
theorem L.casesListSharp.genG_closed (Γ Δ : List (Atom V)) :
    ∀ (X : List V) (ψ : List (Atom V) → List Bool → List (FStep V)),
      L.casesListSharp.genG Δ X.reverse Γ ψ = (List.range (2 ^ X.length)).flatMap fun k =>
        preL (Γ.map ofAtom) (Δ.map ofAtom) X k 0 ++
          ψ ((PTK.pairsAt k 0 X).map (fun p => Atom.lit p.1 p.2) ++ Γ)
            (PTK.bitsAt k 0 X.length) ++ postL (Γ.map ofAtom) (Δ.map ofAtom) X k 0
  | [], ψ => by simp [L.casesListSharp.genG, preL, postL, PTK.pairsAt_nil, PTK.bitsAt]
  | w :: X, ψ => by
    rw [List.reverse_cons, L.casesListSharp.genG_snoc, L.casesListSharp.genG_closed Γ Δ X,
      List.length_cons, pow_succ, PTK.range_mul_two_pairs, List.flatMap_assoc]
    refine List.flatMap_congr fun k _ => ?_
    have h0 : (2 * k).testBit 0 = false := by simp [Nat.testBit_zero]
    have h1 : (2 * k + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    have e0 : 2 * k / 2 = k := by omega
    have e1 : (2 * k + 1) / 2 = k := by omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, preL_cons, postL_cons,
      preItem, PTK.bitsAt_succ, PTK.bitsAt_shift, PTK.pairsAt_cons, PTK.pairsAt_shift,
      preL_shift, postL_shift, h0, h1, e0, e1, Bool.cond_false, Bool.cond_true,
      Bool.not_false, Bool.not_true, L.casesLit.gen_eq_abc, List.map_cons, List.map_append,
      List.map_map, Function.comp_def, ofAtom, nodeCtx, List.append_assoc, List.cons_append,
      List.nil_append]

/-- **The generator of the case split in closed form.** -/
@[blueprint "uni:literalscertb-caseslistsharp-gen-closed"
  (statement := /-- The generator of the case split over a list $X$ of $q$ variables is the
    concatenation over the leaves $k<2^q$ of: the steps of the nodes that the leaf opens (outer
    nodes first: the opening steps of a node whose first case starts at $k$, the middle steps
    of a node whose second case starts at $k$), the list $\pi(b)$ of the case with the values
    $b_i=\neg\mathrm{bit}_i(k)$, and the closing steps of the nodes whose second case ends at
    $k$ (inner nodes first). -/)]
theorem L.casesListSharp.gen_closed (X : List V) (Γ Δ : List (Atom V))
    (π : List Bool → List (FStep V)) :
    L.casesListSharp.gen X Γ Δ π = (List.range (2 ^ X.length)).flatMap fun k =>
      preL (Γ.map ofAtom) (Δ.map ofAtom) X k 0 ++ π (PTK.bitsAt k 0 X.length) ++
        postL (Γ.map ofAtom) (Δ.map ofAtom) X k 0 := by
  rw [L.casesListSharp.gen, L.casesListSharp.genR_eq_genG, L.casesListSharp.genG_closed]

end Gen

end CasesClosed

section CasesCert

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

@[fun_prop, blueprint "uni:lcb-nodectx-polytime"
  (statement := /-- The context of a node is polynomial-time in its data. -/)]
theorem nodeCtx_polyTime {G0 : α → List (FAtom W)} {rest : α → List W} {k t : α → ℕ}
    (hG : PolyTime G0) (hr : PolyTime rest) (hk : PolyTime k) (ht : PolyTime t) :
    PolyTime fun x => nodeCtx (G0 x) (rest x) (k x) (t x) := by
  unfold nodeCtx
  fun_prop

@[fun_prop, blueprint "uni:lcb-allzeros-polytime"
  (statement := /-- $x\mapsto\mathrm{zeros}(k_x,s_x,i_x)$ is polynomial-time if $k,s,i$ are (in
    unary). -/)]
theorem allZeros_polyTime {k s i : α → ℕ} (hk : PolyTime k) (hs : PolyTime s)
    (hi : PolyTime i) : PolyTime fun x => allZeros (k x) (s x) (i x) := by
  have h : PolyTime fun x =>
      decide ((((List.range (i x)).filter fun j => !(k x).testBit (s x + j))).length = i x) :=
    PTK.LawCalcIndCert.decide_natEq_polyTime (by fun_prop) hi
  refine h.congr fun x => ?_
  simp only [allZeros]
  have e := List.length_filter_eq_length_iff (l := List.range (i x))
    (p := fun j => !(k x).testBit (s x + j))
  rw [List.length_range] at e
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true, e]

@[fun_prop, blueprint "uni:lcb-preitem-polytime"
  (statement := /-- The steps of a node before a leaf are polynomial-time in their data. -/)]
theorem preItem_polyTime {G0 D : α → List (FAtom W)} {v : α → W} {rest : α → List W}
    {k t : α → ℕ} (hG : PolyTime G0) (hD : PolyTime D) (hv : PolyTime v) (hr : PolyTime rest)
    (hk : PolyTime k) (ht : PolyTime t) :
    PolyTime fun x => preItem (G0 x) (D x) (v x) (rest x) (k x) (t x) := by
  unfold preItem casesA casesB
  exact PolyTime.cond (by fun_prop) (by fun_prop) (by fun_prop)

@[blueprint "uni:lcb-prel-polytime"
  (statement := /-- The steps before a leaf are polynomial-time in their data. -/)]
theorem preL_polyTime {G0 D : α → List (FAtom W)} {l : α → List W} {k s : α → ℕ}
    (hG : PolyTime G0) (hD : PolyTime D) (hl : PolyTime l) (hk : PolyTime k)
    (hs : PolyTime s) : PolyTime fun x => preL (G0 x) (D x) (l x) (k x) (s x) := by
  unfold preL
  refine PolyTime.flatMap ?_ (by fun_prop)
  refine PolyTime.cond (by fun_prop) ?_ (PolyTime.const _)
  exact PTK.listChunkAt_input_polyTime (F := fun p : α × ℕ => fun e r =>
    preItem (G0 p.1) (D p.1) e r (k p.1) (s p.1 + p.2)) (by fun_prop) (by fun_prop)

@[blueprint "uni:lcb-postl-polytime"
  (statement := /-- The steps after a leaf are polynomial-time in their data. -/)]
theorem postL_polyTime {G0 D : α → List (FAtom W)} {l : α → List W} {k s : α → ℕ}
    (hG : PolyTime G0) (hD : PolyTime D) (hl : PolyTime l) (hk : PolyTime k)
    (hs : PolyTime s) : PolyTime fun x => postL (G0 x) (D x) (l x) (k x) (s x) := by
  unfold postL
  refine PolyTime.flatMap ?_ (by fun_prop)
  refine PolyTime.cond (by fun_prop) ?_ (PolyTime.const _)
  exact PTK.listChunkAt_input_polyTime (F := fun p : α × ℕ => fun e r =>
    casesC (nodeCtx (G0 p.1) r (k p.1) (s p.1 + p.2)) (D p.1) e) (by unfold casesC; fun_prop)
    (by fun_prop)

@[fun_prop, blueprint "uni:lcb-bitsat-polytime"
  (statement := /-- $x\mapsto\mathrm{bits}(k_x,s_x,n_x)$ is polynomial-time if $k,s,n$ are (in
    unary). -/)]
theorem bitsAt_polyTime {k s n : α → ℕ} (hk : PolyTime k) (hs : PolyTime s) (hn : PolyTime n) :
    PolyTime fun x => PTK.bitsAt (k x) (s x) (n x) := by
  unfold PTK.bitsAt
  fun_prop

/-- **The generator of the case split is polynomial-time**, given a unary bound
`N ≥ 2 ^ |X|`. -/
@[blueprint "uni:literalscertb-caseslistsharp-gen-polytime"
  (statement := /-- The generator of the case split over a list $X$ of variables is
    polynomial-time in $X$, the first-order images of the context and the succedent, the
    family of the cases (as a function of the input and the list of values) and a unary bound
    $N\ge2^{|X|}$: by its closed form, a concatenation over the first $\min(N,2^{|X|})$
    numbers. -/)]
theorem L.casesListSharp.gen_polyTime_closed [DecidableEq W] {X : α → List W}
    {Γ Δ : α → List (Atom W)} {π : α → List Bool → List (FStep W)} {N : α → ℕ}
    (hX : PolyTime X) (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hΔ : PolyTime fun x => (Δ x).map ofAtom) (hπ : PolyTime fun p : α × List Bool => π p.1 p.2)
    (hN : PolyTime N) (hXN : ∀ x, 2 ^ (X x).length ≤ N x) :
    PolyTime fun x => L.casesListSharp.gen (X x) (Γ x) (Δ x) (π x) := by
  have hn : PolyTime fun x => min (N x) (2 ^ (X x).length) :=
    PTK.SumLawsCountCert.pow2Min_polyTime hN (by fun_prop)
  have hleaf : PolyTime fun q : α × ℕ => π q.1 (PTK.bitsAt q.2 0 (X q.1).length) :=
    PolyTime.comp (g := fun q : α × ℕ => (q.1, PTK.bitsAt q.2 0 (X q.1).length)) hπ
      (by fun_prop)
  have h : PolyTime fun x => (List.range (min (N x) (2 ^ (X x).length))).flatMap fun k =>
      preL ((Γ x).map ofAtom) ((Δ x).map ofAtom) (X x) k 0 ++
        π x (PTK.bitsAt k 0 (X x).length) ++
          postL ((Γ x).map ofAtom) ((Δ x).map ofAtom) (X x) k 0 :=
    PolyTime.flatMap (PolyTime.append (PolyTime.append
      (preL_polyTime (polyTime_fst hΓ) (polyTime_fst hΔ) (polyTime_fst hX) (by fun_prop)
        (PolyTime.const _)) hleaf)
      (postL_polyTime (polyTime_fst hΓ) (polyTime_fst hΔ) (polyTime_fst hX) (by fun_prop)
        (PolyTime.const _))) (PolyTime.range hn)
  refine h.congr fun x => ?_
  rw [min_eq_right (hXN x), L.casesListSharp.gen_closed]

end CasesCert

end Cert

end TC0SubExp
