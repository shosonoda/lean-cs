import TC0SubExp.Uniform.Cert.ListsB
import TC0SubExp.Certified.ProdSum

/-!
# General distributivity and the rules in budget form with their lists named (stage U5, M)

Every producing statement of `Certified/ProdSum.lean` as a pack `L.X.pack` whose witness is the
generator `L.X.gen` of a list of flat first-order steps, and whose property is the library's
statement with `Derives` replaced by `LRealizes`; the realized statement is `LRealizes.X`, and
the library's statement is recovered from it (`example : type_of% @Derives.X`).

Names: `Derives.x_y₀` ↦ `LRealizes.x_y₀` with generator `L.xY₀.gen`; `Derives.x_y` ↦
`LRealizes.x_y`, `L.xY.gen`.

* **General distributivity** (`prod_sum_aux`, an induction on the list of factors). The
  library's statement is about choice functions with a default value `dflt`
  (`Cert.piList`); the proof of `prod_sum_piFinset` takes the default by choice
  (`(hne i).choose`). A generator cannot follow a choice, and it does not need to: for a list
  of factors without repetition, the terms of the expansion depend only on the lists of the
  entries of the factors (`piTerms_eq_expand`: `piTerms Λ dflt a l` is the list of the products
  of `expand (l.map fun i => (Λ i).map (a i))`, the choice sequences of these lists). The
  generator `L.prodSum.gen Ls` is a recursion on that list of lists `Ls` (the decidable datum
  that replaces the choice functions and their default), and the induction is run on `Ls`
  (`LRealizes.prod_sum_list`); the library's statements follow unchanged. The families of the
  step are indexed by numbers (positions in the expansion and in the factor), as the
  certificates require.
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

universe u

/-! ### Combinators without size conditions -/

section Budget

variable {V : Type u} [DecidableEq V]

namespace L

/-- `Cert.Derives.eq_trans₀`. -/
def eqTrans₀.pack (a b d : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ},
      LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq a b]) → LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq b d]) →
      LRealizes ρ H c (13 * (s₁ + s₂)) ([] ⟹ᶜ [.eq a d])} :=
  ⟨_, fun h₁ h₂ => by
    have w₁ := Derives.size_le_cost h₁.derives
    have w₂ := Derives.size_le_cost h₂.derives
    refine (LRealizes.eq_trans h₁ h₂).mono_cost ?_
    simp only [Atom.sizeList_nil]
    omega⟩

/-- The generator of `eq_trans₀`. -/
def eqTrans₀.gen (a b d : Expr V) (π₁ π₂ : List (FStep V)) : List (FStep V) :=
  (eqTrans₀.pack a b d π₁ π₂).1

end L

@[blueprint "uni:prodsum-eq-trans"
  (statement := /-- \emph{Transitivity in budget form, with the list named}: if $\pi_1$, $\pi_2$
    realize $\mathsf{Cert}[c,s_1]\vdash\ \Rightarrow a=b$ and
    $\mathsf{Cert}[c,s_2]\vdash\ \Rightarrow b=d$, the generator realizes
    $\mathsf{Cert}[c,\ 13(s_1+s_2)]\vdash\ \Rightarrow a=d$. -/)]
theorem LRealizes.eq_trans₀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ} {a b d : Expr V}
    {π₁ π₂ : List (FStep V)} (h₁ : LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq a b]))
    (h₂ : LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq b d])) :
    LRealizes (L.eqTrans₀.gen a b d π₁ π₂) H c (13 * (s₁ + s₂)) ([] ⟹ᶜ [.eq a d]) :=
  (L.eqTrans₀.pack a b d π₁ π₂).2 h₁ h₂

namespace L

/-- `Cert.Derives.eq_symm₀`. -/
def eqSymm₀.pack (a b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s ([] ⟹ᶜ [.eq a b]) → LRealizes ρ H c (9 * s) ([] ⟹ᶜ [.eq b a])} :=
  ⟨_, fun h => by
    have w := Derives.size_le_cost h.derives
    refine (LRealizes.eq_symm h).mono_cost ?_
    simp only [Atom.sizeList_nil]
    omega⟩

/-- The generator of `eq_symm₀`. -/
def eqSymm₀.gen (a b : Expr V) (π : List (FStep V)) : List (FStep V) := (eqSymm₀.pack a b π).1

end L

@[blueprint "uni:prodsum-eq-symm"
  (statement := /-- \emph{Symmetry in budget form, with the list named}: if $\pi$ realizes
    $\mathsf{Cert}[c,s]\vdash\ \Rightarrow a=b$, the generator realizes
    $\mathsf{Cert}[c,\ 9s]\vdash\ \Rightarrow b=a$. -/)]
theorem LRealizes.eq_symm₀ {H : Set (Judgement V)} {c s : ℕ} {a b : Expr V}
    {π : List (FStep V)} (h : LRealizes π H c s ([] ⟹ᶜ [.eq a b])) :
    LRealizes (L.eqSymm₀.gen a b π) H c (9 * s) ([] ⟹ᶜ [.eq b a]) :=
  (L.eqSymm₀.pack a b π).2 h

namespace L

/-- `Cert.Derives.congr_mul₀`. -/
def congrMul₀.pack (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ},
      LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq a a']) → LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq b b']) →
      max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c →
      LRealizes ρ H c (13 * (s₁ + s₂)) ([] ⟹ᶜ [.eq (mul a b) (mul a' b')])} :=
  ⟨_, fun h₁ h₂ hc => by
    have w₁ := Derives.size_le_cost h₁.derives
    have w₂ := Derives.size_le_cost h₂.derives
    refine (LRealizes.congr_mul h₁ h₂ hc).mono_cost ?_
    simp only [Atom.sizeList_nil]
    omega⟩

/-- The generator of `congr_mul₀`. -/
def congrMul₀.gen (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) : List (FStep V) :=
  (congrMul₀.pack a a' b b' π₁ π₂).1

end L

@[blueprint "uni:prodsum-congr-mul"
  (statement := /-- \emph{Congruence of a product in budget form, with the list named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.congr_mul₀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ} {a a' b b' : Expr V}
    {π₁ π₂ : List (FStep V)} (h₁ : LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq a a']))
    (h₂ : LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq b b']))
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    LRealizes (L.congrMul₀.gen a a' b b' π₁ π₂) H c (13 * (s₁ + s₂))
      ([] ⟹ᶜ [.eq (mul a b) (mul a' b')]) :=
  (L.congrMul₀.pack a a' b b' π₁ π₂).2 h₁ h₂ hc

namespace L

/-- `Cert.Derives.eq_refl₀`. -/
def eqRefl₀.pack (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, a.size ≤ W → a.opDepth ≤ c →
      LRealizes ρ H c (4 * W + 4) ([] ⟹ᶜ [.eq a a])} :=
  ⟨_, fun {H c W} ha hc => by
    refine (LRealizes.eq_refl (H := H) (Γ := []) a (Example.depthList_nil_le c) hc).mono_cost ?_
    simp only [Atom.sizeList_nil]
    omega⟩

/-- The generator of `eq_refl₀`. -/
def eqRefl₀.gen (a : Expr V) : List (FStep V) := (eqRefl₀.pack a).1

end L

@[blueprint "uni:prodsum-eq-refl"
  (statement := /-- \emph{Reflexivity in budget form, with the list named}: for $|a|\le W$ and
    $\mathrm{od}(a)\le c$ the generator realizes
    $\mathsf{Cert}[c,\ 4W+4]\vdash\ \Rightarrow a=a$. -/)]
theorem LRealizes.eq_refl₀ {H : Set (Judgement V)} {c : ℕ} (a : Expr V) {W : ℕ}
    (ha : a.size ≤ W) (hc : a.opDepth ≤ c) :
    LRealizes (L.eqRefl₀.gen a) H c (4 * W + 4) ([] ⟹ᶜ [.eq a a]) :=
  (L.eqRefl₀.pack a).2 ha hc

namespace L

/-- `Cert.Derives.mul_left₀`. -/
def mulLeft₀.pack (a b b' : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s W : ℕ}, a.size ≤ W →
      LRealizes π H c s ([] ⟹ᶜ [.eq b b']) →
      max a.opDepth (max b.opDepth b'.opDepth) + 1 ≤ c →
      LRealizes ρ H c (13 * (4 * W + 4 + s)) ([] ⟹ᶜ [.eq (mul a b) (mul a b')])} :=
  ⟨_, fun ha h hc =>
    LRealizes.congr_mul₀ (LRealizes.eq_refl₀ a ha (by omega)) h (by omega)⟩

/-- The generator of `mul_left₀`. -/
def mulLeft₀.gen (a b b' : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (mulLeft₀.pack a b b' π).1

end L

@[blueprint "uni:prodsum-mul-left"
  (statement := /-- \emph{Multiplication on the left in budget form, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_left₀ {H : Set (Judgement V)} {c : ℕ} (a : Expr V) {s W : ℕ}
    {b b' : Expr V} {π : List (FStep V)} (ha : a.size ≤ W)
    (h : LRealizes π H c s ([] ⟹ᶜ [.eq b b']))
    (hc : max a.opDepth (max b.opDepth b'.opDepth) + 1 ≤ c) :
    LRealizes (L.mulLeft₀.gen a b b' π) H c (13 * (4 * W + 4 + s))
      ([] ⟹ᶜ [.eq (mul a b) (mul a b')]) :=
  (L.mulLeft₀.pack a b b' π).2 ha h hc

namespace L

/-- `Cert.Derives.mul_right₀`. -/
def mulRight₀.pack (b a a' : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s W : ℕ}, b.size ≤ W →
      LRealizes π H c s ([] ⟹ᶜ [.eq a a']) →
      max (max a.opDepth a'.opDepth) b.opDepth + 1 ≤ c →
      LRealizes ρ H c (13 * (s + (4 * W + 4))) ([] ⟹ᶜ [.eq (mul a b) (mul a' b)])} :=
  ⟨_, fun hb h hc =>
    LRealizes.congr_mul₀ h (LRealizes.eq_refl₀ b hb (by omega)) (by omega)⟩

/-- The generator of `mul_right₀`. -/
def mulRight₀.gen (b a a' : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (mulRight₀.pack b a a' π).1

end L

@[blueprint "uni:prodsum-mul-right"
  (statement := /-- \emph{Multiplication on the right in budget form, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_right₀ {H : Set (Judgement V)} {c : ℕ} (b : Expr V) {s W : ℕ}
    {a a' : Expr V} {π : List (FStep V)} (hb : b.size ≤ W)
    (h : LRealizes π H c s ([] ⟹ᶜ [.eq a a']))
    (hc : max (max a.opDepth a'.opDepth) b.opDepth + 1 ≤ c) :
    LRealizes (L.mulRight₀.gen b a a' π) H c (13 * (s + (4 * W + 4)))
      ([] ⟹ᶜ [.eq (mul a b) (mul a' b)]) :=
  (L.mulRight₀.pack b a a' π).2 hb h hc

namespace L

/-- `Cert.Derives.congr_sum₀`; the premises are a family of lists indexed like the
expressions. -/
def congrSum₀.pack {ι : Type*} (l : List ι) (a b : ι → Expr V) (π : ι → List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c t W : ℕ}, l.length ≤ W →
      (∀ j ∈ l, LRealizes (π j) H c t ([] ⟹ᶜ [.eq (a j) (b j)])) →
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c →
      LRealizes ρ H c (8 * (W + 1) ^ 2 * (t + 1))
        ([] ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))])} :=
  ⟨_, fun {H c t W} hl h hc => by
    have hS := Derives.sizeList_le_of_forall l a b fun j hj => (h j hj).derives
    refine (LRealizes.congr_sum_map (Γ := []) l a b π (fun _ => t) h
      (Example.depthList_nil_le c) hc).mono_cost ?_
    have e : (l.map fun _ => t).sum = l.length * t := by simp
    rw [e]
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Derives.congr_arith hl hS⟩

/-- The generator of `congr_sum₀`. -/
def congrSum₀.gen {ι : Type*} (l : List ι) (a b : ι → Expr V) (π : ι → List (FStep V)) :
    List (FStep V) :=
  (congrSum₀.pack l a b π).1

end L

@[blueprint "uni:prodsum-congr-sum"
  (statement := /-- \emph{Congruence of sums in budget form, with the lists named}: if $\pi_j$
    realizes $\mathsf{Cert}[c,t]\vdash\ \Rightarrow a_j=b_j$ for every $j\in l$, then under the
    hypotheses and with the cost of the library's rule the generator realizes
    $\Rightarrow\sum(a_j)_{j\in l}=\sum(b_j)_{j\in l}$. -/)]
theorem LRealizes.congr_sum₀ {H : Set (Judgement V)} {c : ℕ} {ι : Type*} (l : List ι)
    (a b : ι → Expr V) (π : ι → List (FStep V)) {t W : ℕ} (hl : l.length ≤ W)
    (h : ∀ j ∈ l, LRealizes (π j) H c t ([] ⟹ᶜ [.eq (a j) (b j)]))
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    LRealizes (L.congrSum₀.gen l a b π) H c (8 * (W + 1) ^ 2 * (t + 1))
      ([] ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))]) :=
  (L.congrSum₀.pack l a b π).2 hl h hc

namespace L

/-- `Cert.Derives.congr_prod₀`. -/
def congrProd₀.pack {ι : Type*} (l : List ι) (a b : ι → Expr V) (π : ι → List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c t W : ℕ}, l.length ≤ W →
      (∀ j ∈ l, LRealizes (π j) H c t ([] ⟹ᶜ [.eq (a j) (b j)])) →
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c →
      LRealizes ρ H c (8 * (W + 1) ^ 2 * (t + 1))
        ([] ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))])} :=
  ⟨_, fun {H c t W} hl h hc => by
    have hS := Derives.sizeList_le_of_forall l a b fun j hj => (h j hj).derives
    refine (LRealizes.congr_prod_map (Γ := []) l a b π (fun _ => t) h
      (Example.depthList_nil_le c) hc).mono_cost ?_
    have e : (l.map fun _ => t).sum = l.length * t := by simp
    rw [e]
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Derives.congr_arith hl hS⟩

/-- The generator of `congr_prod₀`. -/
def congrProd₀.gen {ι : Type*} (l : List ι) (a b : ι → Expr V) (π : ι → List (FStep V)) :
    List (FStep V) :=
  (congrProd₀.pack l a b π).1

end L

@[blueprint "uni:prodsum-congr-prod"
  (statement := /-- \emph{Congruence of products in budget form, with the lists named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.congr_prod₀ {H : Set (Judgement V)} {c : ℕ} {ι : Type*} (l : List ι)
    (a b : ι → Expr V) (π : ι → List (FStep V)) {t W : ℕ} (hl : l.length ≤ W)
    (h : ∀ j ∈ l, LRealizes (π j) H c t ([] ⟹ᶜ [.eq (a j) (b j)]))
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    LRealizes (L.congrProd₀.gen l a b π) H c (8 * (W + 1) ^ 2 * (t + 1))
      ([] ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))]) :=
  (L.congrProd₀.pack l a b π).2 hl h hc

/-! ### Leaves in budget form -/

namespace L

/-- `Cert.Derives.tt_eq₀`. -/
def ttEq₀.pack (X : List V) (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, 2 ^ X.length ≤ W →
      a.size + b.size ≤ W → a.vars ⊆ X → b.vars ⊆ X →
      (∀ σ : V → Bool, a.eval σ = b.eval σ) → max a.opDepth b.opDepth ≤ c →
      LRealizes ρ H c (W * (W + 2)) ([] ⟹ᶜ [.eq a b])} :=
  ⟨_, fun hX hW ha hb hval hc =>
    (LRealizes.tt_eq X a b ha hb hval hc).mono_cost (Nat.mul_le_mul hX (by omega))⟩

/-- The generator of `tt_eq₀`. -/
def ttEq₀.gen (X : List V) (a b : Expr V) : List (FStep V) := (ttEq₀.pack X a b).1

end L

@[blueprint "uni:prodsum-tt-eq"
  (statement := /-- \emph{Truth-table equality in budget form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.tt_eq₀ {H : Set (Judgement V)} {c : ℕ} (X : List V) (a b : Expr V) {W : ℕ}
    (hX : 2 ^ X.length ≤ W) (hW : a.size + b.size ≤ W) (ha : a.vars ⊆ X) (hb : b.vars ⊆ X)
    (hval : ∀ σ : V → Bool, a.eval σ = b.eval σ) (hc : max a.opDepth b.opDepth ≤ c) :
    LRealizes (L.ttEq₀.gen X a b) H c (W * (W + 2)) ([] ⟹ᶜ [.eq a b]) :=
  (L.ttEq₀.pack X a b).2 hX hW ha hb hval hc

namespace L

/-- `Cert.Derives.closed_eq₀`. -/
def closedEq₀.pack (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, a.size + b.size ≤ W →
      a.vars = [] → b.vars = [] → (∀ σ : V → Bool, a.eval σ = b.eval σ) →
      max a.opDepth b.opDepth ≤ c → LRealizes ρ H c (2 * W + 4) ([] ⟹ᶜ [.eq a b])} :=
  ⟨_, fun {H c W} hW ha hb hval hc => by
    refine (LRealizes.closed_eq (H := H) (Γ := []) a b ha hb hval (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil]
    omega⟩

/-- The generator of `closed_eq₀`. -/
def closedEq₀.gen (a b : Expr V) : List (FStep V) := (closedEq₀.pack a b).1

end L

@[blueprint "uni:prodsum-closed-eq"
  (statement := /-- \emph{Closed evaluation in budget form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.closed_eq₀ {H : Set (Judgement V)} {c : ℕ} (a b : Expr V) {W : ℕ}
    (hW : a.size + b.size ≤ W) (ha : a.vars = []) (hb : b.vars = [])
    (hval : ∀ σ : V → Bool, a.eval σ = b.eval σ) (hc : max a.opDepth b.opDepth ≤ c) :
    LRealizes (L.closedEq₀.gen a b) H c (2 * W + 4) ([] ⟹ᶜ [.eq a b]) :=
  (L.closedEq₀.pack a b).2 hW ha hb hval hc

namespace L

/-- `Cert.Derives.prod_cons₀`. -/
def prodCons₀.pack (a : Expr V) (bs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, a.size + sizeList bs ≤ W →
      max a.opDepth (opDepthList bs) + 3 ≤ c →
      LRealizes ρ H c (1000 * (W + 1) * (W + 4))
        ([] ⟹ᶜ [.eq (prod (a :: bs)) (mul a (prod bs))])} :=
  ⟨_, fun {H c W} hW hc => by
    have hl := length_le_sizeList bs
    refine (LRealizes.prod_cons (H := H) (Γ := []) a bs (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)⟩

/-- The generator of `prod_cons₀`. -/
def prodCons₀.gen (a : Expr V) (bs : List (Expr V)) : List (FStep V) := (prodCons₀.pack a bs).1

end L

@[blueprint "uni:prodsum-prod-cons"
  (statement := /-- \emph{The recurrence of products at the front in budget form, with the
    list named}, under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.prod_cons₀ {H : Set (Judgement V)} {c : ℕ} (a : Expr V) (bs : List (Expr V))
    {W : ℕ} (hW : a.size + sizeList bs ≤ W) (hc : max a.opDepth (opDepthList bs) + 3 ≤ c) :
    LRealizes (L.prodCons₀.gen a bs) H c (1000 * (W + 1) * (W + 4))
      ([] ⟹ᶜ [.eq (prod (a :: bs)) (mul a (prod bs))]) :=
  (L.prodCons₀.pack a bs).2 hW hc

namespace L

/-- `Cert.Derives.prod_append₀`. -/
def prodAppend₀.pack (as bs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList as + sizeList bs ≤ W → max (opDepthList as) (opDepthList bs) + 3 ≤ c →
      LRealizes ρ H c (400 * (W + 1) * (W + 4))
        ([] ⟹ᶜ [.eq (prod (as ++ bs)) (mul (prod as) (prod bs))])} :=
  ⟨_, fun {H c W} hW hc => by
    have hl := length_le_sizeList bs
    refine (LRealizes.prod_append (H := H) (Γ := []) as bs (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)⟩

/-- The generator of `prod_append₀`. -/
def prodAppend₀.gen (as bs : List (Expr V)) : List (FStep V) := (prodAppend₀.pack as bs).1

end L

@[blueprint "uni:prodsum-prod-append"
  (statement := /-- \emph{Products of a concatenation in budget form, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.prod_append₀ {H : Set (Judgement V)} {c : ℕ} (as bs : List (Expr V)) {W : ℕ}
    (hW : sizeList as + sizeList bs ≤ W) (hc : max (opDepthList as) (opDepthList bs) + 3 ≤ c) :
    LRealizes (L.prodAppend₀.gen as bs) H c (400 * (W + 1) * (W + 4))
      ([] ⟹ᶜ [.eq (prod (as ++ bs)) (mul (prod as) (prod bs))]) :=
  (L.prodAppend₀.pack as bs).2 hW hc

namespace L

/-- `Cert.Derives.prod_flatMap₀`. -/
def prodFlatMap₀.pack {ι : Type*} (l : List ι) (f : ι → List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList (l.flatMap f) + l.length ≤ W → opDepthList (l.flatMap f) + 3 ≤ c →
      LRealizes ρ H c (700 * (W + 1) * (W + 4))
        ([] ⟹ᶜ [.eq (prod (l.map fun i => prod (f i))) (prod (l.flatMap f))])} :=
  ⟨_, fun {H c W} hW hc => by
    have hl := length_le_sizeList (l.flatMap f)
    refine (LRealizes.prod_flatMap (H := H) (Γ := []) l f (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)⟩

/-- The generator of `prod_flatMap₀`. -/
def prodFlatMap₀.gen {ι : Type*} (l : List ι) (f : ι → List (Expr V)) : List (FStep V) :=
  (prodFlatMap₀.pack l f).1

end L

@[blueprint "uni:prodsum-prod-flatmap"
  (statement := /-- \emph{Flattening of a product of products in budget form, with the list
    named}, under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.prod_flatMap₀ {H : Set (Judgement V)} {c : ℕ} {ι : Type*} (l : List ι)
    (f : ι → List (Expr V)) {W : ℕ} (hW : sizeList (l.flatMap f) + l.length ≤ W)
    (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    LRealizes (L.prodFlatMap₀.gen l f) H c (700 * (W + 1) * (W + 4))
      ([] ⟹ᶜ [.eq (prod (l.map fun i => prod (f i))) (prod (l.flatMap f))]) :=
  (L.prodFlatMap₀.pack l f).2 hW hc

namespace L

/-- `Cert.Derives.sum_flatMap₀`. -/
def sumFlatMap₀.pack {ι : Type*} (l : List ι) (f : ι → List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList (l.flatMap f) + l.length ≤ W → opDepthList (l.flatMap f) + 3 ≤ c →
      LRealizes ρ H c (700 * (W + 1) * (W + 4))
        ([] ⟹ᶜ [.eq (sum (l.map fun i => sum (f i))) (sum (l.flatMap f))])} :=
  ⟨_, fun {H c W} hW hc => by
    have hl := length_le_sizeList (l.flatMap f)
    refine (LRealizes.sum_flatMap (H := H) (Γ := []) l f (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)⟩

/-- The generator of `sum_flatMap₀`. -/
def sumFlatMap₀.gen {ι : Type*} (l : List ι) (f : ι → List (Expr V)) : List (FStep V) :=
  (sumFlatMap₀.pack l f).1

end L

@[blueprint "uni:prodsum-sum-flatmap"
  (statement := /-- \emph{Flattening of a sum of sums in budget form, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_flatMap₀ {H : Set (Judgement V)} {c : ℕ} {ι : Type*} (l : List ι)
    (f : ι → List (Expr V)) {W : ℕ} (hW : sizeList (l.flatMap f) + l.length ≤ W)
    (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    LRealizes (L.sumFlatMap₀.gen l f) H c (700 * (W + 1) * (W + 4))
      ([] ⟹ᶜ [.eq (sum (l.map fun i => sum (f i))) (sum (l.flatMap f))]) :=
  (L.sumFlatMap₀.pack l f).2 hW hc

namespace L

/-- `Cert.Derives.prod_perm₀`. -/
def prodPerm₀.pack (as bs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, as.Perm bs →
      sizeList as ≤ W → opDepthList as + 3 ≤ c →
      LRealizes ρ H c (600 * (W + 1) ^ 2 * (W + 4)) ([] ⟹ᶜ [.eq (prod as) (prod bs)])} :=
  ⟨_, fun {H c W} hp hW hc => by
    have hl := length_le_sizeList as
    refine (LRealizes.prod_perm (H := H) (Γ := []) hp (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)⟩

/-- The generator of `prod_perm₀`. -/
def prodPerm₀.gen (as bs : List (Expr V)) : List (FStep V) := (prodPerm₀.pack as bs).1

end L

@[blueprint "uni:prodsum-prod-perm"
  (statement := /-- \emph{Permutation of a product in budget form, with the list named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.prod_perm₀ {H : Set (Judgement V)} {c : ℕ} {as bs : List (Expr V)}
    (hp : as.Perm bs) {W : ℕ} (hW : sizeList as ≤ W) (hc : opDepthList as + 3 ≤ c) :
    LRealizes (L.prodPerm₀.gen as bs) H c (600 * (W + 1) ^ 2 * (W + 4))
      ([] ⟹ᶜ [.eq (prod as) (prod bs)]) :=
  (L.prodPerm₀.pack as bs).2 hp hW hc

namespace L

/-- `Cert.Derives.sum_perm₀`. -/
def sumPerm₀.pack (as bs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, as.Perm bs →
      sizeList as ≤ W → opDepthList as + 3 ≤ c →
      LRealizes ρ H c (600 * (W + 1) ^ 2 * (W + 4)) ([] ⟹ᶜ [.eq (sum as) (sum bs)])} :=
  ⟨_, fun {H c W} hp hW hc => by
    have hl := length_le_sizeList as
    refine (LRealizes.sum_perm (H := H) (Γ := []) hp (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)⟩

/-- The generator of `sum_perm₀`. -/
def sumPerm₀.gen (as bs : List (Expr V)) : List (FStep V) := (sumPerm₀.pack as bs).1

end L

@[blueprint "uni:prodsum-sum-perm"
  (statement := /-- \emph{Permutation of a sum in budget form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_perm₀ {H : Set (Judgement V)} {c : ℕ} {as bs : List (Expr V)}
    (hp : as.Perm bs) {W : ℕ} (hW : sizeList as ≤ W) (hc : opDepthList as + 3 ≤ c) :
    LRealizes (L.sumPerm₀.gen as bs) H c (600 * (W + 1) ^ 2 * (W + 4))
      ([] ⟹ᶜ [.eq (sum as) (sum bs)]) :=
  (L.sumPerm₀.pack as bs).2 hp hW hc

namespace L

/-- `Cert.Derives.prod_mul_prod₀`. -/
def prodMulProd₀.pack {ι : Type*} (l : List ι) (a b : ι → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList (l.map a) + sizeList (l.map b) ≤ W →
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c →
      LRealizes ρ H c (9000 * (W + 1) ^ 2 * (W + 4))
        ([] ⟹ᶜ [.eq (prod (l.map fun i => mul (a i) (b i)))
          (mul (prod (l.map a)) (prod (l.map b)))])} :=
  ⟨_, fun {H c W} hW hc => by
    have hl := length_le_sizeList (l.map a)
    rw [List.length_map] at hl
    refine (LRealizes.prod_mul_prod (H := H) (Γ := []) l a b (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)⟩

/-- The generator of `prod_mul_prod₀`. -/
def prodMulProd₀.gen {ι : Type*} (l : List ι) (a b : ι → Expr V) : List (FStep V) :=
  (prodMulProd₀.pack l a b).1

end L

@[blueprint "uni:prodsum-prod-mul-prod"
  (statement := /-- \emph{A product of products in budget form, with the list named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.prod_mul_prod₀ {H : Set (Judgement V)} {c : ℕ} {ι : Type*} (l : List ι)
    (a b : ι → Expr V) {W : ℕ} (hW : sizeList (l.map a) + sizeList (l.map b) ≤ W)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c) :
    LRealizes (L.prodMulProd₀.gen l a b) H c (9000 * (W + 1) ^ 2 * (W + 4))
      ([] ⟹ᶜ [.eq (prod (l.map fun i => mul (a i) (b i)))
        (mul (prod (l.map a)) (prod (l.map b)))]) :=
  (L.prodMulProd₀.pack l a b).2 hW hc

namespace L

/-- `Cert.Derives.prod_comm₀`. -/
def prodComm₀.pack {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c d W : ℕ}, l₁.length ≤ W →
      l₂.length ≤ W → sizeList (l₁.map fun i => prod (l₂.map fun j => a i j)) ≤ W →
      (∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) → d + 3 ≤ c →
      LRealizes ρ H c (2500 * (W + 1) ^ 4 * (2 * W + 4))
        ([] ⟹ᶜ [.eq (prod (l₁.map fun i => prod (l₂.map fun j => a i j)))
          (prod (l₂.map fun j => prod (l₁.map fun i => a i j)))])} :=
  ⟨_, fun {H c d W} h₁ h₂ hW hd hc => by
    refine (LRealizes.prod_comm (H := H) (Γ := []) l₁ l₂ a hd (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    have e : (W + 1) ^ 4 = ((W + 1) * (W + 1)) ^ 2 := by ring
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul (by omega) (by omega)) 2)) (by omega)⟩

/-- The generator of `prod_comm₀`. -/
def prodComm₀.gen {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) :
    List (FStep V) :=
  (prodComm₀.pack l₁ l₂ a).1

end L

@[blueprint "uni:prodsum-prod-comm"
  (statement := /-- \emph{Exchange of two products in budget form, with the list named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.prod_comm₀ {H : Set (Judgement V)} {c : ℕ} {ι κ : Type*} (l₁ : List ι)
    (l₂ : List κ) (a : ι → κ → Expr V) {d W : ℕ} (h₁ : l₁.length ≤ W) (h₂ : l₂.length ≤ W)
    (hW : sizeList (l₁.map fun i => prod (l₂.map fun j => a i j)) ≤ W)
    (hd : ∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) (hc : d + 3 ≤ c) :
    LRealizes (L.prodComm₀.gen l₁ l₂ a) H c (2500 * (W + 1) ^ 4 * (2 * W + 4))
      ([] ⟹ᶜ [.eq (prod (l₁.map fun i => prod (l₂.map fun j => a i j)))
        (prod (l₂.map fun j => prod (l₁.map fun i => a i j)))]) :=
  (L.prodComm₀.pack l₁ l₂ a).2 h₁ h₂ hW hd hc

namespace L

/-- `Cert.Derives.mul_sum₀`. -/
def mulSum₀.pack (a : Expr V) (bs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, a.size ≤ W →
      sizeList bs ≤ W → max a.opDepth (opDepthList bs) + 4 ≤ c →
      LRealizes ρ H c (5002 * (W + 1) * (W + 2) ^ 2)
        ([] ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))])} :=
  ⟨_, fun {H c W} ha hW hc => by
    have hl := length_le_sizeList bs
    refine (LRealizes.mul_sum (H := H) (Γ := []) a bs (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    have h1 : bs.length * (a.size + 1) ≤ W * (W + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : sizeList bs + bs.length * (a.size + 1) + a.size + 4 ≤ (W + 2) ^ 2 := by
      nlinarith
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h2⟩

/-- The generator of `mul_sum₀`. -/
def mulSum₀.gen (a : Expr V) (bs : List (Expr V)) : List (FStep V) := (mulSum₀.pack a bs).1

end L

@[blueprint "uni:prodsum-mul-sum"
  (statement := /-- \emph{Scalar distributivity in budget form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_sum₀ {H : Set (Judgement V)} {c : ℕ} (a : Expr V) (bs : List (Expr V))
    {W : ℕ} (ha : a.size ≤ W) (hW : sizeList bs ≤ W)
    (hc : max a.opDepth (opDepthList bs) + 4 ≤ c) :
    LRealizes (L.mulSum₀.gen a bs) H c (5002 * (W + 1) * (W + 2) ^ 2)
      ([] ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))]) :=
  (L.mulSum₀.pack a bs).2 ha hW hc

namespace L

/-- `Cert.Derives.sum_mul₀`. -/
def sumMul₀.pack (as : List (Expr V)) (b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, b.size ≤ W →
      sizeList as ≤ W → max b.opDepth (opDepthList as) + 4 ≤ c →
      LRealizes ρ H c (6002 * (W + 1) * (W + 2) ^ 2)
        ([] ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))])} :=
  ⟨_, fun {H c W} hb hW hc => by
    have hl := length_le_sizeList as
    refine (LRealizes.sum_mul (H := H) (Γ := []) as b (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    have h1 : as.length * (b.size + 1) ≤ W * (W + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : sizeList as + as.length * (b.size + 1) + b.size + 4 ≤ (W + 2) ^ 2 := by
      nlinarith
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h2⟩

/-- The generator of `sum_mul₀`. -/
def sumMul₀.gen (as : List (Expr V)) (b : Expr V) : List (FStep V) := (sumMul₀.pack as b).1

end L

@[blueprint "uni:prodsum-sum-mul"
  (statement := /-- \emph{Right distributivity in budget form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_mul₀ {H : Set (Judgement V)} {c : ℕ} (as : List (Expr V)) (b : Expr V)
    {W : ℕ} (hb : b.size ≤ W) (hW : sizeList as ≤ W)
    (hc : max b.opDepth (opDepthList as) + 4 ≤ c) :
    LRealizes (L.sumMul₀.gen as b) H c (6002 * (W + 1) * (W + 2) ^ 2)
      ([] ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))]) :=
  (L.sumMul₀.pack as b).2 hb hW hc

namespace L

/-- `Cert.Derives.mul_zero₀`. -/
def mulZero₀.pack (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, a.size ≤ W →
      a.opDepth + 4 ≤ c →
      LRealizes ρ H c (4010 * (W + 1)) ([] ⟹ᶜ [.eq (mul a (const 0)) (const 0)])} :=
  ⟨_, fun {H c W} ha hc => by
    refine (LRealizes.mul_zero (H := H) (Γ := []) a (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (by omega)⟩

/-- The generator of `mul_zero₀`. -/
def mulZero₀.gen (a : Expr V) : List (FStep V) := (mulZero₀.pack a).1

end L

@[blueprint "uni:prodsum-mul-zero"
  (statement := /-- \emph{$a\cdot\underline0=\underline0$ in budget form, with the list
    named}, under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_zero₀ {H : Set (Judgement V)} {c : ℕ} (a : Expr V) {W : ℕ}
    (ha : a.size ≤ W) (hc : a.opDepth + 4 ≤ c) :
    LRealizes (L.mulZero₀.gen a) H c (4010 * (W + 1)) ([] ⟹ᶜ [.eq (mul a (const 0)) (const 0)]) :=
  (L.mulZero₀.pack a).2 ha hc

namespace L

/-- `Cert.Derives.zero_mul₀`. -/
def zeroMul₀.pack (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, a.size ≤ W →
      a.opDepth + 4 ≤ c →
      LRealizes ρ H c (4200 * (W + 1)) ([] ⟹ᶜ [.eq (mul (const 0) a) (const 0)])} :=
  ⟨_, fun {H c W} ha hc => by
    refine (LRealizes.zero_mul (H := H) (Γ := []) a (Example.depthList_nil_le c)
      hc).mono_cost ?_
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (by omega)⟩

/-- The generator of `zero_mul₀`. -/
def zeroMul₀.gen (a : Expr V) : List (FStep V) := (zeroMul₀.pack a).1

end L

@[blueprint "uni:prodsum-zero-mul"
  (statement := /-- \emph{$\underline0\cdot a=\underline0$ in budget form, with the list
    named}, under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.zero_mul₀ {H : Set (Judgement V)} {c : ℕ} (a : Expr V) {W : ℕ}
    (ha : a.size ≤ W) (hc : a.opDepth + 4 ≤ c) :
    LRealizes (L.zeroMul₀.gen a) H c (4200 * (W + 1)) ([] ⟹ᶜ [.eq (mul (const 0) a) (const 0)]) :=
  (L.zeroMul₀.pack a).2 ha hc

namespace L

/-- `Cert.Derives.mul_assoc₀`. -/
def mulAssoc₀.pack (a b d : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      a.size + b.size + d.size ≤ W → max (max a.opDepth b.opDepth) d.opDepth + 2 ≤ c →
      LRealizes ρ H c (4 * W + 12) ([] ⟹ᶜ [.eq (mul (mul a b) d) (mul a (mul b d))])} :=
  ⟨_, fun {H c W} hW hc => by
    refine (LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.mulAssoc a b d) rfl rfl
      (Example.depthList_nil_le c) (by
        simp only [Atom.depthList, Atom.depth, opDepth]
        omega)).mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
      Expr.size]
    omega⟩

/-- The generator of `mul_assoc₀`. -/
def mulAssoc₀.gen (a b d : Expr V) : List (FStep V) := (mulAssoc₀.pack a b d).1

end L

@[blueprint "uni:prodsum-mul-assoc"
  (statement := /-- \emph{Associativity in budget form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_assoc₀ {H : Set (Judgement V)} {c : ℕ} (a b d : Expr V) {W : ℕ}
    (hW : a.size + b.size + d.size ≤ W)
    (hc : max (max a.opDepth b.opDepth) d.opDepth + 2 ≤ c) :
    LRealizes (L.mulAssoc₀.gen a b d) H c (4 * W + 12)
      ([] ⟹ᶜ [.eq (mul (mul a b) d) (mul a (mul b d))]) :=
  (L.mulAssoc₀.pack a b d).2 hW hc

namespace L

/-- `Cert.Derives.mul_comm₀`. -/
def mulComm₀.pack (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, a.size + b.size ≤ W →
      max a.opDepth b.opDepth + 1 ≤ c →
      LRealizes ρ H c (4 * W + 8) ([] ⟹ᶜ [.eq (mul a b) (mul b a)])} :=
  ⟨_, fun {H c W} hW hc => by
    refine (LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.mulComm a b) rfl rfl
      (Example.depthList_nil_le c) (by
        simp only [Atom.depthList, Atom.depth, opDepth]
        omega)).mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
      Expr.size]
    omega⟩

/-- The generator of `mul_comm₀`. -/
def mulComm₀.gen (a b : Expr V) : List (FStep V) := (mulComm₀.pack a b).1

end L

@[blueprint "uni:prodsum-mul-comm"
  (statement := /-- \emph{Commutativity in budget form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_comm₀ {H : Set (Judgement V)} {c : ℕ} (a b : Expr V) {W : ℕ}
    (hW : a.size + b.size ≤ W) (hc : max a.opDepth b.opDepth + 1 ≤ c) :
    LRealizes (L.mulComm₀.gen a b) H c (4 * W + 8) ([] ⟹ᶜ [.eq (mul a b) (mul b a)]) :=
  (L.mulComm₀.pack a b).2 hW hc

/-! ### Additive forms for inductions -/

namespace L

/-- `Cert.Derives.eq_trans_add`. -/
def eqTransAdd.pack (a b d : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ W : ℕ},
      LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq a b]) → LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq b d]) →
      a.size + b.size + d.size ≤ W →
      LRealizes ρ H c (s₁ + s₂ + 12 * W + 24) ([] ⟹ᶜ [.eq a d])} :=
  ⟨_, fun h₁ h₂ hW => by
    refine (LRealizes.eq_trans h₁ h₂).mono_cost ?_
    simp only [Atom.sizeList_nil]
    omega⟩

/-- The generator of `eq_trans_add`. -/
def eqTransAdd.gen (a b d : Expr V) (π₁ π₂ : List (FStep V)) : List (FStep V) :=
  (eqTransAdd.pack a b d π₁ π₂).1

end L

@[blueprint "uni:prodsum-eq-trans-add"
  (statement := /-- \emph{Transitivity in additive form, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_trans_add {H : Set (Judgement V)} {c s₁ s₂ W : ℕ} {a b d : Expr V}
    {π₁ π₂ : List (FStep V)} (h₁ : LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq a b]))
    (h₂ : LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq b d])) (hW : a.size + b.size + d.size ≤ W) :
    LRealizes (L.eqTransAdd.gen a b d π₁ π₂) H c (s₁ + s₂ + 12 * W + 24) ([] ⟹ᶜ [.eq a d]) :=
  (L.eqTransAdd.pack a b d π₁ π₂).2 h₁ h₂ hW

namespace L

/-- `Cert.Derives.congr_mul_add`. -/
def congrMulAdd.pack (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ W : ℕ},
      LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq a a']) → LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq b b']) →
      a.size + a'.size + b.size + b'.size ≤ W →
      max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c →
      LRealizes ρ H c (s₁ + s₂ + 12 * W + 36) ([] ⟹ᶜ [.eq (mul a b) (mul a' b')])} :=
  ⟨_, fun h₁ h₂ hW hc => by
    refine (LRealizes.congr_mul h₁ h₂ hc).mono_cost ?_
    simp only [Atom.sizeList_nil]
    omega⟩

/-- The generator of `congr_mul_add`. -/
def congrMulAdd.gen (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) : List (FStep V) :=
  (congrMulAdd.pack a a' b b' π₁ π₂).1

end L

@[blueprint "uni:prodsum-congr-mul-add"
  (statement := /-- \emph{Congruence of a product in additive form, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.congr_mul_add {H : Set (Judgement V)} {c s₁ s₂ W : ℕ} {a a' b b' : Expr V}
    {π₁ π₂ : List (FStep V)} (h₁ : LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq a a']))
    (h₂ : LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq b b']))
    (hW : a.size + a'.size + b.size + b'.size ≤ W)
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    LRealizes (L.congrMulAdd.gen a a' b b' π₁ π₂) H c (s₁ + s₂ + 12 * W + 36)
      ([] ⟹ᶜ [.eq (mul a b) (mul a' b')]) :=
  (L.congrMulAdd.pack a a' b b' π₁ π₂).2 h₁ h₂ hW hc

namespace L

/-- `Cert.Derives.congr_sum_sz`. -/
def congrSumSz.pack {ι : Type*} (l : List ι) (a b : ι → Expr V) (π : ι → List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c t n W : ℕ}, l.length ≤ n →
      sizeList (l.map a) + sizeList (l.map b) ≤ W →
      (∀ j ∈ l, LRealizes (π j) H c t ([] ⟹ᶜ [.eq (a j) (b j)])) →
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c →
      LRealizes ρ H c (n * t + (2 * n + 2) * (2 * W + n + 4))
        ([] ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))])} :=
  ⟨_, fun {H c t n W} hl hW h hc => by
    refine (LRealizes.congr_sum_map (Γ := []) l a b π (fun _ => t) h
      (Example.depthList_nil_le c) hc).mono_cost ?_
    have e : (l.map fun _ => t).sum = l.length * t := by simp
    rw [e]
    simp only [Atom.sizeList_nil, Nat.add_zero]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul (by omega) (by omega))⟩

/-- The generator of `congr_sum_sz`. -/
def congrSumSz.gen {ι : Type*} (l : List ι) (a b : ι → Expr V) (π : ι → List (FStep V)) :
    List (FStep V) :=
  (congrSumSz.pack l a b π).1

end L

@[blueprint "uni:prodsum-congr-sum-sz"
  (statement := /-- \emph{Congruence of sums with size bounds, with the lists named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.congr_sum_sz {H : Set (Judgement V)} {c : ℕ} {ι : Type*} (l : List ι)
    (a b : ι → Expr V) (π : ι → List (FStep V)) {t n W : ℕ} (hl : l.length ≤ n)
    (hW : sizeList (l.map a) + sizeList (l.map b) ≤ W)
    (h : ∀ j ∈ l, LRealizes (π j) H c t ([] ⟹ᶜ [.eq (a j) (b j)]))
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    LRealizes (L.congrSumSz.gen l a b π) H c (n * t + (2 * n + 2) * (2 * W + n + 4))
      ([] ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))]) :=
  (L.congrSumSz.pack l a b π).2 hl hW h hc

end Budget

/-! ### The choice sequences of a list of lists -/

section Choices

/-- The choice sequences of a list of lists: one entry from each list, the entry of the first
list varying fastest (the order of `Cert.piList`). -/
@[blueprint "uni:prodsum-choices"
  (statement := /-- The list of the \emph{choice sequences} of a list $(A_1,\dots,A_n)$ of lists:
    $\mathrm{ch}()=(())$ and
    $\mathrm{ch}(A,\mathbf L)=\bigl((b,\mathbf r)\bigr)_{\mathbf r\in\mathrm{ch}(\mathbf L),\
    b\in A}$. -/)]
def choices {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | A :: Ls => (choices Ls).flatMap fun r => A.map fun b => b :: r

theorem choices_nil {α : Type*} : choices ([] : List (List α)) = [[]] := rfl

theorem choices_cons {α : Type*} (A : List α) (Ls : List (List α)) :
    choices (A :: Ls) = (choices Ls).flatMap fun r => A.map fun b => b :: r := rfl

theorem list_eq_map_range_getD {β : Type*} (l : List β) (d : β) :
    l = (List.range l.length).map fun j => l.getD j d := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h1]

/-- A map over a list is a map over the positions. -/
theorem map_eq_map_range_getD {β γ : Type*} (l : List β) (d : β) (g : β → γ) :
    l.map g = (List.range l.length).map fun j => g (l.getD j d) := by
  conv_lhs => rw [list_eq_map_range_getD l d]
  rw [List.map_map]
  rfl

/-- A concatenation over a list is a concatenation over the positions. -/
theorem flatMap_eq_flatMap_range_getD {β γ : Type*} (l : List β) (d : β) (g : β → List γ) :
    l.flatMap g = (List.range l.length).flatMap fun j => g (l.getD j d) := by
  conv_lhs => rw [list_eq_map_range_getD l d]
  rw [List.flatMap_map]

theorem getD_mem_of_mem_range {β : Type*} {l : List β} (d : β) {j : ℕ}
    (hj : j ∈ List.range l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ (List.mem_range.1 hj)]
  exact List.getElem_mem _

variable {V : Type u} {ι : Type*} [DecidableEq ι] {κ : ι → Type*}

/-- For a list of factors without repetition, the choice functions read on the factors are the
choice sequences of the lists of the entries. -/
theorem map_piList_eq_choices (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V)
    {l : List ι} (hl : l.Nodup) :
    (piList Λ dflt l).map (fun f => l.map fun j => a j (f j)) =
      choices (l.map fun i => (Λ i).map (a i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, choices_cons, ← ih hl', List.flatMap_map]
    simp only [piList, List.map_flatMap, List.map_map]
    congr 1
    funext f
    simp only [Function.comp_def, List.map_cons, Function.update_self]
    congr 1
    funext b
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hji]

/-- **The terms of the expansion without the default**: for a list of factors without
repetition, `piTerms` is the list of the products of the choice sequences of the lists of the
entries (it does not depend on the default family). -/
@[blueprint "uni:prodsum-piterms-eq-choices"
  (statement := /-- For a list $l$ of factors without repetition, the terms of the expansion
    $\prod_{i\in l}\sum_{\beta\in\Lambda_i}a_{i,\beta}$ are the products of the choice
    sequences of the lists $(a_{i,\beta})_{\beta\in\Lambda_i}$, $i\in l$; in particular they
    do not depend on the default family $\delta$. -/)]
theorem piTerms_eq_choices (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V)
    {l : List ι} (hl : l.Nodup) :
    piTerms Λ dflt a l = (choices (l.map fun i => (Λ i).map (a i))).map prod := by
  rw [← map_piList_eq_choices Λ dflt a hl, List.map_map]
  rfl

end Choices

section ChoicesSize

variable {V : Type u}

theorem map_prod_choices_cons (A : List (Expr V)) (Ls : List (List (Expr V))) :
    (choices (A :: Ls)).map prod =
      (choices Ls).flatMap fun r => A.map fun b => prod (b :: r) := by
  simp only [choices_cons, List.map_flatMap, List.map_map]
  rfl

theorem sizeList_choices_cons (A : List (Expr V)) (Ls : List (List (Expr V))) :
    sizeList ((choices (A :: Ls)).map prod) =
      (choices Ls).length * sizeList A + A.length * sizeList ((choices Ls).map prod) := by
  rw [map_prod_choices_cons]
  have h := sizeList_flatMap_prod_cons (choices Ls) A (fun b => b) (fun r => r)
  simpa only [List.map_id'] using h

theorem length_choices_pos {Ls : List (List (Expr V))} (hne : ∀ B ∈ Ls, B ≠ []) :
    0 < (choices Ls).length := by
  induction Ls with
  | nil => simp [choices]
  | cons A Ls ih =>
    have h1 := ih fun B hB => hne B (List.mem_cons_of_mem _ hB)
    have h2 := List.length_pos_iff.2 (hne A List.mem_cons_self)
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos h1
    obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos h2
    exact List.length_pos_of_mem (List.mem_flatMap.2
      ⟨r, hr, List.mem_map_of_mem (f := fun b => b :: r) hb⟩)

theorem sizeList_choices_mono (A : List (Expr V)) (Ls : List (List (Expr V))) (hA : A ≠ [])
    (hne : ∀ B ∈ Ls, B ≠ []) :
    sizeList ((choices Ls).map prod) ≤ sizeList ((choices (A :: Ls)).map prod) ∧
      sizeList A ≤ sizeList ((choices (A :: Ls)).map prod) := by
  have hq := length_choices_pos hne
  have hm : 0 < A.length := List.length_pos_iff.2 hA
  rw [sizeList_choices_cons]
  have h1 := Nat.le_mul_of_pos_left (sizeList A) hq
  have h2 := Nat.le_mul_of_pos_left (sizeList ((choices Ls).map prod)) hm
  omega

theorem sizeList_sums_le_choices {Ls : List (List (Expr V))} (hne : ∀ B ∈ Ls, B ≠ []) :
    sizeList (Ls.map sum) ≤ 2 * sizeList ((choices Ls).map prod) := by
  induction Ls with
  | nil => simp [sizeList, choices]
  | cons A Ls ih =>
    have ih' := ih fun B hB => hne B (List.mem_cons_of_mem _ hB)
    have hq := length_choices_pos fun B hB => hne B (List.mem_cons_of_mem _ hB)
    have hm : 0 < A.length := List.length_pos_iff.2 (hne A List.mem_cons_self)
    have hA := length_le_sizeList A
    rw [sizeList_choices_cons]
    have h1 := Nat.le_mul_of_pos_left (sizeList A) hq
    have h2 := Nat.le_mul_of_pos_left (sizeList ((choices Ls).map prod)) hm
    simp only [List.map_cons, sizeList, Expr.size]
    omega

theorem opDepth_mem_choices {Ls : List (List (Expr V))} {d : ℕ}
    (hd : ∀ B ∈ Ls, ∀ e ∈ B, e.opDepth ≤ d) : ∀ r ∈ choices Ls, opDepthList r ≤ d := by
  induction Ls with
  | nil =>
    intro r hr
    simp only [choices, List.mem_singleton] at hr
    subst hr
    simp [opDepthList]
  | cons A Ls ih =>
    intro r hr
    rw [choices_cons, List.mem_flatMap] at hr
    obtain ⟨r', hr', hr⟩ := hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
    have h1 := ih (fun B hB => hd B (List.mem_cons_of_mem _ hB)) r' hr'
    have h2 := hd A List.mem_cons_self b hb
    simp only [opDepthList]
    omega

theorem sizeList_map_mul_right (A : List (Expr V)) (p : Expr V) :
    sizeList (A.map fun b => mul b p) = sizeList A + A.length * p.size + A.length := by
  have h1 := Lists.sizeList_map_op .times A (fun b => b) (fun _ => p)
  have h2 := Lists.sizeList_map_const A p
  simp only [Lists.Kind.op, List.map_id'] at h1
  omega

theorem sizeList_map_mul_left {β : Type*} (R : List β) (S : Expr V) (g : β → Expr V) :
    sizeList (R.map fun r => mul S (g r)) = R.length * S.size + sizeList (R.map g) +
      R.length := by
  have h1 := Lists.sizeList_map_op .times R (fun _ => S) g
  have h2 := Lists.sizeList_map_const R S
  simp only [Lists.Kind.op] at h1
  omega

end ChoicesSize

/-! ### General distributivity: the generator, a recursion on the lists of entries -/

section ProdSum

variable {V : Type u} [DecidableEq V]

namespace L

/-- The base case of `Cert.Derives.prod_sum_aux` (no factor). -/
def prodSumAux.base.pack :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c d W : ℕ}, d + 5 ≤ c →
      LRealizes ρ H c ((([] : List (List (Expr V))).length + 1) * (2 * 10 ^ 8 * (W + 2) ^ 4))
        ([] ⟹ᶜ [.eq (prod (([] : List (List (Expr V))).map sum))
          (sum ((choices ([] : List (List (Expr V)))).map prod))])} :=
  ⟨_, fun {H c d W} hc => by
    have h := LRealizes.closed_eq₀ (H := H) (c := c) (prod ([] : List (Expr V))) (sum [prod []])
      (W := 3) (by simp [Expr.size, sizeList]) rfl rfl (fun σ => by simp [eval, evalList])
      (by simp only [opDepth, opDepthList]; omega)
    refine h.mono_cost ?_
    have h1 : 1 ≤ (W + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    simp only [List.length_nil]
    linarith⟩

/-- The step of `Cert.Derives.prod_sum_aux` for a factor with the list `A` of entries in front
of factors with the lists `Ls`: the library's step, with the choice functions of the rest
replaced by the positions in the list of the choice sequences of `Ls`, and the entries of the
factor by their positions in `A` (families indexed by numbers). -/
def prodSumAux.step.pack (A : List (Expr V)) (Ls : List (List (Expr V))) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c d W : ℕ}, d + 5 ≤ c → A ≠ [] →
      (∀ B ∈ Ls, B ≠ []) → (∀ e ∈ A, e.opDepth ≤ d) → (∀ B ∈ Ls, ∀ e ∈ B, e.opDepth ≤ d) →
      sizeList ((choices (A :: Ls)).map prod) ≤ W →
      LRealizes π H c ((Ls.length + 1) * (2 * 10 ^ 8 * (W + 2) ^ 4))
        ([] ⟹ᶜ [.eq (prod (Ls.map sum)) (sum ((choices Ls).map prod))]) →
      LRealizes ρ H c ((Ls.length + 1 + 1) * (2 * 10 ^ 8 * (W + 2) ^ 4))
        ([] ⟹ᶜ [.eq (prod ((A :: Ls).map sum)) (sum ((choices (A :: Ls)).map prod))])} :=
  ⟨_, fun {H c d W} hc hA hne hdi hd' hW ihW => by
    /- sizes -/
    obtain ⟨hBB, hAB⟩ := sizeList_choices_mono A Ls hA hne
    have hLs := sizeList_sums_le_choices (Ls := A :: Ls) fun B hB =>
      (List.mem_cons.1 hB).elim (fun h => h ▸ hA) (hne B)
    have hB'eq := sizeList_choices_cons A Ls
    have hflat := map_prod_choices_cons A Ls
    have hqB : (choices Ls).length ≤ sizeList ((choices Ls).map prod) := by
      have h := length_le_sizeList ((choices Ls).map prod)
      rwa [List.length_map] at h
    have hmA := length_le_sizeList A
    simp only [List.map_cons, sizeList, Expr.size] at hLs
    have hpf : ∀ r ∈ choices Ls, (prod r).size ≤ sizeList ((choices Ls).map prod) :=
      fun r hr => size_le_sizeList (List.mem_map_of_mem (f := prod) hr)
    have hqA : (choices Ls).length * sizeList A ≤ W := by omega
    have hmB : A.length * sizeList ((choices Ls).map prod) ≤ W := by omega
    /- operation depths -/
    have dA : opDepthList A ≤ d := opDepthList_le_iff.2 hdi
    have drest : opDepthList (Ls.map sum) ≤ d + 1 :=
      opDepthList_map_le _ _ fun B hB => by
        have := opDepthList_le_iff.2 (hd' B hB)
        simp only [opDepth]
        omega
    have dr : ∀ r ∈ choices Ls, opDepthList r ≤ d := opDepth_mem_choices hd'
    have dP : opDepthList ((choices Ls).map prod) ≤ d + 1 :=
      opDepthList_map_le _ _ fun r hr => by
        have := dr r hr
        simp only [opDepth]
        omega
    /- the recurrence at the front, and the induction hypothesis -/
    have g1 := LRealizes.prod_cons₀ (H := H) (c := c) (sum A) (Ls.map sum) (W := 2 * W)
      (by simp only [Expr.size]; omega) (by simp only [opDepth]; omega)
    have g2 := LRealizes.congr_mul_add (LRealizes.eq_refl₀ (H := H) (c := c) (sum A)
      (W := 2 * W) (by simp only [Expr.size]; omega) (by simp only [opDepth]; omega)) ihW
      (W := 8 * W + 8) (by simp only [Expr.size]; omega) (by simp only [opDepth]; omega)
    /- scalar distributivity over the terms of the rest -/
    have m1 := LRealizes.mul_sum₀ (H := H) (c := c) (sum A) ((choices Ls).map prod)
      (W := 2 * W) (by simp only [Expr.size]; omega) (by omega)
      (by simp only [opDepth]; omega)
    simp only [List.map_map, Function.comp_def] at m1
    rw [map_eq_map_range_getD (choices Ls) [] (fun r => mul (sum A) (prod r))] at m1
    /- every entry -/
    have m3 := LRealizes.congr_sum_sz (H := H) (c := c) (List.range (choices Ls).length)
      (fun j => mul (sum A) (prod ((choices Ls).getD j [])))
      (fun j => sum ((List.range A.length).map fun k =>
        prod (A.getD k (const 0) :: (choices Ls).getD j [])))
      _ (n := W) (W := 6 * W) (by simp only [List.length_range]; omega)
      (by
        rw [← map_eq_map_range_getD (choices Ls) [] (fun r => mul (sum A) (prod r)),
          ← map_eq_map_range_getD (choices Ls) []
            (fun r => sum ((List.range A.length).map fun k => prod (A.getD k (const 0) :: r)))]
        have e : ∀ r : List (Expr V), (List.range A.length).map
            (fun k => prod (A.getD k (const 0) :: r)) = A.map fun b => prod (b :: r) :=
          fun r => (map_eq_map_range_getD A (const 0) (fun b => prod (b :: r))).symm
        simp only [e]
        have h1 := sizeList_map_mul_left (choices Ls) (sum A) prod
        have h3 := sizeList_map_sum_eq (choices Ls) (fun r => A.map fun b => prod (b :: r))
        rw [← hflat] at h3
        simp only [Expr.size] at h1
        have h4 : (choices Ls).length * (sizeList A + 1) =
            (choices Ls).length * sizeList A + (choices Ls).length := by ring
        omega)
      (fun j hj => by
        have hr := getD_mem_of_mem_range [] hj
        have hp := hpf _ hr
        have hrf : sizeList ((choices Ls).getD j []) + 1 ≤ sizeList ((choices Ls).map prod) := by
          simpa only [Expr.size] using hp
        have n1 := LRealizes.sum_mul₀ (H := H) (c := c) A (prod ((choices Ls).getD j []))
          (W := W) (by omega) (by omega)
          (by have := dr _ hr; simp only [opDepth]; omega)
        rw [map_eq_map_range_getD A (const 0)
          (fun a => mul a (prod ((choices Ls).getD j [])))] at n1
        have hmp : A.length * (prod ((choices Ls).getD j [])).size ≤ W :=
          (Nat.mul_le_mul_left _ hp).trans hmB
        have n3 := LRealizes.congr_sum_sz (H := H) (c := c) (List.range A.length)
          (fun k => mul (A.getD k (const 0)) (prod ((choices Ls).getD j [])))
          (fun k => prod (A.getD k (const 0) :: (choices Ls).getD j [])) _ (n := W)
          (W := 5 * W) (by simp only [List.length_range]; omega)
          (by
            rw [← map_eq_map_range_getD A (const 0)
                (fun b => mul b (prod ((choices Ls).getD j []))),
              ← map_eq_map_range_getD A (const 0)
                (fun b => prod (b :: (choices Ls).getD j []))]
            have h1 := sizeList_map_mul_right A (prod ((choices Ls).getD j []))
            have h3 := sizeList_map_prod_cons A (fun b => b) ((choices Ls).getD j [])
            simp only [List.map_id'] at h3
            simp only [Expr.size, Nat.mul_add, Nat.mul_one] at h1 h3 hmp
            omega)
          (fun k hk => (LRealizes.prod_cons₀ (H := H) (c := c) (A.getD k (const 0))
            ((choices Ls).getD j []) (W := 2 * W) (by
              have := size_le_sizeList (getD_mem_of_mem_range (const 0) hk)
              omega)
            (by
              have := dr _ hr
              have := hdi _ (getD_mem_of_mem_range (const 0) hk)
              omega)).eq_symm₀)
          (by
            have h1 : opDepthList ((List.range A.length).map fun k =>
                mul (A.getD k (const 0)) (prod ((choices Ls).getD j []))) ≤ d + 2 :=
              opDepthList_map_le _ _ fun k hk => by
                have := dr _ hr
                have := hdi _ (getD_mem_of_mem_range (const 0) hk)
                simp only [opDepth]
                omega
            have h2 : opDepthList ((List.range A.length).map fun k =>
                prod (A.getD k (const 0) :: (choices Ls).getD j [])) ≤ d + 2 :=
              opDepthList_map_le _ _ fun k hk => by
                have := dr _ hr
                have := hdi _ (getD_mem_of_mem_range (const 0) hk)
                simp only [opDepth, opDepthList]
                omega
            omega)
        exact n1.eq_trans₀ n3)
      (by
        have h1 : opDepthList ((List.range (choices Ls).length).map fun j =>
            mul (sum A) (prod ((choices Ls).getD j []))) ≤ d + 2 :=
          opDepthList_map_le _ _ fun j hj => by
            have := dr _ (getD_mem_of_mem_range [] hj)
            simp only [opDepth]
            omega
        have h2 : opDepthList ((List.range (choices Ls).length).map fun j =>
            sum ((List.range A.length).map fun k =>
              prod (A.getD k (const 0) :: (choices Ls).getD j []))) ≤ d + 2 :=
          opDepthList_map_le _ _ fun j hj => by
            have h3 : opDepthList ((List.range A.length).map fun k =>
                prod (A.getD k (const 0) :: (choices Ls).getD j [])) ≤ d + 1 :=
              opDepthList_map_le _ _ fun k hk => by
                have := dr _ (getD_mem_of_mem_range [] hj)
                have := hdi _ (getD_mem_of_mem_range (const 0) hk)
                simp only [opDepth, opDepthList]
                omega
            simp only [opDepth]
            omega
        omega)
    /- flattening -/
    have hflat' : ((List.range (choices Ls).length).flatMap fun j =>
        (List.range A.length).map fun k => prod (A.getD k (const 0) :: (choices Ls).getD j [])) =
          (choices (A :: Ls)).map prod := by
      rw [hflat, flatMap_eq_flatMap_range_getD (choices Ls) []]
      congr 1
      funext j
      exact (map_eq_map_range_getD A (const 0) (fun b => prod (b :: (choices Ls).getD j []))).symm
    have m4 := LRealizes.sum_flatMap₀ (H := H) (c := c) (List.range (choices Ls).length)
      (fun j => (List.range A.length).map fun k =>
        prod (A.getD k (const 0) :: (choices Ls).getD j [])) (W := 2 * W)
      (by rw [hflat', List.length_range]; omega)
      (by
        rw [hflat']
        have h3 : opDepthList ((choices (A :: Ls)).map prod) ≤ d + 1 :=
          opDepthList_map_le _ _ fun r hr => by
            have := opDepth_mem_choices (Ls := A :: Ls) (fun B hB =>
              (List.mem_cons.1 hB).elim (fun h => h ▸ hdi) (hd' B)) r hr
            simp only [opDepth]
            omega
        omega)
    have g3 := (m1.eq_trans₀ m3).eq_trans₀ m4
    rw [hflat'] at g3
    have e12 := LRealizes.eq_trans_add g1 g2 (W := 8 * W + 8)
      (by simp only [Expr.size, sizeList]; omega)
    have e13 := LRealizes.eq_trans_add e12 g3 (W := 8 * W + 8)
      (by simp only [Expr.size, sizeList]; omega)
    refine e13.mono_cost ?_
    linarith [Nat.zero_le (W ^ 2), Nat.zero_le (W ^ 3), Nat.zero_le (W ^ 4)]⟩

/-- The step generator of general distributivity. -/
def prodSumAux.step.gen (A : List (Expr V)) (Ls : List (List (Expr V))) (π : List (FStep V)) :
    List (FStep V) :=
  (prodSumAux.step.pack A Ls π).1

/-- **The generator of general distributivity**: a recursion on the lists of the entries of
the factors (the first factor in front). -/
def prodSumAux.gen : List (List (Expr V)) → List (FStep V)
  | [] => (prodSumAux.base.pack (V := V)).1
  | A :: Ls => prodSumAux.step.gen A Ls (prodSumAux.gen Ls)

theorem prodSumAux.gen_cons (A : List (Expr V)) (Ls : List (List (Expr V))) :
    prodSumAux.gen (A :: Ls) = prodSumAux.step.gen A Ls (prodSumAux.gen Ls) := rfl

end L

@[blueprint "uni:prodsum-prod-sum-list"
  (statement := /-- \emph{General distributivity on the lists of the entries, with the list
    named.} Let $\mathbf L=(A_1,\dots,A_n)$ be nonempty lists of expressions of operation
    depth $\le d$, $c\ge d+5$, and $W$ at least the total size of the products of the choice
    sequences of $\mathbf L$. The generator (a recursion on $\mathbf L$) realizes
    $\mathsf{Cert}\bigl[c,\ (n+1)\cdot2\cdot10^8\,(W+2)^4\bigr]\vdash\ \Rightarrow
    \prod\bigl(\sum A_i\bigr)_i=\sum\bigl(\prod\mathbf r\bigr)_{\mathbf r\in
    \mathrm{ch}(\mathbf L)}$. -/)]
theorem LRealizes.prod_sum_list {H : Set (Judgement V)} {c d : ℕ} (hc : d + 5 ≤ c)
    (Ls : List (List (Expr V))) : (∀ B ∈ Ls, B ≠ []) → (∀ B ∈ Ls, ∀ e ∈ B, e.opDepth ≤ d) →
      ∀ W : ℕ, sizeList ((choices Ls).map prod) ≤ W →
      LRealizes (L.prodSumAux.gen Ls) H c ((Ls.length + 1) * (2 * 10 ^ 8 * (W + 2) ^ 4))
        ([] ⟹ᶜ [.eq (prod (Ls.map sum)) (sum ((choices Ls).map prod))]) := by
  induction Ls with
  | nil => exact fun _ _ W _ => L.prodSumAux.base.pack.2 hc
  | cons A Ls ih =>
    intro hne hd W hW
    have hA : A ≠ [] := hne A List.mem_cons_self
    have hne' : ∀ B ∈ Ls, B ≠ [] := fun B hB => hne B (List.mem_cons_of_mem _ hB)
    have hd' : ∀ B ∈ Ls, ∀ e ∈ B, e.opDepth ≤ d := fun B hB => hd B (List.mem_cons_of_mem _ hB)
    have hBB := (sizeList_choices_mono A Ls hA hne').1
    exact (L.prodSumAux.step.pack A Ls (L.prodSumAux.gen Ls)).2 hc hA hne'
      (hd A List.mem_cons_self) hd' hW (ih hne' hd' W (by omega))

end ProdSum

/-! ### General distributivity in the library's form -/

section ProdSumLib

variable {V : Type u} [DecidableEq V] {ι : Type*} [DecidableEq ι] {κ : ι → Type*}

namespace L

/-- `Cert.Derives.prod_sum_aux`: the generator on the lists of the entries of the factors; it
does not depend on the default family (`piTerms_eq_choices`). -/
def prodSumAux'.pack (Λ : ∀ i, List (κ i)) (a : ∀ i, κ i → Expr V) (l : List ι) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ} (dflt : ∀ i, κ i) {d : ℕ},
      d + 5 ≤ c → l.Nodup → (∀ i ∈ l, Λ i ≠ []) →
      (∀ i ∈ l, ∀ β ∈ Λ i, (a i β).opDepth ≤ d) → ∀ W : ℕ,
      sizeList (piTerms Λ dflt a l) ≤ W →
      LRealizes ρ H c ((l.length + 1) * (2 * 10 ^ 8 * (W + 2) ^ 4))
        ([] ⟹ᶜ [.eq (prod (l.map fun i => sum ((Λ i).map (a i))))
          (sum (piTerms Λ dflt a l))])} :=
  ⟨prodSumAux.gen (l.map fun i => (Λ i).map (a i)), fun {H c} dflt {d} hc hl hne hd W hW => by
    rw [piTerms_eq_choices Λ dflt a hl] at hW ⊢
    have h := LRealizes.prod_sum_list (H := H) hc (l.map fun i => (Λ i).map (a i))
      (fun B hB => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hB
        exact fun h => hne i hi (List.map_eq_nil_iff.1 h))
      (fun B hB e he => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hB
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 he
        exact hd i hi β hβ) W hW
    rw [List.length_map, List.map_map] at h
    exact h⟩

end L

@[blueprint "uni:prodsum-prod-sum-aux"
  (statement := /-- \emph{General distributivity, inductive form, with the list named}: under
    the hypotheses and with the cost of the library's rule, the generator applied to the lists
    $\bigl((a_{i,\beta})_{\beta\in\Lambda_i}\bigr)_{i\in l}$ realizes
    $\Rightarrow\prod\bigl(\sum(a_{i,\beta})_{\beta\in\Lambda_i}\bigr)_{i\in l}=
    \sum\bigl(\prod(a_{i,f_i})_{i\in l}\bigr)_{f\in\Pi_l\Lambda}$ (for every default
    family). -/)]
theorem LRealizes.prod_sum_aux {H : Set (Judgement V)} {c : ℕ} (Λ : ∀ i, List (κ i))
    (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V) {d : ℕ} (hc : d + 5 ≤ c) (l : List ι) :
    l.Nodup → (∀ i ∈ l, Λ i ≠ []) → (∀ i ∈ l, ∀ β ∈ Λ i, (a i β).opDepth ≤ d) →
      ∀ W : ℕ, sizeList (piTerms Λ dflt a l) ≤ W →
      LRealizes (L.prodSumAux.gen (l.map fun i => (Λ i).map (a i))) H c
        ((l.length + 1) * (2 * 10 ^ 8 * (W + 2) ^ 4))
        ([] ⟹ᶜ [.eq (prod (l.map fun i => sum ((Λ i).map (a i))))
          (sum (piTerms Λ dflt a l))]) :=
  fun hl hne hd W hW => (L.prodSumAux'.pack Λ a l).2 dflt hc hl hne hd W hW

namespace L

/-- `Cert.Derives.prod_sum`. -/
def prodSum.pack (l : List ι) (Λ : ∀ i, List (κ i)) (a : ∀ i, κ i → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, l.Nodup →
      ∀ (dflt : ∀ i, κ i) {d : ℕ}, (∀ i ∈ l, Λ i ≠ []) →
      (∀ i ∈ l, ∀ β ∈ Λ i, (a i β).opDepth ≤ d) → d + 5 ≤ c →
      LRealizes ρ H c (2 * 10 ^ 8 * (l.length + 1) * (sizeList (piTerms Λ dflt a l) + 2) ^ 4)
        ([] ⟹ᶜ [.eq (prod (l.map fun i => sum ((Λ i).map (a i))))
          (sum (piTerms Λ dflt a l))])} :=
  ⟨_, fun hl dflt _ hne hd hc =>
    (LRealizes.prod_sum_aux Λ dflt a hc l hl hne hd _ le_rfl).mono_cost
      (Nat.le_of_eq (by ring))⟩

/-- The generator of `prod_sum`. -/
def prodSum.gen (l : List ι) (Λ : ∀ i, List (κ i)) (a : ∀ i, κ i → Expr V) : List (FStep V) :=
  (prodSum.pack l Λ a).1

theorem prodSum.gen_eq (l : List ι) (Λ : ∀ i, List (κ i)) (a : ∀ i, κ i → Expr V) :
    prodSum.gen l Λ a = prodSumAux.gen (l.map fun i => (Λ i).map (a i)) := rfl

end L

@[blueprint "uni:prodsum-prod-sum"
  (statement := /-- \textbf{General distributivity with the list named}: under the hypotheses
    and with the cost of the library's rule \texttt{prod\_sum}, the generator realizes
    $\Rightarrow\prod\bigl(\sum(a_{i,\beta})_{\beta\in\Lambda_i}\bigr)_{i\in l}=
    \sum\bigl(\prod(a_{i,f_i})_{i\in l}\bigr)_{f\in\Pi_l\Lambda}$; the generator is a
    function of the lists of the entries of the factors only. -/)]
theorem LRealizes.prod_sum {H : Set (Judgement V)} {c : ℕ} (l : List ι) (hl : l.Nodup)
    (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V) {d : ℕ}
    (hne : ∀ i ∈ l, Λ i ≠ []) (hd : ∀ i ∈ l, ∀ β ∈ Λ i, (a i β).opDepth ≤ d) (hc : d + 5 ≤ c) :
    LRealizes (L.prodSum.gen l Λ a) H c
      (2 * 10 ^ 8 * (l.length + 1) * (sizeList (piTerms Λ dflt a l) + 2) ^ 4)
      ([] ⟹ᶜ [.eq (prod (l.map fun i => sum ((Λ i).map (a i))))
        (sum (piTerms Λ dflt a l))]) :=
  (L.prodSum.pack l Λ a).2 hl dflt hne hd hc

end ProdSumLib

section PiFinset

open _root_.TC0SubExp.Certified

variable {V : Type u} [DecidableEq V] {ι : Type*} [Fintype ι] [FinEnum ι] [DecidableEq ι]
  {κ : ι → Type*}

namespace L

/-- `Cert.Derives.prod_sum_piFinset`. The library's proof takes the default family of the
choice functions by choice (`(hne i).choose`); the generator does not need it: the terms of
the expansion are rewritten to the products of the choice sequences (`piTerms_eq_choices`)
before the reindexing, so that the generator is a function of the lists of the entries and of
the enumeration of `Fintype.piFinset t`. -/
noncomputable def prodSumPiFinset.pack (t : ∀ i, Finset (κ i)) [FinEnum ↥(Fintype.piFinset t)]
    (a : ∀ i, κ i → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, (∀ i, (t i).Nonempty) →
      ∀ {d : ℕ}, (∀ i, ∀ β ∈ t i, (a i β).opDepth ≤ d) → d + 5 ≤ c → ∀ {W : ℕ},
      sizeList ((enum ↥(Fintype.piFinset t)).map fun f =>
        prod ((enum ι).map fun i => a i (f.1 i))) ≤ W →
      LRealizes ρ H c (3 * 10 ^ 9 * (W + 2) ^ 5)
        ([] ⟹ᶜ [.eq (prod ((enum ι).map fun i => sum ((t i).toList.map (a i))))
          (sum ((enum ↥(Fintype.piFinset t)).map fun f =>
            prod ((enum ι).map fun i => a i (f.1 i))))])} :=
  ⟨_, fun {H c} hne {d} hd hc {W} hW => by
    have hne' : ∀ i ∈ enum ι, (t i).toList ≠ [] := fun i _ h =>
      (hne i).ne_empty (Finset.toList_eq_nil.1 h)
    have hd' : ∀ i ∈ enum ι, ∀ β ∈ (t i).toList, (a i β).opDepth ≤ d := fun i _ β hβ =>
      hd i β (Finset.mem_toList.1 hβ)
    have e := piTerms_eq_choices (fun i => (t i).toList) (fun i => (hne i).choose) a
      (nodup_enum ι)
    have hperm := piTerms_perm_enum t (fun i => (hne i).choose) a
    have hsz := Lists.sizeList_perm hperm
    have hlen := length_lt_sizeList_piTerms (fun i => (t i).toList) (fun i => (hne i).choose) a
      hne'
    have hdep : opDepthList (piTerms (fun i => (t i).toList) (fun i => (hne i).choose) a
        (enum ι)) ≤ d + 1 := by
      rw [Lists.opDepthList_perm hperm]
      refine opDepthList_map_le _ _ fun f _ => ?_
      have : opDepthList ((enum ι).map fun i => a i (f.1 i)) ≤ d :=
        opDepthList_map_le _ _ fun i _ => hd i _ (Fintype.mem_piFinset.1 f.2 i)
      simp only [opDepth]
      omega
    have core := LRealizes.prod_sum (H := H) (c := c) (enum ι) (nodup_enum ι)
      (fun i => (t i).toList) (fun i => (hne i).choose) a hne' hd' hc
    rw [e] at hperm hsz hlen hdep core
    have perm := LRealizes.sum_perm₀ (H := H) (c := c) hperm (W := W) (by omega) (by omega)
    refine (core.eq_trans₀ perm).mono_cost ?_
    rw [hsz]
    obtain ⟨n, hn⟩ : ∃ n, n = (enum ι).length := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = sizeList ((enum ↥(Fintype.piFinset t)).map fun f =>
        prod ((enum ι).map fun i => a i (f.1 i))) := ⟨_, rfl⟩
    rw [← hn, ← hB]
    rw [hsz, ← hn, ← hB] at hlen
    rw [← hB] at hW
    have h1 : (n + 1) * (B + 2) ^ 4 ≤ (W + 2) ^ 5 :=
      calc (n + 1) * (B + 2) ^ 4 ≤ (W + 2) * (W + 2) ^ 4 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
        _ = (W + 2) ^ 5 := by ring
    have h2 : (W + 1) ^ 2 * (W + 4) ≤ (W + 2) ^ 5 :=
      calc (W + 1) ^ 2 * (W + 4) ≤ (W + 2) ^ 2 * ((W + 2) ^ 2 * (W + 2)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by nlinarith)
        _ = (W + 2) ^ 5 := by ring
    have e1 : 2 * 10 ^ 8 * (n + 1) * (B + 2) ^ 4 = 2 * 10 ^ 8 * ((n + 1) * (B + 2) ^ 4) := by
      ring
    have e2 : 600 * (W + 1) ^ 2 * (W + 4) = 600 * ((W + 1) ^ 2 * (W + 4)) := by ring
    rw [e1, e2]
    omega⟩

/-- The generator of `prod_sum_piFinset`. -/
noncomputable def prodSumPiFinset.gen (t : ∀ i, Finset (κ i)) [FinEnum ↥(Fintype.piFinset t)]
    (a : ∀ i, κ i → Expr V) : List (FStep V) :=
  (prodSumPiFinset.pack t a).1

end L

@[blueprint "uni:prodsum-prod-sum-pifinset"
  (statement := /-- \textbf{General distributivity over a finite type of factors, with the list
    named}: under the hypotheses and with the cost of the library's rule
    \texttt{prod\_sum\_piFinset}, the generator realizes
    $\Rightarrow\prod\bigl(\sum(a_{i,\beta})_{\beta\in t_i}\bigr)_{i\in\iota}=
    \sum\bigl(\prod(a_{i,f_i})_{i\in\iota}\bigr)_{f\in\prod_it_i}$. The generator is a
    function of the lists of the entries of the factors and of the enumeration of
    $\prod_it_i$; it takes no default value (the library's proof takes one by choice). -/)]
theorem LRealizes.prod_sum_piFinset {H : Set (Judgement V)} {c : ℕ} (t : ∀ i, Finset (κ i))
    [FinEnum ↥(Fintype.piFinset t)] (a : ∀ i, κ i → Expr V) (hne : ∀ i, (t i).Nonempty)
    {d : ℕ} (hd : ∀ i, ∀ β ∈ t i, (a i β).opDepth ≤ d) (hc : d + 5 ≤ c) {W : ℕ}
    (hW : sizeList ((enum ↥(Fintype.piFinset t)).map fun f =>
      prod ((enum ι).map fun i => a i (f.1 i))) ≤ W) :
    LRealizes (L.prodSumPiFinset.gen t a) H c (3 * 10 ^ 9 * (W + 2) ^ 5)
      ([] ⟹ᶜ [.eq (prod ((enum ι).map fun i => sum ((t i).toList.map (a i))))
        (sum ((enum ↥(Fintype.piFinset t)).map fun f =>
          prod ((enum ι).map fun i => a i (f.1 i))))]) :=
  (L.prodSumPiFinset.pack t a).2 hne hd hc hW

end PiFinset

/-! ### The library's statements recovered -/

section Recovered

universe v w

example : type_of% @Derives.eq_trans₀.{u} := fun h₁ h₂ => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.eq_trans₀ h₁ h₂).derives

example : type_of% @Derives.eq_symm₀.{u} := fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_symm₀ h).derives

example : type_of% @Derives.congr_mul₀.{u} := fun h₁ h₂ hc => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.congr_mul₀ h₁ h₂ hc).derives

example : type_of% @Derives.eq_refl₀.{u} := fun a => fun ha hc => by
  classical
  exact (LRealizes.eq_refl₀ a ha hc).derives

example : type_of% @Derives.mul_left₀.{u} := fun a => fun ha h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.mul_left₀ a ha h hc).derives

example : type_of% @Derives.mul_right₀.{u} := fun b => fun hb h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.mul_right₀ b hb h hc).derives

example : type_of% @Derives.congr_sum₀.{u, v} := fun {V H c ι} l a b {t W} hl h hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (H := H) (c := c) (t := fun _ => t)
    (P := fun j _ => ([] ⟹ᶜ [.eq (a j) (b j)])) h
  exact (LRealizes.congr_sum₀ l a b π hl (fun j hj => by convert hπ j hj) hc).derives

example : type_of% @Derives.congr_prod₀.{u, v} := fun {V H c ι} l a b {t W} hl h hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (H := H) (c := c) (t := fun _ => t)
    (P := fun j _ => ([] ⟹ᶜ [.eq (a j) (b j)])) h
  exact (LRealizes.congr_prod₀ l a b π hl (fun j hj => by convert hπ j hj) hc).derives

example : type_of% @Derives.tt_eq₀.{u} := fun X a b => fun hX hW ha hb hval hc => by
  classical
  exact (LRealizes.tt_eq₀ X a b hX hW ha hb hval hc).derives

example : type_of% @Derives.closed_eq₀.{u} := fun a b => fun hW ha hb hval hc => by
  classical
  exact (LRealizes.closed_eq₀ a b hW ha hb hval hc).derives

example : type_of% @Derives.prod_cons₀.{u} := fun a bs => fun hW hc => by
  classical
  exact (LRealizes.prod_cons₀ a bs hW hc).derives

example : type_of% @Derives.prod_append₀.{u} := fun as bs => fun hW hc => by
  classical
  exact (LRealizes.prod_append₀ as bs hW hc).derives

example : type_of% @Derives.prod_flatMap₀.{u, v} := fun l f => fun hW hc => by
  classical
  exact (LRealizes.prod_flatMap₀ l f hW hc).derives

example : type_of% @Derives.sum_flatMap₀.{u, v} := fun l f => fun hW hc => by
  classical
  exact (LRealizes.sum_flatMap₀ l f hW hc).derives

example : type_of% @Derives.prod_perm₀.{u} := fun hp => fun hW hc => by
  classical
  exact (LRealizes.prod_perm₀ hp hW hc).derives

example : type_of% @Derives.sum_perm₀.{u} := fun hp => fun hW hc => by
  classical
  exact (LRealizes.sum_perm₀ hp hW hc).derives

example : type_of% @Derives.prod_mul_prod₀.{u, v} := fun l a b => fun hW hc => by
  classical
  exact (LRealizes.prod_mul_prod₀ l a b hW hc).derives

example : type_of% @Derives.prod_comm₀.{u, v, w} := fun l₁ l₂ a => fun h₁ h₂ hW hd hc => by
  classical
  exact (LRealizes.prod_comm₀ l₁ l₂ a h₁ h₂ hW hd hc).derives

example : type_of% @Derives.mul_sum₀.{u} := fun a bs => fun ha hW hc => by
  classical
  exact (LRealizes.mul_sum₀ a bs ha hW hc).derives

example : type_of% @Derives.sum_mul₀.{u} := fun as b => fun hb hW hc => by
  classical
  exact (LRealizes.sum_mul₀ as b hb hW hc).derives

example : type_of% @Derives.mul_zero₀.{u} := fun a => fun ha hc => by
  classical
  exact (LRealizes.mul_zero₀ a ha hc).derives

example : type_of% @Derives.zero_mul₀.{u} := fun a => fun ha hc => by
  classical
  exact (LRealizes.zero_mul₀ a ha hc).derives

example : type_of% @Derives.mul_assoc₀.{u} := fun a b d => fun hW hc => by
  classical
  exact (LRealizes.mul_assoc₀ a b d hW hc).derives

example : type_of% @Derives.mul_comm₀.{u} := fun a b => fun hW hc => by
  classical
  exact (LRealizes.mul_comm₀ a b hW hc).derives

example : type_of% @Derives.eq_trans_add.{u} := fun h₁ h₂ hW => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.eq_trans_add h₁ h₂ hW).derives

example : type_of% @Derives.congr_mul_add.{u} := fun h₁ h₂ hW hc => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.congr_mul_add h₁ h₂ hW hc).derives

example : type_of% @Derives.congr_sum_sz.{u, v} := fun {V H c ι} l a b {t n W} hl hW h hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (H := H) (c := c) (t := fun _ => t)
    (P := fun j _ => ([] ⟹ᶜ [.eq (a j) (b j)])) h
  exact (LRealizes.congr_sum_sz l a b π hl hW (fun j hj => by convert hπ j hj) hc).derives

example : type_of% @Derives.prod_sum_aux.{u, v, w} := by
  intro V H c ι _ κ Λ dflt a d hc l hl hne hd W hW
  classical
  exact (LRealizes.prod_sum_aux Λ dflt a hc l hl hne hd W hW).derives

example : type_of% @Derives.prod_sum.{u, v, w} := by
  intro V H c ι _ κ l hl Λ dflt a d hne hd hc
  classical
  exact (LRealizes.prod_sum l hl Λ dflt a hne hd hc).derives

example : type_of% @Derives.prod_sum_piFinset.{u, v, w} := by
  intro V H c ι _ _ _ κ t _ a hne d hd hc W hW
  classical
  exact (LRealizes.prod_sum_piFinset t a hne hd hc hW).derives

end Recovered

end Cert

end TC0SubExp
