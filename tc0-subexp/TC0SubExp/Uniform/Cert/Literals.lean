import TC0SubExp.Uniform.Cert.Examples
import TC0SubExp.Cert.Literals

/-!
# The rules about Boolean side conditions with their lists named (stage U5, part M)

The 18 producing statements of `Cert/Literals.lean`, each as a pack `L.X.pack` whose witness is
the generator `L.X.gen`, the realized statement `LRealizes.x` (names of the library with
`Derives` replaced by `LRealizes`), and the library's statement recovered
(`example : type_of% @Derives.x`).

* Structure (`weaken_ante`, `weaken_lits`, `atom_id`, `atom_id_ctx`, `lit_contra`): the
  library's proofs with the rules replaced by their realized forms; `atom_id` by cases on the
  atom. The truth-table axioms enter through their raw forms (`LRealizes.ax_tt`).
* Congruence under literals (`tab_restrict_ctx`, `restrict_eq_aux`, `restrict_eq`, the four
  transports): `restrict_eq_aux` is a recursion over the expression (`L.restrictEqAux.gen`,
  structural, the library's induction); the bound `W` enters the cost only, so the generator
  does not take it.
* Case split (`cases_list_sharp` … `cases_assign`, `eq_of_forall_restrict`): the premise for
  every list of truth values (every assignment) is a family of lists indexed by the lists of
  truth values (by the assignments). `cases_list_sharp` is a recursion on the list of
  variables (two recursive calls, `cases_lit`). The library's `cases_assign_nodup` chooses an
  assignment for every list of values (`exists_assign`); the generator takes the explicit
  one, `Literals.assignOfLits X bs` (the value of the first position of `v` in `X`).
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

universe u

namespace L

variable {V : Type u} [DecidableEq V]

/-! ### Weakening, identity, contradiction -/

/-- `Cert.Derives.weaken_ante`: one structural step. -/
def weakenAnte.pack (Γ Γ' Δ : List (Atom V)) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ Δ) → Γ ⊆ Γ' → Atom.depthList Γ' ≤ c →
      LRealizes ρ H c (s + (Γ' ⟹ᶜ Δ).weight) (Γ' ⟹ᶜ Δ)} :=
  ⟨_, fun h hΓ hc => LRealizes.struct h hΓ (List.Subset.refl Δ) (Judgement.depth_le_iff.2
    ⟨Atom.depthList_le_iff.1 hc, (Judgement.depth_le_iff.1 h.depth_le).2⟩)⟩

/-- The generator of `weaken_ante`. -/
def weakenAnte.gen (Γ Γ' Δ : List (Atom V)) (π : List (FStep V)) : List (FStep V) :=
  (weakenAnte.pack Γ Γ' Δ π).1

end L

@[blueprint "uni:lrealizes-weaken-ante"
  (statement := /-- \emph{Weakening of the antecedent, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.weaken_ante {V : Type u} [DecidableEq V] {H : Set (Judgement V)} {c s : ℕ}
    {Γ Γ' Δ : List (Atom V)} {π : List (FStep V)} (h : LRealizes π H c s (Γ ⟹ᶜ Δ))
    (hΓ : Γ ⊆ Γ') (hc : Atom.depthList Γ' ≤ c) :
    LRealizes (L.weakenAnte.gen Γ Γ' Δ π) H c (s + (Γ' ⟹ᶜ Δ).weight) (Γ' ⟹ᶜ Δ) :=
  (L.weakenAnte.pack Γ Γ' Δ π).2 h hΓ hc

namespace L

variable {V : Type u} [DecidableEq V]

/-- `Cert.Derives.weaken_lits`. -/
def weakenLits.pack (Λ Γ Δ : List (Atom V)) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      Literals.IsLits Λ → LRealizes π H c s (Γ ⟹ᶜ Δ) →
      LRealizes ρ H c (s + Λ.length + (Γ ⟹ᶜ Δ).weight) (Λ ++ Γ ⟹ᶜ Δ)} :=
  ⟨_, fun {H c s} hΛ h => by
    have hd := Judgement.depth_le_iff.1 h.depth_le
    refine (LRealizes.weaken_ante h (List.subset_append_right Λ Γ)
      (Atom.depthList_le_iff.2 fun P hP => ?_)).mono_cost ?_
    · rcases List.mem_append.1 hP with hP | hP
      · exact Atom.depthList_le_iff.1 (hΛ.depthList_le c) P hP
      · exact hd.1 P hP
    · simp only [Judgement.weight_mk, Atom.sizeList_append, hΛ.sizeList]
      omega⟩

/-- The generator of `weaken_lits`. -/
def weakenLits.gen (Λ Γ Δ : List (Atom V)) (π : List (FStep V)) : List (FStep V) :=
  (weakenLits.pack Λ Γ Δ π).1

end L

@[blueprint "uni:lrealizes-weaken-lits"
  (statement := /-- \emph{Weakening by literals, with the list named}, with the cost of the
    library's rule. -/)]
theorem LRealizes.weaken_lits {V : Type u} [DecidableEq V] {H : Set (Judgement V)} {c s : ℕ}
    {Γ Δ : List (Atom V)} (Λ : List (Atom V)) (hΛ : Literals.IsLits Λ) {π : List (FStep V)}
    (h : LRealizes π H c s (Γ ⟹ᶜ Δ)) :
    LRealizes (L.weakenLits.gen Λ Γ Δ π) H c (s + Λ.length + (Γ ⟹ᶜ Δ).weight) (Λ ++ Γ ⟹ᶜ Δ) :=
  (L.weakenLits.pack Λ Γ Δ π).2 hΛ h

namespace L

variable {V : Type u} [DecidableEq V]

/-- `Cert.Derives.atom_id`, by cases on the atom. -/
def atomId.pack : (P : Atom V) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, P.depth ≤ c →
      LRealizes ρ H c (12 * P.size + 5) ([P] ⟹ᶜ [P])}
  | .lit v b => ⟨_, fun {H c} _ => by
      have h := LRealizes.ax_tt (H := H) (c := c) [v] [.lit v b] [.lit v b]
        (by simp [Atom.vars]) (by simp [Atom.vars])
        (fun σ hσ => ⟨_, List.mem_singleton_self _, hσ _ (List.mem_singleton_self _)⟩)
        (by simp [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth])
      exact h.mono_cost (by simp [Axiom.cost, Atom.size])⟩
  | .eq a b => ⟨_, fun {H c} hP => by
      have hba : (Atom.eq b a).depth ≤ c := by simp only [Atom.depth] at hP ⊢; omega
      have h1 := LRealizes.ax (H := H) (.symm a b) (Judgement.depth_le_iff.2
        ⟨by simpa [Axiom.judgement] using hP, by simpa [Axiom.judgement] using hba⟩)
      have h2 := LRealizes.ax (H := H) (.symm b a) (Judgement.depth_le_iff.2
        ⟨by simpa [Axiom.judgement] using hba, by simpa [Axiom.judgement] using hP⟩)
      simp only [Axiom.judgement] at h1 h2
      have e1 := LRealizes.struct h1 (List.Subset.refl [Atom.eq a b])
        (show [Atom.eq b a] ⊆ [Atom.eq b a, Atom.eq a b] by simp)
        (Judgement.depth_le_iff.2 ⟨by simpa using hP, by simpa using ⟨hba, hP⟩⟩)
      have e2 := LRealizes.struct h2 (show [Atom.eq b a] ⊆ [Atom.eq b a, Atom.eq a b] by simp)
        (List.Subset.refl [Atom.eq a b])
        (Judgement.depth_le_iff.2 ⟨by simpa using ⟨hba, hP⟩, by simpa using hP⟩)
      refine (LRealizes.cut (Atom.eq b a) e1 e2).mono_cost ?_
      simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
        Atom.sizeList_nil, Atom.size]
      omega⟩
  | .nonneg a => ⟨_, fun {H c} hP => by
      have haa : (Atom.eq a a).depth ≤ c := by simp only [Atom.depth] at hP ⊢; omega
      have h1 := LRealizes.ax (H := H) (.refl a) (Judgement.depth_le_iff.2
        ⟨by simp [Axiom.judgement], by simpa [Axiom.judgement] using haa⟩)
      have h2 := LRealizes.ax (H := H) (.congrNonneg a a) (Judgement.depth_le_iff.2
        ⟨by simpa [Axiom.judgement] using ⟨haa, hP⟩, by simpa [Axiom.judgement] using hP⟩)
      simp only [Axiom.judgement] at h1 h2
      have e1 := LRealizes.struct h1 (List.nil_subset [Atom.nonneg a])
        (show [Atom.eq a a] ⊆ [Atom.eq a a, Atom.nonneg a] by simp)
        (Judgement.depth_le_iff.2 ⟨by simpa using hP, by simpa using ⟨haa, hP⟩⟩)
      refine (LRealizes.cut (Atom.eq a a) e1 h2).mono_cost ?_
      simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
        Atom.sizeList_nil, Atom.size]
      omega⟩

/-- The generator of `atom_id`. -/
def atomId.gen (P : Atom V) : List (FStep V) := (atomId.pack P).1

end L

@[blueprint "uni:lrealizes-atom-id"
  (statement := /-- \emph{Identity, with the list named}: the generator (by cases on the atom)
    realizes $\mathsf{Cert}[c,\ 12|P|+5]\vdash_{\mathcal H}P\Rightarrow P$. -/)]
theorem LRealizes.atom_id {V : Type u} [DecidableEq V] {H : Set (Judgement V)} {c : ℕ}
    (P : Atom V) (hP : P.depth ≤ c) :
    LRealizes (L.atomId.gen P) H c (12 * P.size + 5) ([P] ⟹ᶜ [P]) :=
  (L.atomId.pack P).2 hP

section Ctx

variable {V : Type u} [DecidableEq V] {H : Set (Judgement V)} {c : ℕ}

namespace L

/-- `Cert.Derives.atom_id_ctx`. -/
def atomIdCtx.pack (Γ Δ : List (Atom V)) (P : Atom V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, P ∈ Γ → P ∈ Δ →
      (Γ ⟹ᶜ Δ).depth ≤ c →
      LRealizes ρ H c (12 * P.size + 5 + (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ)} :=
  ⟨_, fun hΓ hΔ hc => LRealizes.struct (LRealizes.atom_id P
    ((Judgement.depth_le_iff.1 hc).1 P hΓ)) (by simpa using hΓ) (by simpa using hΔ) hc⟩

/-- The generator of `atom_id_ctx`. -/
def atomIdCtx.gen (Γ Δ : List (Atom V)) (P : Atom V) : List (FStep V) :=
  (atomIdCtx.pack Γ Δ P).1

/-- `Cert.Derives.lit_contra`: one truth-table axiom on one variable and a weakening. -/
def litContra.pack (Γ Δ : List (Atom V)) (v : V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.lit v true ∈ Γ →
      Atom.lit v false ∈ Γ → (Γ ⟹ᶜ Δ).depth ≤ c →
      LRealizes ρ H c ((Γ ⟹ᶜ Δ).weight + 6) (Γ ⟹ᶜ Δ)} :=
  ⟨_, fun {H c} h₁ h₀ hc => by
    have h := LRealizes.ax_tt (H := H) (c := c) [v] [.lit v true, .lit v false] []
      (by simp [Atom.vars]) (by simp)
      (fun σ hσ => by
        have h1 : σ v = true := hσ (.lit v true) (by simp)
        have h0 : σ v = false := hσ (.lit v false) (by simp)
        rw [h1] at h0
        cases h0)
      (by simp [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth])
    simp only [Axiom.judgement] at h
    refine (LRealizes.struct h (by simp [h₁, h₀]) (List.nil_subset Δ) hc).mono_cost ?_
    simp only [Axiom.cost, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
      Atom.size, List.length_cons, List.length_nil]
    omega⟩

/-- The generator of `lit_contra`. -/
def litContra.gen (Γ Δ : List (Atom V)) (v : V) : List (FStep V) := (litContra.pack Γ Δ v).1

end L

@[blueprint "uni:lrealizes-atom-id-ctx"
  (statement := /-- \emph{Identity under a context, with the list named}, under the hypotheses
    and with the cost of the library's rule. -/)]
theorem LRealizes.atom_id_ctx {Γ Δ : List (Atom V)} (P : Atom V) (hΓ : P ∈ Γ) (hΔ : P ∈ Δ)
    (hc : (Γ ⟹ᶜ Δ).depth ≤ c) :
    LRealizes (L.atomIdCtx.gen Γ Δ P) H c (12 * P.size + 5 + (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) :=
  (L.atomIdCtx.pack Γ Δ P).2 hΓ hΔ hc

@[blueprint "uni:lrealizes-lit-contra"
  (statement := /-- \emph{Contradictory literals, with the list named}, under the hypotheses
    and with the cost of the library's rule. -/)]
theorem LRealizes.lit_contra {Γ Δ : List (Atom V)} (v : V) (h₁ : Atom.lit v true ∈ Γ)
    (h₀ : Atom.lit v false ∈ Γ) (hc : (Γ ⟹ᶜ Δ).depth ≤ c) :
    LRealizes (L.litContra.gen Γ Δ v) H c ((Γ ⟹ᶜ Δ).weight + 6) (Γ ⟹ᶜ Δ) :=
  (L.litContra.pack Γ Δ v).2 h₁ h₀ hc

/-! ### Congruence under literals -/

namespace L

/-- The literals of a partial assignment on the variables of a list (the antecedent of the
truth-table axiom of `tab_restrict_ctx`). -/
def tabRestrictCtx.lits (xs : List V) (ρ : V → Option Bool) : List (Atom V) :=
  xs.filterMap fun v => (ρ v).map (Atom.lit v)

/-- `Cert.Derives.tab_restrict_ctx`: one truth-table axiom and one structural step. -/
def tabRestrictCtx.pack (Γ : List (Atom V)) (xs : List V) (f : List Bool → ℤ)
    (ρ : V → Option Bool) :
    {π : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      (∀ v ∈ xs, ∀ b, ρ v = some b → Atom.lit v b ∈ Γ) → Atom.depthList Γ ≤ c →
      LRealizes π H c (2 * (tab xs f).size ^ 2 + 2 * (tab xs f).size + Atom.sizeList Γ + 2)
        (Γ ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)])} :=
  ⟨[.ax (.tt xs ((tabRestrictCtx.lits xs ρ).map ofAtom)
      ([Atom.eq (tab xs f) ((tab xs f).restrict ρ)].map ofAtom))] ++
    [.struct (ofJ (tabRestrictCtx.lits xs ρ ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)]))
      (ofJ (Γ ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)]))], fun {H c} hρ hΓ => by
    obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = tabRestrictCtx.lits xs ρ := ⟨_, rfl⟩
    rw [← hΛdef]
    have hmem : ∀ P ∈ Λ, ∃ v ∈ xs, ∃ b, ρ v = some b ∧ P = Atom.lit v b := by
      intro P hP
      rw [hΛdef, tabRestrictCtx.lits] at hP
      obtain ⟨v, hv, hPv⟩ := List.mem_filterMap.1 hP
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hPv
      exact ⟨v, hv, b, hb, rfl⟩
    have hΛ : Literals.IsLits Λ := fun P hP => by
      obtain ⟨v, -, b, -, rfl⟩ := hmem P hP
      exact ⟨v, b, rfl⟩
    have hdeq : (Atom.eq (tab xs f) ((tab xs f).restrict ρ)).depth ≤ c := by
      simp [Atom.depth, opDepth, restrict]
    have hax := LRealizes.ax_tt (H := H) (c := c) xs Λ [.eq (tab xs f) ((tab xs f).restrict ρ)]
      (fun P hP => by
        obtain ⟨v, hv, b, -, rfl⟩ := hmem P hP
        simpa [Atom.vars] using hv)
      (by simp [Atom.vars, vars, restrict])
      (fun σ hσ => by
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        simp only [Atom.Holds, restrict, eval, overrideList_map]
        congr 1
        refine (List.map_congr_left fun v hv => ?_).symm
        cases hb : ρ v with
        | none => rfl
        | some b =>
          have hmemΛ : Atom.lit v b ∈ Λ := by
            rw [hΛdef, tabRestrictCtx.lits]
            exact List.mem_filterMap.2 ⟨v, hv, by simp [hb]⟩
          exact (hσ (.lit v b) hmemΛ).symm)
      (Judgement.depth_le_iff.2
        ⟨fun P hP => Atom.depthList_le_iff.1 (hΛ.depthList_le c) P hP,
          by simpa [Axiom.judgement] using hdeq⟩)
    simp only [Axiom.judgement] at hax
    refine (LRealizes.struct hax (fun P hP => ?_) (List.Subset.refl _)
      (Judgement.depth_le_iff.2 ⟨Atom.depthList_le_iff.1 hΓ, by simpa using hdeq⟩)).mono_cost ?_
    · obtain ⟨v, hv, b, hb, rfl⟩ := hmem P hP
      exact hρ v hv b hb
    · have hlen : Λ.length ≤ xs.length := by
        rw [hΛdef, tabRestrictCtx.lits]
        exact List.length_filterMap_le _ _
      have hn' := Literals.size_restrict_le ρ (tab xs f)
      have hq : xs.length ≤ 2 ^ xs.length := Nat.lt_two_pow_self.le
      have hP1 : 1 ≤ 2 ^ xs.length := Nat.one_le_two_pow
      have hP : 2 * 2 ^ xs.length ≤ (tab xs f).size := by
        simp only [Expr.size]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      simp only [Axiom.cost, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, hΛ.sizeList]
      generalize (tab xs f).size = n at hn' hP ⊢
      generalize ((tab xs f).restrict ρ).size = n' at hn' ⊢
      generalize 2 ^ xs.length = P at hq hP hP1 ⊢
      have h1 : P * (Λ.length + (n + n' + 1 + 0) + 1) ≤ P * (P + 2 * n + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hA : 2 * P * (2 * P) ≤ n * n := Nat.mul_le_mul hP hP
      have hB : 2 * P * n ≤ n * n := Nat.mul_le_mul_right n hP
      have hn2 : 2 ≤ n := by omega
      have hC : n * 2 ≤ n * n := Nat.mul_le_mul_left n hn2
      nlinarith [h1, hA, hB, hC, hP, hn']⟩

/-- The generator of `tab_restrict_ctx`. -/
def tabRestrictCtx.gen (Γ : List (Atom V)) (xs : List V) (f : List Bool → ℤ)
    (ρ : V → Option Bool) : List (FStep V) :=
  (tabRestrictCtx.pack Γ xs f ρ).1

end L

@[blueprint "uni:lrealizes-tab-restrict-ctx"
  (statement := /-- \emph{Restriction of a table under a context, with the list named}: one
    raw truth-table axiom on $\mathbf x$ (antecedent: the literals of $\rho$ on $\mathbf x$)
    and a weakening realize the library's judgement with its cost. -/)]
theorem LRealizes.tab_restrict_ctx {Γ : List (Atom V)} (xs : List V) (f : List Bool → ℤ)
    (ρ : V → Option Bool) (hρ : ∀ v ∈ xs, ∀ b, ρ v = some b → Atom.lit v b ∈ Γ)
    (hΓ : Atom.depthList Γ ≤ c) :
    LRealizes (L.tabRestrictCtx.gen Γ xs f ρ) H c
      (2 * (tab xs f).size ^ 2 + 2 * (tab xs f).size + Atom.sizeList Γ + 2)
      (Γ ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)]) :=
  (L.tabRestrictCtx.pack Γ xs f ρ).2 hρ hΓ

namespace L

mutual
/-- The generator of `Cert.Derives.restrict_eq_aux`: a recursion over the expression (the
library's induction), reflexivity at a constant, `tab_restrict_ctx` at a table, the congruence
rules at the operations. -/
def restrictEqAux.gen (Γ : List (Atom V)) (ρ : V → Option Bool) : Expr V → List (FStep V)
  | .const k => eqRefl.gen Γ (.const k)
  | .tab xs f => tabRestrictCtx.gen Γ xs f ρ
  | .neg a => congrNeg.gen Γ a (a.restrict ρ) (restrictEqAux.gen Γ ρ a)
  | .add a b => congrAdd.gen Γ a (a.restrict ρ) b (b.restrict ρ) (restrictEqAux.gen Γ ρ a)
      (restrictEqAux.gen Γ ρ b)
  | .mul a b => congrMul.gen Γ a (a.restrict ρ) b (b.restrict ρ) (restrictEqAux.gen Γ ρ a)
      (restrictEqAux.gen Γ ρ b)
  | .sum es => congrSumMap.gen Γ (restrictEqAux.pairs Γ ρ es) Prod.fst
      (fun p => p.1.restrict ρ) Prod.snd
  | .prod es => congrProdMap.gen Γ (restrictEqAux.pairs Γ ρ es) Prod.fst
      (fun p => p.1.restrict ρ) Prod.snd
/-- The entries of a list with their generators. -/
def restrictEqAux.pairs (Γ : List (Atom V)) (ρ : V → Option Bool) :
    List (Expr V) → List (Expr V × List (FStep V))
  | [] => []
  | e :: es => (e, restrictEqAux.gen Γ ρ e) :: restrictEqAux.pairs Γ ρ es
end

theorem restrictEqAux.pairs_eq (Γ : List (Atom V)) (ρ : V → Option Bool) (es : List (Expr V)) :
    restrictEqAux.pairs Γ ρ es = es.map fun e => (e, restrictEqAux.gen Γ ρ e) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [restrictEqAux.pairs, ih]

end L

/-- **Congruence under literals, inductive form, with the list named.** -/
@[blueprint "uni:lrealizes-restrict-eq-aux"
  (statement := /-- \emph{Congruence under literals, inductive form, with the list named}:
    the generator (a recursion over the expression: one truth-table axiom per table term, the
    congruence rules at the operations) realizes the library's judgement
    $\Gamma\Rightarrow e=e^\rho$ under its hypotheses and with its cost $(40|e|-20)W$. -/)]
theorem LRealizes.restrict_eq_aux {Γ : List (Atom V)} (ρ : V → Option Bool)
    (hΓ : Atom.depthList Γ ≤ c) (W : ℕ) (e : Expr V) :
    (∀ v ∈ e.vars, ∀ b, ρ v = some b → Atom.lit v b ∈ Γ) → e.opDepth ≤ c →
      e.size + Atom.sizeList Γ + 1 ≤ W →
      LRealizes (L.restrictEqAux.gen Γ ρ e) H c ((40 * e.size - 20) * W)
        (Γ ⟹ᶜ [.eq e (e.restrict ρ)]) := by
  induction e with
  | const k =>
    intro _ hc hW
    have hn := size_pos (const k : Expr V)
    refine (LRealizes.eq_refl (H := H) (const k) hΓ hc).mono_cost ?_
    calc 4 * (const k : Expr V).size + 2 * Atom.sizeList Γ + 4 ≤ 20 * W := by omega
      _ ≤ (40 * (const k : Expr V).size - 20) * W := Nat.mul_le_mul_right W (by omega)
  | tab xs f =>
    intro hρ _ hW
    have hn := size_pos (tab xs f)
    refine (LRealizes.tab_restrict_ctx (H := H) xs f ρ hρ hΓ).mono_cost ?_
    generalize (tab xs f).size = n at hn hW ⊢
    have h1 : 20 * W ≤ (40 * n - 20) * W := Nat.mul_le_mul_right W (by omega)
    have h2 : n * (n + Atom.sizeList Γ + 1) ≤ n * W := Nat.mul_le_mul_left n hW
    have h3 : (40 * n - 20) * W + 20 * W = 40 * n * W := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith [h1, h2, h3, hW]
  | neg a ih =>
    intro hρ hc hW
    simp only [opDepth] at hc
    simp only [Expr.size] at hW
    have ha := size_pos a
    have hs := Literals.size_restrict_le ρ a
    have h := LRealizes.congr_neg (ih hρ (by omega) (by omega))
      (by rw [Literals.opDepth_restrict]; omega)
    refine h.mono_cost ?_
    simp only [Expr.size]
    have e1 : 40 * (a.size + 1) - 20 = (40 * a.size - 20) + 40 := by omega
    rw [e1, Nat.add_mul]
    omega
  | add a b iha ihb =>
    intro hρ hc hW
    simp only [opDepth] at hc
    simp only [Expr.size] at hW
    have ha := size_pos a
    have hb := size_pos b
    have hsa := Literals.size_restrict_le ρ a
    have hsb := Literals.size_restrict_le ρ b
    have h := LRealizes.congr_add
      (iha (fun v hv => hρ v (List.mem_append_left _ hv)) (by omega) (by omega))
      (ihb (fun v hv => hρ v (List.mem_append_right _ hv)) (by omega) (by omega))
      (by rw [Literals.opDepth_restrict, Literals.opDepth_restrict]; omega)
    refine h.mono_cost ?_
    simp only [Expr.size]
    have e1 : 40 * (a.size + b.size + 1) - 20 =
        (40 * a.size - 20) + (40 * b.size - 20) + 60 := by omega
    rw [e1, Nat.add_mul, Nat.add_mul]
    omega
  | mul a b iha ihb =>
    intro hρ hc hW
    simp only [opDepth] at hc
    simp only [Expr.size] at hW
    have ha := size_pos a
    have hb := size_pos b
    have hsa := Literals.size_restrict_le ρ a
    have hsb := Literals.size_restrict_le ρ b
    have h := LRealizes.congr_mul
      (iha (fun v hv => hρ v (List.mem_append_left _ hv)) (by omega) (by omega))
      (ihb (fun v hv => hρ v (List.mem_append_right _ hv)) (by omega) (by omega))
      (by rw [Literals.opDepth_restrict, Literals.opDepth_restrict]; omega)
    refine h.mono_cost ?_
    simp only [Expr.size]
    have e1 : 40 * (a.size + b.size + 1) - 20 =
        (40 * a.size - 20) + (40 * b.size - 20) + 60 := by omega
    rw [e1, Nat.add_mul, Nat.add_mul]
    omega
  | sum es ih =>
    intro hρ hc hW
    simp only [opDepth] at hc
    simp only [Expr.size] at hW
    have h := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ)
      (L.restrictEqAux.pairs Γ ρ es) Prod.fst (fun p => p.1.restrict ρ) Prod.snd
      (fun p => (40 * p.1.size - 20) * W)
      (fun p hp => by
        rw [L.restrictEqAux.pairs_eq] at hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
        exact ih e he (fun v hv => hρ v (Literals.mem_varsList he hv))
          (by have := opDepthList_le_iff.1 (le_refl (opDepthList es)) e he; omega)
          (by have := size_le_sizeList he; omega))
      hΓ (by
        rw [L.restrictEqAux.pairs_eq, List.map_map, List.map_map]
        simp only [Function.comp_def, List.map_id']
        rw [Literals.opDepthList_map_restrict]; omega)
    have ef : (L.restrictEqAux.pairs Γ ρ es).map Prod.fst = es := by
      rw [L.restrictEqAux.pairs_eq, List.map_map]; simp [Function.comp_def]
    have eb : (L.restrictEqAux.pairs Γ ρ es).map (fun p => p.1.restrict ρ) =
        es.map (restrict ρ) := by
      rw [L.restrictEqAux.pairs_eq, List.map_map]; rfl
    have et : (L.restrictEqAux.pairs Γ ρ es).map (fun p => (40 * p.1.size - 20) * W) =
        es.map (fun e => (40 * e.size - 20) * W) := by
      rw [L.restrictEqAux.pairs_eq, List.map_map]; rfl
    have el : (L.restrictEqAux.pairs Γ ρ es).length = es.length := by
      rw [L.restrictEqAux.pairs_eq, List.length_map]
    rw [ef, eb, et, el] at h
    simp only [restrict, restrictList_eq_map]
    rw [L.restrictEqAux.gen]
    refine h.mono_cost ?_
    have hB := Literals.sizeList_map_restrict_le ρ es
    have hm := length_le_sizeList es
    have hS := Literals.sum_cost_le es W
    have hN : (2 * es.length + 2) * (2 * (sizeList es + sizeList (es.map (restrict ρ))) +
        Atom.sizeList Γ + es.length + 4) ≤ (2 * es.length + 2) * (5 * W) :=
      Nat.mul_le_mul_left _ (by omega)
    have e1 : 40 * (sizeList es + 1) - 20 = 40 * sizeList es + 20 := by omega
    simp only [Expr.size]
    rw [e1]
    nlinarith [hS, hN, Nat.zero_le (es.length * W)]
  | prod es ih =>
    intro hρ hc hW
    simp only [opDepth] at hc
    simp only [Expr.size] at hW
    have h := LRealizes.congr_prod_map (H := H) (c := c) (Γ := Γ)
      (L.restrictEqAux.pairs Γ ρ es) Prod.fst (fun p => p.1.restrict ρ) Prod.snd
      (fun p => (40 * p.1.size - 20) * W)
      (fun p hp => by
        rw [L.restrictEqAux.pairs_eq] at hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
        exact ih e he (fun v hv => hρ v (Literals.mem_varsList he hv))
          (by have := opDepthList_le_iff.1 (le_refl (opDepthList es)) e he; omega)
          (by have := size_le_sizeList he; omega))
      hΓ (by
        rw [L.restrictEqAux.pairs_eq, List.map_map, List.map_map]
        simp only [Function.comp_def, List.map_id']
        rw [Literals.opDepthList_map_restrict]; omega)
    have ef : (L.restrictEqAux.pairs Γ ρ es).map Prod.fst = es := by
      rw [L.restrictEqAux.pairs_eq, List.map_map]; simp [Function.comp_def]
    have eb : (L.restrictEqAux.pairs Γ ρ es).map (fun p => p.1.restrict ρ) =
        es.map (restrict ρ) := by
      rw [L.restrictEqAux.pairs_eq, List.map_map]; rfl
    have et : (L.restrictEqAux.pairs Γ ρ es).map (fun p => (40 * p.1.size - 20) * W) =
        es.map (fun e => (40 * e.size - 20) * W) := by
      rw [L.restrictEqAux.pairs_eq, List.map_map]; rfl
    have el : (L.restrictEqAux.pairs Γ ρ es).length = es.length := by
      rw [L.restrictEqAux.pairs_eq, List.length_map]
    rw [ef, eb, et, el] at h
    simp only [restrict, restrictList_eq_map]
    rw [L.restrictEqAux.gen]
    refine h.mono_cost ?_
    have hB := Literals.sizeList_map_restrict_le ρ es
    have hm := length_le_sizeList es
    have hS := Literals.sum_cost_le es W
    have hN : (2 * es.length + 2) * (2 * (sizeList es + sizeList (es.map (restrict ρ))) +
        Atom.sizeList Γ + es.length + 4) ≤ (2 * es.length + 2) * (5 * W) :=
      Nat.mul_le_mul_left _ (by omega)
    have e1 : 40 * (sizeList es + 1) - 20 = 40 * sizeList es + 20 := by omega
    simp only [Expr.size]
    rw [e1]
    nlinarith [hS, hN, Nat.zero_le (es.length * W)]

/-- The generator of `restrict_eq`: the generator of `restrict_eq_aux`. -/
def L.restrictEq.gen (Γ : List (Atom V)) (e : Expr V) (ρ : V → Option Bool) :
    List (FStep V) :=
  L.restrictEqAux.gen Γ ρ e

@[blueprint "uni:lrealizes-restrict-eq"
  (statement := /-- \emph{Congruence under literals, with the list named}: under the
    hypotheses and with the cost $40|e|(|e|+|\Gamma|+1)$ of the library's rule, the generator
    realizes $\Gamma\Rightarrow e=e^\rho$. -/)]
theorem LRealizes.restrict_eq {Γ : List (Atom V)} (e : Expr V) (ρ : V → Option Bool)
    (hρ : ∀ v ∈ e.vars, ∀ b, ρ v = some b → Atom.lit v b ∈ Γ) (hΓ : Atom.depthList Γ ≤ c)
    (hc : e.opDepth ≤ c) :
    LRealizes (L.restrictEq.gen Γ e ρ) H c (40 * e.size * (e.size + Atom.sizeList Γ + 1))
      (Γ ⟹ᶜ [.eq e (e.restrict ρ)]) :=
  (LRealizes.restrict_eq_aux ρ hΓ _ e hρ hc le_rfl).mono_cost
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

namespace L

/-- `Cert.Derives.eq_of_restrict_eq`. -/
def eqOfRestrictEq.pack (Γ : List (Atom V)) (a b : Expr V) (ρ : V → Option Bool)
    (π : List (FStep V)) :
    {ρ' : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      (∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Γ) →
      LRealizes π H c s (Γ ⟹ᶜ [.eq (a.restrict ρ) b]) →
      LRealizes ρ' H c (s + 40 * a.size * (a.size + Atom.sizeList Γ + 1) + 24 * a.size +
        12 * b.size + 6 * Atom.sizeList Γ + 24) (Γ ⟹ᶜ [.eq a b])} :=
  ⟨_, fun hρ h => by
    obtain ⟨hΓ, ha, _⟩ := h.depth_eq
    rw [Literals.opDepth_restrict] at ha
    have hs := Literals.size_restrict_le ρ a
    refine (LRealizes.eq_trans (LRealizes.restrict_eq a ρ hρ hΓ ha) h).mono_cost ?_
    omega⟩

/-- The generator of `eq_of_restrict_eq`. -/
def eqOfRestrictEq.gen (Γ : List (Atom V)) (a b : Expr V) (ρ : V → Option Bool)
    (π : List (FStep V)) : List (FStep V) :=
  (eqOfRestrictEq.pack Γ a b ρ π).1

/-- `Cert.Derives.restrict_eq_of_eq`. -/
def restrictEqOfEq.pack (Γ : List (Atom V)) (a b : Expr V) (ρ : V → Option Bool)
    (π : List (FStep V)) :
    {ρ' : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      (∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Γ) →
      LRealizes π H c s (Γ ⟹ᶜ [.eq a b]) →
      LRealizes ρ' H c (s + 40 * a.size * (a.size + Atom.sizeList Γ + 1) + 40 * a.size +
        12 * b.size + 10 * Atom.sizeList Γ + 36) (Γ ⟹ᶜ [.eq (a.restrict ρ) b])} :=
  ⟨_, fun hρ h => by
    obtain ⟨hΓ, ha, _⟩ := h.depth_eq
    have hs := Literals.size_restrict_le ρ a
    refine (LRealizes.eq_trans (LRealizes.eq_symm (LRealizes.restrict_eq a ρ hρ hΓ ha))
      h).mono_cost ?_
    omega⟩

/-- The generator of `restrict_eq_of_eq`. -/
def restrictEqOfEq.gen (Γ : List (Atom V)) (a b : Expr V) (ρ : V → Option Bool)
    (π : List (FStep V)) : List (FStep V) :=
  (restrictEqOfEq.pack Γ a b ρ π).1

end L

@[blueprint "uni:lrealizes-eq-of-restrict-eq"
  (statement := /-- \emph{Removing a restriction, with the list named}, under the hypotheses
    and with the cost of the library's rule. -/)]
theorem LRealizes.eq_of_restrict_eq {Γ : List (Atom V)} {s : ℕ} {a b : Expr V}
    (ρ : V → Option Bool) (hρ : ∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Γ)
    {π : List (FStep V)} (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (a.restrict ρ) b])) :
    LRealizes (L.eqOfRestrictEq.gen Γ a b ρ π) H c
      (s + 40 * a.size * (a.size + Atom.sizeList Γ + 1) + 24 * a.size + 12 * b.size +
        6 * Atom.sizeList Γ + 24) (Γ ⟹ᶜ [.eq a b]) :=
  (L.eqOfRestrictEq.pack Γ a b ρ π).2 hρ h

@[blueprint "uni:lrealizes-restrict-eq-of-eq"
  (statement := /-- \emph{Introducing a restriction, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.restrict_eq_of_eq {Γ : List (Atom V)} {s : ℕ} {a b : Expr V}
    (ρ : V → Option Bool) (hρ : ∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Γ)
    {π : List (FStep V)} (h : LRealizes π H c s (Γ ⟹ᶜ [.eq a b])) :
    LRealizes (L.restrictEqOfEq.gen Γ a b ρ π) H c
      (s + 40 * a.size * (a.size + Atom.sizeList Γ + 1) + 40 * a.size + 12 * b.size +
        10 * Atom.sizeList Γ + 36) (Γ ⟹ᶜ [.eq (a.restrict ρ) b]) :=
  (L.restrictEqOfEq.pack Γ a b ρ π).2 hρ h

namespace L

/-- `Cert.Derives.eq_of_restrict_eq_lits`. -/
def eqOfRestrictEqLits.pack (Γ : List (Atom V)) (a b : Expr V) (ρ : V → Option Bool)
    (Λ : List (Atom V)) (π : List (FStep V)) :
    {ρ' : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ}, Literals.IsLits Λ →
      (∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Λ) →
      LRealizes π H c s (Γ ⟹ᶜ [.eq (a.restrict ρ) b]) →
      LRealizes ρ' H c (s + 40 * a.size * (a.size + Λ.length + Atom.sizeList Γ + 1) +
        25 * a.size + 13 * b.size + 7 * (Λ.length + Atom.sizeList Γ) + 26)
        (Λ ++ Γ ⟹ᶜ [.eq a b])} :=
  ⟨_, fun hΛ hρ h => by
    have hs := Literals.size_restrict_le ρ a
    refine (LRealizes.eq_of_restrict_eq ρ
      (fun v hv b' hb' => List.mem_append_left Γ (hρ v hv b' hb'))
      (LRealizes.weaken_lits Λ hΛ h)).mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_append, hΛ.sizeList, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size]
    have e1 : a.size + (Λ.length + Atom.sizeList Γ) + 1 =
        a.size + Λ.length + Atom.sizeList Γ + 1 := by omega
    rw [e1]
    omega⟩

/-- The generator of `eq_of_restrict_eq_lits`. -/
def eqOfRestrictEqLits.gen (Γ : List (Atom V)) (a b : Expr V) (ρ : V → Option Bool)
    (Λ : List (Atom V)) (π : List (FStep V)) : List (FStep V) :=
  (eqOfRestrictEqLits.pack Γ a b ρ Λ π).1

/-- `Cert.Derives.restrict_eq_of_eq_lits`. -/
def restrictEqOfEqLits.pack (Γ : List (Atom V)) (a b : Expr V) (ρ : V → Option Bool)
    (Λ : List (Atom V)) (π : List (FStep V)) :
    {ρ' : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ}, Literals.IsLits Λ →
      (∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Λ) →
      LRealizes π H c s (Γ ⟹ᶜ [.eq a b]) →
      LRealizes ρ' H c (s + 40 * a.size * (a.size + Λ.length + Atom.sizeList Γ + 1) +
        41 * a.size + 13 * b.size + 11 * (Λ.length + Atom.sizeList Γ) + 38)
        (Λ ++ Γ ⟹ᶜ [.eq (a.restrict ρ) b])} :=
  ⟨_, fun hΛ hρ h => by
    refine (LRealizes.restrict_eq_of_eq ρ
      (fun v hv b' hb' => List.mem_append_left Γ (hρ v hv b' hb'))
      (LRealizes.weaken_lits Λ hΛ h)).mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_append, hΛ.sizeList, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size]
    have e1 : a.size + (Λ.length + Atom.sizeList Γ) + 1 =
        a.size + Λ.length + Atom.sizeList Γ + 1 := by omega
    rw [e1]
    omega⟩

/-- The generator of `restrict_eq_of_eq_lits`. -/
def restrictEqOfEqLits.gen (Γ : List (Atom V)) (a b : Expr V) (ρ : V → Option Bool)
    (Λ : List (Atom V)) (π : List (FStep V)) : List (FStep V) :=
  (restrictEqOfEqLits.pack Γ a b ρ Λ π).1

end L

@[blueprint "uni:lrealizes-eq-of-restrict-eq-lits"
  (statement := /-- \emph{Removing a restriction under its literals, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_of_restrict_eq_lits {Γ : List (Atom V)} {s : ℕ} {a b : Expr V}
    (ρ : V → Option Bool) (Λ : List (Atom V)) (hΛ : Literals.IsLits Λ)
    (hρ : ∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Λ) {π : List (FStep V)}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (a.restrict ρ) b])) :
    LRealizes (L.eqOfRestrictEqLits.gen Γ a b ρ Λ π) H c
      (s + 40 * a.size * (a.size + Λ.length + Atom.sizeList Γ + 1) + 25 * a.size +
        13 * b.size + 7 * (Λ.length + Atom.sizeList Γ) + 26) (Λ ++ Γ ⟹ᶜ [.eq a b]) :=
  (L.eqOfRestrictEqLits.pack Γ a b ρ Λ π).2 hΛ hρ h

@[blueprint "uni:lrealizes-restrict-eq-of-eq-lits"
  (statement := /-- \emph{Introducing a restriction under its literals, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.restrict_eq_of_eq_lits {Γ : List (Atom V)} {s : ℕ} {a b : Expr V}
    (ρ : V → Option Bool) (Λ : List (Atom V)) (hΛ : Literals.IsLits Λ)
    (hρ : ∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Λ) {π : List (FStep V)}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq a b])) :
    LRealizes (L.restrictEqOfEqLits.gen Γ a b ρ Λ π) H c
      (s + 40 * a.size * (a.size + Λ.length + Atom.sizeList Γ + 1) + 41 * a.size +
        13 * b.size + 11 * (Λ.length + Atom.sizeList Γ) + 38)
      (Λ ++ Γ ⟹ᶜ [.eq (a.restrict ρ) b]) :=
  (L.restrictEqOfEqLits.pack Γ a b ρ Λ π).2 hΛ hρ h

/-! ### Case split over a list of variables -/

namespace L

/-- The generator of `Cert.Derives.cases_list_sharp` on the reversed list of variables: a case
split on the last variable, the two halves by recursion under the extended contexts. -/
def casesListSharp.genR (Δ : List (Atom V)) :
    List V → List (Atom V) → (List Bool → List (FStep V)) → List (FStep V)
  | [], _, π => π []
  | v :: r, Γ, π => casesLit.gen Γ Δ v
      (casesListSharp.genR Δ r (Atom.lit v true :: Γ) fun bs => π (bs ++ [true]))
      (casesListSharp.genR Δ r (Atom.lit v false :: Γ) fun bs => π (bs ++ [false]))

/-- The generator of `cases_list_sharp`: the family `π` of the lists of the cases, indexed by
the lists of truth values. -/
def casesListSharp.gen (X : List V) (Γ Δ : List (Atom V)) (π : List Bool → List (FStep V)) :
    List (FStep V) :=
  casesListSharp.genR Δ X.reverse Γ π

theorem casesListSharp.gen_snoc (X : List V) (v : V) (Γ Δ : List (Atom V))
    (π : List Bool → List (FStep V)) :
    casesListSharp.gen (X ++ [v]) Γ Δ π = casesLit.gen Γ Δ v
      (casesListSharp.gen X (Atom.lit v true :: Γ) Δ fun bs => π (bs ++ [true]))
      (casesListSharp.gen X (Atom.lit v false :: Γ) Δ fun bs => π (bs ++ [false])) := by
  simp only [casesListSharp.gen, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, casesListSharp.genR]

end L

@[blueprint "uni:lrealizes-cases-list-sharp"
  (statement := /-- \emph{Case split over a list of variables, sharp form, with the lists
    named.} If $\pi(b)$ realizes $\mathsf{Cert}[c,t(b)]\vdash_{\mathcal H}(x_1=b_1),\dots,
    (x_q=b_q),\Gamma\Rightarrow\Delta$ for every $b\in\{0,1\}^q$, the generator (the case tree,
    a recursion on the list of variables) realizes the library's judgement
    $\Gamma\Rightarrow\Delta$ with its cost. -/)]
theorem LRealizes.cases_list_sharp (X : List V) : ∀ {Γ Δ : List (Atom V)} (t : List Bool → ℕ)
    (π : List Bool → List (FStep V)),
    (∀ bs : List Bool, bs.length = X.length →
      LRealizes (π bs) H c (t bs) (List.zipWith Atom.lit X bs ++ Γ ⟹ᶜ Δ)) →
    LRealizes (L.casesListSharp.gen X Γ Δ π) H c (((Literals.boolLists X.length).map t).sum +
      (2 ^ X.length - 1) * (4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) := by
  induction X using List.reverseRecOn with
  | nil =>
    intro Γ Δ t π h
    have h0 := h [] rfl
    simpa [Literals.boolLists, L.casesListSharp.gen, L.casesListSharp.genR] using h0
  | append_singleton X v ih =>
    intro Γ Δ t π h
    have hb : ∀ b : Bool, LRealizes
        (L.casesListSharp.gen X (Atom.lit v b :: Γ) Δ fun bs => π (bs ++ [b])) H c
        (((Literals.boolLists X.length).map fun bs => t (bs ++ [b])).sum +
          (2 ^ X.length - 1) * (4 * ((Atom.lit v b :: Γ ⟹ᶜ Δ).weight + X.length) + 12))
        (Atom.lit v b :: Γ ⟹ᶜ Δ) := fun b =>
      ih (fun bs => t (bs ++ [b])) (fun bs => π (bs ++ [b])) fun bs hbs => by
        have h1 := h (bs ++ [b]) (by simp [hbs])
        rwa [List.zipWith_append hbs.symm, List.zipWith_cons_cons, List.zipWith_nil_right,
          List.append_assoc, List.singleton_append] at h1
    rw [L.casesListSharp.gen_snoc]
    refine (LRealizes.cases_lit v (hb true) (hb false)).mono_cost ?_
    obtain ⟨P, hP⟩ : ∃ P, 2 ^ X.length = P + 1 :=
      ⟨2 ^ X.length - 1, by have := Nat.one_le_two_pow (n := X.length); omega⟩
    have e1 : 2 ^ (X ++ [v]).length - 1 = 2 * P + 1 := by
      rw [List.length_append, List.length_singleton, pow_succ, hP]
      omega
    rw [e1, hP, Nat.add_sub_cancel, List.length_append, List.length_singleton,
      Literals.sum_boolLists_succ]
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.size]
    have e2 : 1 + Atom.sizeList Γ + Atom.sizeList Δ + 1 + X.length =
        Atom.sizeList Γ + Atom.sizeList Δ + 1 + (X.length + 1) := by omega
    obtain ⟨w, hw⟩ : ∃ w, w = Atom.sizeList Γ + Atom.sizeList Δ + 1 + (X.length + 1) :=
      ⟨_, rfl⟩
    rw [e2, ← hw]
    have e3 : (2 * P + 1) * (4 * w + 12) =
        P * (4 * w + 12) + P * (4 * w + 12) + (4 * w + 12) := by
      ring
    rw [e3]
    omega

/-- The generator of `cases_list`: the generator of `cases_list_sharp`. -/
def L.casesList.gen (X : List V) (Γ Δ : List (Atom V)) (π : List Bool → List (FStep V)) :
    List (FStep V) :=
  L.casesListSharp.gen X Γ Δ π

@[blueprint "uni:lrealizes-cases-list"
  (statement := /-- \emph{Case split over a list of variables, with the lists named}, with the
    cost of the library's rule. -/)]
theorem LRealizes.cases_list (X : List V) {Γ Δ : List (Atom V)} (t : List Bool → ℕ)
    (π : List Bool → List (FStep V))
    (h : ∀ bs : List Bool, bs.length = X.length →
      LRealizes (π bs) H c (t bs) (List.zipWith Atom.lit X bs ++ Γ ⟹ᶜ Δ)) :
    LRealizes (L.casesList.gen X Γ Δ π) H c (((Literals.boolLists X.length).map t).sum +
      2 ^ X.length * (4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) :=
  (LRealizes.cases_list_sharp X t π h).mono_cost
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)

/-- The generator of `cases_list_le`: the generator of `cases_list`. -/
def L.casesListLe.gen (X : List V) (Γ Δ : List (Atom V)) (π : List Bool → List (FStep V)) :
    List (FStep V) :=
  L.casesList.gen X Γ Δ π

@[blueprint "uni:lrealizes-cases-list-le"
  (statement := /-- \emph{Case split over a list of variables, uniform cost, with the lists
    named}, with the cost of the library's rule. -/)]
theorem LRealizes.cases_list_le (X : List V) {Γ Δ : List (Atom V)} {s : ℕ}
    (π : List Bool → List (FStep V))
    (h : ∀ bs : List Bool, bs.length = X.length →
      LRealizes (π bs) H c s (List.zipWith Atom.lit X bs ++ Γ ⟹ᶜ Δ)) :
    LRealizes (L.casesListLe.gen X Γ Δ π) H c
      (2 ^ X.length * (s + 4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) := by
  refine (LRealizes.cases_list X (fun _ => s) π h).mono_cost ?_
  have h1 := Literals.sum_boolLists_le X.length (fun _ => s) s fun _ _ => le_rfl
  have e1 : 2 ^ X.length * (s + 4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12) =
      2 ^ X.length * s + 2 ^ X.length * (4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12) := by ring
  rw [e1]
  omega

/-- The explicit assignment of a list of values to a list of variables: `v` gets the value at
the first position of `v` in the list (`false` for a variable outside the list, a value that
no literal of the list reads). -/
def Literals.assignOfLits (X : List V) (bs : List Bool) (v : V) : Bool :=
  bs.getD (X.idxOf v) false

theorem Literals.zipWith_eq_map_assignOfLits : ∀ (X : List V), X.Nodup → ∀ (bs : List Bool),
    bs.length = X.length →
      List.zipWith Atom.lit X bs = X.map fun v => Atom.lit v (assignOfLits X bs v)
  | [], _, bs, _ => by simp
  | v :: X, hX, [], h => by simp at h
  | v :: X, hX, b :: bs, h => by
    obtain ⟨hv, hX'⟩ := List.nodup_cons.1 hX
    rw [List.zipWith_cons_cons, List.map_cons,
      zipWith_eq_map_assignOfLits X hX' bs (by simpa using h)]
    simp only [assignOfLits, List.idxOf_cons_self, List.getD_cons_zero, List.cons.injEq,
      true_and]
    refine List.map_congr_left fun w hw => ?_
    have hne : v ≠ w := fun e => hv (e ▸ hw)
    rw [List.idxOf_cons_ne _ hne, List.getD_cons_succ]

namespace L

/-- The generator of `Cert.Derives.cases_assign_nodup`: the case split over the lists of
values, the case of a list `bs` being the case of the assignment `assignOfLits X bs`. -/
def casesAssignNodup.gen (X : List V) (Γ Δ : List (Atom V)) (π : (V → Bool) → List (FStep V)) :
    List (FStep V) :=
  casesListLe.gen X Γ Δ fun bs => π (Literals.assignOfLits X bs)

end L

@[blueprint "uni:lrealizes-cases-assign-nodup"
  (statement := /-- \emph{Case split over the assignments of a list without repetition, with
    the lists named}: the case of a list $b$ of values is the case of the assignment that
    gives every variable the value at its position. Cost of the library's rule. -/)]
theorem LRealizes.cases_assign_nodup (X : List V) (hX : X.Nodup) {Γ Δ : List (Atom V)} {s : ℕ}
    (π : (V → Bool) → List (FStep V))
    (h : ∀ a : V → Bool,
      LRealizes (π a) H c s ((X.map fun v => Atom.lit v (a v)) ++ Γ ⟹ᶜ Δ)) :
    LRealizes (L.casesAssignNodup.gen X Γ Δ π) H c
      (2 ^ X.length * (s + 4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) :=
  LRealizes.cases_list_le X _ fun bs hbs => by
    rw [Literals.zipWith_eq_map_assignOfLits X hX bs hbs]
    exact h _

namespace L

/-- The generator of `Cert.Derives.cases_assign`: in every case a weakening to the list without
repetitions, then the case split over that list. -/
def casesAssign.gen (X : List V) (Γ Δ : List (Atom V)) (π : (V → Bool) → List (FStep V)) :
    List (FStep V) :=
  casesAssignNodup.gen X.dedup Γ Δ fun a =>
    weakenAnte.gen ((X.map fun v => Atom.lit v (a v)) ++ Γ)
      ((X.dedup.map fun v => Atom.lit v (a v)) ++ Γ) Δ (π a)

end L

@[blueprint "uni:lrealizes-cases-assign"
  (statement := /-- \emph{Case split over the assignments of a list of variables, with the
    lists named}, with the cost of the library's rule. -/)]
theorem LRealizes.cases_assign (X : List V) {Γ Δ : List (Atom V)} {s : ℕ}
    (π : (V → Bool) → List (FStep V))
    (h : ∀ a : V → Bool,
      LRealizes (π a) H c s ((X.map fun v => Atom.lit v (a v)) ++ Γ ⟹ᶜ Δ)) :
    LRealizes (L.casesAssign.gen X Γ Δ π) H c
      (2 ^ X.length * (s + 5 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) := by
  have hlen : X.dedup.length ≤ X.length := (List.dedup_sublist X).length_le
  have hd := Judgement.depth_le_iff.1 (h fun _ => false).depth_le
  have h' : ∀ a : V → Bool, LRealizes
      (L.weakenAnte.gen ((X.map fun v => Atom.lit v (a v)) ++ Γ)
        ((X.dedup.map fun v => Atom.lit v (a v)) ++ Γ) Δ (π a)) H c
      (s + ((Γ ⟹ᶜ Δ).weight + X.length))
      ((X.dedup.map fun v => Atom.lit v (a v)) ++ Γ ⟹ᶜ Δ) := fun a => by
    refine (LRealizes.weaken_ante (h a) (fun P hP => ?_)
      (Atom.depthList_le_iff.2 fun P hP => ?_)).mono_cost ?_
    · rcases List.mem_append.1 hP with hP | hP
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hP
        exact List.mem_append_left _ (List.mem_map.2 ⟨v, List.mem_dedup.2 hv, rfl⟩)
      · exact List.mem_append_right _ hP
    · rcases List.mem_append.1 hP with hP | hP
      · exact Atom.depthList_le_iff.1 ((Literals.isLits_map_assign _ a).depthList_le c) P hP
      · exact hd.1 P (List.mem_append_right _ hP)
    · simp only [Judgement.weight_mk, Atom.sizeList_append,
        (Literals.isLits_map_assign _ a).sizeList, List.length_map]
      omega
  refine (LRealizes.cases_assign_nodup X.dedup (List.nodup_dedup X) _ h').mono_cost ?_
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hlen) (by omega)

namespace L

/-- The generator of `Cert.Derives.eq_of_forall_restrict`: in every case the removal of the
restriction under the literals of the case, then the case split. -/
def eqOfForallRestrict.gen (X : List V) (Γ : List (Atom V)) (e d : Expr V)
    (ρ : (V → Bool) → V → Option Bool) (π : (V → Bool) → List (FStep V)) : List (FStep V) :=
  casesAssign.gen X Γ [.eq e d] fun a =>
    eqOfRestrictEqLits.gen Γ e d (ρ a) (X.map fun v => Atom.lit v (a v)) (π a)

end L

@[blueprint "uni:lrealizes-eq-of-forall-restrict"
  (statement := /-- \emph{Equality from all restrictions (the step of the descent), with the
    lists named.} If $\pi(a)$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow
    e^{\rho_a}=d$ for every assignment $a$, under the hypotheses of the library's rule the
    generator realizes $\Gamma\Rightarrow e=d$ with the library's cost. -/)]
theorem LRealizes.eq_of_forall_restrict (X : List V) {Γ : List (Atom V)} {s : ℕ}
    (e d : Expr V) (ρ : (V → Bool) → V → Option Bool)
    (hρ : ∀ a, ∀ v ∈ e.vars, ∀ b, ρ a v = some b → v ∈ X ∧ b = a v)
    (π : (V → Bool) → List (FStep V))
    (h : ∀ a : V → Bool, LRealizes (π a) H c s (Γ ⟹ᶜ [.eq (e.restrict (ρ a)) d])) :
    LRealizes (L.eqOfForallRestrict.gen X Γ e d ρ π) H c
      (2 ^ X.length * (s + 100 * (e.size + d.size + Atom.sizeList Γ + X.length) ^ 2))
      (Γ ⟹ᶜ [.eq e d]) := by
  have he := size_pos e
  have hd := size_pos d
  obtain ⟨M, hM⟩ : ∃ M, M = e.size + d.size + Atom.sizeList Γ + X.length := ⟨_, rfl⟩
  have hleaf : ∀ a : V → Bool, LRealizes
      (L.eqOfRestrictEqLits.gen Γ e d (ρ a) (X.map fun v => Atom.lit v (a v)) (π a)) H c
      (s + 60 * M ^ 2) ((X.map fun v => Atom.lit v (a v)) ++ Γ ⟹ᶜ [.eq e d]) := fun a => by
    refine (LRealizes.eq_of_restrict_eq_lits (ρ a) (X.map fun v => Atom.lit v (a v))
      (Literals.isLits_map_assign X a) (fun v hv b hb => ?_) (h a)).mono_cost ?_
    · obtain ⟨hvX, rfl⟩ := hρ a v hv b hb
      exact List.mem_map.2 ⟨v, hvX, rfl⟩
    · rw [List.length_map]
      have h1 : e.size * (e.size + X.length + Atom.sizeList Γ + 1) ≤ M * M :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
      nlinarith [h1, h2]
  refine (LRealizes.cases_assign X _ hleaf).mono_cost ?_
  refine Nat.mul_le_mul_left _ ?_
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size]
  rw [← hM]
  have h2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  nlinarith [h2]

end Ctx

/-! ### The library's statements, recovered -/

example : type_of% @Derives.weaken_ante.{u} := fun h hΓ hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.weaken_ante h hΓ hc).derives

example : type_of% @Derives.weaken_lits.{u} := fun Λ hΛ h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.weaken_lits Λ hΛ h).derives

example : type_of% @Derives.atom_id.{u} := fun P hP => by
  classical
  exact (LRealizes.atom_id P hP).derives

example : type_of% @Derives.atom_id_ctx.{u} := fun P hΓ hΔ hc => by
  classical
  exact (LRealizes.atom_id_ctx P hΓ hΔ hc).derives

example : type_of% @Derives.lit_contra.{u} := fun v h₁ h₀ hc => by
  classical
  exact (LRealizes.lit_contra v h₁ h₀ hc).derives

example : type_of% @Derives.tab_restrict_ctx.{u} := fun xs f ρ hρ hΓ => by
  classical
  exact (LRealizes.tab_restrict_ctx xs f ρ hρ hΓ).derives

example : type_of% @Derives.restrict_eq_aux.{u} := fun ρ hΓ W e hρ hc hW => by
  classical
  exact (LRealizes.restrict_eq_aux ρ hΓ W e hρ hc hW).derives

example : type_of% @Derives.restrict_eq.{u} := fun e ρ hρ hΓ hc => by
  classical
  exact (LRealizes.restrict_eq e ρ hρ hΓ hc).derives

example : type_of% @Derives.eq_of_restrict_eq.{u} := fun ρ hρ h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_of_restrict_eq ρ hρ h).derives

example : type_of% @Derives.restrict_eq_of_eq.{u} := fun ρ hρ h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.restrict_eq_of_eq ρ hρ h).derives

example : type_of% @Derives.eq_of_restrict_eq_lits.{u} := fun ρ Λ hΛ hρ h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_of_restrict_eq_lits ρ Λ hΛ hρ h).derives

example : type_of% @Derives.restrict_eq_of_eq_lits.{u} := fun ρ Λ hΛ hρ h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.restrict_eq_of_eq_lits ρ Λ hΛ hρ h).derives

example : type_of% @Derives.cases_list_sharp.{u} := fun X => fun t h => by
  classical
  have h' : ∀ bs : List Bool, ∃ π : List (FStep _), bs.length = X.length →
      LRealizes π _ _ (t bs) (List.zipWith Atom.lit X bs ++ _ ⟹ᶜ _) := fun bs => by
    by_cases hb : bs.length = X.length
    · obtain ⟨π, hπ⟩ := (h bs hb).exists_lrealizes
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨[], fun h => absurd h hb⟩
  choose π hπ using h'
  exact (LRealizes.cases_list_sharp X t π hπ).derives

example : type_of% @Derives.cases_list.{u} := fun X => fun t h => by
  classical
  have h' : ∀ bs : List Bool, ∃ π : List (FStep _), bs.length = X.length →
      LRealizes π _ _ (t bs) (List.zipWith Atom.lit X bs ++ _ ⟹ᶜ _) := fun bs => by
    by_cases hb : bs.length = X.length
    · obtain ⟨π, hπ⟩ := (h bs hb).exists_lrealizes
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨[], fun h => absurd h hb⟩
  choose π hπ using h'
  exact (LRealizes.cases_list X t π hπ).derives

example : type_of% @Derives.cases_list_le.{u} := fun X => fun h => by
  classical
  have h' : ∀ bs : List Bool, ∃ π : List (FStep _), bs.length = X.length →
      LRealizes π _ _ _ (List.zipWith Atom.lit X bs ++ _ ⟹ᶜ _) := fun bs => by
    by_cases hb : bs.length = X.length
    · obtain ⟨π, hπ⟩ := (h bs hb).exists_lrealizes
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨[], fun h => absurd h hb⟩
  choose π hπ using h'
  exact (LRealizes.cases_list_le X π hπ).derives

example : type_of% @Derives.cases_assign_nodup.{u} := fun X hX => fun h => by
  classical
  choose π hπ using fun a => (h a).exists_lrealizes
  exact (LRealizes.cases_assign_nodup X hX π hπ).derives

example : type_of% @Derives.cases_assign.{u} := fun X => fun h => by
  classical
  choose π hπ using fun a => (h a).exists_lrealizes
  exact (LRealizes.cases_assign X π hπ).derives

example : type_of% @Derives.eq_of_forall_restrict.{u} := fun X => fun e d ρ hρ h => by
  classical
  choose π hπ using fun a => (h a).exists_lrealizes
  exact (LRealizes.eq_of_forall_restrict X e d ρ hρ π hπ).derives

end Cert

end TC0SubExp
