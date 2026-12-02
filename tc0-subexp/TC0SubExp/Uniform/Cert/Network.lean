import TC0SubExp.Uniform.Cert.Literals
import TC0SubExp.Uniform.Cert.Rename
import TC0SubExp.Certified.Network

/-!
# The network layer of the certified calculus with its lists named (stage U5, part M2)

The twelve producing statements of `Certified/Network.lean`, each with its generator
`L.X.gen` (the witness of a pack `L.X.pack`, or an explicit list), the realized statement
`LRealizes.x` (the library's names with `Derives` replaced by `LRealizes`) and the library's
statement recovered (`example : type_of% @x`).

* `network_cases_succ` is a recursion on the list of the cases: the cases are a list of pairs
  (atom, list), the atoms of the disjunction being its first components (the convention of
  `cut_list` in `Uniform/Cert/Derived.lean`); the pack is the library's induction, with the
  main list as an accumulator.
* `network_refute_cert`: a generator of the network and of the given list (the derivation of
  `⟹ [[P]] = 0`).
* `network_clause_atom`: an explicit generator (the hypothesis of the clause, a weakening,
  and the case split over the literals of the clause with one truth table per literal);
  the library's proof with `generalize` checks it.
* `network_cnf_atom`: the renamed constraint atoms with their lists, as a list of pairs
  (`L.networkCnfAtom.pairs`: variable vertices, clause vertices, wires, in the order of
  `constraintAtoms`), whose first components are the renamed constraint atoms.
* `cnf_of_network_cert`: the given list renamed along `endVar F`, then the cut of the list of
  pairs.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO

universe u u₁ u₂ u₃

/-! ### Atoms and truth tables -/

section General

variable {X : Type u} [DecidableEq X] {H : Set (Judgement X)} {c : ℕ}

/-- A list realizes an equal judgement. -/
@[blueprint "uni:net--l-realizes-of-judgement-eq"
  (statement := /-- A list that realizes a judgement realizes every equal judgement. -/)]
theorem LRealizes.of_judgement_eq {π : List (FStep X)} {s : ℕ} {J J' : Judgement X}
    (h : LRealizes π H c s J) (e : J = J') : LRealizes π H c s J' :=
  e ▸ h

namespace L

/-- The generator of `network_tt`: the raw truth-table axiom. -/
@[blueprint "uni:network-tt-gen"
  (statement := /-- The generator of the truth-table axiom on a list $Y$ of variables for
    $\Gamma\Rightarrow\Delta$: the one-step list of its raw form. -/)]
def networkTt.gen (Y : List X) (Γ Δ : List (Atom X)) : List (FStep X) :=
  [.ax (.tt Y (Γ.map ofAtom) (Δ.map ofAtom))]

end L

@[blueprint "uni:lrealizes-network-tt"
  (statement := /-- \emph{Truth table, with the list named}: the one-step list of the raw
    truth-table axiom realizes the statement of the library. -/)]
theorem LRealizes.network_tt (Y : List X) (Γ Δ : List (Atom X)) (hΓ : ∀ P ∈ Γ, P.vars ⊆ Y)
    (hΔ : ∀ P ∈ Δ, P.vars ⊆ Y) (hvalid : (Γ ⟹ᶜ Δ).Valid)
    (hc : (Γ ⟹ᶜ Δ).depth ≤ c) :
    LRealizes (L.networkTt.gen Y Γ Δ) H c (2 ^ Y.length * (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) :=
  Cert.LRealizes.ax_tt Y Γ Δ hΓ hΔ hvalid hc

namespace L

/-- `network_tt_atom`. -/
@[blueprint "uni:net-network-tt-atom-pack"
  (statement := /-- The generator of a valid atom with its realized statement (one truth
    table). -/)]
def networkTtAtom.pack (Y : List X) (P : Atom X) :
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ}, P.vars ⊆ Y →
      (∀ σ : X → Bool, P.Holds σ) → P.depth ≤ c →
      LRealizes ρ H c (2 ^ Y.length * (P.size + 1)) ([] ⟹ᶜ [P])} :=
  ⟨_, fun {H c} hvars hvalid hc => by
    refine (LRealizes.network_tt Y [] [P] (by simp)
      (fun Q hQ => by rwa [List.mem_singleton.1 hQ])
      (fun σ _ => ⟨P, List.mem_singleton_self _, hvalid σ⟩)
      (Judgement.depth_le_iff.2 ⟨by simp, fun Q hQ => by
        rwa [List.mem_singleton.1 hQ]⟩)).mono_cost (Nat.mul_le_mul_left _ ?_)
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil]
    omega⟩

/-- The generator of `network_tt_atom`. -/
@[blueprint "uni:net-network-tt-atom-gen"
  (statement := /-- The generator of a valid atom: one truth-table axiom. -/)]
def networkTtAtom.gen (Y : List X) (P : Atom X) : List (FStep X) := (networkTtAtom.pack Y P).1

end L

@[blueprint "uni:lrealizes-network-tt-atom"
  (statement := /-- \emph{A valid atom, with the list named}: the generator (one truth-table
    axiom) realizes the statement of the library. -/)]
theorem LRealizes.network_tt_atom (Y : List X) (P : Atom X) (hvars : P.vars ⊆ Y)
    (hvalid : ∀ σ : X → Bool, P.Holds σ) (hc : P.depth ≤ c) :
    LRealizes (L.networkTtAtom.gen Y P) H c (2 ^ Y.length * (P.size + 1)) ([] ⟹ᶜ [P]) :=
  (L.networkTtAtom.pack Y P).2 hvars hvalid hc

namespace L

/-- `network_cases_succ`, on the list of pairs (atom, list of its case): the library's
induction on the list, the main list as an accumulator. -/
@[blueprint "uni:net-cases-succ-pack"
  (statement := /-- The generator of the elimination of a disjunction with its realized
    statement: the induction of the library on the list of cases, the main list as an
    accumulator. -/)]
def casesSucc.pack (Γ Δ : List (Atom X)) :
    (zs : List (Atom X × List (FStep X))) → (π : List (FStep X)) →
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c t s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ zs.map Prod.fst ++ Δ) →
      (∀ z ∈ zs, LRealizes z.2 H c t (z.1 :: Γ ⟹ᶜ Δ)) →
      LRealizes ρ H c
        (s + (zs.map Prod.fst).length * (t + 2 * (Γ ⟹ᶜ zs.map Prod.fst ++ Δ).weight))
        (Γ ⟹ᶜ Δ)}
  | [], π => ⟨π, fun {H c t s} h _ => h.mono_cost (by simp)⟩
  | z :: zs, π => ⟨_, fun {H c t s} h hΛ => by
      have h' : LRealizes π H c s (Γ ⟹ᶜ z.1 :: (zs.map Prod.fst ++ Δ)) := h
      have hd := Judgement.depth_le_iff.1 h'.depth_le
      have hQ := hΛ z List.mem_cons_self
      have hdQ := Judgement.depth_le_iff.1 hQ.depth_le
      have h1 : LRealizes _ H c (t + (z.1 :: Γ ⟹ᶜ zs.map Prod.fst ++ Δ).weight)
          (z.1 :: Γ ⟹ᶜ zs.map Prod.fst ++ Δ) :=
        LRealizes.struct hQ (List.Subset.refl _) (List.subset_append_right _ _)
          (Judgement.depth_le_iff.2 ⟨hdQ.1, fun R hR => hd.2 R (List.mem_cons_of_mem _ hR)⟩)
      have h3 := (casesSucc.pack Γ Δ zs _).2 (LRealizes.cut z.1 h' h1)
        fun R hR => hΛ R (List.mem_cons_of_mem _ hR)
      refine h3.mono_cost ?_
      simp only [Judgement.weight_mk, List.cons_append, Atom.sizeList_cons, Atom.sizeList_append,
        List.length_cons, List.map_cons]
      have e1 : (zs.map Prod.fst).length * (t + 2 * (Atom.sizeList Γ +
          (Atom.sizeList (zs.map Prod.fst) + Atom.sizeList Δ) + 1))
          ≤ (zs.map Prod.fst).length * (t + 2 * (Atom.sizeList Γ + (z.1.size +
            (Atom.sizeList (zs.map Prod.fst) + Atom.sizeList Δ)) + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith⟩

/-- The generator of `network_cases_succ`. -/
@[blueprint "uni:net-cases-succ-gen"
  (statement := /-- The generator of the elimination of a disjunction. -/)]
def casesSucc.gen (Γ Δ : List (Atom X)) (zs : List (Atom X × List (FStep X)))
    (π : List (FStep X)) : List (FStep X) :=
  (casesSucc.pack Γ Δ zs π).1

end L

@[blueprint "uni:lrealizes-network-cases-succ"
  (statement := /-- \emph{Elimination of a disjunction, with the lists named.} Let
    $(Q_i,\pi_i)$ be pairs such that $\pi_i$ realizes
    $\mathsf{Cert}[c,t]\vdash_{\mathcal H}Q_i,\Gamma\Rightarrow\Delta$, and let $\pi$ realize
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow Q_1,\dots,Q_k,\Delta$. Then the
    generator ($k$ cuts, each after a weakening of the succedent) realizes the statement of the
    library. -/)]
theorem LRealizes.network_cases_succ {t : ℕ} {Γ Δ : List (Atom X)}
    (zs : List (Atom X × List (FStep X))) {π : List (FStep X)} {s : ℕ}
    (h : LRealizes π H c s (Γ ⟹ᶜ zs.map Prod.fst ++ Δ))
    (hΛ : ∀ z ∈ zs, LRealizes z.2 H c t (z.1 :: Γ ⟹ᶜ Δ)) :
    LRealizes (L.casesSucc.gen Γ Δ zs π) H c
      (s + (zs.map Prod.fst).length * (t + 2 * (Γ ⟹ᶜ zs.map Prod.fst ++ Δ).weight))
      (Γ ⟹ᶜ Δ) :=
  (L.casesSucc.pack Γ Δ zs π).2 h hΛ

/-! ### From `∏ · ∏ = 0` to a refutation of the atoms `e = 1` -/

namespace L

/-- `network_prod_one`: identity judgements and the rule "a product of ones". -/
@[blueprint "uni:net-network-prod-one-pack"
  (statement := /-- The generator of a product of ones from the atoms with its realized
    statement. -/)]
def networkProdOne.pack (Γ : List (Atom X)) (es : List (Expr X)) :
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      (∀ e ∈ es, Atom.eq e (.const 1) ∈ Γ) → Atom.depthList Γ ≤ c →
      Expr.opDepthList es + 1 ≤ c →
      LRealizes ρ H c (es.length * (14 * Atom.sizeList Γ + 6) +
          80 * (es.length + 1) * (Expr.sizeList es + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (.prod es) (.const 1)])} :=
  ⟨_, fun {H c} hmem hΓ hc => by
    have h1 : ∀ e ∈ es,
        LRealizes (Cert.L.atomIdCtx.gen Γ [.eq e (.const 1)] (.eq e (.const 1))) H c
          (14 * Atom.sizeList Γ + 6) (Γ ⟹ᶜ [.eq (id e) (.const 1)]) := by
      intro e he
      have hP := hmem e he
      have hsz := network_atom_size_le hP
      refine (LRealizes.atom_id_ctx (Atom.eq e (.const 1)) hP (List.mem_singleton_self _)
        (Judgement.depth_le_iff.2 ⟨Atom.depthList_le_iff.1 hΓ, fun Q hQ => ?_⟩)).mono_cost ?_
      · rw [List.mem_singleton.1 hQ]
        exact Atom.depthList_le_iff.1 hΓ _ hP
      · simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil]
        omega
    have h2 := Cert.LRealizes.prod_one es id _ (fun _ => 14 * Atom.sizeList Γ + 6) h1 hΓ
      (by rwa [List.map_id])
    rw [List.map_id] at h2
    refine h2.mono_cost (le_of_eq ?_)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]⟩

/-- The generator of `network_prod_one`. -/
@[blueprint "uni:net-network-prod-one-gen"
  (statement := /-- The generator of a product of ones from the atoms. -/)]
def networkProdOne.gen (Γ : List (Atom X)) (es : List (Expr X)) : List (FStep X) :=
  (networkProdOne.pack Γ es).1

end L

@[blueprint "uni:lrealizes-network-prod-one"
  (statement := /-- \emph{A product of ones, from the atoms, with the list named}: the
    generator realizes the statement of the library. -/)]
theorem LRealizes.network_prod_one {Γ : List (Atom X)} (es : List (Expr X))
    (hmem : ∀ e ∈ es, Atom.eq e (.const 1) ∈ Γ) (hΓ : Atom.depthList Γ ≤ c)
    (hc : Expr.opDepthList es + 1 ≤ c) :
    LRealizes (L.networkProdOne.gen Γ es) H c (es.length * (14 * Atom.sizeList Γ + 6) +
        80 * (es.length + 1) * (Expr.sizeList es + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.prod es) (.const 1)]) :=
  (L.networkProdOne.pack Γ es).2 hmem hΓ hc

namespace L

/-- `network_refute_mul`. -/
@[blueprint "uni:net-network-refute-mul-pack"
  (statement := /-- The generator of $1\cdot1\ne0$ with its realized statement. -/)]
def networkRefuteMul.pack (Γ : List (Atom X)) (a b : Expr X) (π π₁ π₂ : List (FStep X)) :
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c s s₁ s₂ : ℕ},
      LRealizes π H c s ([] ⟹ᶜ [.eq (.mul a b) (.const 0)]) →
      LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a (.const 1)]) →
      LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b (.const 1)]) →
      LRealizes ρ H c (s + s₁ + s₂ + 50 * (a.size + b.size) + 30 * Atom.sizeList Γ + 500)
        (Γ ⟹ᶜ [])} :=
  ⟨_, fun {H c s s₁ s₂} h ha hb => by
    obtain ⟨-, hab, -⟩ := LRealizes.depth_eq h
    obtain ⟨hΓ, -, -⟩ := LRealizes.depth_eq ha
    simp only [Expr.opDepth] at hab
    have h1 := LRealizes.congr_mul ha hb (by simp only [Expr.opDepth]; omega)
    have h2 : LRealizes _ H c _ (Γ ⟹ᶜ [.eq (.mul (.const 1) (.const 1)) (.const 1)]) :=
      LRealizes.closed_eq (.mul (.const 1) (.const 1)) (.const 1) rfl rfl
        (fun σ => by simp [Expr.eval]) hΓ (by simp only [Expr.opDepth]; omega)
    have h3 := LRealizes.eq_trans h1 h2
    have h4 := LRealizes.eq_symm h3
    have h5 := Lists.LRealizes.weaken (Γ := Γ) h hΓ
    have h6 := LRealizes.eq_trans h4 h5
    have h7 : LRealizes _ H c _ ([Atom.eq (.const 1 : Expr X) (.const 0)] ⟹ᶜ []) :=
      LRealizes.network_tt [] [.eq (.const 1) (.const 0)] [] (by simp [Atom.vars, Expr.vars])
        (by simp)
        (fun σ hσ => absurd (hσ _ (List.mem_singleton_self _)) (by simp [Atom.Holds, Expr.eval]))
        (by simp [Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth])
    have h8 := LRealizes.weaken_ante (Γ' := Atom.eq (.const 1) (.const 0) :: Γ) h7 (by simp)
      (by simpa [Atom.depthList, Atom.depth, Expr.opDepth] using hΓ)
    refine (LRealizes.cut _ h6 h8).mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size,
      List.length_nil, pow_zero, one_mul, Int.natAbs_one, Int.natAbs_zero, Nat.size_zero,
      Nat.size_one]
    omega⟩

/-- The generator of `network_refute_mul`. -/
@[blueprint "uni:net-network-refute-mul-gen"
  (statement := /-- The generator of $1\cdot1\ne0$. -/)]
def networkRefuteMul.gen (Γ : List (Atom X)) (a b : Expr X) (π π₁ π₂ : List (FStep X)) :
    List (FStep X) :=
  (networkRefuteMul.pack Γ a b π π₁ π₂).1

end L

@[blueprint "uni:lrealizes-network-refute-mul"
  (statement := /-- \emph{$1\cdot1\ne0$, with the list named}: the generator realizes the
    statement of the library. -/)]
theorem LRealizes.network_refute_mul {Γ : List (Atom X)} {s s₁ s₂ : ℕ} {a b : Expr X}
    {π π₁ π₂ : List (FStep X)}
    (h : LRealizes π H c s ([] ⟹ᶜ [.eq (.mul a b) (.const 0)]))
    (ha : LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a (.const 1)]))
    (hb : LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b (.const 1)])) :
    LRealizes (L.networkRefuteMul.gen Γ a b π π₁ π₂) H c
      (s + s₁ + s₂ + 50 * (a.size + b.size) + 30 * Atom.sizeList Γ + 500) (Γ ⟹ᶜ []) :=
  (L.networkRefuteMul.pack Γ a b π π₁ π₂).2 h ha hb

namespace L

/-- `network_refute_prod`. -/
@[blueprint "uni:net-network-refute-prod-pack"
  (statement := /-- The generator of the refutation of the factors of a product of two products
    with its realized statement. -/)]
def networkRefuteProd.pack (es₁ es₂ : List (Expr X)) (π : List (FStep X)) :
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c s : ℕ},
      LRealizes π H c s ([] ⟹ᶜ [.eq (.mul (.prod es₁) (.prod es₂)) (.const 0)]) →
      LRealizes ρ H c (s + 2000 * (Expr.mul (.prod es₁) (.prod es₂)).size ^ 2)
        ((es₁ ++ es₂).map (fun e => Atom.eq e (.const 1)) ⟹ᶜ [])} :=
  ⟨_, fun {H c s} h => by
    obtain ⟨-, hd, -⟩ := LRealizes.depth_eq h
    simp only [Expr.opDepth] at hd
    have hΓ : Atom.depthList ((es₁ ++ es₂).map fun e => Atom.eq e (.const 1)) ≤ c :=
      Atom.depthList_le_iff.2 fun P hP => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hP
        have he' : e.opDepth ≤ max (Expr.opDepthList es₁) (Expr.opDepthList es₂) := by
          rcases List.mem_append.1 he with he | he
          · exact (Lists.opDepth_le_opDepthList he).trans (le_max_left _ _)
          · exact (Lists.opDepth_le_opDepthList he).trans (le_max_right _ _)
        simp only [Atom.depth, Expr.opDepth]
        omega
    have p₁ := LRealizes.network_prod_one (H := H) (c := c) es₁
      (fun e he => List.mem_map.2 ⟨e, List.mem_append_left _ he, rfl⟩) hΓ (by omega)
    have p₂ := LRealizes.network_prod_one (H := H) (c := c) es₂
      (fun e he => List.mem_map.2 ⟨e, List.mem_append_right _ he, rfl⟩) hΓ (by omega)
    refine (LRealizes.network_refute_mul h p₁ p₂).mono_cost ?_
    have hG : Atom.sizeList ((es₁ ++ es₂).map fun e => Atom.eq e (.const 1))
        = Expr.sizeList es₁ + Expr.sizeList es₂ + 4 * (es₁.length + es₂.length) := by
      rw [network_sizeList_atoms, Expr.sizeList_append, List.length_append]
    have ha := network_refute_arith (Expr.length_le_sizeList es₁)
      (Expr.length_le_sizeList es₂) hG
    simp only [Expr.size]
    omega⟩

/-- The generator of `network_refute_prod`. -/
@[blueprint "uni:net-network-refute-prod-gen"
  (statement := /-- The generator of the refutation of the factors of a product of two
    products. -/)]
def networkRefuteProd.gen (es₁ es₂ : List (Expr X)) (π : List (FStep X)) : List (FStep X) :=
  (networkRefuteProd.pack es₁ es₂ π).1

end L

@[blueprint "uni:lrealizes-network-refute-prod"
  (statement := /-- \emph{A product of two products that is zero refutes its factors being
    one, with the list named}: the generator realizes the statement of the library. -/)]
theorem LRealizes.network_refute_prod {s : ℕ} (es₁ es₂ : List (Expr X)) {π : List (FStep X)}
    (h : LRealizes π H c s ([] ⟹ᶜ [.eq (.mul (.prod es₁) (.prod es₂)) (.const 0)])) :
    LRealizes (L.networkRefuteProd.gen es₁ es₂ π) H c
      (s + 2000 * (Expr.mul (.prod es₁) (.prod es₂)).size ^ 2)
      ((es₁ ++ es₂).map (fun e => Atom.eq e (.const 1)) ⟹ᶜ []) :=
  (L.networkRefuteProd.pack es₁ es₂ π).2 h

end General

namespace L

/-- The generator of `network_refute_cert`: the generator of `network_refute_prod` on the
tables of the vertices and of the wires. -/
@[blueprint "uni:network-refute-gen"
  (statement := /-- The generator of the refutation of the constraints of a network $N$ from
    a list $\pi$ (of $\Rightarrow[\![P]\!]=\underline0$): the generator of the refutation of
    the factors of a product of two products, on the tables of the vertices $u$ and $v$ and
    on the tables of the wires. -/)]
noncomputable def networkRefute.gen {U : Type u₁} {V : Type u₂} {E : Type u₃} [FinEnum U]
    [FinEnum V] [FinEnum E] [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (N : Network U V E) (π : List (FStep (E ⊕ E))) : List (FStep (E ⊕ E)) :=
  networkRefuteProd.gen ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr)
    ((enum E).map Network.wireTab) π

end L

/-- **`thm:network`, the refutation of the constraints, with the list named.** -/
@[blueprint "uni:lrealizes-network-refute"
  (statement := /-- \textbf{From $P=0$ to a refutation of the constraints, with the list
    named.} There is an absolute constant $K$ such that for every Boolean incidence network
    $N$: if a list $\pi$ realizes $\mathsf{Cert}[c_\ast,s]\vdash\ \Rightarrow
    [\![P]\!]=\underline0$, then the generator of $N$ and $\pi$ realizes
    $\mathsf{Cert}[c_\ast,\ s+K(|[\![P]\!]|+2)^K]\vdash\mathrm{constraints}\Rightarrow$. -/)]
theorem LRealizes.network_refute_cert :
    ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃)
    [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq U]
      [DecidableEq V] [DecidableEq E]
    (N : Network U V E) (s : ℕ) (π : List (FStep (E ⊕ E))),
    LRealizes π (∅ : Set (Judgement (E ⊕ E))) certDepth s
      ([] ⟹ᶜ [.eq N.targetExpr (.const 0)]) →
    LRealizes (L.networkRefute.gen N π) (∅ : Set (Judgement (E ⊕ E))) certDepth
      (s + K * (N.targetExpr.size + 2) ^ K) (N.constraintAtoms ⟹ᶜ []) := by
  refine ⟨13, fun U V E _ _ _ _ _ _ _ _ _ N s π h => ?_⟩
  /-- Step 1: the constraint atoms are the atoms $T=\underline1$ for the tables $T$ of the two
  products of $[\![P]\!]$. -/
  have hΓ : N.constraintAtoms = (((enum U).map N.predUExpr ++ (enum V).map N.predVExpr) ++
      (enum E).map Network.wireTab).map fun e => Atom.eq e (.const 1) := by
    simp only [Network.constraintAtoms, List.map_append, List.map_map, List.append_assoc]
    rfl
  /-- Step 2: the refutation of the factors of the product of two products. -/
  have h' := LRealizes.network_refute_prod ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr)
    ((enum E).map Network.wireTab) h
  rw [hΓ]
  /-- Step 3: the uniform constant. -/
  have hD : 2000 * N.targetExpr.size ^ 2 ≤ 13 * (N.targetExpr.size + 2) ^ 13 :=
    calc 2000 * N.targetExpr.size ^ 2 ≤ 2 ^ 11 * (N.targetExpr.size + 2) ^ 2 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_right _ 2) 2)
      _ ≤ (N.targetExpr.size + 2) ^ 11 * (N.targetExpr.size + 2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left 2 _) 11)
      _ = (N.targetExpr.size + 2) ^ 13 := by rw [← pow_add]
      _ ≤ 13 * (N.targetExpr.size + 2) ^ 13 := Nat.le_mul_of_pos_left _ (by norm_num)
  exact h'.mono_cost (Nat.add_le_add_left hD _)

/-! ### Back to the variables of the CNF -/

section CNF

variable {m : ℕ}

namespace L

/-- `network_var_atom`: one truth table on one variable. -/
@[blueprint "uni:net-network-var-atom-pack"
  (statement := /-- The generator of the atom of a variable vertex with its realized statement. -/)]
noncomputable def networkVarAtom.pack (F : CNF m) (i : Fin m) :
    {ρ : List (FStep (Fin m)) // ∀ {H : Set (Judgement (Fin m))} {c : ℕ},
      LRealizes ρ H c
        (2 * (((Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename (endVar F)).size + 1))
        ([] ⟹ᶜ [(Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename (endVar F)])} :=
  ⟨_, fun {H c} => by
    refine LRealizes.network_tt_atom [i] _ ?_ (fun σ => ?_) ?_
    · rw [Atom.vars_rename]
      intro v hv
      simp only [Atom.vars, Network.predUExpr, tabOf, Expr.vars, List.append_nil, Network.varsU,
        List.map_map, List.mem_map, List.mem_filter, mem_enum, decide_eq_true_eq,
        true_and, Function.comp] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact List.mem_singleton.2 he
    · rw [Atom.holds_rename]
      simp only [Atom.Holds, Network.eval_predUExpr, Expr.eval]
      refine ite_eq_left ((F.evalU_toNetwork_iff i _).2 fun e e' he he' => ?_)
      change σ (F.occLit e).1 = σ (F.occLit e').1
      rw [he, he']
    · rw [Atom.depth_rename]
      exact Nat.zero_le _⟩

/-- The generator of `network_var_atom`. -/
@[blueprint "uni:net-network-var-atom-gen"
  (statement := /-- The generator of the atom of a variable vertex: one truth table on one
    variable. -/)]
noncomputable def networkVarAtom.gen (F : CNF m) (i : Fin m) : List (FStep (Fin m)) :=
  (networkVarAtom.pack F i).1

/-- `network_wire_atom`: one truth table on one variable. -/
@[blueprint "uni:net-network-wire-atom-pack"
  (statement := /-- The generator of the atom of a wire with its realized statement. -/)]
def networkWireAtom.pack (F : CNF m) (e : F.Occ) :
    {ρ : List (FStep (Fin m)) // ∀ {H : Set (Judgement (Fin m))} {c : ℕ},
      LRealizes ρ H c
        (2 * (((Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F)).size + 1))
        ([] ⟹ᶜ [(Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F)])} :=
  ⟨_, fun {H c} => by
    refine LRealizes.network_tt_atom [(F.occLit e).1] _ ?_ (fun σ => ?_) ?_
    · rw [Atom.vars_rename]
      intro v hv
      simp only [Atom.vars, Network.wireTab, tabOf, Expr.vars, List.append_nil, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact List.mem_singleton.2 rfl
    · rw [Atom.holds_rename]
      simp only [Atom.Holds, Network.eval_wireTab, Expr.eval]
      exact ite_eq_left rfl
    · rw [Atom.depth_rename]
      exact Nat.zero_le _⟩

/-- The generator of `network_wire_atom`. -/
@[blueprint "uni:net-network-wire-atom-gen"
  (statement := /-- The generator of the atom of a wire: one truth table on one variable. -/)]
def networkWireAtom.gen (F : CNF m) (e : F.Occ) : List (FStep (Fin m)) :=
  (networkWireAtom.pack F e).1

end L

@[blueprint "uni:lrealizes-network-var-atom"
  (statement := /-- \emph{Variable vertices, with the list named}: the generator (one truth
    table on one variable) realizes the statement of the library. -/)]
theorem LRealizes.network_var_atom (F : CNF m) {H : Set (Judgement (Fin m))} {c : ℕ}
    (i : Fin m) :
    LRealizes (L.networkVarAtom.gen F i) H c
      (2 * (((Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename (endVar F)).size + 1))
      ([] ⟹ᶜ [(Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename (endVar F)]) :=
  (L.networkVarAtom.pack F i).2

@[blueprint "uni:lrealizes-network-wire-atom"
  (statement := /-- \emph{Wires, with the list named}: the generator (one truth table on one
    variable) realizes the statement of the library. -/)]
theorem LRealizes.network_wire_atom (F : CNF m) {H : Set (Judgement (Fin m))} {c : ℕ}
    (e : F.Occ) :
    LRealizes (L.networkWireAtom.gen F e) H c
      (2 * (((Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F)).size + 1))
      ([] ⟹ᶜ [(Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F)]) :=
  (L.networkWireAtom.pack F e).2

namespace L

/-- The renamed constraint atom of the clause vertex `j`. -/
@[blueprint "uni:net-clause-atom"
  (statement := /-- The renamed constraint atom of a clause vertex. -/)]
noncomputable abbrev clauseAtom (F : CNF m) (j : Fin F.length) : Atom (Fin m) :=
  (Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)

/-- The cases of the clause vertex `j`: for every literal of the clause, the literal with the
one-step list of the truth table `ℓ ⟹ P`. -/
@[blueprint "uni:net-network-clause-atom-cases"
  (statement := /-- The cases of a clause vertex: every literal of the clause with the one-step
    list of its truth table. -/)]
noncomputable def networkClauseAtom.cases (F : CNF m) (j : Fin F.length) :
    List (Atom (Fin m) × List (FStep (Fin m))) :=
  (F.get j).map fun l => (Atom.lit l.1 l.2,
    networkTt.gen ((F.toNetwork.varsV j).map (endVar F)) [Atom.lit l.1 l.2] [clauseAtom F j])

/-- The generator of `network_clause_atom`: the hypothesis of the clause, its weakening by
the atom, and the case split over the literals. -/
@[blueprint "uni:network-clause-atom-gen"
  (statement := /-- The generator of the atom of a clause vertex: the hypothesis
    $\Rightarrow\ell_1,\dots,\ell_k$, its weakening to $\Rightarrow\ell_1,\dots,\ell_k,P$, and
    the elimination of the disjunction with the truth tables $\ell_i\Rightarrow P$. -/)]
noncomputable def networkClauseAtom.gen (F : CNF m) (j : Fin F.length) :
    List (FStep (Fin m)) :=
  casesSucc.gen [] [clauseAtom F j] (networkClauseAtom.cases F j)
    [.hyp (ofJ (clauseJ (F.get j))),
      .struct (ofJ ([] ⟹ᶜ (F.get j).map fun l => Atom.lit l.1 l.2))
        (ofJ ([] ⟹ᶜ (F.get j).map (fun l => Atom.lit l.1 l.2) ++ [clauseAtom F j]))]

@[blueprint "uni:net-network-clause-atom-map-fst-cases"
  (statement := /-- The atoms of the cases of a clause vertex are the literals of the clause. -/)]
theorem networkClauseAtom.map_fst_cases (F : CNF m) (j : Fin F.length) :
    (networkClauseAtom.cases F j).map Prod.fst = (F.get j).map fun l => Atom.lit l.1 l.2 := by
  simp [networkClauseAtom.cases, List.map_map, Function.comp_def]

end L

@[blueprint "uni:lrealizes-network-clause-atom"
  (statement := /-- \emph{Clause vertices, with the list named}: the generator realizes the
    statement of the library. -/)]
theorem LRealizes.network_clause_atom (F : CNF m) {c : ℕ} (j : Fin F.length) :
    LRealizes (L.networkClauseAtom.gen F j) (cnfHyps F) c
      ((((Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)).size + 2) ^ 3)
      ([] ⟹ᶜ [(Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)]) := by
  have hPd : ((Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)).depth ≤ c := by
    rw [Atom.depth_rename]
    exact Nat.zero_le _
  have hlen : (F.toNetwork.varsV j).length = (F.get j).length := by
    rw [Network.varsV, List.length_map, length_filter_enum]
    exact F.degV_toNetwork j
  have hsize : 2 ^ (F.toNetwork.varsV j).length
      ≤ ((Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)).size := by
    rw [Atom.size_rename]
    simp only [Atom.size, Network.predVExpr, tabOf, Expr.size]
    nlinarith [Nat.zero_le (2 ^ (F.toNetwork.varsV j).length)]
  have hfst := L.networkClauseAtom.map_fst_cases F j
  unfold L.networkClauseAtom.gen L.networkClauseAtom.cases at *
  unfold L.clauseAtom at hfst ⊢
  generalize hP : (Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F) = P
    at hPd hsize hfst ⊢
  have hΛ := Literals.isLits_map_pair (F.get j)
  have hΛd : ∀ Q ∈ (F.get j).map (fun l => Atom.lit l.1 l.2), Q.depth ≤ c := fun Q hQ =>
    Atom.depthList_le_iff.1 (hΛ.depthList_le c) Q hQ
  /-- Step 1: the judgement of the clause, a hypothesis, weakened by $P$. -/
  have h0 : LRealizes _ (cnfHyps F) c _ ([] ⟹ᶜ (F.get j).map fun l => Atom.lit l.1 l.2) :=
    LRealizes.hyp (J := clauseJ (F.get j)) ⟨F.get j, List.get_mem F j, rfl⟩
      (Judgement.depth_le_iff.2 ⟨by simp [clauseJ], hΛd⟩)
  have h1 := LRealizes.struct h0 (List.Subset.refl _)
    (List.subset_append_left _ [P])
    (Judgement.depth_le_iff.2 ⟨by simp, fun Q hQ => by
      rcases List.mem_append.1 hQ with hQ | hQ
      · exact hΛd Q hQ
      · rwa [List.mem_singleton.1 hQ]⟩)
  /-- Step 2: for every literal $\ell$ of the clause, $\ell\Rightarrow P$ is a truth table on
  the variables of the clause. -/
  have h2 : ∀ z ∈ (F.get j).map (fun l => (Atom.lit l.1 l.2,
      L.networkTt.gen ((F.toNetwork.varsV j).map (endVar F)) [Atom.lit l.1 l.2] [P])),
      LRealizes z.2 (cnfHyps F) c
        (2 ^ ((F.toNetwork.varsV j).map (endVar F)).length * (P.size + 2)) ([z.1] ⟹ᶜ [P]) := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
    obtain ⟨p, rfl⟩ := List.mem_iff_get.1 hl
    refine (LRealizes.network_tt ((F.toNetwork.varsV j).map (endVar F))
      [.lit ((F.get j).get p).1 ((F.get j).get p).2] [P] (fun R hR => ?_) (fun R hR => ?_)
      (fun σ hσ => ⟨P, List.mem_singleton_self _, ?_⟩)
      (Judgement.depth_le_iff.2 ⟨fun R hR => by rw [List.mem_singleton.1 hR]; exact Nat.zero_le _,
        fun R hR => by rwa [List.mem_singleton.1 hR]⟩)).mono_cost (Nat.mul_le_mul_left _ ?_)
    · rw [List.mem_singleton.1 hR]
      intro v hv
      rw [Atom.vars, List.mem_singleton] at hv
      rw [hv]
      exact List.mem_map.2 ⟨Sum.inr ⟨j, p⟩, List.mem_map.2 ⟨⟨j, p⟩,
        List.mem_filter.2 ⟨mem_enum _, decide_eq_true rfl⟩, rfl⟩, rfl⟩
    · rw [List.mem_singleton.1 hR, ← hP, Atom.vars_rename]
      simp only [Atom.vars, Network.predVExpr, tabOf, Expr.vars, List.append_nil]
      exact List.Subset.refl _
    · have hl' : σ ((F.get j).get p).1 = ((F.get j).get p).2 :=
        hσ (.lit _ _) (List.mem_singleton_self _)
      rw [← hP, Atom.holds_rename]
      simp only [Atom.Holds, Network.eval_predVExpr, Expr.eval]
      exact ite_eq_left ((F.evalV_toNetwork_iff j _).2 ⟨p, hl'⟩)
    · simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil]
      change 1 + 0 + (P.size + 0) + 1 ≤ P.size + 2
      omega
  /-- Step 3: the $k$ cuts, and the bound $k<2^k\le|P|$. -/
  refine (LRealizes.network_cases_succ (Γ := []) (Δ := [P]) _
    (LRealizes.of_judgement_eq h1 (by rw [hfst])) h2).mono_cost ?_
  rw [hfst]
  simp only [clauseJ, Judgement.weight_mk, Atom.sizeList_append, Atom.sizeList_cons,
    Atom.sizeList_nil, hΛ.sizeList, List.length_map, Nat.zero_add, Nat.add_zero] at hsize ⊢
  rw [hlen] at hsize ⊢
  exact network_clause_arith ((Nat.lt_two_pow_self).le.trans hsize) hsize

namespace L

/-- The renamed constraint atoms of the network of a CNF with their lists: the variable
vertices, the clause vertices and the wires, in the order of the constraint atoms. -/
@[blueprint "uni:network-cnf-atom-pairs"
  (statement := /-- The renamed constraint atoms of the incidence network of a CNF $F$, each
    with the list of its derivation from the clauses: the atoms of the variable vertices, of
    the clause vertices and of the wires, in the order of the constraint atoms. -/)]
noncomputable def networkCnfAtom.pairs (F : CNF m) :
    List (Atom (Fin m) × List (FStep (Fin m))) :=
  (enum (Fin m)).map (fun i => ((Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename
      (endVar F), networkVarAtom.gen F i)) ++
    ((enum (Fin F.length)).map (fun j => ((Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename
      (endVar F), networkClauseAtom.gen F j)) ++
    (enum F.Occ).map fun e => ((Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F),
      networkWireAtom.gen F e))

@[blueprint "uni:network-cnf-atom-pairs-fst"
  (statement := /-- The first components of the pairs are the renamed constraint atoms. -/)]
theorem networkCnfAtom.map_fst_pairs (F : CNF m) :
    (networkCnfAtom.pairs F).map Prod.fst =
      F.toNetwork.constraintAtoms.map (Atom.rename (endVar F)) := by
  simp [networkCnfAtom.pairs, Network.constraintAtoms, List.map_map, Function.comp_def]

end L

/-- Every renamed constraint atom is realized from the judgements of the clauses. -/
@[blueprint "uni:lrealizes-network-cnf-atom"
  (statement := /-- \textbf{The renamed constraint atoms follow from the clauses, with the
    lists named.} For every pair $(P,\pi)$ of the list of the renamed constraint atoms of the
    incidence network of a CNF $F$ with their lists, $\pi$ realizes
    $\mathsf{Cert}[c,\ (|P|+2)^3]\vdash_{\{\Rightarrow\ell_1,\dots,\ell_k\ :\
    (\ell_1,\dots,\ell_k)\in F\}}\ \Rightarrow P$. -/)]
theorem LRealizes.network_cnf_atom (F : CNF m) {c : ℕ} :
    ∀ z ∈ L.networkCnfAtom.pairs F,
      LRealizes z.2 (cnfHyps F) c ((z.1.size + 2) ^ 3) ([] ⟹ᶜ [z.1]) := by
  intro z hz
  simp only [L.networkCnfAtom.pairs, List.mem_append, List.mem_map] at hz
  have hle : ∀ p : ℕ, 2 * (p + 1) ≤ (p + 2) ^ 3 := fun p => by
    nlinarith [Nat.zero_le (p ^ 3), Nat.zero_le (p ^ 2)]
  rcases hz with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩ | ⟨e, -, rfl⟩
  · exact (LRealizes.network_var_atom F i).mono_cost (hle _)
  · exact LRealizes.network_clause_atom F j
  · exact (LRealizes.network_wire_atom F e).mono_cost (hle _)

end CNF

namespace L

/-- The generator of `cnf_of_network_cert`: the given list renamed along `endVar F`, then the
cut of the renamed constraint atoms with their lists. -/
@[blueprint "uni:cnf-of-network-gen"
  (statement := /-- The generator of the passage from the network to the CNF: the given list
    renamed step by step along $\theta_F$, then the cut of the list of the renamed constraint
    atoms with their lists. -/)]
noncomputable def cnfOfNetwork.gen {m : ℕ} (F : CNF m) (π : List (FStep (F.Occ ⊕ F.Occ))) :
    List (FStep (Fin m)) :=
  Cert.L.cutList.gen [] [] (networkCnfAtom.pairs F) (Cert.L.renameClosed.gen (endVar F) π)

end L

/-- **From the network to the CNF, with the list named.** -/
@[blueprint "uni:lrealizes-cnf-of-network"
  (statement := /-- \textbf{Back to the variables of the CNF, with the list named.} There is
    an absolute constant $K$ such that for every CNF $F$: if a list $\pi$ realizes a certified
    refutation of the constraint atoms of $N_F$ of operation depth $c_\ast$ and cost $s$
    without hypotheses, then the generator of $F$ and $\pi$ realizes
    $\mathsf{Cert}\bigl[c_\ast,\ K\,(s+|F|+2)^K\bigr]\vdash_{\{\Rightarrow\ell_1,\dots,\ell_k\ :\
      (\ell_1,\dots,\ell_k)\in F\}}\ \Rightarrow$. -/)]
theorem LRealizes.cnf_of_network_cert : ∃ K : ℕ, ∀ (m : ℕ) (F : CNF m) (s : ℕ)
    (π : List (FStep (F.Occ ⊕ F.Occ))),
    LRealizes π (∅ : Set (Judgement (F.Occ ⊕ F.Occ))) certDepth s
      (F.toNetwork.constraintAtoms ⟹ᶜ []) →
    LRealizes (L.cnfOfNetwork.gen F π) (cnfHyps F) certDepth (K * (s + F.encLength + 2) ^ K)
      ([] ⟹ᶜ []) := by
  refine ⟨4, fun m F s π h => ?_⟩
  /-- Step 1: rename the endpoint bits to the variables of the CNF, in the whole list. -/
  have h1 : LRealizes (Cert.L.renameClosed.gen (endVar F) π) (cnfHyps F) certDepth s
      ((L.networkCnfAtom.pairs F).map Prod.fst ++ [] ⟹ᶜ []) := by
    rw [List.append_nil, L.networkCnfAtom.map_fst_pairs]
    exact Cert.LRealizes.rename_closed (endVar F) h (cnfHyps F)
  /-- Step 2: the cost $s$ bounds the weight of the judgement. -/
  have hw := Snoc.weight_le_cost h1.derives
  have hG : Atom.sizeList ((L.networkCnfAtom.pairs F).map Prod.fst) + 1 ≤ s := by
    simpa only [Judgement.weight_mk, List.append_nil, Atom.sizeList_nil, Nat.add_zero] using hw
  have hn := network_length_le_sizeList ((L.networkCnfAtom.pairs F).map Prod.fst)
  /-- Step 3: every renamed constraint atom with its list, at the cost $(s+1)^3$. -/
  have h2 : List.Forall₂ (fun z t => LRealizes z.2 (cnfHyps F) certDepth t ([] ⟹ᶜ [z.1]))
      (L.networkCnfAtom.pairs F) ((L.networkCnfAtom.pairs F).map fun _ => (s + 1) ^ 3) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun z hz =>
      (LRealizes.network_cnf_atom F z hz).mono_cost (Nat.pow_le_pow_left (by
        have := network_atom_size_le (List.mem_map_of_mem (f := Prod.fst) hz)
        omega) 3))
  /-- Step 4: cut all the atoms; the total cost is at most $(s+1)^4$. -/
  refine (Cert.LRealizes.cut_list_zip h2 h1).mono_cost ?_
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  rw [List.length_map] at hn ⊢
  generalize (L.networkCnfAtom.pairs F).length = n at hn ⊢
  generalize ((L.networkCnfAtom.pairs F).map Prod.fst ++ [] ⟹ᶜ []).weight = W at hw ⊢
  have hn' : n ≤ s := by omega
  have a1 : n * (s + 1) ^ 3 ≤ s * (s + 1) ^ 3 := Nat.mul_le_mul_right _ hn'
  have a2 : 2 * n * W ≤ 2 * s * s := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn') hw
  have a3 : s + s * (s + 1) ^ 3 + 2 * s * s ≤ (s + 1) ^ 4 := by
    nlinarith [Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 2)]
  have a4 : (s + 1) ^ 4 ≤ (s + F.encLength + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  exact ((Nat.add_le_add (Nat.add_le_add_left a1 s) a2).trans a3).trans
    (a4.trans (Nat.le_mul_of_pos_left _ (by norm_num)))

/-! ### The library's statements, recovered -/

section Recovered

variable {X : Type u} {H : Set (Judgement X)} {c : ℕ}

example : type_of% @network_tt.{u} := fun Y Γ Δ hΓ hΔ hvalid hc => by
  classical
  exact (LRealizes.network_tt Y Γ Δ hΓ hΔ hvalid hc).derives

example : type_of% @network_tt_atom.{u} := fun Y P hvars hvalid hc => by
  classical
  exact (LRealizes.network_tt_atom Y P hvars hvalid hc).derives

example : type_of% @network_cases_succ.{u} := by
  intro X H c t Γ Δ Λ s h hΛ
  classical
  obtain ⟨π, hπ⟩ := h.exists_lrealizes
  let zs := Λ.map fun Q =>
    (Q, if hQ : Q ∈ Λ then Classical.choose (hΛ Q hQ).exists_lrealizes else [])
  have hzs : zs.map Prod.fst = Λ := by simp [zs, List.map_map, Function.comp_def]
  have h' := LRealizes.network_cases_succ (t := _) zs (π := π) (by rw [hzs]; exact hπ)
    (fun z hz => by
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hz
      simp only [hQ, dite_true]
      exact Classical.choose_spec (hΛ Q hQ).exists_lrealizes)
  rw [hzs] at h'
  exact h'.derives

example : type_of% @network_prod_one.{u} := fun es hmem hΓ hc => by
  classical
  exact (LRealizes.network_prod_one es hmem hΓ hc).derives

example : type_of% @network_refute_mul.{u} := fun h ha hb => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  obtain ⟨_, ha⟩ := ha.exists_lrealizes
  obtain ⟨_, hb⟩ := hb.exists_lrealizes
  exact (LRealizes.network_refute_mul h ha hb).derives

example : type_of% @network_refute_prod.{u} := fun es₁ es₂ h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.network_refute_prod es₁ es₂ h).derives

end Recovered

example : type_of% @network_refute_cert.{u₁, u₂, u₃} := by
  obtain ⟨K, hK⟩ := LRealizes.network_refute_cert.{u₁, u₂, u₃}
  refine ⟨K, fun U V E _ _ _ _ _ _ _ _ _ N s h => ?_⟩
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (hK U V E N s _ h).derives

example : type_of% @network_var_atom := by
  intro m F H c i
  exact (LRealizes.network_var_atom F i).derives

example : type_of% @network_wire_atom := by
  intro m F H c e
  exact (LRealizes.network_wire_atom F e).derives

example : type_of% @network_clause_atom := by
  intro m F c j
  exact (LRealizes.network_clause_atom F j).derives

example : type_of% @network_cnf_atom := by
  intro m F c P hP
  rw [← L.networkCnfAtom.map_fst_pairs] at hP
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hP
  exact (LRealizes.network_cnf_atom F z hz).derives

example : type_of% @cnf_of_network_cert := by
  obtain ⟨K, hK⟩ := LRealizes.cnf_of_network_cert
  refine ⟨K, fun m F s h => ?_⟩
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (hK m F s _ h).derives

end Certified

end TC0SubExp
