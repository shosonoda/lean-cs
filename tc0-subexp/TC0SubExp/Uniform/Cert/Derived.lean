import TC0SubExp.Uniform.Cert.Realizes

/-!
# The derived rules of the certified calculus with their lists named (stage U5, pilot P1)

Every producing statement of `Cert/Derived.lean` as a pack: a subtype whose witness is the
generator of a list of flat first-order steps (a function of the data of the statement, not of
its bounds) and whose property is the library's statement with `Derives` replaced by
`LRealizes`. The proofs are the library's proofs with `Derives.` → `LRealizes.` (and the lists
passed to the callees). The generator `X.gen` is the witness of `X.pack`; `LRealizes.X` is the
statement; the library's statement is recovered from it (`Derives.X'`, by
`Derives.exists_lrealizes`).

* Families by membership (`chain_list`: `∀ J' ∈ Js`): a list of pairs
  `zs : List (Judgement V × List (FStep V))` with `Js = zs.map Prod.fst`.
* Families of atoms with their costs (`cut_list`, `mp_list`, `ax_mp`): a list of pairs
  `zs : List (Atom V × List (FStep V))` (`Forall₂`), or three aligned lists (`LForall₃`) where
  the caller writes the premises one by one.
* Families by index (`congr_sum_map`: `∀ j ∈ l`): a family of lists `π : ι → List (FStep V)`.
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

universe u

variable {V : Type u} [DecidableEq V] {H : Set (Judgement V)} {c : ℕ}

/-! ### Structure -/

theorem LRealizes.depth_of_forall₂_zip {Γ : List (Atom V)}
    {zs : List (Atom V × List (FStep V))} {ts : List ℕ}
    (hPs : List.Forall₂ (fun z t => LRealizes z.2 H c t (Γ ⟹ᶜ [z.1])) zs ts) :
    ∀ P ∈ zs.map Prod.fst, P.depth ≤ c :=
  Derives.depth_of_forall₂ (List.forall₂_map_left_iff.2 (hPs.imp fun _ _ h => h.1))

namespace L

/-- `Cert.Derives.chain_list` on a list of pairs: the recursion of the library's induction. -/
def chainList.pack (J : Judgement V) :
    (zs : List (Judgement V × List (FStep V))) → (π : List (FStep V)) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ} {t : Judgement V → ℕ},
      (∀ z ∈ zs, LRealizes z.2 H c (t z.1) z.1) →
      LRealizes π (H ∪ {J' | J' ∈ zs.map Prod.fst}) c s J →
      LRealizes ρ H c (((zs.map Prod.fst).map t).sum + s) J}
  | [], π => ⟨π, fun {H c s t} _ h => (h.mono_hyps (by simp)).mono_cost (by simp)⟩
  | z :: zs, π => ⟨z.2 ++ (chainList.pack J zs π).1, fun {H c s t} hJs h => by
      have h2 : LRealizes (chainList.pack J zs π).1 (insert z.1 H) c
          (((zs.map Prod.fst).map t).sum + s) J :=
        (chainList.pack J zs π).2 (fun z' hz' => (hJs z' (by simp [hz'])).mono_hyps
          (Set.subset_insert _ _))
          (h.mono_hyps (by
            intro x hx
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons,
              List.map_cons] at hx ⊢
            tauto))
      refine (LRealizes.chain (hJs z (by simp)) h2).mono_cost ?_
      simp only [List.map_cons, List.sum_cons]
      omega⟩

/-- The generator of `chain_list`. -/
def chainList.gen (J : Judgement V) (zs : List (Judgement V × List (FStep V)))
    (π : List (FStep V)) : List (FStep V) :=
  (chainList.pack J zs π).1

end L

/-- The generator of `chain_list` is the concatenation of the lists of the family and of the
main list (the chain rule is an append). -/
theorem L.chainList.gen_eq (J : Judgement V) :
    ∀ (zs : List (Judgement V × List (FStep V))) (π : List (FStep V)),
      L.chainList.gen J zs π = zs.flatMap Prod.snd ++ π
  | [], π => rfl
  | z :: zs, π => by
    simp only [L.chainList.gen, L.chainList.pack, List.flatMap_cons, List.append_assoc]
    exact congrArg (z.2 ++ ·) (L.chainList.gen_eq J zs π)

@[blueprint "uni:lrealizes-chain-list"
  (statement := /-- \emph{Chain rule for a list, with the lists named.} If the list
    $\pi_{J'}$ realizes $\mathsf{Cert}[c,t(J')]\vdash_{\mathcal H}J'$ for every pair
    $(J',\pi_{J'})$ of a list $z$ and $\pi$ realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H\cup L}J$ ($L$ the judgements of $z$), then the
    concatenation of the $\pi_{J'}$ and $\pi$ realizes
    $\mathsf{Cert}[c,\sum_{J'\in L}t(J')+s]\vdash_{\mathcal H}J$. -/)]
theorem LRealizes.chain_list {J : Judgement V} (zs : List (Judgement V × List (FStep V)))
    (t : Judgement V → ℕ) {π : List (FStep V)} {s : ℕ}
    (hJs : ∀ z ∈ zs, LRealizes z.2 H c (t z.1) z.1)
    (h : LRealizes π (H ∪ {J' | J' ∈ zs.map Prod.fst}) c s J) :
    LRealizes (L.chainList.gen J zs π) H c (((zs.map Prod.fst).map t).sum + s) J :=
  (L.chainList.pack J zs π).2 hJs h

namespace L

/-- `Cert.Derives.cut_list`, on the list of pairs (atom, list): a recursion on the list with
the main list as an accumulator. -/
def cutList.pack (Γ Δ : List (Atom V)) :
    (zs : List (Atom V × List (FStep V))) → (π : List (FStep V)) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ} {ts : List ℕ} {s : ℕ},
      List.Forall₂ (fun z t => LRealizes z.2 H c t (Γ ⟹ᶜ [z.1])) zs ts →
      LRealizes π H c s (zs.map Prod.fst ++ Γ ⟹ᶜ Δ) →
      LRealizes ρ H c
        (s + ts.sum + 2 * (zs.map Prod.fst).length * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight)
        (Γ ⟹ᶜ Δ)}
  | [], π => ⟨_, fun {H c ts s} hPs h => by
      cases hPs
      exact h.mono_cost (by simp)⟩
  | z :: zs, π => ⟨_, fun {H c ts s} hPs h => by
      obtain ⟨t, ts', hP, hPs', rfl⟩ := List.forall₂_cons_left_iff.1 hPs
      have hd := Judgement.depth_le_iff.1 h.depth_le
      have h1 : LRealizes _ H c (t + (zs.map Prod.fst ++ Γ ⟹ᶜ z.1 :: Δ).weight)
          (zs.map Prod.fst ++ Γ ⟹ᶜ z.1 :: Δ) :=
        LRealizes.struct hP (List.subset_append_right _ _) (by simp)
          (Judgement.depth_le_iff.2 ⟨fun Q hQ => hd.1 Q (List.mem_cons_of_mem _ hQ),
            fun Q hQ => by
              rcases List.mem_cons.1 hQ with rfl | hQ
              · exact hd.1 _ (by simp)
              · exact hd.2 Q hQ⟩)
      have h3 := (cutList.pack Γ Δ zs _).2 hPs' (LRealizes.cut z.1 h1 h)
      refine h3.mono_cost ?_
      simp only [Judgement.weight_mk, Atom.sizeList_append, Atom.sizeList_cons, List.sum_cons,
        List.length_cons, List.cons_append, List.map_cons]
      have : 2 * (zs.map Prod.fst).length *
          (Atom.sizeList (zs.map Prod.fst) + Atom.sizeList Γ + Atom.sizeList Δ + 1) ≤
          2 * (zs.map Prod.fst).length *
            (z.1.size + (Atom.sizeList (zs.map Prod.fst) + Atom.sizeList Γ) +
              Atom.sizeList Δ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * ((zs.map Prod.fst).length + 1) *
            (z.1.size + (Atom.sizeList (zs.map Prod.fst) + Atom.sizeList Γ) +
              Atom.sizeList Δ + 1) =
          2 * (zs.map Prod.fst).length *
            (z.1.size + (Atom.sizeList (zs.map Prod.fst) + Atom.sizeList Γ) +
              Atom.sizeList Δ + 1) +
            2 * (z.1.size + (Atom.sizeList (zs.map Prod.fst) + Atom.sizeList Γ) +
              Atom.sizeList Δ + 1) := by
        ring
      omega⟩

/-- The generator of `cut_list`. -/
def cutList.gen (Γ Δ : List (Atom V)) (zs : List (Atom V × List (FStep V)))
    (π : List (FStep V)) : List (FStep V) :=
  (cutList.pack Γ Δ zs π).1

end L

@[blueprint "uni:lrealizes-cut-list"
  (statement := /-- \emph{Cut of a list, with the lists named.} Let $(P_i,\pi_i)$ be pairs
    such that $\pi_i$ realizes $\mathsf{Cert}[c,t_i]\vdash_{\mathcal H}\Gamma\Rightarrow P_i$,
    and let $\pi$ realize $\mathsf{Cert}[c,s]\vdash_{\mathcal H}P_1,\dots,P_m,\Gamma\Rightarrow
    \Delta$. Then the generator of the cut of a list realizes
    $\mathsf{Cert}[c,\ s+\sum_it_i+2m\,\mathrm{wt}(P_1,\dots,P_m,\Gamma\Rightarrow\Delta)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem LRealizes.cut_list_zip {Γ Δ : List (Atom V)} {zs : List (Atom V × List (FStep V))}
    {π : List (FStep V)} {ts : List ℕ} {s : ℕ}
    (hPs : List.Forall₂ (fun z t => LRealizes z.2 H c t (Γ ⟹ᶜ [z.1])) zs ts)
    (h : LRealizes π H c s (zs.map Prod.fst ++ Γ ⟹ᶜ Δ)) :
    LRealizes (L.cutList.gen Γ Δ zs π) H c
      (s + ts.sum + 2 * (zs.map Prod.fst).length * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight)
      (Γ ⟹ᶜ Δ) :=
  (L.cutList.pack Γ Δ zs π).2 hPs h

namespace L

/-- `Cert.Derives.mp_list`. -/
def mpList.pack (Γ Δ : List (Atom V)) (zs : List (Atom V × List (FStep V)))
    (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ} {ts : List ℕ} {s : ℕ},
      LRealizes π H c s (zs.map Prod.fst ⟹ᶜ Δ) →
      List.Forall₂ (fun z t => LRealizes z.2 H c t (Γ ⟹ᶜ [z.1])) zs ts →
      Atom.depthList Γ ≤ c →
      LRealizes ρ H c
        (s + ts.sum + (2 * (zs.map Prod.fst).length + 1) * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight)
        (Γ ⟹ᶜ Δ)} :=
  ⟨_, fun {H c ts s} h hPs hΓ => by
    have hd := Judgement.depth_le_iff.1 h.depth_le
    have h1 : LRealizes _ H c (s + (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight)
        (zs.map Prod.fst ++ Γ ⟹ᶜ Δ) :=
      LRealizes.struct h (List.subset_append_left _ _) (List.Subset.refl _)
        (Judgement.depth_le_iff.2 ⟨fun Q hQ => by
          rcases List.mem_append.1 hQ with hQ | hQ
          · exact hd.1 Q hQ
          · exact Atom.depthList_le_iff.1 hΓ Q hQ, hd.2⟩)
    refine (LRealizes.cut_list_zip hPs h1).mono_cost ?_
    have : (2 * (zs.map Prod.fst).length + 1) * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight =
        2 * (zs.map Prod.fst).length * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight +
          (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight := by ring
    omega⟩

/-- The generator of `mp_list`. -/
def mpList.gen (Γ Δ : List (Atom V)) (zs : List (Atom V × List (FStep V)))
    (π : List (FStep V)) : List (FStep V) :=
  (mpList.pack Γ Δ zs π).1

end L

@[blueprint "uni:lrealizes-mp-list"
  (statement := /-- \emph{Modus ponens, with the lists named.} If $\pi$ realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}P_1,\dots,P_m\Rightarrow\Delta$, $\pi_i$ realizes
    $\mathsf{Cert}[c,t_i]\vdash_{\mathcal H}\Gamma\Rightarrow P_i$ for all $i$, and the atoms of
    $\Gamma$ have operation depth $\le c$, then the generator of modus ponens realizes
    $\mathsf{Cert}[c,\ s+\sum_it_i+(2m+1)\,\mathrm{wt}(P_1,\dots,P_m,\Gamma\Rightarrow\Delta)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem LRealizes.mp_list_zip {Γ Δ : List (Atom V)} {zs : List (Atom V × List (FStep V))}
    {π : List (FStep V)} {ts : List ℕ} {s : ℕ}
    (h : LRealizes π H c s (zs.map Prod.fst ⟹ᶜ Δ))
    (hPs : List.Forall₂ (fun z t => LRealizes z.2 H c t (Γ ⟹ᶜ [z.1])) zs ts)
    (hΓ : Atom.depthList Γ ≤ c) :
    LRealizes (L.mpList.gen Γ Δ zs π) H c
      (s + ts.sum + (2 * (zs.map Prod.fst).length + 1) * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight)
      (Γ ⟹ᶜ Δ) :=
  (L.mpList.pack Γ Δ zs π).2 h hPs hΓ

namespace L

/-- `Cert.Derives.ax_mp`, on the list of pairs. The axiom is a datum of the pack; the list
contains `ofAxiom a`, which forgets the proofs of a truth-table axiom. -/
def axMp.pack (a : Axiom V) (Γ Δ : List (Atom V)) (zs : List (Atom V × List (FStep V))) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ} {ts : List ℕ},
      a.judgement = (zs.map Prod.fst ⟹ᶜ Δ) → a.cost = (zs.map Prod.fst ⟹ᶜ Δ).weight →
      List.Forall₂ (fun z t => LRealizes z.2 H c t (Γ ⟹ᶜ [z.1])) zs ts →
      Atom.depthList Γ ≤ c → Atom.depthList Δ ≤ c →
      LRealizes ρ H c
        (ts.sum + (2 * (zs.map Prod.fst).length + 2) * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight)
        (Γ ⟹ᶜ Δ)} :=
  ⟨mpList.gen Γ Δ zs [.ax (ofAxiom a)], fun {H c ts} hj hcost hPs hΓ hΔ => by
    have hax := LRealizes.ax (H := H) (c := c) a (by
      rw [hj]
      exact Judgement.depth_le_iff.2 ⟨LRealizes.depth_of_forall₂_zip hPs,
        Atom.depthList_le_iff.1 hΔ⟩)
    rw [hj, hcost] at hax
    refine (LRealizes.mp_list_zip hax hPs hΓ).mono_cost ?_
    have h1 : (zs.map Prod.fst ⟹ᶜ Δ).weight ≤ (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight := by
      simp only [Judgement.weight_mk, Atom.sizeList_append]; omega
    have h2 : (2 * (zs.map Prod.fst).length + 2) * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight =
        (2 * (zs.map Prod.fst).length + 1) * (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight +
          (zs.map Prod.fst ++ Γ ⟹ᶜ Δ).weight := by ring
    omega⟩

/-- The generator of `ax_mp`. -/
def axMp.gen (a : Axiom V) (Γ Δ : List (Atom V)) (zs : List (Atom V × List (FStep V))) :
    List (FStep V) :=
  (axMp.pack a Γ Δ zs).1

end L

/-- Three aligned lists (atoms, lists of steps, costs). -/
inductive LForall₃ {α β γ : Type*} (R : α → β → γ → Prop) : List α → List β → List γ → Prop
  | nil : LForall₃ R [] [] []
  | cons {a : α} {b : β} {c : γ} {l₁ : List α} {l₂ : List β} {l₃ : List γ} :
      R a b c → LForall₃ R l₁ l₂ l₃ → LForall₃ R (a :: l₁) (b :: l₂) (c :: l₃)

theorem forall₂_zip_of_lforall₃ {α β γ : Type*} {R : α → β → γ → Prop} {l₁ : List α}
    {l₂ : List β} {l₃ : List γ} (h : LForall₃ R l₁ l₂ l₃) :
    List.Forall₂ (fun (z : α × β) t => R z.1 z.2 t) (l₁.zip l₂) l₃ ∧
      (l₁.zip l₂).map Prod.fst = l₁ := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons h _ ih => exact ⟨.cons h ih.1, by simp [ih.2]⟩

@[blueprint "uni:lrealizes-ax-mp"
  (statement := /-- \emph{Modus ponens for an axiom, with the lists named.} Let $A$ be an
    axiom with judgement $P_1,\dots,P_m\Rightarrow\Delta$ whose cost is its weight, and let
    $\pi_i$ realize $\mathsf{Cert}[c,t_i]\vdash_{\mathcal H}\Gamma\Rightarrow P_i$; let the
    atoms of $\Gamma$ and $\Delta$ have operation depth $\le c$. Then the generator of modus
    ponens for $A$ at the pairs $(P_i,\pi_i)$ realizes
    $\mathsf{Cert}[c,\ \sum_it_i+(2m+2)\,\mathrm{wt}(P_1,\dots,P_m,\Gamma\Rightarrow\Delta)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem LRealizes.ax_mp (a : Axiom V) {Γ Δ : List (Atom V)} {Ps : List (Atom V)}
    {πs : List (List (FStep V))} {ts : List ℕ} (hj : a.judgement = (Ps ⟹ᶜ Δ))
    (hcost : a.cost = (Ps ⟹ᶜ Δ).weight)
    (hPs : LForall₃ (fun P π t => LRealizes π H c t (Γ ⟹ᶜ [P])) Ps πs ts)
    (hΓ : Atom.depthList Γ ≤ c) (hΔ : Atom.depthList Δ ≤ c) :
    LRealizes (L.axMp.gen a Γ Δ (Ps.zip πs)) H c
      (ts.sum + (2 * Ps.length + 2) * (Ps ++ Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) := by
  obtain ⟨h₂, e⟩ := forall₂_zip_of_lforall₃ hPs
  have h : LRealizes (L.axMp.gen a Γ Δ (Ps.zip πs)) H c _ _ :=
    (L.axMp.pack a Γ Δ (Ps.zip πs)).2 (by rw [e]; exact hj) (by rw [e]; exact hcost) h₂ hΓ hΔ
  rw [e] at h
  exact h

namespace L

/-- `Cert.Derives.ax_ctx`. -/
def axCtx.pack (a : Axiom V) (Γ Δ : List (Atom V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, a.judgement = ([] ⟹ᶜ Δ) →
      a.cost = ([] ⟹ᶜ Δ).weight → Atom.depthList Γ ≤ c → Atom.depthList Δ ≤ c →
      LRealizes ρ H c (2 * (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ)} :=
  ⟨_, fun {H c} hj hcost hΓ hΔ => by
    have h := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) a hj hcost LForall₃.nil hΓ hΔ
    exact h.mono_cost (by simp)⟩

/-- The generator of `ax_ctx`. -/
def axCtx.gen (a : Axiom V) (Γ Δ : List (Atom V)) : List (FStep V) := (axCtx.pack a Γ Δ).1

end L

@[blueprint "uni:lrealizes-ax-ctx"
  (statement := /-- Let $A$ be an axiom with judgement $\Rightarrow\Delta$ whose cost is its
    weight, and let the atoms of $\Gamma$ and $\Delta$ have operation depth $\le c$. Then the
    generator of the axiom under a context realizes
    $\mathsf{Cert}[c,\ 2\,\mathrm{wt}(\Gamma\Rightarrow\Delta)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. -/)]
theorem LRealizes.ax_ctx (a : Axiom V) {Γ Δ : List (Atom V)} (hj : a.judgement = ([] ⟹ᶜ Δ))
    (hcost : a.cost = ([] ⟹ᶜ Δ).weight) (hΓ : Atom.depthList Γ ≤ c)
    (hΔ : Atom.depthList Δ ≤ c) :
    LRealizes (L.axCtx.gen a Γ Δ) H c (2 * (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) :=
  (L.axCtx.pack a Γ Δ).2 hj hcost hΓ hΔ

/-! ### Equality -/

section Equality

variable {Γ : List (Atom V)}

theorem LRealizes.depth_eq {π : List (FStep V)} {s : ℕ} {a b : Expr V}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq a b])) :
    Atom.depthList Γ ≤ c ∧ a.opDepth ≤ c ∧ b.opDepth ≤ c :=
  h.1.depth_eq

namespace L

/-- `Cert.Derives.eq_refl`. -/
def eqRefl.pack (Γ : List (Atom V)) (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      a.opDepth ≤ c →
      LRealizes ρ H c (4 * a.size + 2 * Atom.sizeList Γ + 4) (Γ ⟹ᶜ [.eq a a])} :=
  ⟨_, fun {H c} hΓ ha => by
    have h := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.refl a) rfl rfl hΓ
      (by simp [Atom.depthList, Atom.depth, ha])
    exact h.mono_cost (by simp [Atom.size]; omega)⟩

/-- The generator of `eq_refl`. -/
def eqRefl.gen (Γ : List (Atom V)) (a : Expr V) : List (FStep V) := (eqRefl.pack Γ a).1

end L

@[blueprint "uni:lrealizes-eq-refl"
  (statement := /-- \emph{Reflexivity, with the list named.} The generator of reflexivity
    realizes $\mathsf{Cert}[c,\ 4|a|+2|\Gamma|+4]\vdash\Gamma\Rightarrow a=a$ if
    $\mathrm{od}(a)\le c$ and the atoms of $\Gamma$ have operation depth $\le c$. -/)]
theorem LRealizes.eq_refl (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (ha : a.opDepth ≤ c) :
    LRealizes (L.eqRefl.gen Γ a) H c (4 * a.size + 2 * Atom.sizeList Γ + 4)
      (Γ ⟹ᶜ [.eq a a]) :=
  (L.eqRefl.pack Γ a).2 hΓ ha

namespace L

/-- `Cert.Derives.eq_symm`. -/
def eqSymm.pack (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq a b]) →
      LRealizes ρ H c (s + 8 * (a.size + b.size) + 4 * Atom.sizeList Γ + 12)
        (Γ ⟹ᶜ [.eq b a])} :=
  ⟨_, fun {H c s} h => by
    obtain ⟨hΓ, ha, hb⟩ := LRealizes.depth_eq h
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.symm a b) rfl rfl
      (.cons h .nil) hΓ (by simp [Atom.depthList, Atom.depth, ha, hb])
    exact h'.mono_cost (by simp [Atom.size]; omega)⟩

/-- The generator of `eq_symm`. -/
def eqSymm.gen (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (eqSymm.pack Γ a b π).1

end L

@[blueprint "uni:lrealizes-eq-symm"
  (statement := /-- \emph{Symmetry, with the list named.} If $\pi$ realizes
    $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a=b$, the generator of symmetry realizes
    $\mathsf{Cert}[c,\ s+8(|a|+|b|)+4|\Gamma|+12]\vdash\Gamma\Rightarrow b=a$. -/)]
theorem LRealizes.eq_symm {π : List (FStep V)} {s : ℕ} {a b : Expr V}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq a b])) :
    LRealizes (L.eqSymm.gen Γ a b π) H c (s + 8 * (a.size + b.size) + 4 * Atom.sizeList Γ + 12)
      (Γ ⟹ᶜ [.eq b a]) :=
  (L.eqSymm.pack Γ a b π).2 h

namespace L

/-- `Cert.Derives.eq_trans`. -/
def eqTrans.pack (Γ : List (Atom V)) (a b d : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ},
      LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a b]) → LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b d]) →
      LRealizes ρ H c
        (s₁ + s₂ + 12 * (a.size + b.size + d.size) + 6 * Atom.sizeList Γ + 24)
        (Γ ⟹ᶜ [.eq a d])} :=
  ⟨_, fun {H c s₁ s₂} h₁ h₂ => by
    obtain ⟨hΓ, ha, _⟩ := LRealizes.depth_eq h₁
    obtain ⟨_, _, hd⟩ := LRealizes.depth_eq h₂
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.trans a b d) rfl rfl
      (.cons h₁ (.cons h₂ .nil)) hΓ (by simp [Atom.depthList, Atom.depth, ha, hd])
    exact h'.mono_cost (by simp [Atom.size]; omega)⟩

/-- The generator of `eq_trans`. -/
def eqTrans.gen (Γ : List (Atom V)) (a b d : Expr V) (π₁ π₂ : List (FStep V)) :
    List (FStep V) :=
  (eqTrans.pack Γ a b d π₁ π₂).1

end L

@[blueprint "uni:lrealizes-eq-trans"
  (statement := /-- \emph{Transitivity, with the list named.} If $\pi_1$ realizes
    $\mathsf{Cert}[c,s_1]\vdash\Gamma\Rightarrow a=b$ and $\pi_2$ realizes
    $\mathsf{Cert}[c,s_2]\vdash\Gamma\Rightarrow b=d$, the generator of transitivity realizes
    $\mathsf{Cert}[c,\ s_1+s_2+12(|a|+|b|+|d|)+6|\Gamma|+24]\vdash\Gamma\Rightarrow a=d$. -/)]
theorem LRealizes.eq_trans {π₁ π₂ : List (FStep V)} {s₁ s₂ : ℕ} {a b d : Expr V}
    (h₁ : LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a b])) (h₂ : LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b d])) :
    LRealizes (L.eqTrans.gen Γ a b d π₁ π₂) H c
      (s₁ + s₂ + 12 * (a.size + b.size + d.size) + 6 * Atom.sizeList Γ + 24)
      (Γ ⟹ᶜ [.eq a d]) :=
  (L.eqTrans.pack Γ a b d π₁ π₂).2 h₁ h₂

namespace L

/-- `Cert.Derives.congr_neg`. -/
def congrNeg.pack (Γ : List (Atom V)) (a a' : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq a a']) → max a.opDepth a'.opDepth + 1 ≤ c →
      LRealizes ρ H c (s + 8 * (a.size + a'.size) + 4 * Atom.sizeList Γ + 20)
        (Γ ⟹ᶜ [.eq (neg a) (neg a')])} :=
  ⟨_, fun {H c s} h hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.congrNeg a a') rfl rfl
      (.cons h .nil) hΓ (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
    exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)⟩

/-- The generator of `congr_neg`. -/
def congrNeg.gen (Γ : List (Atom V)) (a a' : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (congrNeg.pack Γ a a' π).1

end L

@[blueprint "uni:lrealizes-congr-neg"
  (statement := /-- \emph{Congruence for negation, with the list named}, under the hypotheses
    and with the cost of the library's rule. -/)]
theorem LRealizes.congr_neg {π : List (FStep V)} {s : ℕ} {a a' : Expr V}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq a a'])) (hc : max a.opDepth a'.opDepth + 1 ≤ c) :
    LRealizes (L.congrNeg.gen Γ a a' π) H c
      (s + 8 * (a.size + a'.size) + 4 * Atom.sizeList Γ + 20) (Γ ⟹ᶜ [.eq (neg a) (neg a')]) :=
  (L.congrNeg.pack Γ a a' π).2 h hc

namespace L

/-- `Cert.Derives.congr_add`. -/
def congrAdd.pack (Γ : List (Atom V)) (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ},
      LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a a']) → LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b b']) →
      max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c →
      LRealizes ρ H c
        (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
        (Γ ⟹ᶜ [.eq (add a b) (add a' b')])} :=
  ⟨_, fun {H c s₁ s₂} h₁ h₂ hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h₁
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.congrAdd a a' b b') rfl rfl
      (.cons h₁ (.cons h₂ .nil)) hΓ (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
    exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)⟩

/-- The generator of `congr_add`. -/
def congrAdd.gen (Γ : List (Atom V)) (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) :
    List (FStep V) :=
  (congrAdd.pack Γ a a' b b' π₁ π₂).1

end L

@[blueprint "uni:lrealizes-congr-add"
  (statement := /-- \emph{Congruence for binary sums, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.congr_add {π₁ π₂ : List (FStep V)} {s₁ s₂ : ℕ} {a a' b b' : Expr V}
    (h₁ : LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a a'])) (h₂ : LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b b']))
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    LRealizes (L.congrAdd.gen Γ a a' b b' π₁ π₂) H c
      (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
      (Γ ⟹ᶜ [.eq (add a b) (add a' b')]) :=
  (L.congrAdd.pack Γ a a' b b' π₁ π₂).2 h₁ h₂ hc

namespace L

/-- `Cert.Derives.congr_mul`. -/
def congrMul.pack (Γ : List (Atom V)) (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ},
      LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a a']) → LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b b']) →
      max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c →
      LRealizes ρ H c
        (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
        (Γ ⟹ᶜ [.eq (mul a b) (mul a' b')])} :=
  ⟨_, fun {H c s₁ s₂} h₁ h₂ hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h₁
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.congrMul a a' b b') rfl rfl
      (.cons h₁ (.cons h₂ .nil)) hΓ (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
    exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)⟩

/-- The generator of `congr_mul`. -/
def congrMul.gen (Γ : List (Atom V)) (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) :
    List (FStep V) :=
  (congrMul.pack Γ a a' b b' π₁ π₂).1

end L

@[blueprint "uni:lrealizes-congr-mul"
  (statement := /-- \emph{Congruence for binary products, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.congr_mul {π₁ π₂ : List (FStep V)} {s₁ s₂ : ℕ} {a a' b b' : Expr V}
    (h₁ : LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a a'])) (h₂ : LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b b']))
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    LRealizes (L.congrMul.gen Γ a a' b b' π₁ π₂) H c
      (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
      (Γ ⟹ᶜ [.eq (mul a b) (mul a' b')]) :=
  (L.congrMul.pack Γ a a' b b' π₁ π₂).2 h₁ h₂ hc

omit [DecidableEq V] in
/-- The premises of a list congruence axiom, for two lists and a family of lists indexed by a
list `l` (the library's `forall₂_zipWith_map` with the lists). -/
theorem lforall₃_zipWith_map {ι : Type*} (l : List ι) (a b : ι → Expr V)
    (π : ι → List (FStep V)) (t : ι → ℕ) {R : Atom V → List (FStep V) → ℕ → Prop}
    (h : ∀ j ∈ l, R (.eq (a j) (b j)) (π j) (t j)) :
    LForall₃ R (List.zipWith Atom.eq (l.map a) (l.map b)) (l.map π) (l.map t) := by
  induction l with
  | nil => exact .nil
  | cons j l ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    exact .cons (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

namespace L

/-- `Cert.Derives.congr_sum_map`; the premises are a family of lists indexed like the
expressions. -/
def congrSumMap.pack {ι : Type*} (Γ : List (Atom V)) (l : List ι) (a b : ι → Expr V)
    (π : ι → List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ} (t : ι → ℕ),
      (∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)])) →
      Atom.depthList Γ ≤ c →
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c →
      LRealizes ρ H c ((l.map t).sum + (2 * l.length + 2) *
          (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
        (Γ ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))])} :=
  ⟨_, fun {H c} t h hΓ hc => by
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ)
      (.congrSum (l.map a) (l.map b) (by simp)) rfl rfl
      (lforall₃_zipWith_map l a b π t h) hΓ
      (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
    refine h'.mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_append, Derives.sizeList_zipWith_map,
      Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size, List.length_zipWith,
      List.length_map, min_self]
    refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
    omega⟩

/-- The generator of `congr_sum_map`. -/
def congrSumMap.gen {ι : Type*} (Γ : List (Atom V)) (l : List ι) (a b : ι → Expr V)
    (π : ι → List (FStep V)) : List (FStep V) :=
  (congrSumMap.pack Γ l a b π).1

end L

@[blueprint "uni:lrealizes-congr-sum"
  (statement := /-- \emph{Congruence of iterated sums, with the lists named.} If $\pi_j$
    realizes $\mathsf{Cert}[c,t_j]\vdash\Gamma\Rightarrow a_j=b_j$ for every $j\in l$, then,
    under the hypotheses and with the cost of the library's rule, the generator realizes
    $\Gamma\Rightarrow\sum(a_j)_{j\in l}=\sum(b_j)_{j\in l}$. -/)]
theorem LRealizes.congr_sum_map {ι : Type*} (l : List ι) (a b : ι → Expr V)
    (π : ι → List (FStep V)) (t : ι → ℕ)
    (h : ∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)]))
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    LRealizes (L.congrSumMap.gen Γ l a b π) H c ((l.map t).sum + (2 * l.length + 2) *
        (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))]) :=
  (L.congrSumMap.pack Γ l a b π).2 t h hΓ hc

namespace L

/-- `Cert.Derives.congr_prod_map`. -/
def congrProdMap.pack {ι : Type*} (Γ : List (Atom V)) (l : List ι) (a b : ι → Expr V)
    (π : ι → List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ} (t : ι → ℕ),
      (∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)])) →
      Atom.depthList Γ ≤ c →
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c →
      LRealizes ρ H c ((l.map t).sum + (2 * l.length + 2) *
          (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
        (Γ ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))])} :=
  ⟨_, fun {H c} t h hΓ hc => by
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ)
      (.congrProd (l.map a) (l.map b) (by simp)) rfl rfl
      (lforall₃_zipWith_map l a b π t h) hΓ
      (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
    refine h'.mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_append, Derives.sizeList_zipWith_map,
      Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size, List.length_zipWith,
      List.length_map, min_self]
    refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
    omega⟩

/-- The generator of `congr_prod_map`. -/
def congrProdMap.gen {ι : Type*} (Γ : List (Atom V)) (l : List ι) (a b : ι → Expr V)
    (π : ι → List (FStep V)) : List (FStep V) :=
  (congrProdMap.pack Γ l a b π).1

end L

@[blueprint "uni:lrealizes-congr-prod"
  (statement := /-- \emph{Congruence of iterated products, with the lists named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.congr_prod_map {ι : Type*} (l : List ι) (a b : ι → Expr V)
    (π : ι → List (FStep V)) (t : ι → ℕ)
    (h : ∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)]))
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    LRealizes (L.congrProdMap.gen Γ l a b π) H c ((l.map t).sum + (2 * l.length + 2) *
        (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
      (Γ ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))]) :=
  (L.congrProdMap.pack Γ l a b π).2 t h hΓ hc

namespace L

/-- `Cert.Derives.tt_eq`: one axiom step; the raw truth-table axiom has no proofs. -/
def ttEq.pack (X : List V) (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, a.vars ⊆ X →
      b.vars ⊆ X → (∀ σ : V → Bool, a.eval σ = b.eval σ) →
      max a.opDepth b.opDepth ≤ c →
      LRealizes ρ H c (2 ^ X.length * (a.size + b.size + 2)) ([] ⟹ᶜ [.eq a b])} :=
  ⟨_, fun {H c} ha hb hval hc => by
    have h := LRealizes.ax_tt (H := H) (c := c) X [] [.eq a b] (by simp)
      (by simpa [Atom.vars] using ⟨ha, hb⟩)
      (fun σ _ => ⟨_, List.mem_singleton_self _, hval σ⟩)
      (by simpa [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] using hc)
    refine h.mono_cost ?_
    simp [Axiom.cost, Atom.size]⟩

/-- The generator of `tt_eq`. -/
def ttEq.gen (X : List V) (a b : Expr V) : List (FStep V) := (ttEq.pack X a b).1

end L

@[blueprint "uni:lrealizes-tt-eq"
  (statement := /-- \emph{Truth-table equality, with the list named}: the one-step list (the
    raw truth-table axiom on $X$ for $\Rightarrow a=b$) realizes
    $\mathsf{Cert}[c,\ 2^q(|a|+|b|+2)]\vdash\ \Rightarrow a=b$ under the hypotheses of the
    library's rule. -/)]
theorem LRealizes.tt_eq (X : List V) (a b : Expr V) (ha : a.vars ⊆ X) (hb : b.vars ⊆ X)
    (hval : ∀ σ : V → Bool, a.eval σ = b.eval σ) (hc : max a.opDepth b.opDepth ≤ c) :
    LRealizes (L.ttEq.gen X a b) H c (2 ^ X.length * (a.size + b.size + 2)) ([] ⟹ᶜ [.eq a b]) :=
  (L.ttEq.pack X a b).2 ha hb hval hc

end Equality

/-! ### Order and integrality -/

section Order

variable {Γ : List (Atom V)}

theorem LRealizes.depth_nonneg {π : List (FStep V)} {s : ℕ} {a : Expr V}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.nonneg a])) : Atom.depthList Γ ≤ c ∧ a.opDepth ≤ c :=
  h.1.depth_nonneg

namespace L

/-- `Cert.Derives.nonneg_of_eq`. -/
def nonnegOfEq.pack (Γ : List (Atom V)) (a b : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ},
      LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a b]) → LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.nonneg a]) →
      LRealizes ρ H c (s₁ + s₂ + 12 * (a.size + b.size) + 6 * Atom.sizeList Γ + 24)
        (Γ ⟹ᶜ [.nonneg b])} :=
  ⟨_, fun {H c s₁ s₂} h₁ h₂ => by
    obtain ⟨hΓ, _, hb⟩ := LRealizes.depth_eq h₁
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.congrNonneg a b) rfl rfl
      (.cons h₁ (.cons h₂ .nil)) hΓ (by simp [Atom.depthList, Atom.depth, hb])
    exact h'.mono_cost (by simp [Atom.size]; omega)⟩

/-- The generator of `nonneg_of_eq`. -/
def nonnegOfEq.gen (Γ : List (Atom V)) (a b : Expr V) (π₁ π₂ : List (FStep V)) :
    List (FStep V) :=
  (nonnegOfEq.pack Γ a b π₁ π₂).1

end L

@[blueprint "uni:lrealizes-nonneg-of-eq"
  (statement := /-- \emph{Transport of nonnegativity, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.nonneg_of_eq {π₁ π₂ : List (FStep V)} {s₁ s₂ : ℕ} {a b : Expr V}
    (h₁ : LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a b])) (h₂ : LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.nonneg a])) :
    LRealizes (L.nonnegOfEq.gen Γ a b π₁ π₂) H c
      (s₁ + s₂ + 12 * (a.size + b.size) + 6 * Atom.sizeList Γ + 24) (Γ ⟹ᶜ [.nonneg b]) :=
  (L.nonnegOfEq.pack Γ a b π₁ π₂).2 h₁ h₂

namespace L

/-- `Cert.Derives.add_nonneg`. -/
def addNonneg.pack (Γ : List (Atom V)) (a b : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ},
      LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.nonneg a]) → LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.nonneg b]) →
      max a.opDepth b.opDepth + 1 ≤ c →
      LRealizes ρ H c (s₁ + s₂ + 12 * (a.size + b.size) + 6 * Atom.sizeList Γ + 30)
        (Γ ⟹ᶜ [.nonneg (add a b)])} :=
  ⟨_, fun {H c s₁ s₂} h₁ h₂ hc => by
    obtain ⟨hΓ, _⟩ := LRealizes.depth_nonneg h₁
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.addNonneg a b) rfl rfl
      (.cons h₁ (.cons h₂ .nil)) hΓ (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
    exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)⟩

/-- The generator of `add_nonneg`. -/
def addNonneg.gen (Γ : List (Atom V)) (a b : Expr V) (π₁ π₂ : List (FStep V)) :
    List (FStep V) :=
  (addNonneg.pack Γ a b π₁ π₂).1

end L

@[blueprint "uni:lrealizes-add-nonneg"
  (statement := /-- \emph{Sum of nonnegative expressions, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.add_nonneg {π₁ π₂ : List (FStep V)} {s₁ s₂ : ℕ} {a b : Expr V}
    (h₁ : LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.nonneg a])) (h₂ : LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.nonneg b]))
    (hc : max a.opDepth b.opDepth + 1 ≤ c) :
    LRealizes (L.addNonneg.gen Γ a b π₁ π₂) H c
      (s₁ + s₂ + 12 * (a.size + b.size) + 6 * Atom.sizeList Γ + 30)
      (Γ ⟹ᶜ [.nonneg (add a b)]) :=
  (L.addNonneg.pack Γ a b π₁ π₂).2 h₁ h₂ hc

namespace L

/-- `Cert.Derives.eq_zero_of_add_eq_zero`. -/
def eqZeroOfAddEqZero.pack (Γ : List (Atom V)) (a b : Expr V) (π₁ π₂ π₃ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ s₃ : ℕ},
      LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.nonneg a]) → LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.nonneg b]) →
      LRealizes π₃ H c s₃ (Γ ⟹ᶜ [.eq (add a b) (const 0)]) →
      LRealizes ρ H c (s₁ + s₂ + s₃ + 24 * (a.size + b.size) + 8 * Atom.sizeList Γ + 80)
        (Γ ⟹ᶜ [.eq a (const 0)])} :=
  ⟨_, fun {H c s₁ s₂ s₃} h₁ h₂ h₃ => by
    obtain ⟨hΓ, ha⟩ := LRealizes.depth_nonneg h₁
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.addEqZero a b) rfl rfl
      (.cons h₁ (.cons h₂ (.cons h₃ .nil))) hΓ
      (by simp [Atom.depthList, Atom.depth, opDepth, ha])
    exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)⟩

/-- The generator of `eq_zero_of_add_eq_zero`. -/
def eqZeroOfAddEqZero.gen (Γ : List (Atom V)) (a b : Expr V) (π₁ π₂ π₃ : List (FStep V)) :
    List (FStep V) :=
  (eqZeroOfAddEqZero.pack Γ a b π₁ π₂ π₃).1

end L

@[blueprint "uni:lrealizes-eq-zero-of-add"
  (statement := /-- \emph{A nonnegative summand of a zero sum is zero, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_zero_of_add_eq_zero {π₁ π₂ π₃ : List (FStep V)} {s₁ s₂ s₃ : ℕ}
    {a b : Expr V}
    (h₁ : LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.nonneg a])) (h₂ : LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.nonneg b]))
    (h₃ : LRealizes π₃ H c s₃ (Γ ⟹ᶜ [.eq (add a b) (const 0)])) :
    LRealizes (L.eqZeroOfAddEqZero.gen Γ a b π₁ π₂ π₃) H c
      (s₁ + s₂ + s₃ + 24 * (a.size + b.size) + 8 * Atom.sizeList Γ + 80)
      (Γ ⟹ᶜ [.eq a (const 0)]) :=
  (L.eqZeroOfAddEqZero.pack Γ a b π₁ π₂ π₃).2 h₁ h₂ h₃

namespace L

/-- `Cert.Derives.mul_eq_zero`. -/
def mulEqZero.pack (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq (mul a b) (const 0)]) →
      LRealizes ρ H c (s + 8 * (a.size + b.size) + 4 * Atom.sizeList Γ + 44)
        (Γ ⟹ᶜ [.eq a (const 0), .eq b (const 0)])} :=
  ⟨_, fun {H c s} h => by
    obtain ⟨hΓ, hab, _⟩ := LRealizes.depth_eq h
    simp only [opDepth] at hab
    have h' := LRealizes.ax_mp (H := H) (c := c) (Γ := Γ) (.mulEqZero a b) rfl rfl
      (.cons h .nil) hΓ (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
    exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)⟩

/-- The generator of `mul_eq_zero`. -/
def mulEqZero.gen (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (mulEqZero.pack Γ a b π).1

end L

@[blueprint "uni:lrealizes-mul-eq-zero"
  (statement := /-- \emph{No zero divisors, with the list named}, under the hypotheses and
    with the cost of the library's rule. -/)]
theorem LRealizes.mul_eq_zero {π : List (FStep V)} {s : ℕ} {a b : Expr V}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (mul a b) (const 0)])) :
    LRealizes (L.mulEqZero.gen Γ a b π) H c (s + 8 * (a.size + b.size) + 4 * Atom.sizeList Γ + 44)
      (Γ ⟹ᶜ [.eq a (const 0), .eq b (const 0)]) :=
  (L.mulEqZero.pack Γ a b π).2 h

namespace L

/-- `Cert.Derives.eq_zero_of_mul_self`. -/
def eqZeroOfMulSelf.pack (Γ : List (Atom V)) (a : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq (mul a a) (const 0)]) →
      LRealizes ρ H c (s + 17 * a.size + 5 * Atom.sizeList Γ + 48) (Γ ⟹ᶜ [.eq a (const 0)])} :=
  ⟨_, fun {H c s} h => by
    have h1 := LRealizes.mul_eq_zero h
    have hd := Judgement.depth_le_iff.1 h1.depth_le
    have h2 := LRealizes.struct h1 (List.Subset.refl Γ)
      (show [Atom.eq a (const 0), Atom.eq a (const 0)] ⊆ [Atom.eq a (const 0)] by simp)
      (Judgement.depth_le_iff.2 ⟨hd.1, fun Q hQ => hd.2 Q (by simpa using hQ)⟩)
    exact h2.mono_cost (by simp [Atom.size, Expr.size]; omega)⟩

/-- The generator of `eq_zero_of_mul_self`. -/
def eqZeroOfMulSelf.gen (Γ : List (Atom V)) (a : Expr V) (π : List (FStep V)) :
    List (FStep V) :=
  (eqZeroOfMulSelf.pack Γ a π).1

end L

@[blueprint "uni:lrealizes-eq-zero-of-mul-self"
  (statement := /-- \emph{An expression whose square is zero is zero, with the list named},
    under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_zero_of_mul_self {π : List (FStep V)} {s : ℕ} {a : Expr V}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (mul a a) (const 0)])) :
    LRealizes (L.eqZeroOfMulSelf.gen Γ a π) H c (s + 17 * a.size + 5 * Atom.sizeList Γ + 48)
      (Γ ⟹ᶜ [.eq a (const 0)]) :=
  (L.eqZeroOfMulSelf.pack Γ a π).2 h

namespace L

/-- `Cert.Derives.eq_zero_of_const_mul`. The truth-table axiom `k = 0 ⟹` enters through its
raw form (no proofs), so the generator does not depend on `hk`. -/
def eqZeroOfConstMul.pack (Γ : List (Atom V)) (k : ℤ) (a : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ}, k ≠ 0 →
      LRealizes π H c s (Γ ⟹ᶜ [.eq (mul (const k) a) (const 0)]) →
      LRealizes ρ H c (s + 12 * (a.size + (const k : Expr V).size) + 8 * Atom.sizeList Γ + 72)
        (Γ ⟹ᶜ [.eq a (const 0)])} :=
  ⟨_, fun {H c s} hk h => by
    have h1 := LRealizes.mul_eq_zero h
    have hd := Judgement.depth_le_iff.1 h1.depth_le
    have hdk : (Atom.eq (const k : Expr V) (const 0)).depth ≤ c := hd.2 _ (by simp)
    have hda : (Atom.eq a (const 0)).depth ≤ c := hd.2 _ (by simp)
    have h2 := LRealizes.ax_tt (H := H) (c := c)
      [] [.eq (const k) (const 0)] [] (by simp [Atom.vars, Expr.vars]) (by simp)
        (fun σ hσ => absurd (hσ _ (List.mem_singleton_self _)) (by simpa [Atom.Holds, eval]))
      (Judgement.depth_le_iff.2
        ⟨by simpa [Axiom.judgement] using hdk, by simp [Axiom.judgement]⟩)
    have h3 := LRealizes.struct h2
      (show [Atom.eq (const k : Expr V) (const 0)] ⊆ Atom.eq (const k) (const 0) :: Γ by simp)
      (show ([] : List (Atom V)) ⊆ [Atom.eq a (const 0)] by simp)
      (Judgement.depth_le_iff.2 ⟨fun Q hQ => by
        rcases List.mem_cons.1 hQ with rfl | hQ
        · exact hdk
        · exact hd.1 Q hQ, by simpa using hda⟩)
    refine (LRealizes.cut _ h1 h3).mono_cost ?_
    simp [Axiom.cost, Atom.size, Expr.size]; omega⟩

/-- The generator of `eq_zero_of_const_mul`. -/
def eqZeroOfConstMul.gen (Γ : List (Atom V)) (k : ℤ) (a : Expr V) (π : List (FStep V)) :
    List (FStep V) :=
  (eqZeroOfConstMul.pack Γ k a π).1

end L

@[blueprint "uni:lrealizes-cancel-const"
  (statement := /-- \emph{Cancellation of a nonzero constant, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_zero_of_const_mul {π : List (FStep V)} {s : ℕ} {k : ℤ} (hk : k ≠ 0)
    {a : Expr V} (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (mul (const k) a) (const 0)])) :
    LRealizes (L.eqZeroOfConstMul.gen Γ k a π) H c
      (s + 12 * (a.size + (const k : Expr V).size) + 8 * Atom.sizeList Γ + 72)
      (Γ ⟹ᶜ [.eq a (const 0)]) :=
  (L.eqZeroOfConstMul.pack Γ k a π).2 hk h

end Order

/-! ### Case split on a variable -/

namespace L

/-- `Cert.Derives.cases_lit`. -/
def casesLit.pack (Γ Δ : List (Atom V)) (v : V) (π₁ π₀ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₀ : ℕ},
      LRealizes π₁ H c s₁ (Atom.lit v true :: Γ ⟹ᶜ Δ) →
      LRealizes π₀ H c s₀ (Atom.lit v false :: Γ ⟹ᶜ Δ) →
      LRealizes ρ H c (s₁ + s₀ + 4 * (Γ ⟹ᶜ Δ).weight + 12) (Γ ⟹ᶜ Δ)} :=
  ⟨_, fun {H c s₁ s₀} h₁ h₀ => by
    have hd := Judgement.depth_le_iff.1 h₁.depth_le
    have hdΓ : ∀ P ∈ Γ, P.depth ≤ c := fun P hP => hd.1 P (List.mem_cons_of_mem _ hP)
    -- excluded middle
    have em := LRealizes.ax_tt (H := H) (c := c)
      [v] [] [.lit v true, .lit v false] (by simp) (by simp [Atom.vars])
        (fun σ _ => by
          cases hσ : σ v
          · exact ⟨.lit v false, by simp, hσ⟩
          · exact ⟨.lit v true, by simp, hσ⟩)
      (by simp [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth])
    -- Γ ⟹ v = 1, v = 0, Δ
    have e1 := LRealizes.struct em (List.nil_subset Γ)
      (show [Atom.lit v true, Atom.lit v false] ⊆ Atom.lit v true :: Atom.lit v false :: Δ by
        simp)
      (Judgement.depth_le_iff.2 ⟨hdΓ, fun Q hQ => by
        rcases List.mem_cons.1 hQ with rfl | hQ
        · simp [Atom.depth]
        · rcases List.mem_cons.1 hQ with rfl | hQ
          · simp [Atom.depth]
          · exact hd.2 Q hQ⟩)
    -- v = 1, Γ ⟹ v = 0, Δ
    have e2 := LRealizes.struct h₁ (List.Subset.refl _)
      (List.subset_cons_self (Atom.lit v false) Δ)
      (Judgement.depth_le_iff.2 ⟨hd.1, fun Q hQ => by
        rcases List.mem_cons.1 hQ with rfl | hQ
        · simp [Atom.depth]
        · exact hd.2 Q hQ⟩)
    -- Γ ⟹ v = 0, Δ, then Γ ⟹ Δ
    have e3 := LRealizes.cut (Atom.lit v false) (LRealizes.cut (Atom.lit v true) e1 e2) h₀
    refine e3.mono_cost ?_
    simp only [Axiom.cost, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
      Atom.size, List.length_cons, List.length_nil]
    omega⟩

/-- The generator of `cases_lit`. -/
def casesLit.gen (Γ Δ : List (Atom V)) (v : V) (π₁ π₀ : List (FStep V)) : List (FStep V) :=
  (casesLit.pack Γ Δ v π₁ π₀).1

end L

@[blueprint "uni:lrealizes-cases-lit"
  (statement := /-- \emph{Case split on a bit, with the lists named.} If $\pi_1$ realizes
    $\mathsf{Cert}[c,s_1]\vdash(v=1),\Gamma\Rightarrow\Delta$ and $\pi_0$ realizes
    $\mathsf{Cert}[c,s_0]\vdash(v=0),\Gamma\Rightarrow\Delta$, the generator of the case split
    realizes $\mathsf{Cert}[c,\ s_1+s_0+4\,\mathrm{wt}(\Gamma\Rightarrow\Delta)+12]\vdash
    \Gamma\Rightarrow\Delta$. -/)]
theorem LRealizes.cases_lit {Γ Δ : List (Atom V)} (v : V) {π₁ π₀ : List (FStep V)}
    {s₁ s₀ : ℕ} (h₁ : LRealizes π₁ H c s₁ (Atom.lit v true :: Γ ⟹ᶜ Δ))
    (h₀ : LRealizes π₀ H c s₀ (Atom.lit v false :: Γ ⟹ᶜ Δ)) :
    LRealizes (L.casesLit.gen Γ Δ v π₁ π₀) H c (s₁ + s₀ + 4 * (Γ ⟹ᶜ Δ).weight + 12) (Γ ⟹ᶜ Δ) :=
  (L.casesLit.pack Γ Δ v π₁ π₀).2 h₁ h₀

/-! ### The generators after `rfl` -/

section Unfold

/-- The generator of `eq_refl` with an empty context: the axiom and one structural step. -/
example (a : Expr V) :
    L.eqRefl.gen [] a =
      [.ax (ofAxiom (.refl a)), .struct (ofJ ([] ⟹ᶜ [.eq a a])) (ofJ ([] ⟹ᶜ [.eq a a]))] :=
  rfl

/-- The generator of `eq_trans` with an empty context: the two premises, each followed by its
structural step, the axiom with its structural step, and two cuts. -/
example (a b d : Expr V) (π₁ π₂ : List (FStep V)) :
    L.eqTrans.gen [] a b d π₁ π₂ =
      (π₂ ++ [.struct (ofJ ([] ⟹ᶜ [.eq b d])) (ofJ ([] ⟹ᶜ [.eq b d, .eq a d]))]) ++
        ((π₁ ++ [.struct (ofJ ([] ⟹ᶜ [.eq a b]))
            (ofJ ([.eq b d] ⟹ᶜ [.eq a b, .eq a d]))]) ++
          ([.ax (ofAxiom (.trans a b d))] ++
            [.struct (ofJ ([.eq a b, .eq b d] ⟹ᶜ [.eq a d]))
              (ofJ ([.eq a b, .eq b d] ⟹ᶜ [.eq a d]))]) ++
          [.cut (ofAtom (.eq a b)) (ofJ ([.eq b d] ⟹ᶜ [.eq a d]))]) ++
        [.cut (ofAtom (.eq b d)) (ofJ ([] ⟹ᶜ [.eq a d]))] :=
  rfl

end Unfold

/-! ### The statements of the library, recovered -/

section Recovered

omit [DecidableEq V]

theorem exists_lforall₃ {Γ : List (Atom V)} :
    ∀ {Ps : List (Atom V)} {ts : List ℕ},
      List.Forall₂ (fun P t => Derives H c t (Γ ⟹ᶜ [P])) Ps ts →
      ∃ πs : List (List (FStep V)),
        @LForall₃ _ _ _ (fun P π t => @LRealizes V (Classical.decEq V) π H c t (Γ ⟹ᶜ [P]))
          Ps πs ts
  | [], [], .nil => ⟨[], .nil⟩
  | _ :: _, _ :: _, .cons hP hPs => by
    classical
    obtain ⟨π, hπ⟩ := hP.exists_lrealizes
    obtain ⟨πs, hπs⟩ := exists_lforall₃ hPs
    exact ⟨π :: πs, .cons (by convert hπ) hπs⟩

example : type_of% @Derives.chain_list.{u} := by
  classical
  intro V c J Js t
  induction Js with
  | nil => exact fun hJs h => (h.mono_hyps (by simp)).mono_cost (by simp)
  | cons J₁ Js _ =>
    intro H s hJs h
    have hz : ∃ zs : List (Judgement V × List (FStep V)), zs.map Prod.fst = J₁ :: Js ∧
        ∀ z ∈ zs, LRealizes z.2 H c (t z.1) z.1 := by
      have key : ∀ L : List (Judgement V), (∀ J' ∈ L, Derives H c (t J') J') →
          ∃ zs : List (Judgement V × List (FStep V)), zs.map Prod.fst = L ∧
            ∀ z ∈ zs, LRealizes z.2 H c (t z.1) z.1 := by
        intro L
        induction L with
        | nil => exact fun _ => ⟨[], rfl, by simp⟩
        | cons J' L ihL =>
          intro hL
          obtain ⟨π, hπ⟩ := (hL J' (by simp)).exists_lrealizes
          obtain ⟨zs, e, hzs⟩ := ihL (fun J'' hJ'' => hL J'' (by simp [hJ'']))
          refine ⟨(J', π) :: zs, by simp [e], ?_⟩
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact hπ
          · exact hzs z hz
      exact key _ hJs
    obtain ⟨zs, e, hzs⟩ := hz
    obtain ⟨π, hπ⟩ := h.exists_lrealizes
    rw [← e] at hπ ⊢
    exact (LRealizes.chain_list zs t hzs hπ).derives

example : type_of% @Derives.cut_list.{u} := by
  classical
  intro V H c Γ Δ Ps ts hPs s h
  obtain ⟨πs, h3⟩ := exists_lforall₃ hPs
  obtain ⟨h2, e⟩ := forall₂_zip_of_lforall₃ h3
  obtain ⟨π, hπ⟩ := h.exists_lrealizes
  rw [← e] at hπ ⊢
  exact (LRealizes.cut_list_zip (by convert h2) hπ).derives

example : type_of% @Derives.mp_list.{u} := by
  classical
  intro V H c Γ Δ Ps ts s h hPs hΓ
  obtain ⟨πs, h3⟩ := exists_lforall₃ hPs
  obtain ⟨h2, e⟩ := forall₂_zip_of_lforall₃ h3
  obtain ⟨π, hπ⟩ := h.exists_lrealizes
  rw [← e] at hπ ⊢
  exact (LRealizes.mp_list_zip hπ (by convert h2) hΓ).derives

example : type_of% @Derives.ax_mp.{u} := by
  classical
  intro V H c a Γ Δ Ps ts hj hcost hPs hΓ hΔ
  obtain ⟨πs, h3⟩ := exists_lforall₃ hPs
  exact (LRealizes.ax_mp a hj hcost (by convert h3) hΓ hΔ).derives

example : type_of% @Derives.ax_ctx.{u} := by
  classical
  intro V H c a Γ Δ hj hcost hΓ hΔ
  exact (LRealizes.ax_ctx a hj hcost hΓ hΔ).derives

example : type_of% @Derives.eq_refl.{u} := fun a hΓ ha => by
  classical
  exact (LRealizes.eq_refl a hΓ ha).derives

example : type_of% @Derives.eq_symm.{u} := fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_symm h).derives

example : type_of% @Derives.eq_trans.{u} := fun h₁ h₂ => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.eq_trans h₁ h₂).derives

example : type_of% @Derives.congr_neg.{u} := fun h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.congr_neg h hc).derives

example : type_of% @Derives.congr_add.{u} := fun h₁ h₂ hc => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.congr_add h₁ h₂ hc).derives

example : type_of% @Derives.congr_mul.{u} := fun h₁ h₂ hc => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.congr_mul h₁ h₂ hc).derives

/-- A family of derivations indexed by a list, realized by a family of lists (by choice). -/
theorem exists_family {ι : Type*} {l : List ι} {P : ι → ℕ → Judgement V} {t : ι → ℕ}
    (h : ∀ j ∈ l, Derives H c (t j) (P j (t j))) :
    ∃ π : ι → List (FStep V),
      ∀ j ∈ l, @LRealizes V (Classical.decEq V) (π j) H c (t j) (P j (t j)) := by
  classical
  have h' : ∀ j, ∃ π : List (FStep V), j ∈ l → LRealizes π H c (t j) (P j (t j)) := by
    intro j
    by_cases hj : j ∈ l
    · obtain ⟨π, hπ⟩ := (h j hj).exists_lrealizes
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose π hπ using h'
  exact ⟨π, fun j hj => by convert hπ j hj⟩

example : type_of% @Derives.congr_sum_map.{u} := fun l a b t h hΓ hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (P := fun j _ => (_ ⟹ᶜ [.eq (a j) (b j)])) h
  exact (LRealizes.congr_sum_map l a b π t (fun j hj => by convert hπ j hj) hΓ hc).derives

example : type_of% @Derives.congr_prod_map.{u} := fun l a b t h hΓ hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (P := fun j _ => (_ ⟹ᶜ [.eq (a j) (b j)])) h
  exact (LRealizes.congr_prod_map l a b π t (fun j hj => by convert hπ j hj) hΓ hc).derives

example : type_of% @Derives.tt_eq.{u} := fun X a b ha hb hval hc => by
  classical
  exact (LRealizes.tt_eq X a b ha hb hval hc).derives

example : type_of% @Derives.nonneg_of_eq.{u} := fun h₁ h₂ => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.nonneg_of_eq h₁ h₂).derives

example : type_of% @Derives.add_nonneg.{u} := fun h₁ h₂ hc => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.add_nonneg h₁ h₂ hc).derives

example : type_of% @Derives.eq_zero_of_add_eq_zero.{u} := fun h₁ h₂ h₃ => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  obtain ⟨_, h₃⟩ := h₃.exists_lrealizes
  exact (LRealizes.eq_zero_of_add_eq_zero h₁ h₂ h₃).derives

example : type_of% @Derives.mul_eq_zero.{u} := fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.mul_eq_zero h).derives

example : type_of% @Derives.eq_zero_of_mul_self.{u} := fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_zero_of_mul_self h).derives

example : type_of% @Derives.eq_zero_of_const_mul.{u} := by
  classical
  intro V H c Γ s k hk a h
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_zero_of_const_mul hk h).derives

example : type_of% @Derives.cases_lit.{u} := by
  classical
  intro V H c Γ Δ v s₁ s₀ h₁ h₀
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₀⟩ := h₀.exists_lrealizes
  exact (LRealizes.cases_lit v h₁ h₀).derives

end Recovered

end Cert

end TC0SubExp
