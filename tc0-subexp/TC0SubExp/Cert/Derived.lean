import TC0SubExp.Cert.Sound

/-!
# The certified arithmetic calculus: derived rules with their costs

Theorem module. The rules of `Cert.Derives` are a sequent calculus over atoms; this file derives
the natural-deduction style rules that certificates are written with, each with an explicit
cost. In all statements `Γ` is an arbitrary context (list of atoms, typically literals), and
`|Γ|` (`Atom.sizeList Γ`) its total size.

* Structure: `Derives.depth_le` (every derived judgement has operation depth at most `c`),
  `Derives.mono_hyps`, `Derives.chain_list` (sharing of a list of derived judgements),
  `Derives.cut_list` (cut a list of atoms), `Derives.mp_list` (modus
  ponens for a judgement with several antecedent atoms), `Derives.ax_mp` (the same for an
  axiom).
* Equality: `Derives.eq_refl`, `eq_symm`, `eq_trans`, `congr_neg`, `congr_add`, `congr_mul`,
  `congr_sum_map`, `congr_prod_map` (entrywise equal lists indexed by a list `l` have equal
  sums and products), `nonneg_of_eq`.
* Axioms under a context: `Derives.ax_ctx` and the instances `add_comm'`, … used by the
  examples.
* Order: `Derives.add_nonneg`, `Derives.eq_zero_of_add_eq_zero`,
  `Derives.eq_zero_of_mul_self` (`a * a = 0 ⊢ a = 0`),
  `Derives.eq_zero_of_const_mul` (cancellation of a nonzero constant: `k * a = 0 ⊢ a = 0`).
* Boolean side: `Derives.cases_lit` (case split on a variable).

Costs are stated as explicit linear expressions in the sizes of the displayed expressions, so
that `omega` can combine them.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

namespace Derives

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ}

/-! ### Structure -/

/-- Every derived judgement has operation depth at most the depth bound. -/
@[blueprint "aux:cert-depth-le"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ then $\mathrm{od}(J)\le c$. -/)]
theorem depth_le {s : ℕ} {J : Judgement V} (h : Derives H c s J) : J.depth ≤ c := by
  induction h with
  | hyp _ hc => exact hc
  | ax _ hc => exact hc
  | struct _ _ _ hc _ => exact hc
  | cut P _ _ ih₁ _ =>
    have h := Judgement.depth_le_iff.1 ih₁
    exact Judgement.depth_le_iff.2 ⟨h.1, fun Q hQ => h.2 Q (List.mem_cons_of_mem _ hQ)⟩
  | chain _ _ _ ih₂ => exact ih₂
  | mono _ hc _ ih => exact le_trans ih hc

/-- A derivation from `H` is a derivation from every larger set of hypotheses. -/
@[blueprint "aux:cert-mono-hyps"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ and
    $\mathcal H\subseteq\mathcal H'$ then $\mathsf{Cert}[c,s]\vdash_{\mathcal H'}J$. -/)]
theorem mono_hyps {s : ℕ} {J : Judgement V} {H' : Set (Judgement V)} (h : Derives H c s J)
    (hH : H ⊆ H') : Derives H' c s J := by
  induction h generalizing H' with
  | hyp hJ hc => exact hyp (hH hJ) hc
  | ax a hc => exact ax a hc
  | struct _ hΓ hΔ hc ih => exact struct (ih hH) hΓ hΔ hc
  | cut P _ _ ih₁ ih₂ => exact cut P (ih₁ hH) (ih₂ hH)
  | chain _ _ ih₁ ih₂ => exact chain (ih₁ hH) (ih₂ (Set.insert_subset_insert hH))
  | mono _ hc hs ih => exact mono (ih hH) hc hs

/-- Weakening of the cost bound. -/
@[blueprint "aux:cert-mono-cost"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ and $s\le s'$ then
    $\mathsf{Cert}[c,s']\vdash_{\mathcal H}J$. -/)]
theorem mono_cost {s s' : ℕ} {J : Judgement V} (h : Derives H c s J) (hs : s ≤ s') :
    Derives H c s' J :=
  mono h le_rfl hs

/-- Sharing for a list of judgements: derive each of them once, then use all of them as
hypotheses. -/
@[blueprint "lem:cert-chain-list"
  (statement := /-- \emph{Chain rule for a list} (dag-like sharing). If
    $\mathsf{Cert}[c,t(J')]\vdash_{\mathcal H}J'$ for every judgement $J'$ of a list $L$, and
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H\cup L}J$, then
    $\mathsf{Cert}[c,\ \sum_{J'\in L}t(J')+s]\vdash_{\mathcal H}J$: the judgements of $L$ are
    derived once and may be used any number of times in the derivation of $J$ (each use costs
    the weight of the judgement used). -/)]
theorem chain_list {J : Judgement V} (Js : List (Judgement V)) (t : Judgement V → ℕ) :
    ∀ {H : Set (Judgement V)} {s : ℕ}, (∀ J' ∈ Js, Derives H c (t J') J') →
      Derives (H ∪ {J' | J' ∈ Js}) c s J → Derives H c ((Js.map t).sum + s) J := by
  induction Js with
  | nil =>
    intro H s _ h
    exact (h.mono_hyps (by simp)).mono_cost (by simp)
  | cons J₁ Js ih =>
    intro H s hJs h
    have h2 : Derives (insert J₁ H) c ((Js.map t).sum + s) J :=
      ih (fun J' hJ' => (hJs J' (by simp [hJ'])).mono_hyps (Set.subset_insert _ _))
        (h.mono_hyps (by
          intro x hx
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
            at hx ⊢
          tauto))
    refine (chain (hJs J₁ (by simp)) h2).mono_cost ?_
    simp only [List.map_cons, List.sum_cons]
    omega

@[blueprint "aux:cert-forall2-depth"
  (statement := /-- If every atom $P$ of a list has a derivation of $\Gamma\Rightarrow P$ of
    operation depth $\le c$, then every atom of the list has operation depth $\le c$. -/)]
theorem depth_of_forall₂ {Γ : List (Atom V)} {Ps : List (Atom V)} {ts : List ℕ}
    (hPs : List.Forall₂ (fun P t => Derives H c t (Γ ⟹ᶜ [P])) Ps ts) :
    ∀ P ∈ Ps, P.depth ≤ c := by
  induction hPs with
  | nil => simp
  | cons hP _ ih =>
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact (Judgement.depth_le_iff.1 hP.depth_le).2 _ (by simp)
    · exact ih Q hQ

/-- Cut a list of atoms: if every atom `P` of `Ps` is derivable under `Γ` and
`Ps, Γ ⟹ Δ` is derivable, then `Γ ⟹ Δ` is derivable. -/
@[blueprint "lem:cert-cut-list"
  (statement := /-- \emph{Cut of a list.} Let $P_1,\dots,P_m$ be atoms with
    $\mathsf{Cert}[c,t_i]\vdash_{\mathcal H}\Gamma\Rightarrow P_i$, and
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}P_1,\dots,P_m,\Gamma\Rightarrow\Delta$. Then
    $\mathsf{Cert}[c,\ s+\sum_it_i+2m\,\mathrm{wt}(P_1,\dots,P_m,\Gamma\Rightarrow\Delta)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem cut_list {Γ Δ : List (Atom V)} {Ps : List (Atom V)} {ts : List ℕ}
    (hPs : List.Forall₂ (fun P t => Derives H c t (Γ ⟹ᶜ [P])) Ps ts) :
    ∀ {s : ℕ}, Derives H c s (Ps ++ Γ ⟹ᶜ Δ) →
      Derives H c (s + ts.sum + 2 * Ps.length * (Ps ++ Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) := by
  induction hPs with
  | nil => intro s h; exact h.mono_cost (by simp)
  | @cons P t Ps ts hP _ ih =>
    intro s h
    have hd := Judgement.depth_le_iff.1 h.depth_le
    have h1 : Derives H c (t + (Ps ++ Γ ⟹ᶜ P :: Δ).weight) (Ps ++ Γ ⟹ᶜ P :: Δ) :=
      struct hP (List.subset_append_right _ _) (by simp)
        (Judgement.depth_le_iff.2 ⟨fun Q hQ => hd.1 Q (List.mem_cons_of_mem _ hQ),
          fun Q hQ => by
            rcases List.mem_cons.1 hQ with rfl | hQ
            · exact hd.1 _ (by simp)
            · exact hd.2 Q hQ⟩)
    have h3 := ih (cut P h1 h)
    refine h3.mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_append, Atom.sizeList_cons, List.sum_cons,
      List.length_cons, List.cons_append]
    have : 2 * Ps.length * (Atom.sizeList Ps + Atom.sizeList Γ + Atom.sizeList Δ + 1) ≤
        2 * Ps.length * (P.size + (Atom.sizeList Ps + Atom.sizeList Γ) + Atom.sizeList Δ + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * (Ps.length + 1) *
          (P.size + (Atom.sizeList Ps + Atom.sizeList Γ) + Atom.sizeList Δ + 1) =
        2 * Ps.length * (P.size + (Atom.sizeList Ps + Atom.sizeList Γ) + Atom.sizeList Δ + 1) +
          2 * (P.size + (Atom.sizeList Ps + Atom.sizeList Γ) + Atom.sizeList Δ + 1) := by
      ring
    omega

/-- Modus ponens for a judgement with a list of antecedent atoms. -/
@[blueprint "lem:cert-mp-list"
  (statement := /-- \emph{Modus ponens.} If
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}P_1,\dots,P_m\Rightarrow\Delta$ and
    $\mathsf{Cert}[c,t_i]\vdash_{\mathcal H}\Gamma\Rightarrow P_i$ for all $i$, and the atoms
    of $\Gamma$ have operation depth $\le c$, then
    $\mathsf{Cert}[c,\ s+\sum_it_i+(2m+1)\,\mathrm{wt}(P_1,\dots,P_m,\Gamma\Rightarrow\Delta)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem mp_list {Γ Δ : List (Atom V)} {Ps : List (Atom V)} {ts : List ℕ} {s : ℕ}
    (h : Derives H c s (Ps ⟹ᶜ Δ))
    (hPs : List.Forall₂ (fun P t => Derives H c t (Γ ⟹ᶜ [P])) Ps ts)
    (hΓ : Atom.depthList Γ ≤ c) :
    Derives H c (s + ts.sum + (2 * Ps.length + 1) * (Ps ++ Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) := by
  have hd := Judgement.depth_le_iff.1 h.depth_le
  have h1 : Derives H c (s + (Ps ++ Γ ⟹ᶜ Δ).weight) (Ps ++ Γ ⟹ᶜ Δ) :=
    struct h (List.subset_append_left _ _) (List.Subset.refl _)
      (Judgement.depth_le_iff.2 ⟨fun Q hQ => by
        rcases List.mem_append.1 hQ with hQ | hQ
        · exact hd.1 Q hQ
        · exact Atom.depthList_le_iff.1 hΓ Q hQ, hd.2⟩)
  refine (cut_list hPs h1).mono_cost ?_
  have : (2 * Ps.length + 1) * (Ps ++ Γ ⟹ᶜ Δ).weight =
      2 * Ps.length * (Ps ++ Γ ⟹ᶜ Δ).weight + (Ps ++ Γ ⟹ᶜ Δ).weight := by ring
  omega

/-- Modus ponens for an axiom: from derivations of its antecedent atoms under `Γ`, its
succedent under `Γ`. -/
@[blueprint "lem:cert-ax-mp"
  (statement := /-- Let $A$ be an axiom with judgement $P_1,\dots,P_m\Rightarrow\Delta$ whose
    cost is its weight (every axiom except (TT)), and
    $\mathsf{Cert}[c,t_i]\vdash_{\mathcal H}\Gamma\Rightarrow P_i$ for all $i$; let the atoms
    of $\Gamma$ and of $\Delta$ have operation depth $\le c$. Then
    $\mathsf{Cert}[c,\ \sum_it_i+(2m+2)\,\mathrm{wt}(P_1,\dots,P_m,\Gamma\Rightarrow\Delta)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem ax_mp (a : Axiom V) {Γ Δ : List (Atom V)} {Ps : List (Atom V)} {ts : List ℕ}
    (hj : a.judgement = (Ps ⟹ᶜ Δ)) (hcost : a.cost = (Ps ⟹ᶜ Δ).weight)
    (hPs : List.Forall₂ (fun P t => Derives H c t (Γ ⟹ᶜ [P])) Ps ts)
    (hΓ : Atom.depthList Γ ≤ c) (hΔ : Atom.depthList Δ ≤ c) :
    Derives H c (ts.sum + (2 * Ps.length + 2) * (Ps ++ Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) := by
  have hax : Derives H c (Ps ⟹ᶜ Δ).weight (Ps ⟹ᶜ Δ) := by
    have := ax (H := H) (c := c) a (by
      rw [hj]
      exact Judgement.depth_le_iff.2 ⟨depth_of_forall₂ hPs, Atom.depthList_le_iff.1 hΔ⟩)
    rwa [hj, hcost] at this
  refine (mp_list hax hPs hΓ).mono_cost ?_
  have h1 : (Ps ⟹ᶜ Δ).weight ≤ (Ps ++ Γ ⟹ᶜ Δ).weight := by
    simp only [Judgement.weight_mk, Atom.sizeList_append]; omega
  have h2 : (2 * Ps.length + 2) * (Ps ++ Γ ⟹ᶜ Δ).weight =
      (2 * Ps.length + 1) * (Ps ++ Γ ⟹ᶜ Δ).weight + (Ps ++ Γ ⟹ᶜ Δ).weight := by ring
  omega

/-- An axiom without antecedent atoms, under a context. -/
@[blueprint "lem:cert-ax-ctx"
  (statement := /-- Let $A$ be an axiom with judgement $\Rightarrow\Delta$ whose cost is its
    weight, and let the atoms of $\Gamma$ and $\Delta$ have operation depth $\le c$. Then
    $\mathsf{Cert}[c,\ 2\,\mathrm{wt}(\Gamma\Rightarrow\Delta)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. -/)]
theorem ax_ctx (a : Axiom V) {Γ Δ : List (Atom V)} (hj : a.judgement = ([] ⟹ᶜ Δ))
    (hcost : a.cost = ([] ⟹ᶜ Δ).weight) (hΓ : Atom.depthList Γ ≤ c)
    (hΔ : Atom.depthList Δ ≤ c) : Derives H c (2 * (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) := by
  have h := ax_mp (H := H) (c := c) (Γ := Γ) a hj hcost List.Forall₂.nil hΓ hΔ
  exact h.mono_cost (by simp)

/-! ### Equality -/

section Equality

variable {Γ : List (Atom V)}

/-- The operation depths of the two sides of a derived equality. -/
@[blueprint "aux:cert-depth-eq"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow a=b$ then the
    atoms of $\Gamma$ and the expressions $a$, $b$ have operation depth $\le c$. -/)]
theorem depth_eq {s : ℕ} {a b : Expr V} (h : Derives H c s (Γ ⟹ᶜ [.eq a b])) :
    Atom.depthList Γ ≤ c ∧ a.opDepth ≤ c ∧ b.opDepth ≤ c := by
  have hd := Judgement.depth_le_iff.1 h.depth_le
  have := hd.2 (.eq a b) (by simp)
  simp only [Atom.depth] at this
  exact ⟨Atom.depthList_le_iff.2 hd.1, by omega, by omega⟩

/-- Reflexivity under a context. -/
@[blueprint "lem:cert-eq-refl"
  (statement := /-- $\mathsf{Cert}[c,\ 4|a|+2|\Gamma|+4]\vdash\Gamma\Rightarrow a=a$ if
    $\mathrm{od}(a)\le c$ and the atoms of $\Gamma$ have operation depth $\le c$. -/)]
theorem eq_refl (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (ha : a.opDepth ≤ c) :
    Derives H c (4 * a.size + 2 * Atom.sizeList Γ + 4) (Γ ⟹ᶜ [.eq a a]) := by
  have h := ax_ctx (H := H) (c := c) (Γ := Γ) (.refl a) rfl rfl hΓ
    (by simp [Atom.depthList, Atom.depth, ha])
  exact h.mono_cost (by simp [Atom.size]; omega)

/-- Symmetry. -/
@[blueprint "lem:cert-eq-symm"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a=b$:
    $\mathsf{Cert}[c,\ s+8(|a|+|b|)+4|\Gamma|+12]\vdash\Gamma\Rightarrow b=a$. -/)]
theorem eq_symm {s : ℕ} {a b : Expr V} (h : Derives H c s (Γ ⟹ᶜ [.eq a b])) :
    Derives H c (s + 8 * (a.size + b.size) + 4 * Atom.sizeList Γ + 12) (Γ ⟹ᶜ [.eq b a]) := by
  obtain ⟨hΓ, ha, hb⟩ := depth_eq h
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.symm a b) rfl rfl (.cons h .nil) hΓ
    (by simp [Atom.depthList, Atom.depth, ha, hb])
  exact h'.mono_cost (by simp [Atom.size]; omega)

/-- Transitivity. -/
@[blueprint "lem:cert-eq-trans"
  (statement := /-- From $\mathsf{Cert}[c,s_1]\vdash\Gamma\Rightarrow a=b$ and
    $\mathsf{Cert}[c,s_2]\vdash\Gamma\Rightarrow b=d$:
    $\mathsf{Cert}[c,\ s_1+s_2+12(|a|+|b|+|d|)+6|\Gamma|+24]\vdash\Gamma\Rightarrow a=d$. -/)]
theorem eq_trans {s₁ s₂ : ℕ} {a b d : Expr V} (h₁ : Derives H c s₁ (Γ ⟹ᶜ [.eq a b]))
    (h₂ : Derives H c s₂ (Γ ⟹ᶜ [.eq b d])) :
    Derives H c (s₁ + s₂ + 12 * (a.size + b.size + d.size) + 6 * Atom.sizeList Γ + 24)
      (Γ ⟹ᶜ [.eq a d]) := by
  obtain ⟨hΓ, ha, _⟩ := depth_eq h₁
  obtain ⟨_, _, hd⟩ := depth_eq h₂
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.trans a b d) rfl rfl (.cons h₁ (.cons h₂ .nil))
    hΓ (by simp [Atom.depthList, Atom.depth, ha, hd])
  exact h'.mono_cost (by simp [Atom.size]; omega)

/-- Congruence for negation. -/
@[blueprint "lem:cert-congr-neg"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a=a'$, if
    $\mathrm{od}(a),\mathrm{od}(a')<c$:
    $\mathsf{Cert}[c,\ s+8(|a|+|a'|)+4|\Gamma|+20]\vdash\Gamma\Rightarrow -a=-a'$. -/)]
theorem congr_neg {s : ℕ} {a a' : Expr V} (h : Derives H c s (Γ ⟹ᶜ [.eq a a']))
    (hc : max a.opDepth a'.opDepth + 1 ≤ c) :
    Derives H c (s + 8 * (a.size + a'.size) + 4 * Atom.sizeList Γ + 20)
      (Γ ⟹ᶜ [.eq (neg a) (neg a')]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.congrNeg a a') rfl rfl (.cons h .nil) hΓ
    (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
  exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)

/-- Congruence for binary sums. -/
@[blueprint "lem:cert-congr-add"
  (statement := /-- From $\mathsf{Cert}[c,s_1]\vdash\Gamma\Rightarrow a=a'$ and
    $\mathsf{Cert}[c,s_2]\vdash\Gamma\Rightarrow b=b'$, if the four expressions have operation
    depth $<c$:
    $\mathsf{Cert}[c,\ s_1+s_2+12(|a|+|a'|+|b|+|b'|)+6|\Gamma|+36]\vdash
    \Gamma\Rightarrow a+b=a'+b'$. -/)]
theorem congr_add {s₁ s₂ : ℕ} {a a' b b' : Expr V} (h₁ : Derives H c s₁ (Γ ⟹ᶜ [.eq a a']))
    (h₂ : Derives H c s₂ (Γ ⟹ᶜ [.eq b b']))
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    Derives H c
      (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
      (Γ ⟹ᶜ [.eq (add a b) (add a' b')]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h₁
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.congrAdd a a' b b') rfl rfl
    (.cons h₁ (.cons h₂ .nil)) hΓ (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
  exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)

/-- Congruence for binary products. -/
@[blueprint "lem:cert-congr-mul"
  (statement := /-- From $\mathsf{Cert}[c,s_1]\vdash\Gamma\Rightarrow a=a'$ and
    $\mathsf{Cert}[c,s_2]\vdash\Gamma\Rightarrow b=b'$, if the four expressions have operation
    depth $<c$:
    $\mathsf{Cert}[c,\ s_1+s_2+12(|a|+|a'|+|b|+|b'|)+6|\Gamma|+36]\vdash
    \Gamma\Rightarrow a\cdot b=a'\cdot b'$. -/)]
theorem congr_mul {s₁ s₂ : ℕ} {a a' b b' : Expr V} (h₁ : Derives H c s₁ (Γ ⟹ᶜ [.eq a a']))
    (h₂ : Derives H c s₂ (Γ ⟹ᶜ [.eq b b']))
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    Derives H c
      (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
      (Γ ⟹ᶜ [.eq (mul a b) (mul a' b')]) := by
  obtain ⟨hΓ, _, _⟩ := depth_eq h₁
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.congrMul a a' b b') rfl rfl
    (.cons h₁ (.cons h₂ .nil)) hΓ (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
  exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)

/-- The antecedent atoms of a list congruence axiom, for two lists indexed by a list `l`. -/
@[blueprint "aux:cert-forall2-zipwith"
  (statement := /-- For lists $(a_j)_{j\in l}$, $(b_j)_{j\in l}$ of expressions and numbers
    $(t_j)_{j\in l}$: a relation holds between corresponding entries of the list of the atoms
    $a_j=b_j$ and the list of the $t_j$ as soon as it holds for every $j\in l$. -/)]
theorem forall₂_zipWith_map {ι : Type*} (l : List ι) (a b : ι → Expr V) (t : ι → ℕ)
    {R : Atom V → ℕ → Prop} (h : ∀ j ∈ l, R (.eq (a j) (b j)) (t j)) :
    List.Forall₂ R (List.zipWith Atom.eq (l.map a) (l.map b)) (l.map t) := by
  induction l with
  | nil => exact .nil
  | cons j l ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    exact .cons (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

@[blueprint "aux:cert-size-zipwith"
  (statement := /-- The total size of the atoms $a_j=b_j$, $j\in l$, is
    $\sum_j|a_j|+\sum_j|b_j|+|l|$. -/)]
theorem sizeList_zipWith_map {ι : Type*} (l : List ι) (a b : ι → Expr V) :
    Atom.sizeList (List.zipWith Atom.eq (l.map a) (l.map b)) =
      sizeList (l.map a) + sizeList (l.map b) + l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, Atom.sizeList_cons, ih, sizeList,
      List.length_cons, Atom.size]
    omega

/-- Entrywise equal lists have equal sums (lists indexed by a list `l`). -/
@[blueprint "lem:cert-congr-sum"
  (statement := /-- \emph{Congruence of iterated sums.} Let $l$ be a list of $m$ indices and
    $\mathsf{Cert}[c,t_j]\vdash\Gamma\Rightarrow a_j=b_j$ for every $j\in l$, with all $a_j,b_j$
    of operation depth $<c$. Then, with $A=\sum_j|a_j|$ and $B=\sum_j|b_j|$,
    $\mathsf{Cert}[c,\ \sum_jt_j+(2m+2)(2(A+B)+|\Gamma|+m+4)]\vdash
    \Gamma\Rightarrow\sum(a_j)_{j\in l}=\sum(b_j)_{j\in l}$. (Paper, Lemma
    \texttt{lem:arith}, step kind (2): ``equality of indexed sums by entrywise
    equality''.) -/)]
theorem congr_sum_map {ι : Type*} (l : List ι) (a b : ι → Expr V) (t : ι → ℕ)
    (h : ∀ j ∈ l, Derives H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)]))
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    Derives H c ((l.map t).sum + (2 * l.length + 2) *
        (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))]) := by
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.congrSum (l.map a) (l.map b) (by simp)) rfl rfl
    (forall₂_zipWith_map l a b t h) hΓ
    (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
  refine h'.mono_cost ?_
  simp only [Judgement.weight_mk, Atom.sizeList_append, sizeList_zipWith_map,
    Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size, List.length_zipWith,
    List.length_map, min_self]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  omega

/-- Entrywise equal lists have equal products (lists indexed by a list `l`). -/
@[blueprint "lem:cert-congr-prod"
  (statement := /-- \emph{Congruence of iterated products.} Under the hypotheses of the
    congruence of iterated sums,
    $\mathsf{Cert}[c,\ \sum_jt_j+(2m+2)(2(A+B)+|\Gamma|+m+4)]\vdash
    \Gamma\Rightarrow\prod(a_j)_{j\in l}=\prod(b_j)_{j\in l}$. -/)]
theorem congr_prod_map {ι : Type*} (l : List ι) (a b : ι → Expr V) (t : ι → ℕ)
    (h : ∀ j ∈ l, Derives H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)]))
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    Derives H c ((l.map t).sum + (2 * l.length + 2) *
        (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
      (Γ ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))]) := by
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.congrProd (l.map a) (l.map b) (by simp)) rfl rfl
    (forall₂_zipWith_map l a b t h) hΓ
    (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
  refine h'.mono_cost ?_
  simp only [Judgement.weight_mk, Atom.sizeList_append, sizeList_zipWith_map,
    Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size, List.length_zipWith,
    List.length_map, min_self]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  omega

/-- A truth-table equality: two expressions on the variables `X` with the same value under
every assignment are provably equal, at the cost `2 ^ |X|`. -/
@[blueprint "lem:cert-tt-eq"
  (statement := /-- \emph{Truth-table equality.} If the variables of $a$ and $b$ lie in a list
    $X$ of $q$ variables, $\mathrm{eval}_\sigma(a)=\mathrm{eval}_\sigma(b)$ for all $\sigma$,
    and $\mathrm{od}(a),\mathrm{od}(b)\le c$, then
    $\mathsf{Cert}[c,\ 2^q(|a|+|b|+2)]\vdash\ \Rightarrow a=b$. (Paper: ``a true integer-valued
    equality on at most $2q_\omega$ Boolean inputs; construct its truth-table proof''.) -/)]
theorem tt_eq (X : List V) (a b : Expr V) (ha : a.vars ⊆ X) (hb : b.vars ⊆ X)
    (hval : ∀ σ : V → Bool, a.eval σ = b.eval σ) (hc : max a.opDepth b.opDepth ≤ c) :
    Derives H c (2 ^ X.length * (a.size + b.size + 2)) ([] ⟹ᶜ [.eq a b]) := by
  have h := ax (H := H) (c := c) (.tt X [] [.eq a b] (by simp)
    (by simpa [Atom.vars] using ⟨ha, hb⟩)
    (fun σ _ => ⟨_, List.mem_singleton_self _, hval σ⟩))
    (by simpa [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] using hc)
  refine h.mono_cost ?_
  simp [Axiom.cost, Atom.size]

end Equality

/-! ### Order and integrality -/

section Order

variable {Γ : List (Atom V)}

/-- The operation depth of a derived nonnegativity statement. -/
@[blueprint "aux:cert-depth-nonneg"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow0\le a$ then the
    atoms of $\Gamma$ and the expression $a$ have operation depth $\le c$. -/)]
theorem depth_nonneg {s : ℕ} {a : Expr V} (h : Derives H c s (Γ ⟹ᶜ [.nonneg a])) :
    Atom.depthList Γ ≤ c ∧ a.opDepth ≤ c := by
  have hd := Judgement.depth_le_iff.1 h.depth_le
  have := hd.2 (.nonneg a) (by simp)
  simp only [Atom.depth] at this
  exact ⟨Atom.depthList_le_iff.2 hd.1, this⟩

/-- Nonnegativity is transported along an equality. -/
@[blueprint "lem:cert-nonneg-of-eq"
  (statement := /-- From $\mathsf{Cert}[c,s_1]\vdash\Gamma\Rightarrow a=b$ and
    $\mathsf{Cert}[c,s_2]\vdash\Gamma\Rightarrow0\le a$:
    $\mathsf{Cert}[c,\ s_1+s_2+12(|a|+|b|)+6|\Gamma|+24]\vdash\Gamma\Rightarrow0\le b$. -/)]
theorem nonneg_of_eq {s₁ s₂ : ℕ} {a b : Expr V} (h₁ : Derives H c s₁ (Γ ⟹ᶜ [.eq a b]))
    (h₂ : Derives H c s₂ (Γ ⟹ᶜ [.nonneg a])) :
    Derives H c (s₁ + s₂ + 12 * (a.size + b.size) + 6 * Atom.sizeList Γ + 24)
      (Γ ⟹ᶜ [.nonneg b]) := by
  obtain ⟨hΓ, _, hb⟩ := depth_eq h₁
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.congrNonneg a b) rfl rfl
    (.cons h₁ (.cons h₂ .nil)) hΓ (by simp [Atom.depthList, Atom.depth, hb])
  exact h'.mono_cost (by simp [Atom.size]; omega)

/-- A sum of two nonnegative expressions is nonnegative. -/
@[blueprint "lem:cert-add-nonneg"
  (statement := /-- From $\mathsf{Cert}[c,s_1]\vdash\Gamma\Rightarrow0\le a$ and
    $\mathsf{Cert}[c,s_2]\vdash\Gamma\Rightarrow0\le b$, if $\mathrm{od}(a),\mathrm{od}(b)<c$:
    $\mathsf{Cert}[c,\ s_1+s_2+12(|a|+|b|)+6|\Gamma|+30]\vdash\Gamma\Rightarrow0\le a+b$. -/)]
theorem add_nonneg {s₁ s₂ : ℕ} {a b : Expr V} (h₁ : Derives H c s₁ (Γ ⟹ᶜ [.nonneg a]))
    (h₂ : Derives H c s₂ (Γ ⟹ᶜ [.nonneg b])) (hc : max a.opDepth b.opDepth + 1 ≤ c) :
    Derives H c (s₁ + s₂ + 12 * (a.size + b.size) + 6 * Atom.sizeList Γ + 30)
      (Γ ⟹ᶜ [.nonneg (add a b)]) := by
  obtain ⟨hΓ, _⟩ := depth_nonneg h₁
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.addNonneg a b) rfl rfl
    (.cons h₁ (.cons h₂ .nil)) hΓ (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
  exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)

/-- A nonnegative summand of a zero sum of two nonnegative expressions is zero. -/
@[blueprint "lem:cert-eq-zero-of-add"
  (statement := /-- From $\mathsf{Cert}[c,s_1]\vdash\Gamma\Rightarrow0\le a$,
    $\mathsf{Cert}[c,s_2]\vdash\Gamma\Rightarrow0\le b$ and
    $\mathsf{Cert}[c,s_3]\vdash\Gamma\Rightarrow a+b=\underline0$:
    $\mathsf{Cert}[c,\ s_1+s_2+s_3+24(|a|+|b|)+8|\Gamma|+80]\vdash
    \Gamma\Rightarrow a=\underline0$. -/)]
theorem eq_zero_of_add_eq_zero {s₁ s₂ s₃ : ℕ} {a b : Expr V}
    (h₁ : Derives H c s₁ (Γ ⟹ᶜ [.nonneg a])) (h₂ : Derives H c s₂ (Γ ⟹ᶜ [.nonneg b]))
    (h₃ : Derives H c s₃ (Γ ⟹ᶜ [.eq (add a b) (const 0)])) :
    Derives H c (s₁ + s₂ + s₃ + 24 * (a.size + b.size) + 8 * Atom.sizeList Γ + 80)
      (Γ ⟹ᶜ [.eq a (const 0)]) := by
  obtain ⟨hΓ, ha⟩ := depth_nonneg h₁
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.addEqZero a b) rfl rfl
    (.cons h₁ (.cons h₂ (.cons h₃ .nil))) hΓ (by simp [Atom.depthList, Atom.depth, opDepth, ha])
  exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)

/-- No zero divisors, as a judgement with two succedent atoms. -/
@[blueprint "lem:cert-mul-eq-zero"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a\cdot b=\underline0$:
    $\mathsf{Cert}[c,\ s+8(|a|+|b|)+4|\Gamma|+44]\vdash
    \Gamma\Rightarrow a=\underline0,\ b=\underline0$. -/)]
theorem mul_eq_zero {s : ℕ} {a b : Expr V}
    (h : Derives H c s (Γ ⟹ᶜ [.eq (mul a b) (const 0)])) :
    Derives H c (s + 8 * (a.size + b.size) + 4 * Atom.sizeList Γ + 44)
      (Γ ⟹ᶜ [.eq a (const 0), .eq b (const 0)]) := by
  obtain ⟨hΓ, hab, _⟩ := depth_eq h
  simp only [opDepth] at hab
  have h' := ax_mp (H := H) (c := c) (Γ := Γ) (.mulEqZero a b) rfl rfl (.cons h .nil) hΓ
    (by simp only [Atom.depthList, Atom.depth, opDepth]; omega)
  exact h'.mono_cost (by simp [Atom.size, Expr.size]; omega)

/-- An expression whose square is zero is zero. -/
@[blueprint "lem:cert-eq-zero-of-mul-self"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow a\cdot a=\underline0$:
    $\mathsf{Cert}[c,\ s+17|a|+5|\Gamma|+48]\vdash\Gamma\Rightarrow a=\underline0$ (no zero
    divisors with both factors equal, and a contraction). -/)]
theorem eq_zero_of_mul_self {s : ℕ} {a : Expr V}
    (h : Derives H c s (Γ ⟹ᶜ [.eq (mul a a) (const 0)])) :
    Derives H c (s + 17 * a.size + 5 * Atom.sizeList Γ + 48) (Γ ⟹ᶜ [.eq a (const 0)]) := by
  have h1 := mul_eq_zero h
  have hd := Judgement.depth_le_iff.1 h1.depth_le
  have h2 := struct h1 (List.Subset.refl Γ)
    (show [Atom.eq a (const 0), Atom.eq a (const 0)] ⊆ [Atom.eq a (const 0)] by simp)
    (Judgement.depth_le_iff.2 ⟨hd.1, fun Q hQ => hd.2 Q (by simpa using hQ)⟩)
  exact h2.mono_cost (by simp [Atom.size, Expr.size]; omega)

/-- Cancellation of a nonzero constant: `k * a = 0 ⊢ a = 0` for `k ≠ 0`. -/
@[blueprint "lem:cert-cancel-const"
  (statement := /-- \emph{Cancellation of a nonzero constant.} For an integer $k\ne0$, from
    $\mathsf{Cert}[c,s]\vdash\Gamma\Rightarrow\underline k\cdot a=\underline0$:
    $\mathsf{Cert}[c,\ s+12(|a|+|\underline k|)+8|\Gamma|+72]\vdash
    \Gamma\Rightarrow a=\underline0$. The fact $\underline k\ne\underline0$ is a truth-table
    axiom on no variables. (Paper: ``cancel the nonzero $\Delta_L$''.) -/)]
theorem eq_zero_of_const_mul {s : ℕ} {k : ℤ} (hk : k ≠ 0) {a : Expr V}
    (h : Derives H c s (Γ ⟹ᶜ [.eq (mul (const k) a) (const 0)])) :
    Derives H c (s + 12 * (a.size + (const k : Expr V).size) + 8 * Atom.sizeList Γ + 72)
      (Γ ⟹ᶜ [.eq a (const 0)]) := by
  have h1 := mul_eq_zero h
  have hd := Judgement.depth_le_iff.1 h1.depth_le
  have hdk : (Atom.eq (const k : Expr V) (const 0)).depth ≤ c := hd.2 _ (by simp)
  have hda : (Atom.eq a (const 0)).depth ≤ c := hd.2 _ (by simp)
  have h2 : Derives H c _ ([Atom.eq (const k : Expr V) (const 0)] ⟹ᶜ []) :=
    ax (.tt [] [.eq (const k) (const 0)] [] (by simp [Atom.vars, Expr.vars]) (by simp)
      (fun σ hσ => absurd (hσ _ (List.mem_singleton_self _)) (by simpa [Atom.Holds, eval])))
      (Judgement.depth_le_iff.2
        ⟨by simpa [Axiom.judgement] using hdk, by simp [Axiom.judgement]⟩)
  have h3 := struct h2
    (show [Atom.eq (const k : Expr V) (const 0)] ⊆ Atom.eq (const k) (const 0) :: Γ by simp)
    (show ([] : List (Atom V)) ⊆ [Atom.eq a (const 0)] by simp)
    (Judgement.depth_le_iff.2 ⟨fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hdk
      · exact hd.1 Q hQ, by simpa using hda⟩)
  exact (cut _ h1 h3).mono_cost (by simp [Axiom.cost, Atom.size, Expr.size]; omega)

end Order

/-! ### Case split on a variable -/

/-- Case split on the value of a Boolean variable: the excluded middle `⟹ v = 1, v = 0` is a
truth-table axiom on one variable, followed by two cuts. -/
@[blueprint "lem:cert-cases-lit"
  (statement := /-- \emph{Case split on a bit.} From
    $\mathsf{Cert}[c,s_1]\vdash(v=1),\Gamma\Rightarrow\Delta$ and
    $\mathsf{Cert}[c,s_0]\vdash(v=0),\Gamma\Rightarrow\Delta$:
    $\mathsf{Cert}[c,\ s_1+s_0+4\,\mathrm{wt}(\Gamma\Rightarrow\Delta)+12]\vdash
    \Gamma\Rightarrow\Delta$. Iterated over $q$ variables this is the case tree of the paper
    (``for each prefix, the next bit is either zero or one''), with $2^q$ leaves. -/)]
theorem cases_lit {Γ Δ : List (Atom V)} (v : V) {s₁ s₀ : ℕ}
    (h₁ : Derives H c s₁ (Atom.lit v true :: Γ ⟹ᶜ Δ))
    (h₀ : Derives H c s₀ (Atom.lit v false :: Γ ⟹ᶜ Δ)) :
    Derives H c (s₁ + s₀ + 4 * (Γ ⟹ᶜ Δ).weight + 12) (Γ ⟹ᶜ Δ) := by
  have hd := Judgement.depth_le_iff.1 h₁.depth_le
  have hdΓ : ∀ P ∈ Γ, P.depth ≤ c := fun P hP => hd.1 P (List.mem_cons_of_mem _ hP)
  -- excluded middle
  have em : Derives H c _ ([] ⟹ᶜ [Atom.lit v true, Atom.lit v false]) :=
    ax (.tt [v] [] [.lit v true, .lit v false] (by simp) (by simp [Atom.vars])
      (fun σ _ => by
        cases hσ : σ v
        · exact ⟨.lit v false, by simp, hσ⟩
        · exact ⟨.lit v true, by simp, hσ⟩))
      (by simp [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth])
  -- Γ ⟹ v = 1, v = 0, Δ
  have e1 := struct em (List.nil_subset Γ)
    (show [Atom.lit v true, Atom.lit v false] ⊆ Atom.lit v true :: Atom.lit v false :: Δ by simp)
    (Judgement.depth_le_iff.2 ⟨hdΓ, fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · simp [Atom.depth]
      · rcases List.mem_cons.1 hQ with rfl | hQ
        · simp [Atom.depth]
        · exact hd.2 Q hQ⟩)
  -- v = 1, Γ ⟹ v = 0, Δ
  have e2 := struct h₁ (List.Subset.refl _) (List.subset_cons_self (Atom.lit v false) Δ)
    (Judgement.depth_le_iff.2 ⟨hd.1, fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · simp [Atom.depth]
      · exact hd.2 Q hQ⟩)
  -- Γ ⟹ v = 0, Δ, then Γ ⟹ Δ
  have e3 := cut (Atom.lit v false) (cut (Atom.lit v true) e1 e2) h₀
  refine e3.mono_cost ?_
  simp only [Axiom.cost, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
    List.length_cons, List.length_nil]
  omega

end Derives

end Cert

end TC0SubExp
