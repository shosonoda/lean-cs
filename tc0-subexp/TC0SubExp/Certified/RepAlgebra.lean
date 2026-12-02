import TC0SubExp.Certified.Basic
import TC0SubExp.Cert.Lists
import TC0SubExp.Cert.Literals

/-!
# The certified layer: the representation algebra

Theorem module. The translation `F ↦ [[F]] = F.toExpr` of block-product representations into
expressions of the certified calculus (`TC0SubExp.Certified.Defs`, `Basic`) commutes with the
operations on representations of `TC0SubExp.BlockProduct.Basic`, **as derivations of the
calculus** `TC0SubExp.Cert`, with explicit costs and operation depths. Every rule is a theorem
about `Cert.Derives H c s J` for an arbitrary set of hypotheses `H` and an arbitrary context
`Γ` (a list of atoms of operation depth `≤ c`; `|Γ| = Atom.sizeList Γ`). No rule or axiom is
added to the calculus.

## The rules (namespace `BlockProduct`)

`|[[F]]|` is `F.toExpr.size` (`≤ 4 size(F) + 1` by `BlockProduct.size_toExpr_le`), `T_i` the
expression `F.termExpr i` of a term, `β(k)` the number of binary digits of `|k|`
(`k.natAbs.size`). "needs" is the exact requirement on the operation depth `c` of the
derivation; `od(J)` is the operation depth of the derived identity.

| Rule | Judgement `Γ ⟹ …` | needs | `od(J)` | Cost |
|---|---|---|---|---|
| `toExpr_restrict` | `[[F]]^ρ = [[F^ρ]]` | `3` | `3` | `40 w³` |
| `toExpr_restrict_lits` | `[[F]] = [[F^ρ]]`, literals of `ρ` in `Γ` | `3` | `3` | `200 w³` |
| `toExpr_add` | `[[F + G]] = [[F]] + [[G]]` | `5` | `4` | `2200 w₂³` |
| `toExpr_smul` | `[[k · F]] = k · [[F]]` | `6` | `4` | `50000 (w + β(k))³` |
| `toExpr_neg` | `[[-F]] = -[[F]]` | `6` | `4` | `50000 w³` |
| `toExpr_sub` | `[[F - G]] = [[F]] + (-[[G]])` | `6` | `5` | `53000 w₂³` |
| `toExpr_mul` | `[[F · G]] = [[F]] · [[G]]` | `7` | `4` | `30000 w₂⁶` |
| `toExpr_sigma` | `[[∑_k F_k]] = ∑_k [[F_k]]` | `5` | `4` | `5700 (|[[∑_k F_k]]| + |κ| + |Γ|)³` |
| `toExpr_sumRestrict` | `[[∑_a F^a]] = ∑_a [[F^a]]` | `5` | `4` | `46000 U³` |
| `toExpr_sumRestrict_syn` | `[[∑_a F^a]] = ∑_a [[F]]^a` | `5` | `4` | `47000 U³` |
| `toExpr_sumRestrict_mul` | `[[∑_a (F G)^a]] = ∑_a [[F]]^a · [[G]]^a` | `7` | `5` | `80000 U₂⁶` |
| `toExpr_smul_restrict` | `[[k · F^ρ]] = k · [[F]]^ρ` | `6` | `4` | `51000 (w + β(k))³` |
| `toExpr_sigma_smul_restrict` | `[[∑_h k_h F^{ρ_h}]] = ∑_h k_h · [[F]]^{ρ_h}` | `6` | `5` | (1) |
| `toExpr_sub_sigma_smul_restrict` | `[[k₀ F^{ρ₀} - ∑_h k_h F^{ρ_h}]] = …` | `7` | `7` | (2) |
| `toExpr_reindex` | `[[F]] = [[G]]`, terms matched by `e : ι ≃ κ` | `5` | `3` | `2400 w_G³` |
| `toExpr_eq_sum_of_perm` | `[[F]] = ∑_{i ∈ l} T_i`, `l ~ enum ι` | `5` | `3` | `2400 w³` |

Here `w = |[[F]]| + |Γ|`, `w₂ = |[[F]]| + |[[G]]| + |Γ|`, `w_G = |[[G]]| + |Γ|`, `U = 2^|S| w`,
`U₂ = 2^|S| w₂` (`a` ranges over the assignments of a finite set `S` of variables,
`F^a = F.restrict (Layout.fix S a)`), and `V = (|η| + 1)(|[[F]]| + B + |Γ|)` with `B` a bound
for the `β(k_h)`; the costs (1), (2) are `57000 V⁶` and `540000 V⁶`. The right-hand side of
`toExpr_sub_sigma_smul_restrict` is `k₀ · [[F]]^{ρ₀} + (-∑_h k_h · [[F]]^{ρ_h})`: the
representation on its left is the one of `BlockProduct.transDiff`. The rules for the terms:
`termExpr_restrict` (`T_i^ρ = T_i(F^ρ)`, needs `2`, cost `25 (|T_i| + |Γ|)²`),
`termExpr_smul` (needs `3`, linear cost), `termExpr_neg` (needs `5`, linear cost),
`termExpr_mul` (`T_i · T'_{i'} = T_{(i,i')}(F · G)`, needs `4`, cost
`10000 (|T_i| + |T'_{i'}| + |Γ|)³`).

## Sums over enumerations (namespace `Certified`)

The terms of a sum are listed by `Certified.enum`, a fixed but arbitrary enumeration of a
finite type; the index types of the operations are `ι ⊕ κ`, `ι × κ`, `Σ k, ι k`. The
enumerations are related by permutations (`enum_sum_perm`, `enum_prod_perm`,
`enum_sigma_perm`, `enum_equiv_perm`), and the corresponding rules hold for arbitrary
families of expressions of operation depth `≤ d`, with `c ≥ d + 3`:

* `sum_map_perm`: `∑_{a ∈ l₁} f a = ∑_{a ∈ l₂} f a` for `l₁ ~ l₂`;
* `sum_enum_equiv`: `∑_a f (e a) = ∑_b f b` for a bijection `e`;
* `sum_enum_sum`: `∑_{x : α ⊕ β} f x = ∑_a f (inl a) + ∑_b f (inr b)`;
* `sum_enum_prod`: `∑_a ∑_b f (a, b) = ∑_{p : α × β} f p`;
* `sum_enum_sigma`: `∑_k ∑_i f ⟨k, i⟩ = ∑_{p : Σ k, ι k} f p`;
* `sum_flatMap_perm`: a sum of sums equals the sum of any permutation of the flat list;
* `mul_mul_mul_comm_cert`: `(a · b) · (d · e) = (a · d) · (b · e)` (needs `r + 3`).

Their costs are `≤ 1400 (n + m + 1)² (N + m + |Γ| + 4)` for `n` entries of total size `N` in
`m` groups: a change of enumeration is quadratic in the number of entries.

## Syntactic facts and sizes

* `restrict_add`, `restrict_smul`, `restrict_neg`, `restrict_sub`, `restrict_mul`,
  `restrict_sigma`: restriction commutes with the operations, as an equality of
  representations (so the restriction of a certified identity between representations is
  obtained by applying the rule to the restricted representations; no derivation is
  specialized). `termExpr_add_inl`, `termExpr_add_inr`, `termExpr_sigma`, `termExpr_congr`,
  `tabExpr_ofFun`: equalities of expressions.
* Sizes: `size_toExpr_restrict_le` (`|[[F^ρ]]| ≤ |[[F]]|`), `size_toExpr_add`,
  `size_toExpr_sub` (`|[[F ± G]]| + 1 = |[[F]]| + |[[G]]|`), `size_toExpr_neg`,
  `size_toExpr_smul_le`, `size_toExpr_mul_le` (`|[[F · G]]| ≤ 2 |[[F]]| |[[G]]|`),
  `size_toExpr_sigma`, `size_toExpr_sumRestrict_le` (`≤ 2^|S| |[[F]]|`),
  `card_lt_size_toExpr`, `size_termExpr_lt_toExpr`.
* Operation depths: `opDepth_termExpr` (`= 2`), `opDepthList_termExpr_le`.

## Why the operation depths are what they are

The expression `[[F]]` has operation depth `3` (terms: `2`). A change of enumeration and the
splitting of a sum (`toExpr_add`, `toExpr_sigma`, `toExpr_reindex`) need two more than the
terms plus one (`Cert.Derives.sum_perm`, `sum_append`: a line `(∑ es + a) + b`), that is `5`.
Taking a constant out of a sum (`toExpr_smul`) and the sum of negatives (`toExpr_neg`) need
four more than the terms (`Cert.Derives.sum_const_mul`, `sum_neg`): `6`. The product needs
the rectangular distributivity `Cert.Example.sum_mul_sum` (five more than the terms): `7`; the
product of two terms itself needs `4` (the interchange `(u · P) · (u' · P')` has the line
`((u · P) · u') · P'`). All of them are far below `Certified.certDepth = 16`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Cert

/-- Closes side goals on operation depths. -/
local macro "depth_tac" : tactic =>
  `(tactic| ((try simp only [Atom.depthList, Atom.depth, Expr.opDepth, Expr.opDepthList,
      Expr.opDepthList_append, List.map_append, List.map_cons, List.map_nil] at *); omega))

/-- Unfolds the sizes of the displayed judgements in a cost bound. -/
local macro "size_simp" : tactic =>
  `(tactic| simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
      Expr.size, Expr.sizeList, Expr.sizeList_append, List.length_append, List.length_cons,
      List.length_nil, List.length_map] at *)

/-! ## Enumerations of sums, products and dependent sums -/

namespace Certified

universe u

section Enum

variable {α β : Type*} [Fintype α] [FinEnum α] [Fintype β] [FinEnum β]

omit [Fintype α] in
/-- A list without repetition that contains every element is a permutation of the
enumeration. -/
@[blueprint "aux:certified-rep-perm-enum"
  (statement := /-- A list without repetition that contains every element of a finite type
    $\alpha$ is a permutation of $\mathrm{enum}(\alpha)$. -/)]
theorem perm_enum_of_nodup {l : List α} (hl : l.Nodup) (hmem : ∀ a, a ∈ l) :
    l.Perm (enum α) :=
  (List.perm_ext_iff_of_nodup hl (nodup_enum α)).2 fun a =>
    ⟨fun _ => mem_enum a, fun _ => hmem a⟩

omit [Fintype α] [Fintype β] in
/-- The image of an enumeration under a bijection is a permutation of the enumeration. -/
@[blueprint "aux:certified-rep-enum-equiv"
  (statement := /-- For a bijection $e\colon\alpha\to\beta$ of finite types, the list
    $e(\mathrm{enum}(\alpha))$ is a permutation of $\mathrm{enum}(\beta)$. -/)]
theorem enum_equiv_perm (e : α ≃ β) : ((enum α).map e).Perm (enum β) :=
  perm_enum_of_nodup ((nodup_enum α).map e.injective) fun b =>
    List.mem_map.2 ⟨e.symm b, mem_enum _, e.apply_symm_apply b⟩

/-- The enumeration of a disjoint union. -/
@[blueprint "aux:certified-rep-enum-sum"
  (statement := /-- $\mathrm{enum}(\alpha\sqcup\beta)$ is a permutation of the concatenation
    of $\mathrm{enum}(\alpha)$ and $\mathrm{enum}(\beta)$. -/)]
theorem enum_sum_perm (α β : Type*) [FinEnum α] [FinEnum β] :
    ((enum α).map Sum.inl ++ (enum β).map Sum.inr).Perm (enum (α ⊕ β)) := by
  refine perm_enum_of_nodup ?_ ?_
  · refine List.Nodup.append ((nodup_enum α).map Sum.inl_injective)
      ((nodup_enum β).map Sum.inr_injective) fun x hx hy => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, h⟩ := List.mem_map.1 hy
    cases h
  · rintro (a | b)
    · exact List.mem_append_left _ (List.mem_map_of_mem (mem_enum a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (mem_enum b))

/-- The enumeration of a product. -/
@[blueprint "aux:certified-rep-enum-prod"
  (statement := /-- $\mathrm{enum}(\alpha\times\beta)$ is a permutation of the list of the
    pairs $(a,b)$, $a\in\mathrm{enum}(\alpha)$, $b\in\mathrm{enum}(\beta)$, in the
    lexicographic order. -/)]
theorem enum_prod_perm (α β : Type*) [FinEnum α] [FinEnum β] :
    ((enum α).flatMap fun a => (enum β).map (Prod.mk a)).Perm (enum (α × β)) := by
  refine perm_enum_of_nodup ?_ ?_
  · rw [List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_enum β).map (Prod.mk_right_injective a), ?_⟩
    refine (nodup_enum α).imp fun {a a'} hne x hx hy => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', -, h⟩ := List.mem_map.1 hy
    exact hne (Prod.mk.inj h).1.symm
  · rintro ⟨a, b⟩
    exact List.mem_flatMap.2 ⟨a, mem_enum a, List.mem_map_of_mem (mem_enum b)⟩

/-- The enumeration of a dependent sum. -/
@[blueprint "aux:certified-rep-enum-sigma"
  (statement := /-- For a finite family $(\iota_k)_{k\in\kappa}$ of finite types,
    $\mathrm{enum}(\bigsqcup_k\iota_k)$ is a permutation of the list of the pairs $(k,i)$,
    $k\in\mathrm{enum}(\kappa)$, $i\in\mathrm{enum}(\iota_k)$. -/)]
theorem enum_sigma_perm {κ : Type*} (ι : κ → Type*) [FinEnum κ] [∀ k, FinEnum (ι k)] :
    ((enum κ).flatMap fun k => (enum (ι k)).map (Sigma.mk k)).Perm (enum (Σ k, ι k)) := by
  refine perm_enum_of_nodup ?_ ?_
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => (nodup_enum (ι k)).map sigma_mk_injective, ?_⟩
    refine (nodup_enum κ).imp fun {k k'} hne x hx hy => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i', -, h⟩ := List.mem_map.1 hy
    exact hne (congrArg Sigma.fst h).symm
  · rintro ⟨k, i⟩
    exact List.mem_flatMap.2 ⟨k, mem_enum k, List.mem_map_of_mem (mem_enum i)⟩

end Enum

/-! ## Sums over enumerations: reindexing, disjoint unions, products, dependent sums -/

section SumRules

variable {X : Type u} {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}

/-- The total size of a list indexed by an enumeration, as a sum over the type. -/
@[blueprint "aux:certified-rep-sizelist-enum"
  (statement := /-- $\sum_{a\in\mathrm{enum}(\alpha)}|f(a)|=\sum_{a\in\alpha}|f(a)|$. -/)]
theorem sizeList_map_enum {α : Type*} [Fintype α] [FinEnum α] (f : α → Expr X) :
    Expr.sizeList ((enum α).map f) = ∑ a, (f a).size := by
  rw [Expr.sizeList_eq_sum, List.map_map]
  exact sum_map_enum _

/-- A list of expressions of operation depth at most `d`. -/
@[blueprint "aux:certified-rep-opdepthlist-map"
  (statement := /-- If $\mathrm{od}(f(a))\le d$ for every entry $a$ of a list $l$, the list
    $(f(a))_{a\in l}$ has operation depth at most $d$. -/)]
theorem opDepthList_map_of_le {γ : Type*} (l : List γ) (f : γ → Expr X) {d : ℕ}
    (hd : ∀ a ∈ l, (f a).opDepth ≤ d) : Expr.opDepthList (l.map f) ≤ d :=
  Expr.opDepthList_le_iff.2 fun e he => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact hd a ha

/-- Pointwise comparison of the total sizes of two lists with the same index list. -/
@[blueprint "aux:certified-rep-sizelist-mono"
  (statement := /-- If $|f(a)|\le|g(a)|$ for every entry $a$ of a list $l$ then
    $\sum_{a\in l}|f(a)|\le\sum_{a\in l}|g(a)|$. -/)]
theorem sizeList_map_mono {γ : Type*} (l : List γ) (f g : γ → Expr X)
    (h : ∀ a ∈ l, (f a).size ≤ (g a).size) :
    Expr.sizeList (l.map f) ≤ Expr.sizeList (l.map g) := by
  rw [Expr.sizeList_eq_sum, Expr.sizeList_eq_sum, List.map_map, List.map_map]
  exact List.sum_le_sum fun a ha => h a ha

/-- The total size of a list of sums. -/
@[blueprint "aux:certified-rep-sizelist-map-sum"
  (statement := /-- For a list $l$ of $m$ indices and lists $g(k)$ of expressions:
    $\sum_{k\in l}|\sum(g(k))|=\sum_{k\in l}\sum_{e\in g(k)}|e|+m$. -/)]
theorem sizeList_map_sum {γ : Type*} (l : List γ) (g : γ → List (Expr X)) :
    Expr.sizeList (l.map fun k => Expr.sum (g k)) = Expr.sizeList (l.flatMap g) + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.flatMap_cons, Expr.sizeList, Expr.size,
      Expr.sizeList_append, List.length_cons, ih]
    omega

/-- **Change of enumeration**: the sums of a family over two lists that are permutations of
each other are equal. -/
@[blueprint "aux:certified-rep-sum-map-perm"
  (statement := /-- \emph{Change of enumeration.} Let $l_1$, $l_2$ be lists of indices that
    are permutations of each other, $n=|l_1|$, and $(f(a))_a$ expressions of operation depth
    $\le d$, $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 600(n+1)^2(\textstyle\sum_{a\in l_1}|f(a)|+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum(f(a))_{a\in l_1}=\sum(f(a))_{a\in l_2}.$$ -/)]
theorem sum_map_perm {γ : Type*} {l₁ l₂ : List γ} (hp : l₁.Perm l₂) (f : γ → Expr X) {d : ℕ}
    (hd : ∀ a ∈ l₁, (f a).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    Derives H c (600 * (l₁.length + 1) ^ 2 *
        (Expr.sizeList (l₁.map f) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.sum (l₁.map f)) (.sum (l₂.map f))]) := by
  have h := Derives.sum_perm (H := H) (c := c) (Γ := Γ) (hp.map f) hΓ
    (by have := opDepthList_map_of_le l₁ f hd; omega)
  rwa [List.length_map] at h

/-- **Reindexing along a bijection.** -/
@[blueprint "aux:certified-rep-sum-enum-equiv"
  (statement := /-- \emph{Reindexing a sum along a bijection.} Let $e\colon\alpha\to\beta$ be
    a bijection of finite types, $n=|\beta|$, and $(f(b))_{b\in\beta}$ expressions of
    operation depth $\le d$, $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 600(n+1)^2(\textstyle\sum_b|f(b)|+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum(f(e(a)))_{a\in\alpha}=\sum(f(b))_{b\in\beta}.$$ -/)]
theorem sum_enum_equiv {α β : Type*} [FinEnum α] [Fintype β] [FinEnum β] (e : α ≃ β)
    (f : β → Expr X)
    {d : ℕ} (hd : ∀ b, (f b).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    Derives H c (600 * (Fintype.card β + 1) ^ 2 *
        (Expr.sizeList ((enum β).map f) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.sum ((enum α).map fun a => f (e a))) (.sum ((enum β).map f))]) := by
  have hp : ((enum α).map fun a => f (e a)).Perm ((enum β).map f) := by
    have h := (enum_equiv_perm e).map f
    rw [List.map_map] at h
    exact h
  have h := Derives.sum_perm (H := H) (c := c) (Γ := Γ) hp hΓ
    (by have := opDepthList_map_of_le (enum α) (fun a => f (e a)) (fun a _ => hd (e a)); omega)
  rw [Lists.sizeList_perm hp, List.length_map, length_enum, Fintype.card_congr e] at h
  exact h

/-- **A sum over a disjoint union.** -/
@[blueprint "aux:certified-rep-sum-enum-sum"
  (statement := /-- \emph{A sum over a disjoint union.} Let $\alpha$, $\beta$ be finite
    types, $n=|\alpha|+|\beta|$, and $(f(x))_{x\in\alpha\sqcup\beta}$ expressions of operation
    depth $\le d$, $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 1100(n+1)^2(\textstyle\sum_x|f(x)|+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum(f(x))_{x\in\alpha\sqcup\beta}
      =\sum(f(a))_{a\in\alpha}+\sum(f(b))_{b\in\beta}.$$ -/)]
theorem sum_enum_sum {α β : Type*} [Fintype α] [FinEnum α] [Fintype β] [FinEnum β]
    (f : α ⊕ β → Expr X) {d : ℕ}
    (hd : ∀ x, (f x).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    Derives H c (1100 * (Fintype.card (α ⊕ β) + 1) ^ 2 *
        (Expr.sizeList ((enum (α ⊕ β)).map f) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.sum ((enum (α ⊕ β)).map f))
        (.add (.sum ((enum α).map fun a => f (.inl a)))
          (.sum ((enum β).map fun b => f (.inr b))))]) := by
  have hp : ((enum (α ⊕ β)).map f).Perm
      (((enum α).map fun a => f (.inl a)) ++ ((enum β).map fun b => f (.inr b))) := by
    have h := ((enum_sum_perm α β).map f).symm
    rw [List.map_append, List.map_map, List.map_map] at h
    exact h
  have hs := Lists.sizeList_perm hp
  rw [Expr.sizeList_append] at hs
  have hd0 := opDepthList_map_of_le (enum (α ⊕ β)) f fun x _ => hd x
  have hd1 := opDepthList_map_of_le (enum α) (fun a => f (.inl a)) fun a _ => hd _
  have hd2 := opDepthList_map_of_le (enum β) (fun b => f (.inr b)) fun b _ => hd _
  have p1 := Derives.sum_perm (H := H) (c := c) (Γ := Γ) hp hΓ (by omega)
  have p2 := Derives.sum_append (H := H) (c := c) (Γ := Γ) ((enum α).map fun a => f (.inl a))
    ((enum β).map fun b => f (.inr b)) hΓ (by omega)
  refine (Derives.eq_trans p1 p2).mono_cost ?_
  have hn : Fintype.card β ≤ Fintype.card (α ⊕ β) := by
    rw [Fintype.card_sum]
    omega
  simp only [List.length_map, length_enum, Expr.size, Expr.sizeList_append]
  rw [← hs]
  obtain ⟨M, hM⟩ : ∃ M, M = Expr.sizeList ((enum (α ⊕ β)).map f) + Atom.sizeList Γ + 4 :=
    ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (α ⊕ β) := ⟨_, rfl⟩
  rw [← hn'] at hn ⊢
  have h1 : (Fintype.card β + 1) * M ≤ (n + 1) ^ 2 * M :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have h2 : M ≤ (n + 1) ^ 2 * M := Nat.le_mul_of_pos_left _ (by positivity)
  nlinarith [h1, h2]

/-- A sum of sums whose flat list of entries is a permutation of a given list. -/
@[blueprint "aux:certified-rep-sum-flatmap-perm"
  (statement := /-- \emph{Flattening and reindexing.} Let $l$ be a list of $m$ indices,
    $g(k)$ ($k\in l$) lists of expressions, and $\mathbf b$ a list of $B$ expressions of
    operation depth $\le d$ that is a permutation of the concatenation of the lists $g(k)$;
    $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 1400(B+m+1)^2(\textstyle\sum_{e\in\mathbf b}|e|+m+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum\bigl(\sum(g(k))\bigr)_{k\in l}=\sum(\mathbf b).$$ -/)]
theorem sum_flatMap_perm {γ : Type*} (l : List γ) (g : γ → List (Expr X)) {bs : List (Expr X)}
    (hp : (l.flatMap g).Perm bs) {d : ℕ} (hd : ∀ e ∈ bs, e.opDepth ≤ d)
    (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    Derives H c (1400 * (bs.length + l.length + 1) ^ 2 *
        (Expr.sizeList bs + l.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.sum (l.map fun k => .sum (g k))) (.sum bs)]) := by
  have hd0 : Expr.opDepthList (l.flatMap g) ≤ d := by
    rw [Lists.opDepthList_perm hp]
    exact Expr.opDepthList_le_iff.2 hd
  have p1 := Derives.sum_flatMap (H := H) (c := c) (Γ := Γ) l g hΓ (by omega)
  have p2 := Derives.sum_perm (H := H) (c := c) (Γ := Γ) hp hΓ (by omega)
  refine (Derives.eq_trans p1 p2).mono_cost ?_
  have hs := sizeList_map_sum l g
  simp only [Expr.size]
  rw [hs, Lists.sizeList_perm hp, hp.length_eq]
  obtain ⟨M, hM⟩ : ∃ M, M = Expr.sizeList bs + l.length + Atom.sizeList Γ + 4 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = bs.length + l.length + 1 := ⟨_, rfl⟩
  rw [← hM, ← hP]
  have h1 : P * M ≤ P ^ 2 * M := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) P)
  have h2 : (bs.length + 1) ^ 2 * (Expr.sizeList bs + Atom.sizeList Γ + 4) ≤ P ^ 2 * M :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
  have h3 : M ≤ P ^ 2 * M := Nat.le_mul_of_pos_left _ (by rw [hP]; positivity)
  nlinarith [h1, h2, h3]

/-- **A double sum is the sum over the pairs.** -/
@[blueprint "aux:certified-rep-sum-enum-prod"
  (statement := /-- \emph{A double sum as a sum over pairs.} Let $\alpha$, $\beta$ be finite
    types, $m=|\alpha|$, $n=|\alpha|\,|\beta|$, and $(f(a,b))$ expressions of operation depth
    $\le d$, $c\ge d+3$. Then
    $$\mathsf{Cert}[c,\ 1400(n+m+1)^2(\textstyle\sum_{a,b}|f(a,b)|+m+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum\Bigl(\sum(f(a,b))_{b\in\beta}\Bigr)_{a\in\alpha}
      =\sum(f(p))_{p\in\alpha\times\beta}.$$ -/)]
theorem sum_enum_prod {α β : Type*} [Fintype α] [FinEnum α] [Fintype β] [FinEnum β]
    (f : α × β → Expr X) {d : ℕ}
    (hd : ∀ p, (f p).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    Derives H c (1400 * (Fintype.card (α × β) + Fintype.card α + 1) ^ 2 *
        (Expr.sizeList ((enum (α × β)).map f) + Fintype.card α + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.sum ((enum α).map fun a => .sum ((enum β).map fun b => f (a, b))))
        (.sum ((enum (α × β)).map f))]) := by
  have hp : ((enum α).flatMap fun a => (enum β).map fun b => f (a, b)).Perm
      ((enum (α × β)).map f) := by
    have h := (enum_prod_perm α β).map f
    rw [List.map_flatMap] at h
    simp only [List.map_map] at h
    exact h
  have h := sum_flatMap_perm (H := H) (c := c) (Γ := Γ) (enum α)
    (fun a => (enum β).map fun b => f (a, b)) hp
    (fun e he => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
      exact hd p) hΓ hc
  rw [List.length_map, length_enum, length_enum] at h
  exact h

/-- **A sum of sums is the sum over the dependent pairs.** -/
@[blueprint "aux:certified-rep-sum-enum-sigma"
  (statement := /-- \emph{A sum of sums as a sum over a disjoint union.} Let
    $(\iota_k)_{k\in\kappa}$ be a finite family of finite types, $m=|\kappa|$,
    $n=\sum_k|\iota_k|$, and $(f(k,i))$ expressions of operation depth $\le d$, $c\ge d+3$.
    Then
    $$\mathsf{Cert}[c,\ 1400(n+m+1)^2(\textstyle\sum_{k,i}|f(k,i)|+m+|\Gamma|+4)]\vdash
      \Gamma\Rightarrow\sum\Bigl(\sum(f(k,i))_{i\in\iota_k}\Bigr)_{k\in\kappa}
      =\sum(f(p))_{p\in\bigsqcup_k\iota_k}.$$ -/)]
theorem sum_enum_sigma {κ : Type*} {ι : κ → Type*} [Fintype κ] [FinEnum κ] [∀ k, Fintype (ι k)]
    [∀ k, FinEnum (ι k)]
    (f : (Σ k, ι k) → Expr X) {d : ℕ} (hd : ∀ p, (f p).opDepth ≤ d)
    (hΓ : Atom.depthList Γ ≤ c) (hc : d + 3 ≤ c) :
    Derives H c (1400 * (Fintype.card (Σ k, ι k) + Fintype.card κ + 1) ^ 2 *
        (Expr.sizeList ((enum (Σ k, ι k)).map f) + Fintype.card κ + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.sum ((enum κ).map fun k => .sum ((enum (ι k)).map fun i => f ⟨k, i⟩)))
        (.sum ((enum (Σ k, ι k)).map f))]) := by
  have hp : ((enum κ).flatMap fun k => (enum (ι k)).map fun i => f ⟨k, i⟩).Perm
      ((enum (Σ k, ι k)).map f) := by
    have h := (enum_sigma_perm ι).map f
    rw [List.map_flatMap] at h
    simp only [List.map_map] at h
    exact h
  have h := sum_flatMap_perm (H := H) (c := c) (Γ := Γ) (enum κ)
    (fun k => (enum (ι k)).map fun i => f ⟨k, i⟩) hp
    (fun e he => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
      exact hd p) hΓ hc
  rw [List.length_map, length_enum, length_enum] at h
  exact h

/-- The cost of a list of truth-table axioms on the variables of tables. -/
@[blueprint "aux:certified-rep-sum-tt-cost"
  (statement := /-- Let $l$ be a list of indices and, for $j\in l$, $q_j$ a number with
    $2^{q_j}\le|t_j|$ for an expression $t_j$, and $s_j\le S$. Then
    $\sum_{j\in l}2^{q_j}s_j\le\bigl(\sum_{j\in l}|t_j|\bigr)\,S$. (The cost of one truth-table
    axiom per table of a product is at most the total size of the tables times the largest
    weight.) -/)]
theorem sum_tt_cost_le {γ : Type*} (l : List γ) (q s : γ → ℕ) (t : γ → Expr X) (S : ℕ)
    (hq : ∀ j ∈ l, 2 ^ q j ≤ (t j).size) (hs : ∀ j ∈ l, s j ≤ S) :
    (l.map fun j => 2 ^ q j * s j).sum ≤ Expr.sizeList (l.map t) * S := by
  induction l with
  | nil => simp [Expr.sizeList]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Expr.sizeList, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hq a (by simp)) (hs a (by simp)))
      (ih (fun j hj => hq j (by simp [hj])) fun j hj => hs j (by simp [hj]))

/-- The number of binary digits of a product. -/
@[blueprint "aux:certified-rep-natabs-size-mul"
  (statement := /-- $\beta(|ab|)\le\beta(|a|)+\beta(|b|)$ for integers $a$, $b$ ($\beta$ the
    number of binary digits). -/)]
theorem natAbs_size_mul_le (a b : ℤ) :
    (a * b).natAbs.size ≤ a.natAbs.size + b.natAbs.size := by
  rw [Nat.size_le, Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)

/-- The width of the product of two truth tables. -/
@[blueprint "aux:certified-rep-tabwidth-mul"
  (statement := /-- The width of the entrywise product of two truth tables on $q$ variables
    is at most the sum of their widths. -/)]
theorem tabWidth_mul_le (q : ℕ) (f g : List Bool → ℤ) :
    Expr.tabWidth q (fun a => f a * g a) ≤ Expr.tabWidth q f + Expr.tabWidth q g := by
  unfold Expr.tabWidth
  refine Finset.sup_le fun a _ => (natAbs_size_mul_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun a : Fin q → Bool => (f (List.ofFn a)).natAbs.size)
      (Finset.mem_univ a)
  · exact Finset.le_sup (f := fun a : Fin q → Bool => (g (List.ofFn a)).natAbs.size)
      (Finset.mem_univ a)

/-- Pointwise comparison of the total size of a list with the sum of two others. -/
@[blueprint "aux:certified-rep-sizelist-le-add"
  (statement := /-- If $|f(j)|\le|a(j)|+|b(j)|$ for every entry $j$ of a list $l$ then
    $\sum_{j\in l}|f(j)|\le\sum_{j\in l}|a(j)|+\sum_{j\in l}|b(j)|$. -/)]
theorem sizeList_map_le_add {γ : Type*} (l : List γ) (f a b : γ → Expr X)
    (h : ∀ j ∈ l, (f j).size ≤ (a j).size + (b j).size) :
    Expr.sizeList (l.map f) ≤ Expr.sizeList (l.map a) + Expr.sizeList (l.map b) := by
  induction l with
  | nil => simp [Expr.sizeList]
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun j hj => h j (by simp [hj])
    simp only [List.map_cons, Expr.sizeList]
    omega

/-- The interchange law `(a b)(d e) = (a d)(b e)`. -/
@[blueprint "aux:certified-rep-medial"
  (statement := /-- \emph{Interchange.} For expressions $a,b,d,e$ of operation depth $\le r$
    and $c\ge r+3$:
    $$\mathsf{Cert}[c,\ 280(|a|+|b|+|d|+|e|+|\Gamma|+4)]\vdash\Gamma\Rightarrow
      (a\cdot b)\cdot(d\cdot e)=(a\cdot d)\cdot(b\cdot e).$$
    (Associativity twice and one transposition; the line $((a\cdot b)\cdot d)\cdot e$ has
    operation depth $r+3$.) -/)]
theorem mul_mul_mul_comm_cert (a b d e : Expr X) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (max a.opDepth b.opDepth) (max d.opDepth e.opDepth) + 3 ≤ c) :
    Derives H c (280 * (a.size + b.size + d.size + e.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.mul (.mul a b) (.mul d e)) (.mul (.mul a d) (.mul b e))]) := by
  have s1 := Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc (.mul a b) d e) rfl rfl hΓ
    (by depth_tac)
  have s2 := Lists.op_right_comm (H := H) (c := c) (Γ := Γ) .times a b d hΓ (by omega)
  simp only [Lists.Kind.op] at s2
  have s3 := Derives.congr_mul s2 (Derives.eq_refl (H := H) (c := c) (Γ := Γ) e hΓ (by omega))
    (by depth_tac)
  have s4 := Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc (.mul a d) b e) rfl rfl hΓ
    (by depth_tac)
  refine (Derives.eq_trans (Derives.eq_symm s1) (Derives.eq_trans s3 s4)).mono_cost ?_
  size_simp
  omega

end SumRules

end Certified

/-! ## Block-product representations: syntactic identities, sizes, operation depths -/

namespace BlockProduct

open Certified

universe u

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L}
    {ι κ : Type*}

/-! ### Syntactic identities -/

omit [Fintype X] in
@[blueprint "aux:certified-rep-term-add-inl"
  (statement := /-- The expression of a term of $F+G$ that comes from $F$ is the expression
    of that term of $F$ (syntactically). -/)]
theorem termExpr_add_inl (F : BlockProduct blk ι) (G : BlockProduct blk κ) (i : ι) :
    (F.add G).termExpr (Sum.inl i) = F.termExpr i := rfl

omit [Fintype X] in
@[blueprint "aux:certified-rep-term-add-inr"
  (statement := /-- The expression of a term of $F+G$ that comes from $G$ is the expression
    of that term of $G$ (syntactically). -/)]
theorem termExpr_add_inr (F : BlockProduct blk ι) (G : BlockProduct blk κ) (i : κ) :
    (F.add G).termExpr (Sum.inr i) = G.termExpr i := rfl

omit [Fintype X] in
@[blueprint "aux:certified-rep-term-sigma"
  (statement := /-- The expression of the term $(k,i)$ of $\sum_kF_k$ is the expression of
    the term $i$ of $F_k$ (syntactically). -/)]
theorem termExpr_sigma {κ : Type*} {ι : κ → Type*} (F : (k : κ) → BlockProduct blk (ι k))
    (k : κ) (i : ι k) : (sigma F).termExpr ⟨k, i⟩ = (F k).termExpr i := rfl

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-rep-restrict-smul"
  (statement := /-- $(k\cdot F)^\rho=k\cdot F^\rho$ as representations. -/)]
theorem restrict_smul (k : ℤ) (F : BlockProduct blk ι) (ρ : X → Option Bool) :
    (smul k F).restrict ρ = smul k (F.restrict ρ) := rfl

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-rep-restrict-neg"
  (statement := /-- $(-F)^\rho=-F^\rho$ as representations. -/)]
theorem restrict_neg (F : BlockProduct blk ι) (ρ : X → Option Bool) :
    F.neg.restrict ρ = (F.restrict ρ).neg := rfl

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-rep-restrict-add"
  (statement := /-- $(F+G)^\rho=F^\rho+G^\rho$ as representations. -/)]
theorem restrict_add (F : BlockProduct blk ι) (G : BlockProduct blk κ) (ρ : X → Option Bool) :
    (F.add G).restrict ρ = (F.restrict ρ).add (G.restrict ρ) := by
  simp only [restrict, add]
  congr 1
  funext i j a
  cases i <;> rfl

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-rep-restrict-sub"
  (statement := /-- $(F-G)^\rho=F^\rho-G^\rho$ as representations. -/)]
theorem restrict_sub (F : BlockProduct blk ι) (G : BlockProduct blk κ) (ρ : X → Option Bool) :
    (F.sub G).restrict ρ = (F.restrict ρ).sub (G.restrict ρ) := by
  rw [sub, restrict_add, restrict_neg]
  rfl

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-rep-restrict-mul"
  (statement := /-- $(F\cdot G)^\rho=F^\rho\cdot G^\rho$ as representations. -/)]
theorem restrict_mul (F : BlockProduct blk ι) (G : BlockProduct blk κ) (ρ : X → Option Bool) :
    (F.mul G).restrict ρ = (F.restrict ρ).mul (G.restrict ρ) := rfl

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-rep-restrict-sigma"
  (statement := /-- $(\sum_kF_k)^\rho=\sum_kF_k^\rho$ as representations. -/)]
theorem restrict_sigma {κ : Type*} {ι : κ → Type*} (F : (k : κ) → BlockProduct blk (ι k))
    (ρ : X → Option Bool) : (sigma F).restrict ρ = sigma fun k => (F k).restrict ρ := rfl

omit [Fintype X] in
/-- The table terms of a representation tabulated from block-local functions. -/
@[blueprint "aux:certified-rep-tab-of-fun"
  (statement := /-- If every $\varphi_{ij}$ only depends on the variables of the block $j$,
    the table term of the factor $(i,j)$ of the representation tabulated from the functions
    $\varphi_{ij}$ is the table term $\mathrm{Tab}_{\varphi_{ij}}(X_j)$ (syntactically). -/)]
theorem tabExpr_ofFun (u : ι → ℤ) (φ : ι → Fin L → (X → Bool) → ℤ)
    (hφ : ∀ i j (x y : X → Bool), (∀ v, blk v = j → x v = y v) → φ i j x = φ i j y)
    (i : ι) (j : Fin L) :
    (ofFun blk u φ).tabExpr i j = tabOf (Layout.blockVars blk j) (φ i j) := by
  simp only [tabExpr, tabOf, ofFun]
  congr 1
  funext a
  exact hφ i j _ _ fun v hv => by simp [Layout.extend, Layout.restr, hv]

/-! ### Operation depths -/

omit [Fintype X] in
@[blueprint "aux:certified-rep-opdepth-tabs"
  (statement := /-- A list of table terms of a representation has operation depth $0$. -/)]
theorem opDepthList_tabExpr (F : BlockProduct blk ι) (i : ι) (l : List (Fin L)) :
    Expr.opDepthList (l.map fun j => F.tabExpr i j) = 0 :=
  Nat.le_zero.1 (opDepthList_map_of_le l _ fun _ _ => le_of_eq rfl)

omit [Fintype X] in
@[blueprint "aux:certified-rep-opdepth-term"
  (statement := /-- The expression of a term of a representation has operation depth
    exactly $2$. -/)]
theorem opDepth_termExpr (F : BlockProduct blk ι) (i : ι) : (F.termExpr i).opDepth = 2 := by
  simp only [termExpr, Expr.opDepth, opDepthList_tabExpr]
  rfl

omit [Fintype X] in
@[blueprint "aux:certified-rep-opdepth-terms"
  (statement := /-- A list of expressions of terms of a representation has operation depth
    at most $2$. -/)]
theorem opDepthList_termExpr_le (F : BlockProduct blk ι) (l : List ι) :
    Expr.opDepthList (l.map F.termExpr) ≤ 2 :=
  opDepthList_map_of_le l _ fun i _ => le_of_eq (F.opDepth_termExpr i)

/-! ### Sizes -/

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-tab"
  (statement := /-- A table term of a representation on a block of $q$ variables has size at
    least $2\cdot2^q$. -/)]
theorem two_pow_le_size_tabExpr (F : BlockProduct blk ι) (i : ι) (j : Fin L) :
    2 * 2 ^ (Layout.blockVars blk j).length ≤ (F.tabExpr i j).size := by
  simp only [tabExpr, tabOf, Expr.size]
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [Fintype X] in
/-- Every entry of a table of a representation is displayed in its table term. -/
@[blueprint "aux:certified-rep-tab-entry-width"
  (statement := /-- Every entry $f_{ij}(b)$, $b\in\{0,1\}^{X_j}$, of a table of a
    representation has at most as many binary digits as the width of the truth table of the
    table term $\mathrm{Tab}_{f_{ij}}(X_j)$ (the list of the variables of the block contains
    every variable of the block). -/)]
theorem natAbs_size_tab_le (F : BlockProduct blk ι) (i : ι) (j : Fin L)
    (b : {v : X // blk v = j} → Bool) :
    (F.tab i j b).natAbs.size ≤ Expr.tabWidth (Layout.blockVars blk j).length
      (fun a => F.tab i j (Layout.restr blk j (assignOf (Layout.blockVars blk j) a))) := by
  have h := Literals.natAbs_size_le_tabWidth
    (fun a => F.tab i j (Layout.restr blk j (assignOf (Layout.blockVars blk j) a)))
    ((Layout.blockVars blk j).map (Layout.extend blk j b))
  rw [List.length_map] at h
  have e : Layout.restr blk j (assignOf (Layout.blockVars blk j)
      ((Layout.blockVars blk j).map (Layout.extend blk j b))) = b := by
    funext v
    change assignOf (Layout.blockVars blk j)
      ((Layout.blockVars blk j).map (Layout.extend blk j b)) v.1 = b v
    rw [assignOf_map _ _ ((Layout.mem_blockVars blk j v.1).2 v.2)]
    exact congrFun (Layout.restr_extend blk j b) v
  simp only [e] at h
  exact h

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-tab-restrict"
  (statement := /-- The table terms of a restricted representation are not larger than
    those of the representation. -/)]
theorem size_tabExpr_restrict_le (F : BlockProduct blk ι) (ρ : X → Option Bool) (i : ι)
    (j : Fin L) : ((F.restrict ρ).tabExpr i j).size ≤ (F.tabExpr i j).size := by
  simp only [tabExpr, tabOf, Expr.size]
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 2)
  unfold Expr.tabWidth
  exact Finset.sup_le fun a _ => natAbs_size_tab_le F i j _

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-term"
  (statement := /-- $|T_i|=\beta(|u_i|)+\sum_j|\mathrm{Tab}_{f_{ij}}(X_j)|+4$ for the
    expression $T_i$ of a term of a representation. -/)]
theorem size_termExpr (F : BlockProduct blk ι) (i : ι) :
    (F.termExpr i).size = (F.coeff i).natAbs.size +
      Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) + 4 := by
  simp only [termExpr, Expr.size]
  omega

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-term-blocks"
  (statement := /-- The expression of a term of a representation with $L$ blocks has size at
    least $L+4$. -/)]
theorem length_add_le_size_termExpr (F : BlockProduct blk ι) (i : ι) :
    L + 4 ≤ (F.termExpr i).size := by
  have h := Expr.length_le_sizeList ((List.finRange L).map fun j => F.tabExpr i j)
  rw [List.length_map, List.length_finRange] at h
  rw [size_termExpr]
  omega

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-term-restrict"
  (statement := /-- The expression of a term of a restricted representation is not larger
    than that of the representation. -/)]
theorem size_termExpr_restrict_le (F : BlockProduct blk ι) (ρ : X → Option Bool) (i : ι) :
    ((F.restrict ρ).termExpr i).size ≤ (F.termExpr i).size := by
  rw [size_termExpr, size_termExpr]
  have h := sizeList_map_mono (List.finRange L) (fun j => (F.restrict ρ).tabExpr i j)
    (fun j => F.tabExpr i j) fun j _ => size_tabExpr_restrict_le F ρ i j
  have hc : (F.restrict ρ).coeff i = F.coeff i := rfl
  rw [hc]
  omega

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-term-smul"
  (statement := /-- The expression of a term of $k\cdot F$ is larger than that of $F$ by at
    most the number of binary digits of $|k|$. -/)]
theorem size_termExpr_smul_le (k : ℤ) (F : BlockProduct blk ι) (i : ι) :
    ((smul k F).termExpr i).size ≤ (F.termExpr i).size + k.natAbs.size := by
  rw [size_termExpr, size_termExpr]
  have h := natAbs_size_mul_le k (F.coeff i)
  have e : (smul k F).coeff i = k * F.coeff i := rfl
  have e' : (fun j => (smul k F).tabExpr i j) = fun j => F.tabExpr i j := rfl
  rw [e, e']
  omega

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-term-neg"
  (statement := /-- The expression of a term of $-F$ has the size of that of $F$. -/)]
theorem size_termExpr_neg (F : BlockProduct blk ι) (i : ι) :
    (F.neg.termExpr i).size = (F.termExpr i).size := by
  rw [size_termExpr, size_termExpr]
  have e : F.neg.coeff i = -1 * F.coeff i := rfl
  have e' : (fun j => F.neg.tabExpr i j) = fun j => F.tabExpr i j := rfl
  have e'' : (-1 * F.coeff i).natAbs = (F.coeff i).natAbs := by simp
  rw [e, e', e'']

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-tab-mul"
  (statement := /-- The table term of a factor of $F\cdot G$ is at most as large as the two
    table terms of the factors together. -/)]
theorem size_tabExpr_mul_le (F : BlockProduct blk ι) (G : BlockProduct blk κ) (p : ι × κ)
    (j : Fin L) :
    ((F.mul G).tabExpr p j).size ≤ (F.tabExpr p.1 j).size + (G.tabExpr p.2 j).size := by
  simp only [tabExpr, tabOf, Expr.size]
  have h : Expr.tabWidth (Layout.blockVars blk j).length (fun a => (F.mul G).tab p j
      (Layout.restr blk j (assignOf (Layout.blockVars blk j) a))) ≤ _ :=
    tabWidth_mul_le _
      (fun a => F.tab p.1 j (Layout.restr blk j (assignOf (Layout.blockVars blk j) a)))
      (fun a => G.tab p.2 j (Layout.restr blk j (assignOf (Layout.blockVars blk j) a)))
  have h' := Nat.mul_le_mul_left (2 ^ (Layout.blockVars blk j).length) (Nat.add_le_add_right h 2)
  nlinarith [h', Nat.zero_le (2 ^ (Layout.blockVars blk j).length)]

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-term-mul"
  (statement := /-- The expression of the term $(i,i')$ of $F\cdot G$ is at most as large as
    the expressions of the terms $i$ of $F$ and $i'$ of $G$ together. -/)]
theorem size_termExpr_mul_le (F : BlockProduct blk ι) (G : BlockProduct blk κ) (p : ι × κ) :
    ((F.mul G).termExpr p).size ≤ (F.termExpr p.1).size + (G.termExpr p.2).size := by
  rw [size_termExpr, size_termExpr, size_termExpr]
  have h1 := natAbs_size_mul_le (F.coeff p.1) (G.coeff p.2)
  have h2 := sizeList_map_le_add (List.finRange L) (fun j => (F.mul G).tabExpr p j)
    (fun j => F.tabExpr p.1 j) (fun j => G.tabExpr p.2 j) fun j _ => size_tabExpr_mul_le F G p j
  have e : (F.mul G).coeff p = F.coeff p.1 * G.coeff p.2 := rfl
  rw [e]
  omega

section Fintype

variable [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-expr"
  (statement := /-- $|[\![F]\!]|=\sum_i|T_i|+1$. -/)]
theorem size_toExpr (F : BlockProduct blk ι) :
    F.toExpr.size = Expr.sizeList ((enum ι).map F.termExpr) + 1 := rfl

omit [Fintype X] in
@[blueprint "aux:certified-rep-card-lt-size"
  (statement := /-- The number of terms of a representation is less than the size of its
    expression. -/)]
theorem card_lt_size_toExpr (F : BlockProduct blk ι) : Fintype.card ι < F.toExpr.size := by
  have h := Expr.length_le_sizeList ((enum ι).map F.termExpr)
  rw [List.length_map, length_enum] at h
  rw [size_toExpr]
  omega

omit [Fintype X] in
@[blueprint "aux:certified-rep-size-term-lt"
  (statement := /-- The expression of a term of a representation is smaller than the
    expression of the representation. -/)]
theorem size_termExpr_lt_toExpr (F : BlockProduct blk ι) (i : ι) :
    (F.termExpr i).size < F.toExpr.size := by
  have h := Expr.size_le_sizeList (List.mem_map_of_mem (f := F.termExpr) (mem_enum i))
  rw [size_toExpr]
  omega

omit [Fintype X] in
/-- The expression of a restricted representation is not larger than the expression of the
representation. -/
@[blueprint "aux:certified-rep-size-expr-restrict"
  (statement := /-- $|[\![F^\rho]\!]|\le|[\![F]\!]|$. -/)]
theorem size_toExpr_restrict_le (F : BlockProduct blk ι) (ρ : X → Option Bool) :
    (F.restrict ρ).toExpr.size ≤ F.toExpr.size := by
  rw [size_toExpr, size_toExpr]
  exact Nat.add_le_add_right
    (sizeList_map_mono _ _ _ fun i _ => size_termExpr_restrict_le F ρ i) 1

omit [Fintype X] in
/-- The size of the expression of a sum of two representations. -/
@[blueprint "aux:certified-rep-size-expr-add"
  (statement := /-- $|[\![F+G]\!]|+1=|[\![F]\!]|+|[\![G]\!]|$. -/)]
theorem size_toExpr_add (F : BlockProduct blk ι) (G : BlockProduct blk κ) :
    (F.add G).toExpr.size + 1 = F.toExpr.size + G.toExpr.size := by
  simp only [size_toExpr, sizeList_map_enum, Fintype.sum_sum_type, termExpr_add_inl,
    termExpr_add_inr]
  omega

omit [Fintype X] in
/-- The size of the expression of the negative of a representation. -/
@[blueprint "aux:certified-rep-size-expr-neg"
  (statement := /-- $|[\![-F]\!]|=|[\![F]\!]|$. -/)]
theorem size_toExpr_neg (F : BlockProduct blk ι) : F.neg.toExpr.size = F.toExpr.size := by
  simp only [size_toExpr, sizeList_map_enum, size_termExpr_neg]

omit [Fintype X] in
/-- The size of the expression of a difference of two representations. -/
@[blueprint "aux:certified-rep-size-expr-sub"
  (statement := /-- $|[\![F-G]\!]|+1=|[\![F]\!]|+|[\![G]\!]|$. -/)]
theorem size_toExpr_sub (F : BlockProduct blk ι) (G : BlockProduct blk κ) :
    (F.sub G).toExpr.size + 1 = F.toExpr.size + G.toExpr.size := by
  rw [sub, size_toExpr_add, size_toExpr_neg]

omit [Fintype X] in
/-- The size of the expression of a scalar multiple of a representation. -/
@[blueprint "aux:certified-rep-size-expr-smul"
  (statement := /-- $|[\![k\cdot F]\!]|\le|[\![F]\!]|+s\,\beta(|k|)$ for a representation
    with $s$ terms. -/)]
theorem size_toExpr_smul_le (k : ℤ) (F : BlockProduct blk ι) :
    (smul k F).toExpr.size ≤ F.toExpr.size + Fintype.card ι * k.natAbs.size := by
  simp only [size_toExpr, sizeList_map_enum]
  have h : ∑ i, ((smul k F).termExpr i).size ≤ ∑ i, ((F.termExpr i).size + k.natAbs.size) :=
    Finset.sum_le_sum fun i _ => size_termExpr_smul_le k F i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

omit [Fintype X] in
/-- The total size of the terms of a product of two representations. -/
@[blueprint "aux:certified-rep-sizelist-term-mul"
  (statement := /-- For representations $F$ with $s$ terms $T_i$ and $G$ with $s'$ terms
    $T'_{i'}$, the terms of $F\cdot G$ have total size at most
    $s'\sum_i|T_i|+s\sum_{i'}|T'_{i'}|$. -/)]
theorem sizeList_termExpr_mul_le (F : BlockProduct blk ι) (G : BlockProduct blk κ) :
    Expr.sizeList ((enum (ι × κ)).map (F.mul G).termExpr) ≤
      Fintype.card κ * Expr.sizeList ((enum ι).map F.termExpr) +
        Fintype.card ι * Expr.sizeList ((enum κ).map G.termExpr) := by
  simp only [sizeList_map_enum]
  calc ∑ p, ((F.mul G).termExpr p).size
      ≤ ∑ p : ι × κ, ((F.termExpr p.1).size + (G.termExpr p.2).size) :=
        Finset.sum_le_sum fun p _ => size_termExpr_mul_le F G p
    _ = ∑ i, ∑ i', ((F.termExpr i).size + (G.termExpr i').size) := Fintype.sum_prod_type _
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Finset.mul_sum]

omit [Fintype X] in
/-- The size of the expression of a product of two representations. -/
@[blueprint "aux:certified-rep-size-expr-mul"
  (statement := /-- $|[\![F\cdot G]\!]|\le2\,|[\![F]\!]|\,|[\![G]\!]|$. -/)]
theorem size_toExpr_mul_le (F : BlockProduct blk ι) (G : BlockProduct blk κ) :
    (F.mul G).toExpr.size ≤ 2 * F.toExpr.size * G.toExpr.size := by
  have h := sizeList_termExpr_mul_le F G
  have hn := F.card_lt_size_toExpr
  have hm := G.card_lt_size_toExpr
  rw [size_toExpr] at hn hm ⊢
  rw [size_toExpr, size_toExpr]
  generalize Expr.sizeList ((enum (ι × κ)).map (F.mul G).termExpr) = P at *
  generalize Expr.sizeList ((enum ι).map F.termExpr) = a at *
  generalize Expr.sizeList ((enum κ).map G.termExpr) = b at *
  have h1 : Fintype.card κ * a ≤ b * a := Nat.mul_le_mul_right _ (by omega)
  have h2 : Fintype.card ι * b ≤ a * b := Nat.mul_le_mul_right _ (by omega)
  nlinarith [h1, h2]

omit [Fintype X] in
/-- The total size of the expressions of a family of representations. -/
@[blueprint "aux:certified-rep-size-expr-sigma"
  (statement := /-- $\sum_{k\in\kappa}|[\![F_k]\!]|+1=|[\![\sum_kF_k]\!]|+|\kappa|$. -/)]
theorem size_toExpr_sigma {κ : Type*} {ι : κ → Type*} [Fintype κ] [FinEnum κ] [∀ k, Fintype (ι k)]
    [∀ k, FinEnum (ι k)]
    (F : (k : κ) → BlockProduct blk (ι k)) :
    Expr.sizeList ((enum κ).map fun k => (F k).toExpr) + 1 =
      (sigma F).toExpr.size + Fintype.card κ := by
  simp only [size_toExpr, sizeList_map_enum, Fintype.sum_sigma, termExpr_sigma,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

omit [Fintype X] [FinEnum X] in
/-- The number of the assignments of a finite set of variables. -/
@[blueprint "aux:certified-rep-card-assign"
  (statement := /-- A finite set $S$ of variables has $2^{|S|}$ assignments. -/)]
theorem card_assign (S : Finset X) : Fintype.card (S → Bool) = 2 ^ S.card := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

omit [Fintype X] in
/-- The size of the expression of the sum of the restrictions of a representation. -/
@[blueprint "aux:certified-rep-size-expr-sum-restrict"
  (statement := /-- $|[\![\sum_{a\in\{0,1\}^S}F^{S\mapsto a}]\!]|\le2^{|S|}\,|[\![F]\!]|$. -/)]
theorem size_toExpr_sumRestrict_le (F : BlockProduct blk ι) (S : Finset X) :
    (F.sumRestrict S).toExpr.size ≤ 2 ^ S.card * F.toExpr.size := by
  have h := size_toExpr_sigma fun a : S → Bool => F.restrict (Layout.fix S a)
  have h' := Certified.sizeList_map_le (enum (S → Bool))
    (fun a => (F.restrict (Layout.fix S a)).toExpr) F.toExpr.size
    fun a _ => size_toExpr_restrict_le F _
  rw [length_enum, card_assign] at h'
  rw [card_assign] at h
  have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  change _ + 1 = (F.sumRestrict S).toExpr.size + _ at h
  omega

end Fintype

/-! ## The rules of the representation algebra -/

section Rules

variable {H : Set (Judgement X)} {c : ℕ} {Γ : List (Atom X)}

/-! ### Restriction -/

omit [Fintype X] in
/-- The restriction of the expression of a term is the expression of the term of the
restricted representation. -/
@[blueprint "aux:certified-rep-term-restrict"
  (statement := /-- \emph{Restriction of a term.} For a term $i$ of a representation $F$, a
    partial assignment $\rho$ and $c\ge2$, with $T_i$ the expression of the term:
    $$\mathsf{Cert}[c,\ 25(|T_i|+|\Gamma|)^2]\vdash\Gamma\Rightarrow
      T_i^{\rho}=T_i(F^\rho).$$
    One truth-table axiom per block (the two tables on the block $X_j$ have the same
    entries), congruence of the product. -/)]
theorem termExpr_restrict (F : BlockProduct blk ι) (ρ : X → Option Bool) (i : ι)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 2 ≤ c) :
    Derives H c (25 * ((F.termExpr i).size + Atom.sizeList Γ) ^ 2)
      (Γ ⟹ᶜ [.eq ((F.termExpr i).restrict ρ) ((F.restrict ρ).termExpr i)]) := by
  have e1 : (F.termExpr i).restrict ρ = .mul (.const (F.coeff i))
      (.prod ((List.finRange L).map fun j => (F.tabExpr i j).restrict ρ)) := by
    simp only [termExpr, Expr.restrict, Expr.restrictList_eq_map, List.map_map]
    rfl
  have e2 : (F.restrict ρ).termExpr i = .mul (.const (F.coeff i))
      (.prod ((List.finRange L).map fun j => (F.restrict ρ).tabExpr i j)) := rfl
  rw [e1, e2]
  have hda : Expr.opDepthList ((List.finRange L).map fun j => (F.tabExpr i j).restrict ρ)
      = 0 := Nat.le_zero.1 (opDepthList_map_of_le _ _ fun _ _ => le_of_eq rfl)
  have hdb := (F.restrict ρ).opDepthList_tabExpr i (List.finRange L)
  have q1 := Example.prod_congr_tt (H := H) (c := c) (List.finRange L) (Layout.blockVars blk)
    (fun j => (F.tabExpr i j).restrict ρ) (fun j => (F.restrict ρ).tabExpr i j)
    (fun j _ => List.Subset.refl _) (fun j _ => List.Subset.refl _)
    (fun j _ σ => by
      rw [Expr.eval_restrict, eval_tabExpr, eval_tabExpr]
      rfl)
    (by rw [hda, hdb]; omega)
  have q2 := Derives.congr_mul (Derives.eq_refl (H := H) (c := c) (Γ := [])
    (Expr.const (F.coeff i)) (Example.depthList_nil_le c) (Nat.zero_le c)) q1
    (by simp only [Expr.opDepth, hda, hdb]; omega)
  refine (Lists.weaken q2 hΓ).mono_cost ?_
  have hT := F.size_termExpr i
  have hL := Expr.length_le_sizeList ((List.finRange L).map fun j => F.tabExpr i j)
  rw [List.length_map] at hL
  have hA := sizeList_map_mono (List.finRange L) (fun j => (F.tabExpr i j).restrict ρ)
    (fun j => F.tabExpr i j) fun j _ => Literals.size_restrict_le ρ _
  have hB := sizeList_map_mono (List.finRange L) (fun j => (F.restrict ρ).tabExpr i j)
    (fun j => F.tabExpr i j) fun j _ => size_tabExpr_restrict_le F ρ i j
  have hS := sum_tt_cost_le (List.finRange L) (fun j => (Layout.blockVars blk j).length)
    (fun j => ((F.tabExpr i j).restrict ρ).size + ((F.restrict ρ).tabExpr i j).size + 2)
    (fun j => F.tabExpr i j)
    (2 * Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) + 2)
    (fun j _ => by have := F.two_pow_le_size_tabExpr i j; omega)
    (fun j hj => by
      have h1 := Literals.size_restrict_le ρ (F.tabExpr i j)
      have h2 := size_tabExpr_restrict_le F ρ i j
      have h3 := Expr.size_le_sizeList (List.mem_map_of_mem (f := fun j => F.tabExpr i j) hj)
      omega)
  size_simp
  generalize Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) = T at *
  generalize Expr.sizeList ((List.finRange L).map fun j => (F.tabExpr i j).restrict ρ) = A at *
  generalize Expr.sizeList ((List.finRange L).map fun j => (F.restrict ρ).tabExpr i j) = B at *
  generalize (List.map (fun j => 2 ^ (Layout.blockVars blk j).length *
    (((F.tabExpr i j).restrict ρ).size + ((F.restrict ρ).tabExpr i j).size + 2))
    (List.finRange L)).sum = S at *
  generalize (F.coeff i).natAbs.size = u at *
  generalize Atom.sizeList Γ = g at *
  generalize (List.finRange L).length = n at *
  rw [hT]
  have h2 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * T + 2 by omega)
    (show 2 * (A + B) + n + 4 ≤ 5 * T + 4 by omega)
  nlinarith [h2, hS, Nat.zero_le (u * T), Nat.zero_le (T * g), Nat.zero_le (u * g),
    Nat.zero_le (u * u), Nat.zero_le (g * g)]

omit [Fintype X] in
/-- **Restricted representations are substituted formulas** (`lem:tablerestrict`, syntactic
form, with an explicit cost and under a context). -/
@[blueprint "aux:certified-rep-restrict"
  (statement := /-- \textbf{Restriction of a representation, syntactic form.} For a
    representation $F$, a partial assignment $\rho$ and $c\ge3$:
    $$\mathsf{Cert}[c,\ 40(|[\![F]\!]|+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![F]\!]^{\rho}=[\![F^\rho]\!].$$
    The two expressions differ only in the tables, which have the same entries: one
    truth-table axiom per table, then congruence. No operation depth is added
    ($\mathrm{od}([\![F]\!])\le3$). -/)]
theorem toExpr_restrict [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (ρ : X → Option Bool)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 3 ≤ c) :
    Derives H c (40 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq (F.toExpr.restrict ρ) (F.restrict ρ).toExpr]) := by
  have e1 : F.toExpr.restrict ρ = .sum ((enum ι).map fun i => (F.termExpr i).restrict ρ) := by
    simp only [toExpr, Expr.restrict, Expr.restrictList_eq_map, List.map_map]
    rfl
  rw [e1]
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  have hda : Expr.opDepthList ((enum ι).map fun i => (F.termExpr i).restrict ρ) ≤ 2 :=
    opDepthList_map_of_le _ _ fun i _ => by rw [Literals.opDepth_restrict, opDepth_termExpr]
  have hdb := (F.restrict ρ).opDepthList_termExpr_le (enum ι)
  have h := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum ι)
    (fun i => (F.termExpr i).restrict ρ) (F.restrict ρ).termExpr (fun _ => 25 * W ^ 2)
    (fun i _ => (F.termExpr_restrict ρ i hΓ (by omega)).mono_cost (by
      have := F.size_termExpr_lt_toExpr i
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
    hΓ (by omega)
  refine h.mono_cost ?_
  have hn := F.card_lt_size_toExpr
  have hN := F.size_toExpr
  have hA := sizeList_map_mono (enum ι) (fun i => (F.termExpr i).restrict ρ) F.termExpr
    fun i _ => Literals.size_restrict_le ρ _
  have hB := sizeList_map_mono (enum ι) (F.restrict ρ).termExpr F.termExpr
    fun i _ => size_termExpr_restrict_le F ρ i
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum]
  generalize Expr.sizeList ((enum ι).map F.termExpr) = N at *
  generalize Expr.sizeList ((enum ι).map fun i => (F.termExpr i).restrict ρ) = A at *
  generalize Expr.sizeList ((enum ι).map (F.restrict ρ).termExpr) = B at *
  generalize Fintype.card ι = n at *
  generalize Atom.sizeList Γ = g at *
  have h1 : n * (25 * W ^ 2) ≤ W * (25 * W ^ 2) := Nat.mul_le_mul_right _ (by omega)
  have h2 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
    (show 2 * (A + B) + g + n + 4 ≤ 5 * W by omega)
  have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith [h1, h2, h3]

omit [Fintype X] in
/-- **`lem:tablerestrict` under the literals**, with an explicit cost. -/
@[blueprint "aux:certified-rep-restrict-lits"
  (statement := /-- \textbf{Restriction of a representation under its literals.} Let $\rho$
    be a partial assignment and $\Gamma$ a context that contains the literal $v=\rho(v)$ for
    every variable $v$ fixed by $\rho$; $c\ge3$. Then
    $$\mathsf{Cert}[c,\ 200(|[\![F]\!]|+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![F]\!]=[\![F^\rho]\!].$$
    Congruence under literals for the expression $[\![F]\!]$, then the syntactic form. -/)]
theorem toExpr_restrict_lits [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (ρ : X → Option Bool)
    (hρ : ∀ v b, ρ v = some b → Atom.lit v b ∈ Γ) (hΓ : Atom.depthList Γ ≤ c) (hc : 3 ≤ c) :
    Derives H c (200 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq F.toExpr (F.restrict ρ).toExpr]) := by
  have h1 := Derives.restrict_eq (H := H) (c := c) (Γ := Γ) F.toExpr ρ
    (fun v _ b hb => hρ v b hb) hΓ (le_trans F.opDepth_toExpr_le hc)
  have h2 := F.toExpr_restrict (H := H) (c := c) (Γ := Γ) ρ hΓ hc
  refine (Derives.eq_trans h1 h2).mono_cost ?_
  have hr := Literals.size_restrict_le ρ F.toExpr
  have hr' := F.size_toExpr_restrict_le ρ
  have hpos := Expr.size_pos F.toExpr
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  generalize (F.toExpr.restrict ρ).size = a at *
  generalize (F.restrict ρ).toExpr.size = b at *
  generalize F.toExpr.size = e at *
  generalize Atom.sizeList Γ = g at *
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (show e ≤ W by omega))
    (show e + g + 1 ≤ 2 * W by omega)
  have h4 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  have h6 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [h3, h4, h5, h6]

/-! ### Sums, scalar multiples, negatives, differences -/

omit [Fintype X] in
/-- **The expression of a sum of two representations.** -/
@[blueprint "aux:certified-rep-add"
  (statement := /-- \textbf{Sum.} For representations $F$, $G$ in the same layout and
    $c\ge5$:
    $$\mathsf{Cert}[c,\ 2200(|[\![F]\!]|+|[\![G]\!]|+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![F+G]\!]=[\![F]\!]+[\![G]\!].$$
    (The enumeration of the terms of $F+G$ is a permutation of the terms of $F$ followed by
    those of $G$; the identity has operation depth $4$.) -/)]
theorem toExpr_add [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk κ)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    Derives H c (2200 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq (F.add G).toExpr (.add F.toExpr G.toExpr)]) := by
  have h := sum_enum_sum (H := H) (c := c) (Γ := Γ) (F.add G).termExpr (d := 2)
    (fun x => le_of_eq (opDepth_termExpr _ x)) hΓ (by omega)
  refine Derives.mono_cost h ?_
  have hs := size_toExpr_add F G
  have hn := F.card_lt_size_toExpr
  have hm := G.card_lt_size_toExpr
  rw [size_toExpr (F.add G)] at hs
  rw [Fintype.card_sum]
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  generalize Expr.sizeList ((enum (ι ⊕ κ)).map (F.add G).termExpr) = N at *
  have h1 : (Fintype.card ι + Fintype.card κ + 1) ^ 2 ≤ W ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h2 := Nat.mul_le_mul h1 (show N + Atom.sizeList Γ + 4 ≤ 2 * W by omega)
  nlinarith [h2]

omit [Fintype X] in
/-- A term of a scalar multiple. -/
@[blueprint "aux:certified-rep-term-smul"
  (statement := /-- \emph{A term of a scalar multiple.} For a term $i$ of a representation
    $F$, an integer $k$ and $c\ge3$:
    $$\mathsf{Cert}[c,\ 130(|T_i|+\beta(|k|)+|\Gamma|)]\vdash\Gamma\Rightarrow
      T_i(k\cdot F)=\underline k\cdot T_i,$$
    where $T_i(k\cdot F)=\underline{ku_i}\cdot\prod_j\mathrm{Tab}$: one closed evaluation
    $\underline{ku_i}=\underline k\cdot\underline{u_i}$ and associativity. -/)]
theorem termExpr_smul (k : ℤ) (F : BlockProduct blk ι) (i : ι) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 3 ≤ c) :
    Derives H c (130 * ((F.termExpr i).size + k.natAbs.size + Atom.sizeList Γ))
      (Γ ⟹ᶜ [.eq ((smul k F).termExpr i) (.mul (.const k) (F.termExpr i))]) := by
  obtain ⟨P, hP⟩ : ∃ P : Expr X, P = .prod ((List.finRange L).map fun j => F.tabExpr i j) :=
    ⟨_, rfl⟩
  have hdP : P.opDepth = 1 := by
    rw [hP]
    simp only [Expr.opDepth, opDepthList_tabExpr]
  have hsP : P.size = Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) + 1 := by
    rw [hP]
    rfl
  have e1 := Derives.closed_eq (H := H) (c := c) (Γ := Γ) (Expr.const (k * F.coeff i))
    (.mul (.const k) (.const (F.coeff i))) rfl rfl (fun _ => rfl) hΓ
    (by simp only [Expr.opDepth]; omega)
  have e2 := Derives.congr_mul e1 (Derives.eq_refl (H := H) (c := c) (Γ := Γ) P hΓ (by omega))
    (by simp only [Expr.opDepth, hdP]; omega)
  have e3 := Derives.ax_ctx (H := H) (c := c) (Γ := Γ)
    (.mulAssoc (.const k) (.const (F.coeff i)) P) rfl rfl hΓ
    (by simp only [Atom.depthList, Atom.depth, Expr.opDepth, hdP]; omega)
  have h := Derives.eq_trans e2 e3
  have e : (smul k F).termExpr i = .mul (.const (k * F.coeff i)) P := by
    rw [hP]
    rfl
  have e' : F.termExpr i = .mul (.const (F.coeff i)) P := by
    rw [hP]
    rfl
  rw [e, e']
  refine h.mono_cost ?_
  have hku := natAbs_size_mul_le k (F.coeff i)
  size_simp
  omega

omit [Fintype X] in
/-- **The expression of a scalar multiple of a representation.** -/
@[blueprint "aux:certified-rep-smul"
  (statement := /-- \textbf{Scalar multiple.} For a representation $F$, an integer $k$ and
    $c\ge6$:
    $$\mathsf{Cert}[c,\ 50000(|[\![F]\!]|+\beta(|k|)+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![k\cdot F]\!]=\underline k\cdot[\![F]\!].$$
    (Termwise $\underline{ku_i}\cdot\prod=\underline k\cdot(\underline{u_i}\cdot\prod)$, then
    the common factor is taken out of the sum; the identity has operation depth $4$, the
    distributivity needs two more.) -/)]
theorem toExpr_smul [Fintype ι] [FinEnum ι] (k : ℤ) (F : BlockProduct blk ι)
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : 6 ≤ c) :
    Derives H c (50000 * (F.toExpr.size + k.natAbs.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq (smul k F).toExpr (.mul (.const k) F.toExpr)]) := by
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + k.natAbs.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  have hda := (smul k F).opDepthList_termExpr_le (enum ι)
  have hdb : Expr.opDepthList ((enum ι).map fun i => Expr.mul (.const k) (F.termExpr i)) ≤ 3 :=
    opDepthList_map_of_le _ _ fun i _ => by
      simp only [Expr.opDepth, opDepth_termExpr]
      omega
  have hdc := F.opDepthList_termExpr_le (enum ι)
  have h1 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum ι) (smul k F).termExpr
    (fun i => Expr.mul (.const k) (F.termExpr i)) (fun _ => 130 * W)
    (fun i _ => (termExpr_smul k F i hΓ (by omega)).mono_cost (by
      have := F.size_termExpr_lt_toExpr i
      exact Nat.mul_le_mul_left _ (by omega)))
    hΓ (by omega)
  have h2 := Derives.sum_const_mul (H := H) (c := c) (Γ := Γ) (enum ι) (.const k) F.termExpr hΓ
    (by simp only [Expr.opDepth]; omega)
  refine (Derives.eq_trans h1 h2).mono_cost ?_
  have hn := F.card_lt_size_toExpr
  have hN := F.size_toExpr
  have hA := Certified.sizeList_map_le (enum ι) (smul k F).termExpr W fun i _ => by
    have h1 := size_termExpr_smul_le k F i
    have h2 := F.size_termExpr_lt_toExpr i
    omega
  have hB := Certified.sizeList_map_le (enum ι) (fun i => Expr.mul (.const k) (F.termExpr i))
    (W + 2) fun i _ => by
    have h2 := F.size_termExpr_lt_toExpr i
    simp only [Expr.size]
    omega
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, Expr.size] at hA hB ⊢
  generalize Expr.sizeList ((enum ι).map F.termExpr) = N at *
  generalize Expr.sizeList ((enum ι).map (smul k F).termExpr) = A at *
  generalize Expr.sizeList ((enum ι).map fun i => Expr.mul (.const k) (F.termExpr i)) = B at *
  generalize Fintype.card ι = n at *
  generalize Atom.sizeList Γ = g at *
  generalize k.natAbs.size = pk at *
  have hnW : n ≤ W := by omega
  have hA' : A ≤ W * W := hA.trans (Nat.mul_le_mul_right _ hnW)
  have hB' : B ≤ W * (W + 2) := hB.trans (Nat.mul_le_mul_right _ hnW)
  have b1 : n * (130 * W) ≤ W * (130 * W) := Nat.mul_le_mul_right _ hnW
  have b2 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
    (show 2 * (A + B) + g + n + 4 ≤ 4 * (W * W) + 9 * W by nlinarith)
  have b3 : n * (pk + 2 + 1) ≤ W * (3 * W) := Nat.mul_le_mul hnW (by omega)
  have b4 := Nat.mul_le_mul (Nat.mul_le_mul_left 5100 (show n + 1 ≤ W by omega))
    (show N + n * (pk + 2 + 1) + (pk + 2) + g + 4 ≤ 3 * (W * W) + 6 * W by nlinarith)
  have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  have h5 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [b1, b2, b4, h3, h4, h5, hA', hB']

omit [Fintype X] in
/-- A term of the negative of a representation. -/
@[blueprint "aux:certified-rep-term-neg"
  (statement := /-- \emph{A term of a negative.} For a term $i$ of a representation $F$ and
    $c\ge5$:
    $$\mathsf{Cert}[c,\ 8500(|T_i|+|\Gamma|)]\vdash\Gamma\Rightarrow T_i(-F)=-T_i .$$
    (One closed evaluation $\underline{-u_i}=-\underline{u_i}$ and the rule
    $(-a)\cdot b=-(a\cdot b)$, which needs three operations above the product of the
    tables.) -/)]
theorem termExpr_neg (F : BlockProduct blk ι) (i : ι) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 5 ≤ c) :
    Derives H c (8500 * ((F.termExpr i).size + Atom.sizeList Γ))
      (Γ ⟹ᶜ [.eq (F.neg.termExpr i) (.neg (F.termExpr i))]) := by
  obtain ⟨P, hP⟩ : ∃ P : Expr X, P = .prod ((List.finRange L).map fun j => F.tabExpr i j) :=
    ⟨_, rfl⟩
  have hdP : P.opDepth = 1 := by
    rw [hP]
    simp only [Expr.opDepth, opDepthList_tabExpr]
  have hsP : P.size = Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) + 1 := by
    rw [hP]
    rfl
  have e1 := Derives.closed_eq (H := H) (c := c) (Γ := Γ) (Expr.const (-1 * F.coeff i))
    (.neg (.const (F.coeff i))) rfl rfl (fun _ => by simp [Expr.eval]) hΓ
    (by simp only [Expr.opDepth]; omega)
  have e2 := Derives.congr_mul e1 (Derives.eq_refl (H := H) (c := c) (Γ := Γ) P hΓ (by omega))
    (by simp only [Expr.opDepth, hdP]; omega)
  have e3 := Derives.neg_mul (H := H) (c := c) (Γ := Γ) (.const (F.coeff i)) P hΓ
    (by simp only [Expr.opDepth, hdP]; omega)
  have h := Derives.eq_trans e2 e3
  have e : F.neg.termExpr i = .mul (.const (-1 * F.coeff i)) P := by
    rw [hP]
    rfl
  have e' : F.termExpr i = .mul (.const (F.coeff i)) P := by
    rw [hP]
    rfl
  rw [e, e']
  refine h.mono_cost ?_
  have hku : (-1 * F.coeff i).natAbs = (F.coeff i).natAbs := by simp
  size_simp
  rw [hku]
  omega

omit [Fintype X] in
/-- **The expression of the negative of a representation.** -/
@[blueprint "aux:certified-rep-neg"
  (statement := /-- \textbf{Negative.} For a representation $F$ and $c\ge6$:
    $$\mathsf{Cert}[c,\ 50000(|[\![F]\!]|+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![-F]\!]=-[\![F]\!].$$
    (Termwise, then the rule for a sum of negatives; the identity has operation
    depth $4$.) -/)]
theorem toExpr_neg [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (hΓ : Atom.depthList Γ ≤ c)
    (hc : 6 ≤ c) :
    Derives H c (50000 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq F.neg.toExpr (.neg F.toExpr)]) := by
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  have hda := F.neg.opDepthList_termExpr_le (enum ι)
  have hdb : Expr.opDepthList ((enum ι).map fun i => Expr.neg (F.termExpr i)) ≤ 3 :=
    opDepthList_map_of_le _ _ fun i _ => by
      simp only [Expr.opDepth, opDepth_termExpr]
      omega
  have hdc := F.opDepthList_termExpr_le (enum ι)
  have h1 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum ι) F.neg.termExpr
    (fun i => Expr.neg (F.termExpr i)) (fun _ => 8500 * W)
    (fun i _ => (termExpr_neg F i hΓ (by omega)).mono_cost (by
      have := F.size_termExpr_lt_toExpr i
      exact Nat.mul_le_mul_left _ (by omega)))
    hΓ (by omega)
  have h2 := Derives.sum_neg (H := H) (c := c) (Γ := Γ) (enum ι) F.termExpr hΓ (by omega)
  refine (Derives.eq_trans h1 h2).mono_cost ?_
  have hn := F.card_lt_size_toExpr
  have hN := F.size_toExpr
  have hA := sizeList_map_mono (enum ι) F.neg.termExpr F.termExpr
    fun i _ => le_of_eq (size_termExpr_neg F i)
  have hB := Lists.sizeList_map_neg (enum ι) F.termExpr
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, Expr.size] at hB ⊢
  generalize Expr.sizeList ((enum ι).map F.termExpr) = N at *
  generalize Expr.sizeList ((enum ι).map F.neg.termExpr) = A at *
  generalize Expr.sizeList ((enum ι).map fun i => Expr.neg (F.termExpr i)) = B at *
  generalize Fintype.card ι = n at *
  generalize Atom.sizeList Γ = g at *
  have b1 : n * (8500 * W) ≤ W * (8500 * W) := Nat.mul_le_mul_right _ (by omega)
  have b2 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
    (show 2 * (A + B) + g + n + 4 ≤ 7 * W by omega)
  have b3 := Nat.mul_le_mul (Nat.mul_le_mul_left 10000
    (Nat.pow_le_pow_left (show n + 1 ≤ W by omega) 2)) (show 3 * N + g + 4 ≤ 4 * W by omega)
  have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  have h5 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [b1, b2, b3, h3, h4, h5]

omit [Fintype X] in
/-- **The expression of a difference of two representations.** -/
@[blueprint "aux:certified-rep-sub"
  (statement := /-- \textbf{Difference.} For representations $F$, $G$ in the same layout and
    $c\ge6$:
    $$\mathsf{Cert}[c,\ 53000(|[\![F]\!]|+|[\![G]\!]|+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![F-G]\!]=[\![F]\!]+(-[\![G]\!]).$$ -/)]
theorem toExpr_sub [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk κ)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 6 ≤ c) :
    Derives H c (53000 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq (F.sub G).toExpr (.add F.toExpr (.neg G.toExpr))]) := by
  have hdF := F.opDepth_toExpr_le
  have hdG := G.opDepth_toExpr_le
  have hdG' := G.neg.opDepth_toExpr_le
  have a1 := toExpr_add (H := H) (c := c) (Γ := Γ) F G.neg hΓ (by omega)
  have a2 := toExpr_neg (H := H) (c := c) (Γ := Γ) G hΓ hc
  have a3 := Derives.congr_add (Derives.eq_refl (H := H) (c := c) (Γ := Γ) F.toExpr hΓ
    (by omega)) a2 (by simp only [Expr.opDepth]; omega)
  refine (Derives.eq_trans a1 a3).mono_cost ?_
  have hs := size_toExpr_add F G.neg
  have hneg := size_toExpr_neg G
  have hF := Expr.size_pos F.toExpr
  have hG := Expr.size_pos G.toExpr
  simp only [Expr.size]
  rw [hneg] at hs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  generalize (F.add G.neg).toExpr.size = a at *
  generalize F.toExpr.size = f at *
  generalize G.toExpr.size = g' at *
  generalize Atom.sizeList Γ = g at *
  have b1 : 50000 * (g' + g) ^ 3 ≤ 50000 * W ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have h4 : 4 * W ≤ W ^ 3 := by
    have : 4 ≤ W ^ 2 := by nlinarith
    calc 4 * W ≤ W ^ 2 * W := Nat.mul_le_mul_right _ this
      _ = W ^ 3 := by ring
  have h5 : 8 ≤ W ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ W ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith [b1, h4, h5]

/-! ### Finite sums and sums of restrictions -/

omit [Fintype X] in
/-- **The expression of a finite sum of representations.** -/
@[blueprint "aux:certified-rep-sigma"
  (statement := /-- \textbf{Finite sum.} For a finite family $(F_k)_{k\in\kappa}$ of
    representations in the same layout and $c\ge5$:
    $$\mathsf{Cert}[c,\ 5700(|[\![\textstyle\sum_kF_k]\!]|+|\kappa|+|\Gamma|)^3]\vdash
      \Gamma\Rightarrow[\![\textstyle\sum_kF_k]\!]=\sum\bigl([\![F_k]\!]\bigr)_{k\in\kappa}.$$
    (Flattening of the sum of sums and a change of enumeration; the identity has operation
    depth $4$.) -/)]
theorem toExpr_sigma {κ : Type*} {ι : κ → Type*} [Fintype κ] [FinEnum κ] [∀ k, Fintype (ι k)]
    [∀ k, FinEnum (ι k)]
    (F : (k : κ) → BlockProduct blk (ι k)) (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    Derives H c (5700 * ((sigma F).toExpr.size + Fintype.card κ + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq (sigma F).toExpr (.sum ((enum κ).map fun k => (F k).toExpr))]) := by
  have h := sum_enum_sigma (H := H) (c := c) (Γ := Γ) (sigma F).termExpr (d := 2)
    (fun p => le_of_eq (opDepth_termExpr _ p)) hΓ (by omega)
  refine Derives.mono_cost (Derives.eq_symm h) ?_
  have hs := size_toExpr_sigma F
  have hn := (sigma F).card_lt_size_toExpr
  have hN := (sigma F).size_toExpr
  simp only [Expr.size]
  obtain ⟨W, hW⟩ : ∃ W, W = (sigma F).toExpr.size + Fintype.card κ + Atom.sizeList Γ :=
    ⟨_, rfl⟩
  rw [← hW]
  generalize Expr.sizeList ((enum κ).map fun k => (F k).toExpr) = A at *
  generalize Expr.sizeList ((enum (Σ k, ι k)).map (sigma F).termExpr) = N at *
  generalize (sigma F).toExpr.size = s at *
  generalize Fintype.card (Σ k, ι k) = n at *
  generalize Fintype.card κ = m at *
  generalize Atom.sizeList Γ = g at *
  have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left 1400
    (Nat.pow_le_pow_left (show n + m + 1 ≤ W by omega) 2))
    (show N + m + g + 4 ≤ 4 * W by omega)
  have h4 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  have h5 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [b1, h4, h5]

omit [Fintype X] in
/-- **The expression of the sum of the restrictions of a representation.** -/
@[blueprint "aux:certified-rep-sum-restrict"
  (statement := /-- \textbf{Sum of restrictions.} For a representation $F$, a finite set $S$
    of variables and $c\ge5$:
    $$\mathsf{Cert}[c,\ 46000\,(2^{|S|}(|[\![F]\!]|+|\Gamma|))^3]\vdash\Gamma\Rightarrow
      [\![\textstyle\sum_aF^{S\mapsto a}]\!]
      =\sum\bigl([\![F^{S\mapsto a}]\!]\bigr)_{a\in\{0,1\}^S}.$$ -/)]
theorem toExpr_sumRestrict [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (S : Finset X)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    Derives H c (46000 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3)
      (Γ ⟹ᶜ [.eq (F.sumRestrict S).toExpr
        (.sum ((enum (S → Bool)).map fun a => (F.restrict (Layout.fix S a)).toExpr))]) := by
  have h := toExpr_sigma (H := H) (c := c) (Γ := Γ)
    (fun a : S → Bool => F.restrict (Layout.fix S a)) hΓ hc
  refine Derives.mono_cost h ?_
  have hs := size_toExpr_sumRestrict_le F S
  have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  have hF := Expr.size_pos F.toExpr
  rw [card_assign]
  change 5700 * ((F.sumRestrict S).toExpr.size + 2 ^ S.card + Atom.sizeList Γ) ^ 3 ≤ _
  have h1 : (F.sumRestrict S).toExpr.size + 2 ^ S.card + Atom.sizeList Γ ≤
      2 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) := by
    have : Atom.sizeList Γ ≤ 2 ^ S.card * Atom.sizeList Γ := Nat.le_mul_of_pos_left _ hpos
    have : 2 ^ S.card ≤ 2 ^ S.card * F.toExpr.size := Nat.le_mul_of_pos_right _ hF
    rw [Nat.mul_add]
    omega
  calc 5700 * ((F.sumRestrict S).toExpr.size + 2 ^ S.card + Atom.sizeList Γ) ^ 3
      ≤ 5700 * (2 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ))) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
    _ ≤ 46000 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3 := by
        rw [Nat.mul_pow]
        nlinarith [Nat.zero_le ((2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3)]

omit [Fintype X] in
/-- **The sum of the restrictions, with the restrictions as substituted formulas.** -/
@[blueprint "aux:certified-rep-sum-restrict-syn"
  (statement := /-- \textbf{Sum of restrictions, syntactic form.} For a representation $F$, a
    finite set $S$ of variables and $c\ge5$:
    $$\mathsf{Cert}[c,\ 47000\,(2^{|S|}(|[\![F]\!]|+|\Gamma|))^3]\vdash\Gamma\Rightarrow
      [\![\textstyle\sum_aF^{S\mapsto a}]\!]
      =\sum\bigl([\![F]\!]^{S\mapsto a}\bigr)_{a\in\{0,1\}^S},$$
    the right side being the list of the restrictions of the expression of $F$ (the inner
    list of $\mathrm{SqSum}_S$). -/)]
theorem toExpr_sumRestrict_syn [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (S : Finset X)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    Derives H c (47000 * (2 ^ S.card * (F.toExpr.size + Atom.sizeList Γ)) ^ 3)
      (Γ ⟹ᶜ [.eq (F.sumRestrict S).toExpr
        (.sum ((enum (S → Bool)).map fun a => F.toExpr.restrict (Layout.fix S a)))]) := by
  obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hw]
  have hF := Expr.size_pos F.toExpr
  have t1 := toExpr_sumRestrict (H := H) (c := c) (Γ := Γ) F S hΓ hc
  rw [← hw] at t1
  have hd1 : Expr.opDepthList ((enum (S → Bool)).map fun a =>
      (F.restrict (Layout.fix S a)).toExpr) ≤ 3 :=
    opDepthList_map_of_le _ _ fun a _ => opDepth_toExpr_le _
  have hd2 : Expr.opDepthList ((enum (S → Bool)).map fun a =>
      F.toExpr.restrict (Layout.fix S a)) ≤ 3 :=
    opDepthList_map_of_le _ _ fun a _ => by
      rw [Literals.opDepth_restrict]
      exact F.opDepth_toExpr_le
  have t2 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum (S → Bool))
    (fun a => (F.restrict (Layout.fix S a)).toExpr)
    (fun a => F.toExpr.restrict (Layout.fix S a)) (fun _ => 70 * w ^ 3)
    (fun a _ => (Derives.eq_symm
      (F.toExpr_restrict (Layout.fix S a) hΓ (by omega))).mono_cost (by
        have h1 := Literals.size_restrict_le (Layout.fix S a) F.toExpr
        have h2 := F.size_toExpr_restrict_le (Layout.fix S a)
        rw [← hw]
        have h3 : w ≤ w ^ 3 := Nat.le_self_pow (by norm_num) w
        have h4 : 1 ≤ w ^ 3 := Nat.one_le_pow _ _ (by omega)
        omega))
    hΓ (by omega)
  refine (Derives.eq_trans t1 t2).mono_cost ?_
  have hs := size_toExpr_sumRestrict_le F S
  have hN1 := Certified.sizeList_map_le (enum (S → Bool))
    (fun a => (F.restrict (Layout.fix S a)).toExpr) F.toExpr.size
    fun a _ => size_toExpr_restrict_le F _
  have hN2 := Certified.sizeList_map_le (enum (S → Bool))
    (fun a => F.toExpr.restrict (Layout.fix S a)) F.toExpr.size
    fun a _ => Literals.size_restrict_le _ _
  have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, card_assign,
    Expr.size] at hN1 hN2 ⊢
  generalize Expr.sizeList ((enum (S → Bool)).map fun a =>
    (F.restrict (Layout.fix S a)).toExpr) = N1 at *
  generalize Expr.sizeList ((enum (S → Bool)).map fun a =>
    F.toExpr.restrict (Layout.fix S a)) = N2 at *
  generalize (F.sumRestrict S).toExpr.size = s at *
  generalize 2 ^ S.card = m at *
  generalize F.toExpr.size = e at *
  generalize Atom.sizeList Γ = g at *
  obtain ⟨V, hV⟩ : ∃ V, V = m * w := ⟨_, rfl⟩
  rw [← hV]
  have hmV : m ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hwV : w ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (by omega)
  have heV : m * e ≤ V := hV ▸ Nat.mul_le_mul_left _ (by omega)
  have c1 : m * (70 * w ^ 3) ≤ 70 * V ^ 3 := by
    have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
    have h2 := Nat.mul_le_mul_right (w ^ 3) h1
    rw [hV, Nat.mul_pow]
    nlinarith [h2]
  have c2 := Nat.mul_le_mul (show 2 * m + 2 ≤ 4 * V by omega)
    (show 2 * (N1 + N2) + g + m + 4 ≤ 10 * V by omega)
  have h3 : V ^ 2 ≤ V ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : V ≤ V ^ 3 := Nat.le_self_pow (by norm_num) V
  have h5 : 1 ≤ V ^ 3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [c1, c2, h3, h4, h5]

/-! ### Linear combinations of restrictions -/

omit [Fintype X] in
/-- **A scalar multiple of a restriction**, with the restriction as a substituted formula. -/
@[blueprint "aux:certified-rep-smul-restrict"
  (statement := /-- \textbf{Scalar multiple of a restriction.} For a representation $F$, an
    integer $k$, a partial assignment $\rho$ and $c\ge6$:
    $$\mathsf{Cert}[c,\ 51000(|[\![F]\!]|+\beta(|k|)+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![k\cdot F^\rho]\!]=\underline k\cdot[\![F]\!]^{\rho}.$$ -/)]
theorem toExpr_smul_restrict [Fintype ι] [FinEnum ι] (k : ℤ) (F : BlockProduct blk ι)
    (ρ : X → Option Bool)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 6 ≤ c) :
    Derives H c (51000 * (F.toExpr.size + k.natAbs.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq (smul k (F.restrict ρ)).toExpr (.mul (.const k) (F.toExpr.restrict ρ))]) := by
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + k.natAbs.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  have h1 := toExpr_smul (H := H) (c := c) (Γ := Γ) k (F.restrict ρ) hΓ hc
  have h2 := Derives.eq_symm (F.toExpr_restrict (H := H) (c := c) (Γ := Γ) ρ hΓ (by omega))
  have hd1 := (F.restrict ρ).opDepth_toExpr_le
  have hd2 := Literals.opDepth_restrict ρ F.toExpr
  have hd3 := F.opDepth_toExpr_le
  have h3 := Derives.congr_mul (Derives.eq_refl (H := H) (c := c) (Γ := Γ) (Expr.const k) hΓ
    (Nat.zero_le c)) h2 (by simp only [Expr.opDepth]; omega)
  refine (Derives.eq_trans h1 h3).mono_cost ?_
  have hr := Literals.size_restrict_le ρ F.toExpr
  have hr' := F.size_toExpr_restrict_le ρ
  have hs := size_toExpr_smul_le k (F.restrict ρ)
  have hn := F.card_lt_size_toExpr
  have hF := Expr.size_pos F.toExpr
  simp only [Expr.size]
  generalize (smul k (F.restrict ρ)).toExpr.size = s at *
  generalize (F.restrict ρ).toExpr.size = f' at *
  generalize (F.toExpr.restrict ρ).size = fr at *
  generalize F.toExpr.size = e at *
  generalize k.natAbs.size = pk at *
  generalize Fintype.card ι = n at *
  generalize Atom.sizeList Γ = g at *
  have hnk : n * pk ≤ W * W := Nat.mul_le_mul (by omega) (by omega)
  have b1 : 50000 * (f' + pk + g) ^ 3 ≤ 50000 * W ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have b2 : 40 * (e + g) ^ 3 ≤ 40 * W ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  have h5 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hww : W * W = W ^ 2 := by ring
  linarith [b1, b2, h3, h4, h5, hnk]

omit [Fintype X] in
/-- **A linear combination of restrictions**, with the restrictions as substituted
formulas. -/
@[blueprint "aux:certified-rep-sigma-smul-restrict"
  (statement := /-- \textbf{Linear combination of restrictions.} Let $F$ be a representation,
    $(k_h)_{h\in\eta}$ integers with at most $B$ binary digits and $(\rho_h)_{h\in\eta}$
    partial assignments ($\eta$ a finite type), $c\ge6$. Then
    $$\mathsf{Cert}\bigl[c,\ 57000\,\bigl((|\eta|+1)(|[\![F]\!]|+B+|\Gamma|)\bigr)^6\bigr]
      \vdash\Gamma\Rightarrow[\![\textstyle\sum_hk_h\cdot F^{\rho_h}]\!]
      =\sum\bigl(\underline{k_h}\cdot[\![F]\!]^{\rho_h}\bigr)_{h\in\eta}.$$ -/)]
theorem toExpr_sigma_smul_restrict [Fintype ι] [FinEnum ι] {η : Type*} [Fintype η] [FinEnum η]
    (k : η → ℤ)
    (F : BlockProduct blk ι) (ρ : η → X → Option Bool) (B : ℕ)
    (hk : ∀ h, (k h).natAbs.size ≤ B) (hΓ : Atom.depthList Γ ≤ c) (hc : 6 ≤ c) :
    Derives H c
      (57000 * ((Fintype.card η + 1) * (F.toExpr.size + B + Atom.sizeList Γ)) ^ 6)
      (Γ ⟹ᶜ [.eq (sigma fun h => smul (k h) (F.restrict (ρ h))).toExpr
        (.sum ((enum η).map fun h => .mul (.const (k h)) (F.toExpr.restrict (ρ h))))]) := by
  obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + B + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hw]
  have hF := Expr.size_pos F.toExpr
  have hn := F.card_lt_size_toExpr
  have t1 := toExpr_sigma (H := H) (c := c) (Γ := Γ)
    (fun h => smul (k h) (F.restrict (ρ h))) hΓ (by omega)
  have hd1 : Expr.opDepthList ((enum η).map fun h =>
      (smul (k h) (F.restrict (ρ h))).toExpr) ≤ 3 :=
    opDepthList_map_of_le _ _ fun h _ => opDepth_toExpr_le _
  have hd2 : Expr.opDepthList ((enum η).map fun h =>
      Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) ≤ 4 :=
    opDepthList_map_of_le _ _ fun h _ => by
      have := F.opDepth_toExpr_le
      simp only [Expr.opDepth, Literals.opDepth_restrict]
      omega
  have t2 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum η)
    (fun h => (smul (k h) (F.restrict (ρ h))).toExpr)
    (fun h => Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) (fun _ => 51000 * w ^ 3)
    (fun h _ => (toExpr_smul_restrict (k h) F (ρ h) hΓ hc).mono_cost
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hk h; omega) 3)))
    hΓ (by omega)
  refine (Derives.eq_trans t1 t2).mono_cost ?_
  have hs := size_toExpr_sigma fun h => smul (k h) (F.restrict (ρ h))
  have hN1 := Certified.sizeList_map_le (enum η)
    (fun h => (smul (k h) (F.restrict (ρ h))).toExpr) (w * w) fun h _ => by
      have h1 := size_toExpr_smul_le (k h) (F.restrict (ρ h))
      have h2 := F.size_toExpr_restrict_le (ρ h)
      have h3 := hk h
      have h4 : Fintype.card ι * (k h).natAbs.size ≤ F.toExpr.size * B :=
        Nat.mul_le_mul (by omega) h3
      have h5 : F.toExpr.size * (B + 1) ≤ w * w := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h5
      omega
  have hN2 := Certified.sizeList_map_le (enum η)
    (fun h => Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) (w + 3) fun h _ => by
      have h1 := Literals.size_restrict_le (ρ h) F.toExpr
      have h3 := hk h
      simp only [Expr.size]
      omega
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, Expr.size]
    at hN1 hN2 ⊢
  generalize Expr.sizeList ((enum η).map fun h =>
    (smul (k h) (F.restrict (ρ h))).toExpr) = N1 at *
  generalize Expr.sizeList ((enum η).map fun h =>
    Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) = N2 at *
  generalize (sigma fun h => smul (k h) (F.restrict (ρ h))).toExpr.size = s at *
  generalize Fintype.card η = m at *
  generalize F.toExpr.size = e at *
  generalize Atom.sizeList Γ = g at *
  obtain ⟨V, hV⟩ : ∃ V, V = (m + 1) * w := ⟨_, rfl⟩
  rw [← hV]
  have hw1 : 1 ≤ w := by omega
  have hwV : w ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hmV : m + 1 ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hmw : m * w ≤ V := hV ▸ Nat.mul_le_mul_right _ (by omega)
  have hVV : (m + 1) * (w * w) ≤ V * V := by
    calc (m + 1) * (w * w) = (m + 1) * w * w := by ring
      _ ≤ (m + 1) * w * ((m + 1) * w) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      _ = V * V := by rw [hV]
  have hww : w ≤ w * w := Nat.le_mul_of_pos_left _ (by omega)
  have hN1V : N1 + w * w ≤ V * V := by
    have : m * (w * w) + w * w = (m + 1) * (w * w) := by ring
    omega
  have hN2V : N2 ≤ 4 * V := by
    have h1 : m * (w + 3) ≤ m * (4 * w) := Nat.mul_le_mul_left _ (by omega)
    have h2 : m * (4 * w) = 4 * (m * w) := by ring
    omega
  have c0 : 5700 * (s + m + g) ^ 3 ≤ 5700 * V ^ 6 := by
    calc 5700 * (s + m + g) ^ 3 ≤ 5700 * (V * V) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = 5700 * V ^ 6 := by ring
  have c1 : m * (51000 * w ^ 3) ≤ 51000 * V ^ 3 := by
    have h1 : m ≤ (m + 1) ^ 3 :=
      (Nat.le_succ m).trans (Nat.le_self_pow (by norm_num) (m + 1))
    have h2 := Nat.mul_le_mul_right (w ^ 3) h1
    rw [hV, Nat.mul_pow]
    linarith [h2]
  have c2 := Nat.mul_le_mul (show 2 * m + 2 ≤ 2 * V by omega)
    (show 2 * (N1 + N2) + g + m + 4 ≤ 2 * (V * V) + 14 * V by omega)
  have hV1 : 1 ≤ V := by omega
  have q1 : V ≤ V ^ 6 := Nat.le_self_pow (by norm_num) V
  have q2 : V ^ 2 ≤ V ^ 6 := Nat.pow_le_pow_right hV1 (by norm_num)
  have q3 : V ^ 3 ≤ V ^ 6 := Nat.pow_le_pow_right hV1 (by norm_num)
  have q0 : 1 ≤ V ^ 6 := Nat.one_le_pow _ _ hV1
  linarith [c0, c1, c2, q0, q1, q2, q3, hN1V, hN2V]

omit [Fintype X] in
/-- **A scalar multiple of a restriction minus a linear combination of restrictions** (the
shape of the difference of the two sides of a transition test). -/
@[blueprint "aux:certified-rep-sub-sigma-smul-restrict"
  (statement := /-- \textbf{Difference of linear combinations of restrictions.} Let $F$ be a
    representation, $k_0$ and $(k_h)_{h\in\eta}$ integers with at most $B$ binary digits,
    $\rho_0$ and $(\rho_h)_{h\in\eta}$ partial assignments ($\eta$ a finite type), $c\ge7$.
    Then, with $V=(|\eta|+1)(|[\![F]\!]|+B+|\Gamma|)$,
    $$\mathsf{Cert}[c,\ 540000\,V^6]\vdash\Gamma\Rightarrow
      [\![k_0\cdot F^{\rho_0}-\textstyle\sum_hk_h\cdot F^{\rho_h}]\!]
      =\underline{k_0}\cdot[\![F]\!]^{\rho_0}
       +\Bigl(-\sum\bigl(\underline{k_h}\cdot[\![F]\!]^{\rho_h}\bigr)_{h\in\eta}\Bigr).$$
    (The representation on the left is the one of the difference of the two sides of the
    transition test of the two-layout comparison; the identity has operation depth $7$.) -/)]
theorem toExpr_sub_sigma_smul_restrict [Fintype ι] [FinEnum ι] {η : Type*} [Fintype η] [FinEnum η]
    (k₀ : ℤ)
    (ρ₀ : X → Option Bool) (k : η → ℤ) (ρ : η → X → Option Bool) (F : BlockProduct blk ι)
    (B : ℕ) (hk₀ : k₀.natAbs.size ≤ B) (hk : ∀ h, (k h).natAbs.size ≤ B)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 7 ≤ c) :
    Derives H c
      (540000 * ((Fintype.card η + 1) * (F.toExpr.size + B + Atom.sizeList Γ)) ^ 6)
      (Γ ⟹ᶜ [.eq ((smul k₀ (F.restrict ρ₀)).sub
          (sigma fun h => smul (k h) (F.restrict (ρ h)))).toExpr
        (.add (.mul (.const k₀) (F.toExpr.restrict ρ₀))
          (.neg (.sum ((enum η).map fun h =>
            .mul (.const (k h)) (F.toExpr.restrict (ρ h))))))]) := by
  obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + B + Atom.sizeList Γ := ⟨_, rfl⟩
  have hF := Expr.size_pos F.toExpr
  have hn := F.card_lt_size_toExpr
  have hdF := F.opDepth_toExpr_le
  have a1 := toExpr_sub (H := H) (c := c) (Γ := Γ) (smul k₀ (F.restrict ρ₀))
    (sigma fun h => smul (k h) (F.restrict (ρ h))) hΓ (by omega)
  have a2 := toExpr_smul_restrict (H := H) (c := c) (Γ := Γ) k₀ F ρ₀ hΓ (by omega)
  have a3 := toExpr_sigma_smul_restrict (H := H) (c := c) (Γ := Γ) k F ρ B hk hΓ (by omega)
  have hd0 := (smul k₀ (F.restrict ρ₀)).opDepth_toExpr_le
  have hd1 := (sigma fun h => smul (k h) (F.restrict (ρ h))).opDepth_toExpr_le
  have hd2 : Expr.opDepthList ((enum η).map fun h =>
      Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) ≤ 4 :=
    opDepthList_map_of_le _ _ fun h _ => by
      simp only [Expr.opDepth, Literals.opDepth_restrict]
      omega
  have hd3 := Literals.opDepth_restrict ρ₀ F.toExpr
  have a4 := Derives.congr_neg a3 (by simp only [Expr.opDepth]; omega)
  have a5 := Derives.congr_add a2 a4 (by simp only [Expr.opDepth]; omega)
  refine (Derives.eq_trans a1 a5).mono_cost ?_
  have hsub := size_toExpr_sub (smul k₀ (F.restrict ρ₀))
    (sigma fun h => smul (k h) (F.restrict (ρ h)))
  have hs0 := size_toExpr_smul_le k₀ (F.restrict ρ₀)
  have hr0 := F.size_toExpr_restrict_le ρ₀
  have hrr := Literals.size_restrict_le ρ₀ F.toExpr
  have h4 : Fintype.card ι * k₀.natAbs.size ≤ F.toExpr.size * B :=
    Nat.mul_le_mul (by omega) hk₀
  have h5 : F.toExpr.size * (B + 1) ≤ w * w := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h5
  have hs := size_toExpr_sigma fun h => smul (k h) (F.restrict (ρ h))
  have hN1 := Certified.sizeList_map_le (enum η)
    (fun h => (smul (k h) (F.restrict (ρ h))).toExpr) (w * w) fun h _ => by
      have h1 := size_toExpr_smul_le (k h) (F.restrict (ρ h))
      have h2 := F.size_toExpr_restrict_le (ρ h)
      have h3 := hk h
      have h4 : Fintype.card ι * (k h).natAbs.size ≤ F.toExpr.size * B :=
        Nat.mul_le_mul (by omega) h3
      omega
  have hN2 := Certified.sizeList_map_le (enum η)
    (fun h => Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) (w + 3) fun h _ => by
      have h1 := Literals.size_restrict_le (ρ h) F.toExpr
      have h3 := hk h
      simp only [Expr.size]
      omega
  simp only [length_enum, Expr.size] at hN1 hN2 ⊢
  rw [← hw]
  generalize Expr.sizeList ((enum η).map fun h =>
    (smul (k h) (F.restrict (ρ h))).toExpr) = N1 at *
  generalize Expr.sizeList ((enum η).map fun h =>
    Expr.mul (.const (k h)) (F.toExpr.restrict (ρ h))) = N2 at *
  generalize ((smul k₀ (F.restrict ρ₀)).sub
    (sigma fun h => smul (k h) (F.restrict (ρ h)))).toExpr.size = sd at *
  generalize (sigma fun h => smul (k h) (F.restrict (ρ h))).toExpr.size = s at *
  generalize (smul k₀ (F.restrict ρ₀)).toExpr.size = s0 at *
  generalize (F.restrict ρ₀).toExpr.size = f' at *
  generalize (F.toExpr.restrict ρ₀).size = fr at *
  generalize Fintype.card η = m at *
  generalize Fintype.card ι = n at *
  generalize F.toExpr.size = e at *
  generalize k₀.natAbs.size = pk at *
  generalize Atom.sizeList Γ = g at *
  obtain ⟨V, hV⟩ : ∃ V, V = (m + 1) * w := ⟨_, rfl⟩
  rw [← hV]
  have hw1 : 1 ≤ w := by omega
  have hwV : w ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hmV : m + 1 ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hmw : m * w ≤ V := hV ▸ Nat.mul_le_mul_right _ (by omega)
  have hVV : (m + 1) * (w * w) ≤ V * V := by
    calc (m + 1) * (w * w) = (m + 1) * w * w := by ring
      _ ≤ (m + 1) * w * ((m + 1) * w) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      _ = V * V := by rw [hV]
  have hww : w ≤ w * w := Nat.le_mul_of_pos_left _ (by omega)
  have hN1V : N1 + w * w ≤ V * V := by
    have : m * (w * w) + w * w = (m + 1) * (w * w) := by ring
    omega
  have hN2V : N2 ≤ 4 * V := by
    have h1 : m * (w + 3) ≤ m * (4 * w) := Nat.mul_le_mul_left _ (by omega)
    have h2 : m * (4 * w) = 4 * (m * w) := by ring
    omega
  have c0 : 53000 * (s0 + s + g) ^ 3 ≤ 424000 * V ^ 6 := by
    calc 53000 * (s0 + s + g) ^ 3 ≤ 53000 * (2 * (V * V)) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = 424000 * V ^ 6 := by ring
  have c1 : 51000 * (e + pk + g) ^ 3 ≤ 51000 * V ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have hV1 : 1 ≤ V := by omega
  have q1 : V ≤ V ^ 6 := Nat.le_self_pow (by norm_num) V
  have q2 : V ^ 2 ≤ V ^ 6 := Nat.pow_le_pow_right hV1 (by norm_num)
  have q3 : V ^ 3 ≤ V ^ 6 := Nat.pow_le_pow_right hV1 (by norm_num)
  have q0 : 1 ≤ V ^ 6 := Nat.one_le_pow _ _ hV1
  have hVV2 : V * V = V ^ 2 := by ring
  linarith [c0, c1, q0, q1, q2, q3, hN1V, hN2V]

/-! ### Change of the index type -/

omit [Fintype X] in
/-- Two terms with the same coefficient and the same tables have the same expression. -/
@[blueprint "aux:certified-rep-term-congr"
  (statement := /-- Two terms (of two representations in the same layout) with the same
    coefficient and the same tables have the same expression. -/)]
theorem termExpr_congr (F : BlockProduct blk ι) (G : BlockProduct blk κ) (i : ι)
    (i' : κ) (hcoeff : F.coeff i = G.coeff i') (htab : ∀ j, F.tab i j = G.tab i' j) :
    F.termExpr i = G.termExpr i' := by
  simp only [termExpr, tabExpr, hcoeff, htab]

omit [Fintype X] in
/-- **Reindexing of the terms of a representation.** -/
@[blueprint "aux:certified-rep-reindex"
  (statement := /-- \textbf{Reindexing.} Let $F$, $G$ be representations in the same layout
    and $e$ a bijection of their index sets such that the term $e(i)$ of $G$ has the
    expression of the term $i$ of $F$ (for example: the same coefficient and the same
    tables); $c\ge5$. Then
    $$\mathsf{Cert}[c,\ 2400(|[\![G]\!]|+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![F]\!]=[\![G]\!].$$ -/)]
theorem toExpr_reindex [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (e : ι ≃ κ)
    (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (h : ∀ i, G.termExpr (e i) = F.termExpr i)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    Derives H c (2400 * (G.toExpr.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  have h1 := sum_enum_equiv (H := H) (c := c) (Γ := Γ) e G.termExpr (d := 2)
    (fun x => le_of_eq (opDepth_termExpr _ x)) hΓ (by omega)
  have e1 : (fun a => G.termExpr (e a)) = F.termExpr := funext h
  rw [e1] at h1
  refine Derives.mono_cost h1 ?_
  have hn := G.card_lt_size_toExpr
  have hN := G.size_toExpr
  obtain ⟨W, hW⟩ : ∃ W, W = G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  generalize Expr.sizeList ((enum κ).map G.termExpr) = N at *
  have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left 600
    (Nat.pow_le_pow_left (show Fintype.card κ + 1 ≤ W by omega) 2))
    (show N + Atom.sizeList Γ + 4 ≤ 4 * W by omega)
  nlinarith [b1]

omit [Fintype X] in
/-- **The expression of a representation over any enumeration of its terms.** -/
@[blueprint "aux:certified-rep-enum"
  (statement := /-- \textbf{Change of enumeration.} Let $l$ be a list that is a permutation
    of the enumeration of the terms of a representation $F$; $c\ge5$. Then
    $$\mathsf{Cert}[c,\ 2400(|[\![F]\!]|+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      [\![F]\!]=\sum(T_i)_{i\in l}.$$ -/)]
theorem toExpr_eq_sum_of_perm [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) {l : List ι}
    (hl : (enum ι).Perm l) (hΓ : Atom.depthList Γ ≤ c) (hc : 5 ≤ c) :
    Derives H c (2400 * (F.toExpr.size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq F.toExpr (.sum (l.map F.termExpr))]) := by
  have h1 := sum_map_perm (H := H) (c := c) (Γ := Γ) hl F.termExpr (d := 2)
    (fun i _ => le_of_eq (opDepth_termExpr _ i)) hΓ (by omega)
  refine Derives.mono_cost h1 ?_
  have hn := F.card_lt_size_toExpr
  have hN := F.size_toExpr
  rw [length_enum]
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  generalize Expr.sizeList ((enum ι).map F.termExpr) = N at *
  have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left 600
    (Nat.pow_le_pow_left (show Fintype.card ι + 1 ≤ W by omega) 2))
    (show N + Atom.sizeList Γ + 4 ≤ 4 * W by omega)
  nlinarith [b1]

/-! ### Products -/

omit [Fintype X] in
/-- The product of the expressions of two terms is the expression of the term of the product
representation. -/
@[blueprint "aux:certified-rep-term-mul"
  (statement := /-- \emph{The product of two terms.} For terms $i$ of $F$ and $i'$ of $G$
    (same layout), with the expressions $T_i$, $T'_{i'}$, and $c\ge4$:
    $$\mathsf{Cert}[c,\ 10000(|T_i|+|T'_{i'}|+|\Gamma|)^3]\vdash\Gamma\Rightarrow
      T_i\cdot T'_{i'}=T_{(i,i')}(F\cdot G).$$
    Interchange $(\underline u\cdot P)\cdot(\underline{u'}\cdot P')
    =(\underline u\cdot\underline{u'})\cdot(P\cdot P')$, the product of two products over the
    blocks regrouped blockwise, and one truth-table axiom per block:
    $\mathrm{Tab}_f(X_j)\cdot\mathrm{Tab}_g(X_j)=\mathrm{Tab}_{fg}(X_j)$. -/)]
theorem termExpr_mul (F : BlockProduct blk ι) (G : BlockProduct blk κ) (i : ι) (i' : κ)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 4 ≤ c) :
    Derives H c (10000 * ((F.termExpr i).size + (G.termExpr i').size + Atom.sizeList Γ) ^ 3)
      (Γ ⟹ᶜ [.eq (.mul (F.termExpr i) (G.termExpr i')) ((F.mul G).termExpr (i, i'))]) := by
  have hda := F.opDepthList_tabExpr i (List.finRange L)
  have hdb := G.opDepthList_tabExpr i' (List.finRange L)
  have hdt := (F.mul G).opDepthList_tabExpr (i, i') (List.finRange L)
  have hdm : Expr.opDepthList ((List.finRange L).map fun j =>
      Expr.mul (F.tabExpr i j) (G.tabExpr i' j)) ≤ 1 :=
    opDepthList_map_of_le _ _ fun _ _ => le_of_eq rfl
  have m1 := mul_mul_mul_comm_cert (H := H) (c := c) (Γ := Γ) (.const (F.coeff i))
    (.prod ((List.finRange L).map fun j => F.tabExpr i j)) (.const (G.coeff i'))
    (.prod ((List.finRange L).map fun j => G.tabExpr i' j)) hΓ
    (by simp only [Expr.opDepth, hda, hdb]; omega)
  have m2 := Derives.prod_mul_prod (H := H) (c := c) (Γ := Γ) (List.finRange L)
    (fun j => F.tabExpr i j) (fun j => G.tabExpr i' j) hΓ (by rw [hda, hdb]; omega)
  have m3 := Lists.weaken (Γ := Γ) (Example.prod_congr_tt (H := H) (c := c) (List.finRange L)
    (Layout.blockVars blk) (fun j => Expr.mul (F.tabExpr i j) (G.tabExpr i' j))
    (fun j => (F.mul G).tabExpr (i, i') j)
    (fun j _ => List.append_subset.2 ⟨List.Subset.refl _, List.Subset.refl _⟩)
    (fun j _ => List.Subset.refl _)
    (fun j _ σ => by
      simp only [Expr.eval]
      rw [eval_tabExpr, eval_tabExpr, eval_tabExpr]
      rfl)
    (by rw [hdt]; omega)) hΓ
  have m4 := Derives.closed_eq (H := H) (c := c) (Γ := Γ)
    (Expr.mul (.const (F.coeff i)) (.const (G.coeff i'))) (.const (F.coeff i * G.coeff i'))
    rfl rfl (fun _ => rfl) hΓ (by simp only [Expr.opDepth]; omega)
  have e5 := Derives.eq_trans (Derives.eq_symm m2) m3
  have e6 := Derives.congr_mul m4 e5 (by simp only [Expr.opDepth, hda, hdb, hdt]; omega)
  refine (Derives.eq_trans m1 e6).mono_cost ?_
  have hT := F.size_termExpr i
  have hT' := G.size_termExpr i'
  have hC := sizeList_map_le_add (List.finRange L) (fun j => (F.mul G).tabExpr (i, i') j)
    (fun j => F.tabExpr i j) (fun j => G.tabExpr i' j)
    fun j _ => size_tabExpr_mul_le F G (i, i') j
  have hAB := Lists.sizeList_map_op .times (List.finRange L) (fun j => F.tabExpr i j)
    (fun j => G.tabExpr i' j)
  simp only [Lists.Kind.op] at hAB
  have hn := Expr.length_le_sizeList ((List.finRange L).map fun j => F.tabExpr i j)
  rw [List.length_map] at hn
  have hS := sum_tt_cost_le (List.finRange L) (fun j => (Layout.blockVars blk j).length)
    (fun j => (Expr.mul (F.tabExpr i j) (G.tabExpr i' j)).size +
      ((F.mul G).tabExpr (i, i') j).size + 2)
    (fun j => F.tabExpr i j)
    (2 * Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) +
      2 * Expr.sizeList ((List.finRange L).map fun j => G.tabExpr i' j) + 3)
    (fun j _ => by have := F.two_pow_le_size_tabExpr i j; omega)
    (fun j hj => by
      have h1 : ((F.mul G).tabExpr (i, i') j).size ≤
          (F.tabExpr i j).size + (G.tabExpr i' j).size := size_tabExpr_mul_le F G (i, i') j
      have h2 := Expr.size_le_sizeList (List.mem_map_of_mem (f := fun j => F.tabExpr i j) hj)
      have h3 := Expr.size_le_sizeList (List.mem_map_of_mem (f := fun j => G.tabExpr i' j) hj)
      simp only [Expr.size]
      omega)
  have huu := natAbs_size_mul_le (F.coeff i) (G.coeff i')
  rw [hT, hT']
  size_simp
  generalize Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j) = A at *
  generalize Expr.sizeList ((List.finRange L).map fun j => G.tabExpr i' j) = B at *
  generalize Expr.sizeList ((List.finRange L).map fun j => (F.mul G).tabExpr (i, i') j) = C at *
  generalize Expr.sizeList ((List.finRange L).map fun j =>
    Expr.mul (F.tabExpr i j) (G.tabExpr i' j)) = AB at *
  generalize (List.map (fun j => 2 ^ (Layout.blockVars blk j).length *
    ((F.tabExpr i j).size + (G.tabExpr i' j).size + 1 +
      ((F.mul G).tabExpr (i, i') j).size + 2)) (List.finRange L)).sum = S at *
  generalize (F.coeff i).natAbs.size = u at *
  generalize (G.coeff i').natAbs.size = u' at *
  generalize (F.coeff i * G.coeff i').natAbs.size = uu at *
  generalize Atom.sizeList Γ = g at *
  generalize (List.finRange L).length = n at *
  obtain ⟨W, hW⟩ : ∃ W, W = u + A + 4 + (u' + B + 4) + g := ⟨_, rfl⟩
  rw [← hW]
  have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left 9000
    (Nat.pow_le_pow_left (show n + 1 ≤ W by omega) 2)) (show A + B + g + 4 ≤ W by omega)
  have b2 : S ≤ W * (2 * W) :=
    hS.trans (Nat.mul_le_mul (show A ≤ W by omega) (show 2 * A + 2 * B + 3 ≤ 2 * W by omega))
  have b3 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
    (show 2 * (AB + C) + n + 4 ≤ 7 * W by omega)
  have h8 : 8 ≤ W := by omega
  have hW2 : 8 * W ^ 2 ≤ W ^ 3 := by
    calc 8 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ h8
      _ = W ^ 3 := by ring
  have hW1 : 64 * W ≤ W ^ 3 := by nlinarith [hW2]
  have hW0 : 512 ≤ W ^ 3 := by nlinarith [hW1]
  linarith [b1, b2, b3, hW2, hW1, hW0]

omit [Fintype X] in
/-- **The expression of a product of two representations.** -/
@[blueprint "aux:certified-rep-mul"
  (statement := /-- \textbf{Product.} For representations $F$, $G$ in the same layout and
    $c\ge7$:
    $$\mathsf{Cert}[c,\ 30000(|[\![F]\!]|+|[\![G]\!]|+|\Gamma|)^6]\vdash\Gamma\Rightarrow
      [\![F\cdot G]\!]=[\![F]\!]\cdot[\![G]\!].$$
    Rectangular distributivity (operation depth $2+5$), then for every pair of terms the
    product of two terms, and the double sum as a sum over the pairs (a change of
    enumeration of $ss'$ entries, whose cost is quadratic in their number). -/)]
theorem toExpr_mul [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk κ)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 7 ≤ c) :
    Derives H c (30000 * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ) ^ 6)
      (Γ ⟹ᶜ [.eq (F.mul G).toExpr (.mul F.toExpr G.toExpr)]) := by
  obtain ⟨W, hW⟩ : ∃ W, W = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hW]
  have hdF := F.opDepthList_termExpr_le (enum ι)
  have hdG := G.opDepthList_termExpr_le (enum κ)
  have hn := F.card_lt_size_toExpr
  have hm := G.card_lt_size_toExpr
  have hNF := F.size_toExpr
  have hNG := G.size_toExpr
  have hpair : ∀ i i', (F.termExpr i).size + (G.termExpr i').size + 2 +
      Atom.sizeList Γ ≤ W := fun i i' => by
    have := F.size_termExpr_lt_toExpr i
    have := G.size_termExpr_lt_toExpr i'
    omega
  -- (1) rectangular distributivity
  have s1 := Lists.weaken (Γ := Γ) (Example.sum_mul_sum (H := H) (c := c)
    ((enum ι).map F.termExpr) ((enum κ).map G.termExpr) (by omega)) hΓ
  have e : (((enum ι).map F.termExpr).map fun a =>
      Expr.sum (((enum κ).map G.termExpr).map (Expr.mul a))) =
      (enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
        Expr.mul (F.termExpr i) (G.termExpr i')) := by
    simp only [List.map_map]
    rfl
  rw [e] at s1
  -- sizes and depths of the inner lists
  have hin1 : ∀ i, Expr.sizeList ((enum κ).map fun i' =>
      Expr.mul (F.termExpr i) (G.termExpr i')) ≤ Fintype.card κ * W := fun i => by
    have h := Certified.sizeList_map_le (enum κ)
      (fun i' => Expr.mul (F.termExpr i) (G.termExpr i')) W fun i' _ => by
        have := hpair i i'
        simp only [Expr.size]
        omega
    rwa [length_enum] at h
  have hin2 : ∀ i, Expr.sizeList ((enum κ).map fun i' => (F.mul G).termExpr (i, i')) ≤
      Fintype.card κ * W := fun i => by
    have h := Certified.sizeList_map_le (enum κ) (fun i' => (F.mul G).termExpr (i, i')) W
      fun i' _ => by
        have h1 : ((F.mul G).termExpr (i, i')).size ≤
            (F.termExpr i).size + (G.termExpr i').size := size_termExpr_mul_le F G (i, i')
        have := hpair i i'
        omega
    rwa [length_enum] at h
  have hd1 : ∀ i, Expr.opDepthList ((enum κ).map fun i' =>
      Expr.mul (F.termExpr i) (G.termExpr i')) ≤ 3 := fun i =>
    opDepthList_map_of_le _ _ fun i' _ => by
      simp only [Expr.opDepth, opDepth_termExpr]
      omega
  have hd2 : ∀ i, Expr.opDepthList ((enum κ).map fun i' => (F.mul G).termExpr (i, i')) ≤ 2 :=
    fun i => opDepthList_map_of_le _ _ fun i' _ => le_of_eq (opDepth_termExpr _ _)
  have hmW : Fintype.card κ + 2 ≤ W := by omega
  -- (2) the product of two terms, for every pair
  have s2 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum ι)
    (fun i => Expr.sum ((enum κ).map fun i' => Expr.mul (F.termExpr i) (G.termExpr i')))
    (fun i => Expr.sum ((enum κ).map fun i' => (F.mul G).termExpr (i, i')))
    (fun _ => 10020 * W ^ 4)
    (fun i _ => (Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum κ)
      (fun i' => Expr.mul (F.termExpr i) (G.termExpr i'))
      (fun i' => (F.mul G).termExpr (i, i')) (fun _ => 10000 * W ^ 3)
      (fun i' _ => (termExpr_mul F G i i' hΓ (by omega)).mono_cost
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hpair i i'; omega) 3)))
      hΓ (by have := hd1 i; have := hd2 i; omega)).mono_cost (by
        have h1 := hin1 i
        have h2 := hin2 i
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum]
        generalize Expr.sizeList ((enum κ).map fun i' =>
          Expr.mul (F.termExpr i) (G.termExpr i')) = A at *
        generalize Expr.sizeList ((enum κ).map fun i' => (F.mul G).termExpr (i, i')) = B at *
        generalize Fintype.card κ = m at *
        generalize Atom.sizeList Γ = g at *
        have b1 : m * (10000 * W ^ 3) ≤ W * (10000 * W ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
        have hmW' : m * W ≤ W * W := Nat.mul_le_mul_right _ (by omega)
        have b2 := Nat.mul_le_mul (show 2 * m + 2 ≤ 2 * W by omega)
          (show 2 * (A + B) + g + m + 4 ≤ 4 * (W * W) + 2 * W by omega)
        have h3 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h2 : W ^ 2 ≤ W ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        nlinarith [b1, b2, h3, h2]))
    hΓ (by
      have h1 : Expr.opDepthList ((enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
          Expr.mul (F.termExpr i) (G.termExpr i'))) ≤ 4 :=
        opDepthList_map_of_le _ _ fun i _ => by
          have := hd1 i
          simp only [Expr.opDepth]
          omega
      have h2 : Expr.opDepthList ((enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
          (F.mul G).termExpr (i, i'))) ≤ 3 :=
        opDepthList_map_of_le _ _ fun i _ => by
          have := hd2 i
          simp only [Expr.opDepth]
          omega
      omega)
  -- (3) the double sum as a sum over the pairs
  have s3 := sum_enum_prod (H := H) (c := c) (Γ := Γ) (F.mul G).termExpr (d := 2)
    (fun p => le_of_eq (opDepth_termExpr _ p)) hΓ (by omega)
  refine (Derives.eq_symm (Derives.eq_trans s1 (Derives.eq_trans s2 s3))).mono_cost ?_
  have hR := Certified.sizeList_map_le (enum ι) (fun i => Expr.sum ((enum κ).map fun i' =>
    Expr.mul (F.termExpr i) (G.termExpr i'))) (Fintype.card κ * W + 1) fun i _ => by
      have := hin1 i
      simp only [Expr.size]
      omega
  have hR' := Certified.sizeList_map_le (enum ι) (fun i => Expr.sum ((enum κ).map fun i' =>
    (F.mul G).termExpr (i, i'))) (Fintype.card κ * W + 1) fun i _ => by
      have := hin2 i
      simp only [Expr.size]
      omega
  have hP := sizeList_termExpr_mul_le F G
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, List.length_map,
    Expr.size, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
    Fintype.card_prod] at hR hR' ⊢
  generalize Expr.sizeList ((enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
    Expr.mul (F.termExpr i) (G.termExpr i'))) = R at *
  generalize Expr.sizeList ((enum ι).map fun i => Expr.sum ((enum κ).map fun i' =>
    (F.mul G).termExpr (i, i'))) = R' at *
  generalize Expr.sizeList ((enum (ι × κ)).map (F.mul G).termExpr) = P at *
  generalize Expr.sizeList ((enum ι).map F.termExpr) = NF at *
  generalize Expr.sizeList ((enum κ).map G.termExpr) = NG at *
  generalize Fintype.card ι = n at *
  generalize Fintype.card κ = m at *
  generalize Atom.sizeList Γ = g at *
  have hn1 : n + 1 ≤ W := by omega
  have hm1 : m + 1 ≤ W := by omega
  have hRQ : R ≤ W * (W * W + 1) := hR.trans (Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_right W (by omega)) 1))
  have hRQ' : R' ≤ W * (W * W + 1) := hR'.trans (Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_right W (by omega)) 1))
  have hPW : P ≤ W * W + W * W := hP.trans (Nat.add_le_add
    (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega)))
  have b1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20000 hn1) hm1)
    (show NF + 1 + (NG + 1) + 1 + (R + 1) ≤ W + W * (W * W + 1) + 2 by omega)
  have b2 : n * (10020 * W ^ 4) ≤ W * (10020 * W ^ 4) := Nat.mul_le_mul_right _ (by omega)
  have b3 := Nat.mul_le_mul (show 2 * n + 2 ≤ 2 * W by omega)
    (show 2 * (R + R') + g + n + 4 ≤ 4 * (W * (W * W + 1)) + 2 * W by omega)
  have hnm : n * m + n + 1 ≤ W * W := by nlinarith [Nat.mul_le_mul hn1 hm1]
  have b4 := Nat.mul_le_mul (Nat.mul_le_mul_left 1400 (Nat.pow_le_pow_left hnm 2))
    (show P + n + g + 4 ≤ 2 * (W * W) + 2 * W by omega)
  have hW2 : 2 ≤ W := by omega
  have p1 : 2 * W ≤ W ^ 2 := by
    calc 2 * W ≤ W * W := Nat.mul_le_mul_right _ hW2
      _ = W ^ 2 := by ring
  have p2 : 2 * W ^ 2 ≤ W ^ 3 := by
    calc 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ hW2
      _ = W ^ 3 := by ring
  have p3 : 2 * W ^ 3 ≤ W ^ 4 := by
    calc 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ hW2
      _ = W ^ 4 := by ring
  have p4 : 2 * W ^ 4 ≤ W ^ 5 := by
    calc 2 * W ^ 4 ≤ W * W ^ 4 := Nat.mul_le_mul_right _ hW2
      _ = W ^ 5 := by ring
  have p5 : 2 * W ^ 5 ≤ W ^ 6 := by
    calc 2 * W ^ 5 ≤ W * W ^ 5 := Nat.mul_le_mul_right _ hW2
      _ = W ^ 6 := by ring
  linarith [b1, b2, b3, b4, hRQ, hRQ', hPW, p1, p2, p3, p4, p5]

omit [Fintype X] in
/-- **The sum of the restrictions of a product** (the right-hand side of the parent identity
of the square lifting). -/
@[blueprint "aux:certified-rep-sum-restrict-mul"
  (statement := /-- \textbf{Sum of the restrictions of a product.} For representations $F$,
    $G$ in the same layout, a finite set $S$ of variables and $c\ge7$:
    $$\mathsf{Cert}[c,\ 80000\,(2^{|S|}(|[\![F]\!]|+|[\![G]\!]|+|\Gamma|))^6]\vdash
      \Gamma\Rightarrow[\![\textstyle\sum_a(F\cdot G)^{S\mapsto a}]\!]
      =\sum\bigl([\![F]\!]^{S\mapsto a}\cdot[\![G]\!]^{S\mapsto a}\bigr)_{a\in\{0,1\}^S}.$$
    (The restriction of a product of representations is the product of the restrictions, as
    representations; then the rule for a product and the syntactic form of the restrictions.
    This is the right-hand side of the parent identity
    $G_{\boldsymbol\lambda}=\sum_aG_{\boldsymbol\lambda_L}^{a}G_{\boldsymbol\lambda_R}^{a}$
    of the square lifting.) -/)]
theorem toExpr_sumRestrict_mul [Fintype ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
    (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (S : Finset X) (hΓ : Atom.depthList Γ ≤ c) (hc : 7 ≤ c) :
    Derives H c
      (80000 * (2 ^ S.card * (F.toExpr.size + G.toExpr.size + Atom.sizeList Γ)) ^ 6)
      (Γ ⟹ᶜ [.eq ((F.mul G).sumRestrict S).toExpr
        (.sum ((enum (S → Bool)).map fun a =>
          .mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a))))]) := by
  obtain ⟨w, hw⟩ : ∃ w, w = F.toExpr.size + G.toExpr.size + Atom.sizeList Γ := ⟨_, rfl⟩
  rw [← hw]
  have hF := Expr.size_pos F.toExpr
  have hG := Expr.size_pos G.toExpr
  have hdF := F.opDepth_toExpr_le
  have hdG := G.opDepth_toExpr_le
  have hmul := size_toExpr_mul_le F G
  have hfg : 2 * F.toExpr.size * G.toExpr.size + Atom.sizeList Γ ≤ w * w := by
    rw [hw]
    nlinarith [Nat.zero_le (F.toExpr.size * F.toExpr.size),
      Nat.zero_le (G.toExpr.size * G.toExpr.size),
      Nat.zero_le (Atom.sizeList Γ * Atom.sizeList Γ),
      Nat.zero_le (G.toExpr.size * Atom.sizeList Γ),
      Nat.mul_le_mul_right (Atom.sizeList Γ) hF]
  have t1 := toExpr_sumRestrict (H := H) (c := c) (Γ := Γ) (F.mul G) S hΓ (by omega)
  have hper : ∀ a : S → Bool, Derives H c (30200 * w ^ 6)
      (Γ ⟹ᶜ [.eq ((F.mul G).restrict (Layout.fix S a)).toExpr
        (.mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a)))]) :=
    fun a => by
      rw [restrict_mul]
      have p1 := toExpr_mul (H := H) (c := c) (Γ := Γ) (F.restrict (Layout.fix S a))
        (G.restrict (Layout.fix S a)) hΓ hc
      have q1 := Derives.eq_symm (F.toExpr_restrict (H := H) (c := c) (Γ := Γ)
        (Layout.fix S a) hΓ (by omega))
      have q2 := Derives.eq_symm (G.toExpr_restrict (H := H) (c := c) (Γ := Γ)
        (Layout.fix S a) hΓ (by omega))
      have hd1 := (F.restrict (Layout.fix S a)).opDepth_toExpr_le
      have hd2 := (G.restrict (Layout.fix S a)).opDepth_toExpr_le
      have hd3 := Literals.opDepth_restrict (Layout.fix S a) F.toExpr
      have hd4 := Literals.opDepth_restrict (Layout.fix S a) G.toExpr
      have p2 := Derives.congr_mul q1 q2 (by omega)
      refine (Derives.eq_trans p1 p2).mono_cost ?_
      have h1 := Literals.size_restrict_le (Layout.fix S a) F.toExpr
      have h2 := F.size_toExpr_restrict_le (Layout.fix S a)
      have h3 := Literals.size_restrict_le (Layout.fix S a) G.toExpr
      have h4 := G.size_toExpr_restrict_le (Layout.fix S a)
      have h5 := size_toExpr_mul_le (F.restrict (Layout.fix S a)) (G.restrict (Layout.fix S a))
      have h6 : 2 * (F.restrict (Layout.fix S a)).toExpr.size *
          (G.restrict (Layout.fix S a)).toExpr.size ≤ 2 * F.toExpr.size * G.toExpr.size :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h4
      simp only [Expr.size]
      generalize ((F.restrict (Layout.fix S a)).mul (G.restrict (Layout.fix S a))).toExpr.size
        = sm at *
      generalize (F.restrict (Layout.fix S a)).toExpr.size = f' at *
      generalize (G.restrict (Layout.fix S a)).toExpr.size = g' at *
      generalize (F.toExpr.restrict (Layout.fix S a)).size = fr at *
      generalize (G.toExpr.restrict (Layout.fix S a)).size = gr at *
      generalize F.toExpr.size = f at *
      generalize G.toExpr.size = gg at *
      generalize Atom.sizeList Γ = γ at *
      have b1 : 30000 * (f' + g' + γ) ^ 6 ≤ 30000 * w ^ 6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
      have b2 : 40 * (f + γ) ^ 3 ≤ 40 * w ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      have b3 : 40 * (gg + γ) ^ 3 ≤ 40 * w ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      have hw2 : 2 ≤ w := by omega
      have p1 : 2 * w ≤ w ^ 2 := by
        calc 2 * w ≤ w * w := Nat.mul_le_mul_right _ hw2
          _ = w ^ 2 := by ring
      have q2 : 4 ≤ w ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hw2 2)
      have q3 : 8 ≤ w ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hw2 3)
      have p3 : 4 * w ^ 2 ≤ w ^ 4 := by
        calc 4 * w ^ 2 ≤ w ^ 2 * w ^ 2 := Nat.mul_le_mul_right _ q2
          _ = w ^ 4 := by ring
      have p4 : 8 * w ^ 3 ≤ w ^ 6 := by
        calc 8 * w ^ 3 ≤ w ^ 3 * w ^ 3 := Nat.mul_le_mul_right _ q3
          _ = w ^ 6 := by ring
      have p5 : 4 * w ^ 4 ≤ w ^ 6 := by
        calc 4 * w ^ 4 ≤ w ^ 2 * w ^ 4 := Nat.mul_le_mul_right _ q2
          _ = w ^ 6 := by ring
      linarith [b1, b2, b3, p1, p3, p4, p5]
  have hd1 : Expr.opDepthList ((enum (S → Bool)).map fun a =>
      ((F.mul G).restrict (Layout.fix S a)).toExpr) ≤ 3 :=
    opDepthList_map_of_le _ _ fun a _ => opDepth_toExpr_le _
  have hd2 : Expr.opDepthList ((enum (S → Bool)).map fun a =>
      Expr.mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a))) ≤ 4 :=
    opDepthList_map_of_le _ _ fun a _ => by
      simp only [Expr.opDepth, Literals.opDepth_restrict]
      omega
  have t2 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) (enum (S → Bool))
    (fun a => ((F.mul G).restrict (Layout.fix S a)).toExpr)
    (fun a => Expr.mul (F.toExpr.restrict (Layout.fix S a))
      (G.toExpr.restrict (Layout.fix S a))) (fun _ => 30200 * w ^ 6) (fun a _ => hper a)
    hΓ (by omega)
  refine (Derives.eq_trans t1 t2).mono_cost ?_
  have hs := size_toExpr_sumRestrict_le (F.mul G) S
  have hN1 := Certified.sizeList_map_le (enum (S → Bool))
    (fun a => ((F.mul G).restrict (Layout.fix S a)).toExpr) (F.mul G).toExpr.size
    fun a _ => size_toExpr_restrict_le _ _
  have hN2 := Certified.sizeList_map_le (enum (S → Bool))
    (fun a => Expr.mul (F.toExpr.restrict (Layout.fix S a))
      (G.toExpr.restrict (Layout.fix S a))) (F.toExpr.size + G.toExpr.size + 1)
    fun a _ => by
      have h1 := Literals.size_restrict_le (Layout.fix S a) F.toExpr
      have h3 := Literals.size_restrict_le (Layout.fix S a) G.toExpr
      simp only [Expr.size]
      omega
  have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_enum, card_assign,
    Expr.size] at hN1 hN2 ⊢
  generalize Expr.sizeList ((enum (S → Bool)).map fun a =>
    ((F.mul G).restrict (Layout.fix S a)).toExpr) = N1 at *
  generalize Expr.sizeList ((enum (S → Bool)).map fun a =>
    Expr.mul (F.toExpr.restrict (Layout.fix S a)) (G.toExpr.restrict (Layout.fix S a)))
    = N2 at *
  generalize ((F.mul G).sumRestrict S).toExpr.size = s at *
  generalize (F.mul G).toExpr.size = sm at *
  generalize 2 ^ S.card = m at *
  generalize F.toExpr.size = f at *
  generalize G.toExpr.size = gg at *
  generalize Atom.sizeList Γ = γ at *
  obtain ⟨V, hV⟩ : ∃ V, V = m * w := ⟨_, rfl⟩
  rw [← hV]
  have hmV : m ≤ V := hV ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hwV : w ≤ V := hV ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hV2 : 2 ≤ V := by omega
  have hmww : m * (w * w) ≤ V * V := by
    calc m * (w * w) = m * w * w := by ring
      _ ≤ m * w * (m * w) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      _ = V * V := by rw [hV]
  have hU : m * (sm + γ) ≤ V * V :=
    (Nat.mul_le_mul_left m (show sm + γ ≤ w * w by omega)).trans hmww
  have hms : m * sm ≤ V * V :=
    (Nat.mul_le_mul_left m (show sm ≤ w * w by omega)).trans hmww
  have hmf : m * (f + gg + 1) ≤ 2 * V := by
    have := Nat.mul_le_mul_left m (show f + gg + 1 ≤ 2 * w by omega)
    rw [hV]
    linarith [this]
  have c0 : 46000 * (m * (sm + γ)) ^ 3 ≤ 46000 * V ^ 6 := by
    calc 46000 * (m * (sm + γ)) ^ 3 ≤ 46000 * (V * V) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 3)
      _ = 46000 * V ^ 6 := by ring
  have c1 : m * (30200 * w ^ 6) ≤ 30200 * V ^ 6 := by
    have h1 : m ≤ m ^ 6 := Nat.le_self_pow (by norm_num) m
    have h2 := Nat.mul_le_mul_right (w ^ 6) h1
    rw [hV, Nat.mul_pow]
    linarith [h2]
  have c2 := Nat.mul_le_mul (show 2 * m + 2 ≤ 4 * V by omega)
    (show 2 * (N1 + N2) + γ + m + 4 ≤ 2 * (V * V) + 10 * V by omega)
  have q3 : 8 ≤ V ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hV2 3)
  have q4 : 16 ≤ V ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hV2 4)
  have q5 : 32 ≤ V ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left hV2 5)
  have q6 : 64 ≤ V ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hV2 6)
  have p1 : 32 * V ≤ V ^ 6 := by
    calc 32 * V ≤ V ^ 5 * V := Nat.mul_le_mul_right _ q5
      _ = V ^ 6 := by ring
  have p2 : 16 * V ^ 2 ≤ V ^ 6 := by
    calc 16 * V ^ 2 ≤ V ^ 4 * V ^ 2 := Nat.mul_le_mul_right _ q4
      _ = V ^ 6 := by ring
  have p3 : 8 * V ^ 3 ≤ V ^ 6 := by
    calc 8 * V ^ 3 ≤ V ^ 3 * V ^ 3 := Nat.mul_le_mul_right _ q3
      _ = V ^ 6 := by ring
  linarith [c0, c1, c2, p1, p2, p3, q6, hU, hms, hmf]

end Rules

end BlockProduct

end TC0SubExp
