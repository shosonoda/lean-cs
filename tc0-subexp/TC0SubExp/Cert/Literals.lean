import TC0SubExp.Cert.Examples

/-!
# The certified arithmetic calculus: rules about Boolean side conditions

Theorem module. Derived rules of `Cert.Derives` about the literal atoms `v = b` in the
antecedent of a judgement (the Boolean side conditions of the paper: "under the literals of the
case"), each with an explicit cost and for an arbitrary set of hypotheses `H`. In all statements
`Γ` is an arbitrary context and `|Γ|` (`Atom.sizeList Γ`) its total size.

* Helpers (`Cert.Literals`): lists of literals (`Literals.IsLits`: every atom is a literal;
  such a list has operation depth `0` and its total size is its length); restriction does not
  change the operation depth and does not increase the size (`Literals.opDepth_restrict`,
  `Literals.size_restrict_le`); the list `Literals.boolLists q` of all `2 ^ q` lists of `q`
  truth values.
* Structure: `Derives.weaken_ante` (weakening of the antecedent), `Derives.weaken_lits`
  (weakening by literals: no side condition), `Derives.atom_id` (`P ⟹ P` for every atom),
  `Derives.atom_id_ctx` (`Γ ⟹ Δ` when an atom occurs on both sides), `Derives.lit_contra`
  (a variable with both literals in the antecedent: everything follows).
* **Congruence under literals**: `Derives.restrict_eq`, `Γ ⟹ e = e^ρ` when `Γ` contains the
  literal `v = ρ(v)` for every variable `v` **of `e`** fixed by `ρ`; operation depth that of
  `e`, cost `40 |e| (|e| + |Γ| + 1)`. The leaf case is one truth-table axiom per table term
  (`Derives.tab_restrict_ctx`), the nodes are the congruence rules. Transport of an equality:
  `Derives.eq_of_restrict_eq` (`Γ ⟹ a^ρ = b` gives `Γ ⟹ a = b`), `Derives.restrict_eq_of_eq`
  (`Γ ⟹ a = b` gives `Γ ⟹ a^ρ = b`), and the same with the weakening by the literals built in
  (`Derives.eq_of_restrict_eq_lits`, `Derives.restrict_eq_of_eq_lits`: from a judgement in the
  context `Γ` to the context `Λ ++ Γ`).
* **Case split over a list of variables**: `Derives.cases_list`, from derivations of
  `(x₁ = b₁), …, (x_q = b_q), Γ ⟹ Δ` for all `2 ^ q` lists `b` of truth values, a derivation
  of `Γ ⟹ Δ` of cost `∑_b s_b + 2 ^ q (4 (wt + q) + 12)` (`Derives.cases_list_sharp` with the
  factor `2 ^ q - 1`; `Derives.cases_list_le` for a uniform bound). `Derives.cases_assign` is
  the form for the consumers: the cases are the **total assignments** `a : V → Bool`, with the
  literals `x = a(x)` for `x` in an arbitrary list (`Derives.cases_assign_nodup`, with a
  slightly smaller cost, for a list without repetition).
* **The descent step**: `Derives.eq_of_forall_restrict`, if `Γ ⟹ e^{ρ_a} = d` is derivable for
  every assignment `a`, where `ρ_a` fixes variables of the list `X` to their values under `a`,
  then `Γ ⟹ e = d` (congruence under literals in every case, then the case split).

The lists of literals have three forms in the statements: `Λ` with `Literals.IsLits Λ`
(weakening), `List.zipWith Atom.lit X bs` (`cases_list`), `X.map fun v => Atom.lit v (a v)`
(`cases_assign`); `restrict_eq` only needs membership of the literals in the context.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

namespace Literals

variable {V : Type u}

/-! ### Lists of literals -/

/-- A list of atoms all of which are literals `v = b`. -/
@[blueprint "aux:cert-lit-islits"
  (statement := /-- A list of atoms is a \emph{list of literals} if each of its atoms is a
    literal $v=b$. -/)]
def IsLits (Λ : List (Atom V)) : Prop := ∀ P ∈ Λ, ∃ v b, P = Atom.lit v b

@[blueprint "aux:cert-lit-islits-pairs"
  (statement := /-- The atoms $v=b$ of a list of pairs $(v,b)$ form a list of literals. -/)]
theorem isLits_map_pair (ps : List (V × Bool)) :
    IsLits (ps.map fun p => Atom.lit p.1 p.2) := by
  intro P hP
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hP
  exact ⟨p.1, p.2, rfl⟩

@[blueprint "aux:cert-lit-islits-assign"
  (statement := /-- For a list $X$ of variables and an assignment $a$, the atoms $v=a(v)$,
    $v\in X$, form a list of literals. -/)]
theorem isLits_map_assign (X : List V) (a : V → Bool) :
    IsLits (X.map fun v => Atom.lit v (a v)) := by
  intro P hP
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hP
  exact ⟨v, a v, rfl⟩

@[blueprint "aux:cert-lit-islits-zip"
  (statement := /-- For a list $x_1,\dots,x_q$ of variables and a list $b_1,\dots,b_q$ of
    truth values, the atoms $x_i=b_i$ form a list of literals. -/)]
theorem isLits_zipWith (X : List V) (bs : List Bool) :
    IsLits (List.zipWith Atom.lit X bs) := by
  induction X generalizing bs with
  | nil => intro P hP; simp at hP
  | cons v X ih =>
    cases bs with
    | nil => intro P hP; simp at hP
    | cons b bs =>
      intro P hP
      rw [List.zipWith_cons_cons] at hP
      rcases List.mem_cons.1 hP with rfl | hP
      · exact ⟨v, b, rfl⟩
      · exact ih bs P hP

@[blueprint "aux:cert-lit-islits-append"
  (statement := /-- The concatenation of two lists of literals is a list of literals. -/)]
theorem IsLits.append {Λ Λ' : List (Atom V)} (h : IsLits Λ) (h' : IsLits Λ') :
    IsLits (Λ ++ Λ') := fun P hP =>
  (List.mem_append.1 hP).elim (h P) (h' P)

@[blueprint "aux:cert-lit-islits-depth"
  (statement := /-- A list of literals has operation depth $0$. -/)]
theorem IsLits.depthList {Λ : List (Atom V)} (h : IsLits Λ) : Atom.depthList Λ = 0 := by
  refine Nat.eq_zero_of_le_zero (Atom.depthList_le_iff.2 fun P hP => ?_)
  obtain ⟨v, b, rfl⟩ := h P hP
  exact le_rfl

@[blueprint "aux:cert-lit-islits-depth-le"
  (statement := /-- A list of literals has operation depth $\le c$ for every $c$. -/)]
theorem IsLits.depthList_le {Λ : List (Atom V)} (h : IsLits Λ) (c : ℕ) :
    Atom.depthList Λ ≤ c := by
  rw [h.depthList]
  exact Nat.zero_le c

@[blueprint "aux:cert-lit-islits-size"
  (statement := /-- The total size of a list of literals is its length. -/)]
theorem IsLits.sizeList {Λ : List (Atom V)} (h : IsLits Λ) : Atom.sizeList Λ = Λ.length := by
  induction Λ with
  | nil => rfl
  | cons P Λ ih =>
    obtain ⟨v, b, rfl⟩ := h _ List.mem_cons_self
    rw [Atom.sizeList_cons, ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ), List.length_cons,
      Atom.size]
    omega

/-! ### Restriction: operation depth, size, variables -/

@[blueprint "aux:cert-lit-opdepthlist-map"
  (statement := /-- If a map $\varphi$ of expressions keeps the operation depth of every entry
    of a list, the list and its image have the same largest operation depth. -/)]
theorem opDepthList_map_eq {φ : Expr V → Expr V} (es : List (Expr V))
    (h : ∀ e ∈ es, (φ e).opDepth = e.opDepth) : opDepthList (es.map φ) = opDepthList es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, opDepthList]
    rw [h e List.mem_cons_self, ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]

/-- Restriction does not change the operation depth. -/
@[blueprint "aux:cert-lit-opdepth-restrict"
  (statement := /-- Restriction does not change the operation depth:
    $\mathrm{od}(e^\rho)=\mathrm{od}(e)$. -/)]
theorem opDepth_restrict (ρ : V → Option Bool) (e : Expr V) :
    (e.restrict ρ).opDepth = e.opDepth := by
  induction e with
  | const k => rfl
  | tab xs f => rfl
  | neg a ih => simp only [restrict, opDepth, ih]
  | add a b iha ihb => simp only [restrict, opDepth, iha, ihb]
  | mul a b iha ihb => simp only [restrict, opDepth, iha, ihb]
  | sum es ih => simp only [restrict, opDepth, restrictList_eq_map, opDepthList_map_eq es ih]
  | prod es ih => simp only [restrict, opDepth, restrictList_eq_map, opDepthList_map_eq es ih]

@[blueprint "aux:cert-lit-opdepthlist-restrict"
  (statement := /-- Restriction does not change the largest operation depth of a list of
    expressions. -/)]
theorem opDepthList_map_restrict (ρ : V → Option Bool) (es : List (Expr V)) :
    opDepthList (es.map (restrict ρ)) = opDepthList es :=
  opDepthList_map_eq es fun e _ => opDepth_restrict ρ e

@[blueprint "aux:cert-lit-entry-le-tabwidth"
  (statement := /-- Every entry $f(a)$ of a truth table at a list $a$ of $q$ truth values has
    at most $w(f)$ binary digits, $w(f)$ the width of the table on $q$ variables. -/)]
theorem natAbs_size_le_tabWidth (f : List Bool → ℤ) (l : List Bool) :
    (f l).natAbs.size ≤ tabWidth l.length f := by
  have h := Finset.le_sup (f := fun a : Fin l.length → Bool => (f (List.ofFn a)).natAbs.size)
    (Finset.mem_univ l.get)
  simpa only [tabWidth, List.ofFn_get] using h

@[blueprint "aux:cert-lit-tabwidth-restrict"
  (statement := /-- The restricted table $f^\rho(a)=f(a[\rho])$ on the variables
    $\mathbf x$ has width at most the width of $f$: its entries are entries of $f$. -/)]
theorem tabWidth_override_le (ρ : V → Option Bool) (xs : List V) (f : List Bool → ℤ) :
    tabWidth xs.length (fun a => f (overrideList ρ xs a)) ≤ tabWidth xs.length f := by
  refine Finset.sup_le fun a _ => ?_
  have h := natAbs_size_le_tabWidth f (overrideList ρ xs (List.ofFn a))
  rwa [show (overrideList ρ xs (List.ofFn a)).length = xs.length by simp [overrideList]] at h

@[blueprint "aux:cert-lit-sizelist-map"
  (statement := /-- If a map $\varphi$ of expressions does not increase the size of any entry
    of a list, it does not increase the total size of the list. -/)]
theorem sizeList_map_le {φ : Expr V → Expr V} (es : List (Expr V))
    (h : ∀ e ∈ es, (φ e).size ≤ e.size) : sizeList (es.map φ) ≤ sizeList es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.map_cons, sizeList]
    exact Nat.add_le_add (h e List.mem_cons_self)
      (ih fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- Restriction does not increase the size. -/
@[blueprint "aux:cert-lit-size-restrict"
  (statement := /-- Restriction does not increase the size: $|e^\rho|\le|e|$ (the tables keep
    their variables, and the entries of a restricted table are entries of the table). -/)]
theorem size_restrict_le (ρ : V → Option Bool) (e : Expr V) : (e.restrict ρ).size ≤ e.size := by
  induction e with
  | const k => exact le_rfl
  | tab xs f =>
    simp only [restrict, Expr.size]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (tabWidth_override_le ρ xs f) 2)
  | neg a ih => simp only [restrict, Expr.size]; omega
  | add a b iha ihb => simp only [restrict, Expr.size]; omega
  | mul a b iha ihb => simp only [restrict, Expr.size]; omega
  | sum es ih =>
    simp only [restrict, Expr.size, restrictList_eq_map]
    exact Nat.add_le_add_right (sizeList_map_le es ih) 1
  | prod es ih =>
    simp only [restrict, Expr.size, restrictList_eq_map]
    exact Nat.add_le_add_right (sizeList_map_le es ih) 1

@[blueprint "aux:cert-lit-sizelist-restrict"
  (statement := /-- Restriction does not increase the total size of a list of
    expressions. -/)]
theorem sizeList_map_restrict_le (ρ : V → Option Bool) (es : List (Expr V)) :
    sizeList (es.map (restrict ρ)) ≤ sizeList es :=
  sizeList_map_le es fun e _ => size_restrict_le ρ e

@[blueprint "aux:cert-lit-mem-varslist"
  (statement := /-- A variable of an entry of a list of expressions is a variable of the
    list. -/)]
theorem mem_varsList {v : V} {e : Expr V} {es : List (Expr V)} (he : e ∈ es)
    (hv : v ∈ e.vars) : v ∈ varsList es := by
  induction es with
  | nil => simp at he
  | cons e' es ih =>
    simp only [varsList, List.mem_append]
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl hv
    · exact Or.inr (ih he)

/-! ### All lists of truth values of a given length -/

/-- The list of all `2 ^ q` lists of `q` truth values (the last entry varies slowest). -/
@[blueprint "aux:cert-lit-boollists"
  (statement := /-- $\mathrm{boolLists}(q)$ is the list of all $2^q$ lists
    $(b_1,\dots,b_q)\in\{0,1\}^q$ of truth values, defined by
    $\mathrm{boolLists}(0)=(())$ and $\mathrm{boolLists}(q+1)=
    (b\,1)_{b\in\mathrm{boolLists}(q)}\mathbin{+\!\!+}(b\,0)_{b\in\mathrm{boolLists}(q)}$. -/)]
def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | q + 1 => (boolLists q).map (· ++ [true]) ++ (boolLists q).map (· ++ [false])

@[blueprint "aux:cert-lit-boollists-length"
  (statement := /-- $\mathrm{boolLists}(q)$ has $2^q$ entries. -/)]
theorem length_boolLists (q : ℕ) : (boolLists q).length = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [boolLists, List.length_append, List.length_map, ih]
    omega

@[blueprint "aux:cert-lit-boollists-mem"
  (statement := /-- A list of truth values belongs to $\mathrm{boolLists}(q)$ iff its length
    is $q$. -/)]
theorem mem_boolLists {q : ℕ} {bs : List Bool} : bs ∈ boolLists q ↔ bs.length = q := by
  induction q generalizing bs with
  | zero => simp [boolLists]
  | succ q ih =>
    simp only [boolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp [ih.1 hl]
    · intro h
      rcases List.eq_nil_or_concat bs with rfl | ⟨l, b, rfl⟩
      · simp at h
      · have hl : l.length = q := by simpa using h
        cases b
        · exact Or.inr ⟨l, ih.2 hl, by simp⟩
        · exact Or.inl ⟨l, ih.2 hl, by simp⟩

@[blueprint "aux:cert-lit-boollists-sum-succ"
  (statement := /-- $\sum_{b\in\mathrm{boolLists}(q+1)}t(b)=
    \sum_{b\in\mathrm{boolLists}(q)}t(b\,1)+\sum_{b\in\mathrm{boolLists}(q)}t(b\,0)$. -/)]
theorem sum_boolLists_succ (q : ℕ) (t : List Bool → ℕ) :
    ((boolLists (q + 1)).map t).sum = ((boolLists q).map fun bs => t (bs ++ [true])).sum +
      ((boolLists q).map fun bs => t (bs ++ [false])).sum := by
  simp only [boolLists, List.map_append, List.sum_append, List.map_map]
  rfl

@[blueprint "aux:cert-lit-boollists-sum-le"
  (statement := /-- If $t(b)\le s$ for every list $b$ of $q$ truth values, then
    $\sum_{b\in\mathrm{boolLists}(q)}t(b)\le2^q\,s$. -/)]
theorem sum_boolLists_le (q : ℕ) (t : List Bool → ℕ) (s : ℕ)
    (h : ∀ bs : List Bool, bs.length = q → t bs ≤ s) :
    ((boolLists q).map t).sum ≤ 2 ^ q * s := by
  have h1 := List.sum_le_length_nsmul ((boolLists q).map t) s (by
    intro x hx
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 hx
    exact h bs (mem_boolLists.1 hbs))
  simpa [length_boolLists] using h1

/-- For a list of variables without repetition, every list of truth values of the same length
is the list of the values of an assignment. -/
@[blueprint "aux:cert-lit-exists-assign"
  (statement := /-- Let $x_1,\dots,x_q$ be a list of variables without repetition and
    $b_1,\dots,b_q$ truth values. Then there is an assignment $a$ with $a(x_i)=b_i$ for all
    $i$: the list of the literals $x_i=b_i$ is the list of the literals $x_i=a(x_i)$. -/)]
theorem exists_assign (X : List V) (hX : X.Nodup) (bs : List Bool) (hbs : bs.length = X.length) :
    ∃ a : V → Bool, List.zipWith Atom.lit X bs = X.map fun v => Atom.lit v (a v) := by
  classical
  induction X generalizing bs with
  | nil => exact ⟨fun _ => false, by simp⟩
  | cons v X ih =>
    obtain ⟨hv, hX'⟩ := List.nodup_cons.1 hX
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      obtain ⟨a, ha⟩ := ih hX' bs (by simpa using hbs)
      refine ⟨Function.update a v b, ?_⟩
      rw [List.zipWith_cons_cons, List.map_cons, Function.update_self, ha]
      congr 1
      refine List.map_congr_left fun w hw => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hv)]

/-! ### Arithmetic of the cost of `restrict_eq` -/

@[blueprint "aux:cert-lit-cost-sum"
  (statement := /-- For a list $e_1,\dots,e_m$ of expressions and a number $W$:
    $\sum_j(40|e_j|-20)W+20mW\le40\bigl(\sum_j|e_j|\bigr)W$. -/)]
theorem sum_cost_le (es : List (Expr V)) (W : ℕ) :
    (es.map fun e => (40 * e.size - 20) * W).sum + 20 * es.length * W ≤
      40 * sizeList es * W := by
  induction es with
  | nil => simp [sizeList]
  | cons e es ih =>
    have he := size_pos e
    have h1 : (40 * e.size - 20) * W + 20 * W = 40 * e.size * W := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    simp only [List.map_cons, List.sum_cons, List.length_cons, sizeList]
    have h2 : 20 * (es.length + 1) * W = 20 * es.length * W + 20 * W := by ring
    have h3 : 40 * (e.size + sizeList es) * W = 40 * e.size * W + 40 * sizeList es * W := by
      ring
    omega

end Literals

namespace Derives

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ}

/-! ### Weakening, identity, contradiction -/

/-- Weakening of the antecedent. -/
@[blueprint "aux:cert-lit-weaken-ante"
  (statement := /-- \emph{Weakening of the antecedent.} From
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$, if
    $\Gamma\subseteq\Gamma'$ and the atoms of $\Gamma'$ have operation depth $\le c$:
    $\mathsf{Cert}[c,\ s+\mathrm{wt}(\Gamma'\Rightarrow\Delta)]\vdash_{\mathcal H}
    \Gamma'\Rightarrow\Delta$. -/)]
theorem weaken_ante {s : ℕ} {Γ Γ' Δ : List (Atom V)} (h : Derives H c s (Γ ⟹ᶜ Δ))
    (hΓ : Γ ⊆ Γ') (hc : Atom.depthList Γ' ≤ c) :
    Derives H c (s + (Γ' ⟹ᶜ Δ).weight) (Γ' ⟹ᶜ Δ) :=
  struct h hΓ (List.Subset.refl Δ) (Judgement.depth_le_iff.2
    ⟨Atom.depthList_le_iff.1 hc, (Judgement.depth_le_iff.1 h.depth_le).2⟩)

/-- Weakening by a list of literals: no side condition. -/
@[blueprint "aux:cert-lit-weaken-lits"
  (statement := /-- \emph{Weakening by literals.} From
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$ and a list $\Lambda$ of
    $p$ literals: $\mathsf{Cert}[c,\ s+p+\mathrm{wt}(\Gamma\Rightarrow\Delta)]
    \vdash_{\mathcal H}\Lambda,\Gamma\Rightarrow\Delta$. -/)]
theorem weaken_lits {s : ℕ} {Γ Δ : List (Atom V)} (Λ : List (Atom V))
    (hΛ : Literals.IsLits Λ) (h : Derives H c s (Γ ⟹ᶜ Δ)) :
    Derives H c (s + Λ.length + (Γ ⟹ᶜ Δ).weight) (Λ ++ Γ ⟹ᶜ Δ) := by
  have hd := Judgement.depth_le_iff.1 h.depth_le
  refine (weaken_ante h (List.subset_append_right Λ Γ)
    (Atom.depthList_le_iff.2 fun P hP => ?_)).mono_cost ?_
  · rcases List.mem_append.1 hP with hP | hP
    · exact Atom.depthList_le_iff.1 (hΛ.depthList_le c) P hP
    · exact hd.1 P hP
  · simp only [Judgement.weight_mk, Atom.sizeList_append, hΛ.sizeList]
    omega

/-- The identity judgement `P ⟹ P`, for every atom. -/
@[blueprint "aux:cert-lit-atom-id"
  (statement := /-- \emph{Identity.} For every atom $P$ of operation depth $\le c$:
    $\mathsf{Cert}[c,\ 12|P|+5]\vdash_{\mathcal H}P\Rightarrow P$. For a literal this is a
    truth table on one variable; for an equality $a=b$ symmetry twice
    ($a=b\Rightarrow b=a$ and $b=a\Rightarrow a=b$) and a cut on $b=a$; for $0\le a$
    reflexivity, the congruence $a=a,\ 0\le a\Rightarrow0\le a$ and a cut on $a=a$. -/)]
theorem atom_id (P : Atom V) (hP : P.depth ≤ c) :
    Derives H c (12 * P.size + 5) ([P] ⟹ᶜ [P]) := by
  cases P with
  | lit v b =>
    have h : Derives H c _ ([Atom.lit v b] ⟹ᶜ [Atom.lit v b]) :=
      ax (.tt [v] [.lit v b] [.lit v b] (by simp [Atom.vars]) (by simp [Atom.vars])
        (fun σ hσ => ⟨_, List.mem_singleton_self _, hσ _ (List.mem_singleton_self _)⟩))
        (by simp [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth])
    exact h.mono_cost (by simp [Axiom.cost, Atom.size])
  | eq a b =>
    have hab : max a.opDepth b.opDepth ≤ c := hP
    have hba : (Atom.eq b a).depth ≤ c := by simp only [Atom.depth]; omega
    have h1 : Derives H c _ ([Atom.eq a b] ⟹ᶜ [Atom.eq b a]) :=
      ax (.symm a b) (Judgement.depth_le_iff.2
        ⟨by simpa [Axiom.judgement] using hP, by simpa [Axiom.judgement] using hba⟩)
    have h2 : Derives H c _ ([Atom.eq b a] ⟹ᶜ [Atom.eq a b]) :=
      ax (.symm b a) (Judgement.depth_le_iff.2
        ⟨by simpa [Axiom.judgement] using hba, by simpa [Axiom.judgement] using hP⟩)
    have e1 := struct h1 (List.Subset.refl [Atom.eq a b])
      (show [Atom.eq b a] ⊆ [Atom.eq b a, Atom.eq a b] by simp)
      (Judgement.depth_le_iff.2 ⟨by simpa using hP, by simpa using ⟨hba, hP⟩⟩)
    have e2 := struct h2 (show [Atom.eq b a] ⊆ [Atom.eq b a, Atom.eq a b] by simp)
      (List.Subset.refl [Atom.eq a b])
      (Judgement.depth_le_iff.2 ⟨by simpa using ⟨hba, hP⟩, by simpa using hP⟩)
    refine (cut (Atom.eq b a) e1 e2).mono_cost ?_
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size]
    omega
  | nonneg a =>
    have ha : a.opDepth ≤ c := hP
    have haa : (Atom.eq a a).depth ≤ c := by simp only [Atom.depth]; omega
    have h1 : Derives H c _ ([] ⟹ᶜ [Atom.eq a a]) :=
      ax (.refl a) (Judgement.depth_le_iff.2
        ⟨by simp [Axiom.judgement], by simpa [Axiom.judgement] using haa⟩)
    have h2 : Derives H c _ ([Atom.eq a a, Atom.nonneg a] ⟹ᶜ [Atom.nonneg a]) :=
      ax (.congrNonneg a a) (Judgement.depth_le_iff.2
        ⟨by simpa [Axiom.judgement] using ⟨haa, hP⟩, by simpa [Axiom.judgement] using hP⟩)
    have e1 := struct h1 (List.nil_subset [Atom.nonneg a])
      (show [Atom.eq a a] ⊆ [Atom.eq a a, Atom.nonneg a] by simp)
      (Judgement.depth_le_iff.2 ⟨by simpa using hP, by simpa using ⟨haa, hP⟩⟩)
    refine (cut (Atom.eq a a) e1 h2).mono_cost ?_
    simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size]
    omega

/-- A judgement with a common atom on both sides. -/
@[blueprint "aux:cert-lit-atom-id-ctx"
  (statement := /-- \emph{Identity under a context.} If an atom $P$ occurs in $\Gamma$ and in
    $\Delta$, and $\mathrm{od}(\Gamma\Rightarrow\Delta)\le c$:
    $\mathsf{Cert}[c,\ 12|P|+5+\mathrm{wt}(\Gamma\Rightarrow\Delta)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. -/)]
theorem atom_id_ctx {Γ Δ : List (Atom V)} (P : Atom V) (hΓ : P ∈ Γ) (hΔ : P ∈ Δ)
    (hc : (Γ ⟹ᶜ Δ).depth ≤ c) :
    Derives H c (12 * P.size + 5 + (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) :=
  struct (atom_id P ((Judgement.depth_le_iff.1 hc).1 P hΓ)) (by simpa using hΓ)
    (by simpa using hΔ) hc

/-- A variable with both literals in the antecedent: every succedent follows. -/
@[blueprint "aux:cert-lit-contra"
  (statement := /-- \emph{Contradictory literals.} If the literals $v=1$ and $v=0$ both occur
    in $\Gamma$ and $\mathrm{od}(\Gamma\Rightarrow\Delta)\le c$:
    $\mathsf{Cert}[c,\ \mathrm{wt}(\Gamma\Rightarrow\Delta)+6]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$ (the truth table $v=1,\ v=0\Rightarrow$ on one variable, and
    weakening). -/)]
theorem lit_contra {Γ Δ : List (Atom V)} (v : V) (h₁ : Atom.lit v true ∈ Γ)
    (h₀ : Atom.lit v false ∈ Γ) (hc : (Γ ⟹ᶜ Δ).depth ≤ c) :
    Derives H c ((Γ ⟹ᶜ Δ).weight + 6) (Γ ⟹ᶜ Δ) := by
  have h : Derives H c _ ([Atom.lit v true, Atom.lit v false] ⟹ᶜ []) :=
    ax (.tt [v] [.lit v true, .lit v false] [] (by simp [Atom.vars]) (by simp)
      (fun σ hσ => by
        have h1 : σ v = true := hσ (.lit v true) (by simp)
        have h0 : σ v = false := hσ (.lit v false) (by simp)
        rw [h1] at h0
        cases h0))
      (by simp [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth])
  refine (struct h (by simp [h₁, h₀]) (List.nil_subset Δ) hc).mono_cost ?_
  simp only [Axiom.cost, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
    List.length_cons, List.length_nil]
  omega

/-! ### Congruence under literals -/

/-- The certified restriction of one table under a context that contains the literals of the
partial assignment on the variables of the table: one truth-table axiom on these variables,
and a weakening. -/
@[blueprint "aux:cert-lit-tab-restrict"
  (statement := /-- \emph{Restriction of a table under a context.} Let
    $T=\mathrm{Tab}_f(\mathbf x)$ be a table term, $\rho$ a partial assignment, and $\Gamma$ a
    list of atoms of operation depth $\le c$ that contains the literal $v=\rho(v)$ for every
    variable $v$ of $\mathbf x$ fixed by $\rho$. Then
    $\mathsf{Cert}[c,\ 2|T|^2+2|T|+|\Gamma|+2]\vdash_{\mathcal H}
    \Gamma\Rightarrow T=T^\rho$: one truth-table axiom on $\mathbf x$, whose antecedent is the
    list of the literals $v=\rho(v)$ for the fixed $v\in\mathbf x$, and a weakening. (Paper,
    Lemma \texttt{lem:tablerestrict}: ``the old table after substitution and the restricted
    table select the same integer entry''.) -/)]
theorem tab_restrict_ctx {Γ : List (Atom V)} (xs : List V) (f : List Bool → ℤ)
    (ρ : V → Option Bool) (hρ : ∀ v ∈ xs, ∀ b, ρ v = some b → Atom.lit v b ∈ Γ)
    (hΓ : Atom.depthList Γ ≤ c) :
    Derives H c (2 * (tab xs f).size ^ 2 + 2 * (tab xs f).size + Atom.sizeList Γ + 2)
      (Γ ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)]) := by
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : List (Atom V), Λ = xs.filterMap fun v => (ρ v).map (Atom.lit v) :=
    ⟨_, rfl⟩
  have hmem : ∀ P ∈ Λ, ∃ v ∈ xs, ∃ b, ρ v = some b ∧ P = Atom.lit v b := by
    intro P hP
    rw [hΛdef] at hP
    obtain ⟨v, hv, hPv⟩ := List.mem_filterMap.1 hP
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hPv
    exact ⟨v, hv, b, hb, rfl⟩
  have hΛ : Literals.IsLits Λ := fun P hP => by
    obtain ⟨v, -, b, -, rfl⟩ := hmem P hP
    exact ⟨v, b, rfl⟩
  have hlen : Λ.length ≤ xs.length := by
    rw [hΛdef]
    exact List.length_filterMap_le _ _
  have hdeq : (Atom.eq (tab xs f) ((tab xs f).restrict ρ)).depth ≤ c := by
    simp [Atom.depth, opDepth, restrict]
  have hax : Derives H c _ (Λ ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)]) :=
    ax (.tt xs Λ [.eq (tab xs f) ((tab xs f).restrict ρ)]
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
            rw [hΛdef]
            exact List.mem_filterMap.2 ⟨v, hv, by simp [hb]⟩
          exact (hσ (.lit v b) hmemΛ).symm))
      (Judgement.depth_le_iff.2
        ⟨fun P hP => Atom.depthList_le_iff.1 (hΛ.depthList_le c) P hP,
          by simpa [Axiom.judgement] using hdeq⟩)
  refine (struct hax (fun P hP => ?_) (List.Subset.refl _)
    (Judgement.depth_le_iff.2 ⟨Atom.depthList_le_iff.1 hΓ, by simpa using hdeq⟩)).mono_cost ?_
  · obtain ⟨v, hv, b, hb, rfl⟩ := hmem P hP
    exact hρ v hv b hb
  · have hn' := Literals.size_restrict_le ρ (tab xs f)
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
    nlinarith [h1, hA, hB, hC, hP, hn']

/-- The cost form of the induction for `restrict_eq`: every node of the expression is charged
a multiple of a common bound `W ≥ |e| + |Γ| + 1`. -/
@[blueprint "aux:cert-lit-restrict-eq-aux"
  (statement := /-- \emph{Congruence under literals, inductive form.} Let $\rho$ be a partial
    assignment, $\Gamma$ a list of atoms of operation depth $\le c$ and $W$ a number. For
    every expression $e$ with $\mathrm{od}(e)\le c$ and $|e|+|\Gamma|+1\le W$ such that
    $\Gamma$ contains the literal $v=\rho(v)$ for every variable $v$ of $e$ fixed by $\rho$:
    $\mathsf{Cert}[c,\ (40|e|-20)\,W]\vdash_{\mathcal H}\Gamma\Rightarrow e=e^\rho$.
    Induction on $e$: a table term by one truth-table axiom, a constant by reflexivity, and
    $-$, $+$, $\cdot$, $\sum$, $\prod$ by the congruence rules; a node with $m$ arguments
    costs at most $(10m+10)W$, which is the difference of the potentials
    $(40|e|-20)W$. -/)]
theorem restrict_eq_aux {Γ : List (Atom V)} (ρ : V → Option Bool) (hΓ : Atom.depthList Γ ≤ c)
    (W : ℕ) (e : Expr V) :
    (∀ v ∈ e.vars, ∀ b, ρ v = some b → Atom.lit v b ∈ Γ) → e.opDepth ≤ c →
      e.size + Atom.sizeList Γ + 1 ≤ W →
      Derives H c ((40 * e.size - 20) * W) (Γ ⟹ᶜ [.eq e (e.restrict ρ)]) := by
  induction e with
  | const k =>
    intro _ hc hW
    have hn := size_pos (const k : Expr V)
    refine (eq_refl (H := H) (const k) hΓ hc).mono_cost ?_
    calc 4 * (const k : Expr V).size + 2 * Atom.sizeList Γ + 4 ≤ 20 * W := by omega
      _ ≤ (40 * (const k : Expr V).size - 20) * W := Nat.mul_le_mul_right W (by omega)
  | tab xs f =>
    intro hρ _ hW
    have hn := size_pos (tab xs f)
    refine (tab_restrict_ctx (H := H) xs f ρ hρ hΓ).mono_cost ?_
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
    have h := congr_neg (ih hρ (by omega) (by omega))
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
    have h := congr_add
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
    have h := congr_mul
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
    have h := congr_sum_map (H := H) (c := c) (Γ := Γ) es (fun e => e) (restrict ρ)
      (fun e => (40 * e.size - 20) * W)
      (fun e he => ih e he (fun v hv => hρ v (Literals.mem_varsList he hv))
        (by have := opDepthList_le_iff.1 (le_refl (opDepthList es)) e he; omega)
        (by have := size_le_sizeList he; omega))
      hΓ (by rw [List.map_id', Literals.opDepthList_map_restrict]; omega)
    rw [List.map_id'] at h
    simp only [restrict, restrictList_eq_map]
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
    have h := congr_prod_map (H := H) (c := c) (Γ := Γ) es (fun e => e) (restrict ρ)
      (fun e => (40 * e.size - 20) * W)
      (fun e he => ih e he (fun v hv => hρ v (Literals.mem_varsList he hv))
        (by have := opDepthList_le_iff.1 (le_refl (opDepthList es)) e he; omega)
        (by have := size_le_sizeList he; omega))
      hΓ (by rw [List.map_id', Literals.opDepthList_map_restrict]; omega)
    rw [List.map_id'] at h
    simp only [restrict, restrictList_eq_map]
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

/-- **Congruence under literals**: under a context that contains the literals of a partial
assignment `ρ` on the variables of `e`, the expression `e` equals its restriction. -/
@[blueprint "aux:cert-lit-restrict-eq"
  (statement := /-- \textbf{Congruence under literals.} Let $e$ be an expression with
    $\mathrm{od}(e)\le c$, $\rho$ a partial assignment, and $\Gamma$ a list of atoms of
    operation depth $\le c$ that contains the literal $v=\rho(v)$ for every variable $v$
    \emph{of $e$} fixed by $\rho$. Then
    $$\mathsf{Cert}\bigl[c,\ 40\,|e|\,(|e|+|\Gamma|+1)\bigr]\vdash_{\mathcal H}
      \Gamma\Rightarrow e=e^\rho .$$
    The derivation has the operation depth of $e$: one truth-table axiom per table term of
    $e$, and the congruence rules through $-$, $+$, $\cdot$, $\sum$, $\prod$. (Paper:
    ``formula congruence under its defining literals''; Lemma \texttt{lem:tablerestrict} for
    an arbitrary expression.) -/)]
theorem restrict_eq {Γ : List (Atom V)} (e : Expr V) (ρ : V → Option Bool)
    (hρ : ∀ v ∈ e.vars, ∀ b, ρ v = some b → Atom.lit v b ∈ Γ) (hΓ : Atom.depthList Γ ≤ c)
    (hc : e.opDepth ≤ c) :
    Derives H c (40 * e.size * (e.size + Atom.sizeList Γ + 1))
      (Γ ⟹ᶜ [.eq e (e.restrict ρ)]) :=
  (restrict_eq_aux ρ hΓ _ e hρ hc le_rfl).mono_cost
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- From an equality for the restriction to the equality for the expression, in a context
that contains the literals. -/
@[blueprint "aux:cert-lit-eq-of-restrict-eq"
  (statement := /-- \emph{Removing a restriction.} Let $\Gamma$ contain the literal
    $v=\rho(v)$ for every variable $v$ of $a$ fixed by $\rho$. From
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow a^\rho=b$:
    $$\mathsf{Cert}\bigl[c,\ s+40|a|(|a|+|\Gamma|+1)+24|a|+12|b|+6|\Gamma|+24\bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow a=b .$$ -/)]
theorem eq_of_restrict_eq {Γ : List (Atom V)} {s : ℕ} {a b : Expr V} (ρ : V → Option Bool)
    (hρ : ∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Γ)
    (h : Derives H c s (Γ ⟹ᶜ [.eq (a.restrict ρ) b])) :
    Derives H c (s + 40 * a.size * (a.size + Atom.sizeList Γ + 1) + 24 * a.size +
        12 * b.size + 6 * Atom.sizeList Γ + 24) (Γ ⟹ᶜ [.eq a b]) := by
  obtain ⟨hΓ, ha, _⟩ := depth_eq h
  rw [Literals.opDepth_restrict] at ha
  have hs := Literals.size_restrict_le ρ a
  refine (eq_trans (restrict_eq a ρ hρ hΓ ha) h).mono_cost ?_
  omega

/-- From an equality for an expression to the equality for its restriction, in a context that
contains the literals. -/
@[blueprint "aux:cert-lit-restrict-eq-of-eq"
  (statement := /-- \emph{Introducing a restriction.} Let $\Gamma$ contain the literal
    $v=\rho(v)$ for every variable $v$ of $a$ fixed by $\rho$. From
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow a=b$:
    $$\mathsf{Cert}\bigl[c,\ s+40|a|(|a|+|\Gamma|+1)+40|a|+12|b|+10|\Gamma|+36\bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow a^\rho=b .$$ -/)]
theorem restrict_eq_of_eq {Γ : List (Atom V)} {s : ℕ} {a b : Expr V} (ρ : V → Option Bool)
    (hρ : ∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Γ)
    (h : Derives H c s (Γ ⟹ᶜ [.eq a b])) :
    Derives H c (s + 40 * a.size * (a.size + Atom.sizeList Γ + 1) + 40 * a.size +
        12 * b.size + 10 * Atom.sizeList Γ + 36) (Γ ⟹ᶜ [.eq (a.restrict ρ) b]) := by
  obtain ⟨hΓ, ha, _⟩ := depth_eq h
  have hs := Literals.size_restrict_le ρ a
  refine (eq_trans (eq_symm (restrict_eq a ρ hρ hΓ ha)) h).mono_cost ?_
  omega

/-- The form of the descent: from `Γ ⟹ a^ρ = b`, the equality `a = b` under the literals of
`ρ` (the literals are added to the context). -/
@[blueprint "aux:cert-lit-eq-of-restrict-eq-lits"
  (statement := /-- \emph{Removing a restriction under its literals.} Let $\Lambda$ be a list
    of $p$ literals that contains the literal $v=\rho(v)$ for every variable $v$ of $a$ fixed
    by $\rho$. From $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow a^\rho=b$:
    $$\mathsf{Cert}\bigl[c,\ s+40|a|(|a|+p+|\Gamma|+1)+25|a|+13|b|+7(p+|\Gamma|)+26\bigr]
      \vdash_{\mathcal H}\Lambda,\Gamma\Rightarrow a=b .$$
    With $b=\underline0$: from the zero of the restriction $a^{S\mapsto\alpha}$ to the zero of
    $a$ in the case $S=\alpha$ (one step of the descent of Proposition
    \texttt{prop:abstractlift}). -/)]
theorem eq_of_restrict_eq_lits {Γ : List (Atom V)} {s : ℕ} {a b : Expr V}
    (ρ : V → Option Bool) (Λ : List (Atom V)) (hΛ : Literals.IsLits Λ)
    (hρ : ∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Λ)
    (h : Derives H c s (Γ ⟹ᶜ [.eq (a.restrict ρ) b])) :
    Derives H c (s + 40 * a.size * (a.size + Λ.length + Atom.sizeList Γ + 1) + 25 * a.size +
        13 * b.size + 7 * (Λ.length + Atom.sizeList Γ) + 26) (Λ ++ Γ ⟹ᶜ [.eq a b]) := by
  have hs := Literals.size_restrict_le ρ a
  refine (eq_of_restrict_eq ρ (fun v hv b' hb' => List.mem_append_left Γ (hρ v hv b' hb'))
    (weaken_lits Λ hΛ h)).mono_cost ?_
  simp only [Judgement.weight_mk, Atom.sizeList_append, hΛ.sizeList, Atom.sizeList_cons,
    Atom.sizeList_nil, Atom.size]
  have e1 : a.size + (Λ.length + Atom.sizeList Γ) + 1 =
      a.size + Λ.length + Atom.sizeList Γ + 1 := by omega
  rw [e1]
  omega

/-- The converse form: from `Γ ⟹ a = b`, the equality `a^ρ = b` under the literals of `ρ`. -/
@[blueprint "aux:cert-lit-restrict-eq-of-eq-lits"
  (statement := /-- \emph{Introducing a restriction under its literals.} Let $\Lambda$ be a
    list of $p$ literals that contains the literal $v=\rho(v)$ for every variable $v$ of $a$
    fixed by $\rho$. From $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow a=b$:
    $$\mathsf{Cert}\bigl[c,\ s+40|a|(|a|+p+|\Gamma|+1)+41|a|+13|b|+11(p+|\Gamma|)+38\bigr]
      \vdash_{\mathcal H}\Lambda,\Gamma\Rightarrow a^\rho=b .$$ -/)]
theorem restrict_eq_of_eq_lits {Γ : List (Atom V)} {s : ℕ} {a b : Expr V}
    (ρ : V → Option Bool) (Λ : List (Atom V)) (hΛ : Literals.IsLits Λ)
    (hρ : ∀ v ∈ a.vars, ∀ b', ρ v = some b' → Atom.lit v b' ∈ Λ)
    (h : Derives H c s (Γ ⟹ᶜ [.eq a b])) :
    Derives H c (s + 40 * a.size * (a.size + Λ.length + Atom.sizeList Γ + 1) + 41 * a.size +
        13 * b.size + 11 * (Λ.length + Atom.sizeList Γ) + 38)
      (Λ ++ Γ ⟹ᶜ [.eq (a.restrict ρ) b]) := by
  refine (restrict_eq_of_eq ρ (fun v hv b' hb' => List.mem_append_left Γ (hρ v hv b' hb'))
    (weaken_lits Λ hΛ h)).mono_cost ?_
  simp only [Judgement.weight_mk, Atom.sizeList_append, hΛ.sizeList, Atom.sizeList_cons,
    Atom.sizeList_nil, Atom.size]
  have e1 : a.size + (Λ.length + Atom.sizeList Γ) + 1 =
      a.size + Λ.length + Atom.sizeList Γ + 1 := by omega
  rw [e1]
  omega

/-! ### Case split over a list of variables -/

/-- The `2 ^ q`-way case split over a list of `q` variables, with the sharp count
`2 ^ q - 1` of the inner nodes of the case tree. -/
@[blueprint "aux:cert-lit-cases-list-sharp"
  (statement := /-- \emph{Case split over a list of variables, sharp form.} Let
    $X=(x_1,\dots,x_q)$ be a list of variables and
    $\mathsf{Cert}[c,t(b)]\vdash_{\mathcal H}(x_1=b_1),\dots,(x_q=b_q),\Gamma\Rightarrow\Delta$
    for every $b\in\{0,1\}^q$. Then
    $$\mathsf{Cert}\Bigl[c,\ \sum_{b\in\{0,1\}^q}t(b)+(2^q-1)\bigl(4(\mathrm{wt}(\Gamma
      \Rightarrow\Delta)+q)+12\bigr)\Bigr]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta .$$
    Induction on $q$ from the last variable: the case tree has $2^q-1$ inner nodes, each a
    case split on one bit under at most $q$ literals. Nothing is assumed about $X$ (a
    variable may occur twice: then the cases with contradictory literals are among the
    premises). -/)]
theorem cases_list_sharp (X : List V) : ∀ {Γ Δ : List (Atom V)} (t : List Bool → ℕ),
    (∀ bs : List Bool, bs.length = X.length →
      Derives H c (t bs) (List.zipWith Atom.lit X bs ++ Γ ⟹ᶜ Δ)) →
    Derives H c (((Literals.boolLists X.length).map t).sum +
      (2 ^ X.length - 1) * (4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) := by
  induction X using List.reverseRecOn with
  | nil =>
    intro Γ Δ t h
    have h0 := h [] rfl
    simpa [Literals.boolLists] using h0
  | append_singleton X v ih =>
    intro Γ Δ t h
    have hb : ∀ b : Bool, Derives H c
        (((Literals.boolLists X.length).map fun bs => t (bs ++ [b])).sum +
          (2 ^ X.length - 1) * (4 * ((Atom.lit v b :: Γ ⟹ᶜ Δ).weight + X.length) + 12))
        (Atom.lit v b :: Γ ⟹ᶜ Δ) := fun b =>
      ih (fun bs => t (bs ++ [b])) fun bs hbs => by
        have h1 := h (bs ++ [b]) (by simp [hbs])
        rwa [List.zipWith_append hbs.symm, List.zipWith_cons_cons, List.zipWith_nil_right,
          List.append_assoc, List.singleton_append] at h1
    refine (cases_lit v (hb true) (hb false)).mono_cost ?_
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
    obtain ⟨w, hw⟩ : ∃ w, w = Atom.sizeList Γ + Atom.sizeList Δ + 1 + (X.length + 1) := ⟨_, rfl⟩
    rw [e2, ← hw]
    have e3 : (2 * P + 1) * (4 * w + 12) = P * (4 * w + 12) + P * (4 * w + 12) + (4 * w + 12) := by
      ring
    rw [e3]
    omega

/-- **Case split over a list of variables.** -/
@[blueprint "aux:cert-lit-cases-list"
  (statement := /-- \textbf{Case split over a list of variables.} Let $X=(x_1,\dots,x_q)$ be
    a list of variables and
    $\mathsf{Cert}[c,t(b)]\vdash_{\mathcal H}(x_1=b_1),\dots,(x_q=b_q),\Gamma\Rightarrow\Delta$
    for every $b\in\{0,1\}^q$. Then
    $$\mathsf{Cert}\Bigl[c,\ \sum_{b\in\{0,1\}^q}t(b)+2^q\bigl(4(\mathrm{wt}(\Gamma
      \Rightarrow\Delta)+q)+12\bigr)\Bigr]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta .$$
    (Paper: ``for each prefix, the next bit is either zero or one'': the case tree with
    $2^q$ leaves; ``the exhaustive case deduction and cuts''.) -/)]
theorem cases_list (X : List V) {Γ Δ : List (Atom V)} (t : List Bool → ℕ)
    (h : ∀ bs : List Bool, bs.length = X.length →
      Derives H c (t bs) (List.zipWith Atom.lit X bs ++ Γ ⟹ᶜ Δ)) :
    Derives H c (((Literals.boolLists X.length).map t).sum +
      2 ^ X.length * (4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) :=
  (cases_list_sharp X t h).mono_cost
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)

/-- Case split over a list of variables, with a uniform bound for the cost of the cases. -/
@[blueprint "aux:cert-lit-cases-list-le"
  (statement := /-- \emph{Case split over a list of variables, uniform cost.} If
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}(x_1=b_1),\dots,(x_q=b_q),\Gamma\Rightarrow\Delta$
    for every $b\in\{0,1\}^q$, then
    $\mathsf{Cert}[c,\ 2^q(s+4(\mathrm{wt}(\Gamma\Rightarrow\Delta)+q)+12)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. -/)]
theorem cases_list_le (X : List V) {Γ Δ : List (Atom V)} {s : ℕ}
    (h : ∀ bs : List Bool, bs.length = X.length →
      Derives H c s (List.zipWith Atom.lit X bs ++ Γ ⟹ᶜ Δ)) :
    Derives H c (2 ^ X.length * (s + 4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) := by
  refine (cases_list X (fun _ => s) h).mono_cost ?_
  have h1 := Literals.sum_boolLists_le X.length (fun _ => s) s fun _ _ => le_rfl
  have e1 : 2 ^ X.length * (s + 4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12) =
      2 ^ X.length * s + 2 ^ X.length * (4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12) := by ring
  rw [e1]
  omega

/-- Case split over the assignments of a list of variables without repetition: the cases are
the total assignments, the literals of a case are `x = a x` for the variables `x` of the
list. -/
@[blueprint "aux:cert-lit-cases-assign-nodup"
  (statement := /-- \emph{Case split over the assignments of a list of variables without
    repetition.} Let $X$ be a list of $q$ variables without repetition, and suppose that for
    every assignment $a\colon V\to\{0,1\}$
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}(x=a(x))_{x\in X},\Gamma\Rightarrow\Delta$. Then
    $\mathsf{Cert}[c,\ 2^q(s+4(\mathrm{wt}(\Gamma\Rightarrow\Delta)+q)+12)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$: every list of $q$ truth values is the list
    of the values of an assignment on $X$. -/)]
theorem cases_assign_nodup (X : List V) (hX : X.Nodup) {Γ Δ : List (Atom V)} {s : ℕ}
    (h : ∀ a : V → Bool, Derives H c s ((X.map fun v => Atom.lit v (a v)) ++ Γ ⟹ᶜ Δ)) :
    Derives H c (2 ^ X.length * (s + 4 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) :=
  cases_list_le X fun bs hbs => by
    obtain ⟨a, ha⟩ := Literals.exists_assign X hX bs hbs
    rw [ha]
    exact h a

/-- **Case split over the assignments of a list of variables**: the cases are the total
assignments, the literals of a case are `x = a x` for the variables `x` of the list. Nothing
is assumed about the list. -/
@[blueprint "aux:cert-lit-cases-assign"
  (statement := /-- \textbf{Case split over the assignments of a list of variables.} Let $X$
    be a list of $q$ variables (repetitions are allowed), and suppose that for every
    assignment $a\colon V\to\{0,1\}$
    $$\mathsf{Cert}[c,s]\vdash_{\mathcal H}(x=a(x))_{x\in X},\Gamma\Rightarrow\Delta .$$
    Then $\mathsf{Cert}[c,\ 2^q(s+5(\mathrm{wt}(\Gamma\Rightarrow\Delta)+q)+12)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. (Only the values of $a$ on $X$ matter; the
    premise is stated for total assignments so that the case $X=a$ can be passed to a
    restriction $e^{X\mapsto a}$ without a change of index type. The repetitions are removed
    by one contraction in every case, then the case split is over a list without
    repetition.) -/)]
theorem cases_assign (X : List V) {Γ Δ : List (Atom V)} {s : ℕ}
    (h : ∀ a : V → Bool, Derives H c s ((X.map fun v => Atom.lit v (a v)) ++ Γ ⟹ᶜ Δ)) :
    Derives H c (2 ^ X.length * (s + 5 * ((Γ ⟹ᶜ Δ).weight + X.length) + 12)) (Γ ⟹ᶜ Δ) := by
  classical
  have hlen : X.dedup.length ≤ X.length := (List.dedup_sublist X).length_le
  have hd := Judgement.depth_le_iff.1 (h fun _ => false).depth_le
  have h' : ∀ a : V → Bool, Derives H c (s + ((Γ ⟹ᶜ Δ).weight + X.length))
      ((X.dedup.map fun v => Atom.lit v (a v)) ++ Γ ⟹ᶜ Δ) := fun a => by
    refine (weaken_ante (h a) (fun P hP => ?_)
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
  refine (cases_assign_nodup X.dedup (List.nodup_dedup X) h').mono_cost ?_
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hlen) (by omega)

/-- **The descent step**: an expression all of whose restrictions to the assignments of a list
of variables are provably equal to `d` is provably equal to `d`. -/
@[blueprint "aux:cert-lit-eq-of-forall-restrict"
  (statement := /-- \textbf{Equality from all restrictions} (the step of the descent). Let
    $X$ be a list of $q$ variables, $e,d$ expressions, and for every
    assignment $a$ let $\rho_a$ be a partial assignment such that every variable $v$ of $e$
    fixed by $\rho_a$ lies in $X$ and $\rho_a(v)=a(v)$ (for example $\rho_a=(X\mapsto a)$).
    If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow e^{\rho_a}=d$ for every $a$,
    then
    $$\mathsf{Cert}\bigl[c,\ 2^q\bigl(s+100\,(|e|+|d|+|\Gamma|+q)^2\bigr)\bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow e=d .$$
    In every case $X=a$: weakening by the literals, congruence under literals
    ($e=e^{\rho_a}$) and transitivity; then the case split over $X$. (Paper, proof of
    Proposition \texttt{prop:abstractlift}: from the restricted zeros
    $H_{i+1}(\xi,a)=0$ for all $a$ to $H_{i+1}=0$, ``the exhaustive case deduction and
    cuts''; also step (2) of Theorem \texttt{thm:two}.) -/)]
theorem eq_of_forall_restrict (X : List V) {Γ : List (Atom V)} {s : ℕ}
    (e d : Expr V) (ρ : (V → Bool) → V → Option Bool)
    (hρ : ∀ a, ∀ v ∈ e.vars, ∀ b, ρ a v = some b → v ∈ X ∧ b = a v)
    (h : ∀ a : V → Bool, Derives H c s (Γ ⟹ᶜ [.eq (e.restrict (ρ a)) d])) :
    Derives H c
      (2 ^ X.length * (s + 100 * (e.size + d.size + Atom.sizeList Γ + X.length) ^ 2))
      (Γ ⟹ᶜ [.eq e d]) := by
  have he := size_pos e
  have hd := size_pos d
  obtain ⟨M, hM⟩ : ∃ M, M = e.size + d.size + Atom.sizeList Γ + X.length := ⟨_, rfl⟩
  have hleaf : ∀ a : V → Bool, Derives H c (s + 60 * M ^ 2)
      ((X.map fun v => Atom.lit v (a v)) ++ Γ ⟹ᶜ [.eq e d]) := fun a => by
    refine (eq_of_restrict_eq_lits (ρ a) (X.map fun v => Atom.lit v (a v))
      (Literals.isLits_map_assign X a) (fun v hv b hb => ?_) (h a)).mono_cost ?_
    · obtain ⟨hvX, rfl⟩ := hρ a v hv b hb
      exact List.mem_map.2 ⟨v, hvX, rfl⟩
    · rw [List.length_map]
      have h1 : e.size * (e.size + X.length + Atom.sizeList Γ + 1) ≤ M * M :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
      nlinarith [h1, h2]
  refine (cases_assign X hleaf).mono_cost ?_
  refine Nat.mul_le_mul_left _ ?_
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size]
  rw [← hM]
  have h2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  nlinarith [h2]

end Derives

end Cert

end TC0SubExp
