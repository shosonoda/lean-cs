import TC0SubExp.Cert.Derived

/-!
# The certified arithmetic calculus: renaming of variables

Theorem module. A map `θ : V → W` of variables acts on expressions, atoms, judgements and
axioms of the certified calculus (`TC0SubExp.Cert.Defs`): a table term `tab xs f` becomes
`tab (xs.map θ) f`, a literal `lit v b` becomes `lit (θ v) b`, and nothing else changes. The map
`θ` **need not be injective**: two variables of a table may be identified, and the table keeps
its function, on the list of variables with repetitions.

* `Expr.rename`, `Atom.rename`, `Judgement.rename`, `Axiom.rename`.
* Renaming is substitution: `Expr.eval_rename : (e.rename θ).eval σ = e.eval (σ ∘ θ)`,
  `Atom.holds_rename`, `Judgement.holds_rename`; so validity is preserved
  (`Judgement.Valid.rename`), and reflected when `θ` is injective
  (`Judgement.valid_rename_iff`).
* All the measures are preserved **exactly**: `Expr.size_rename`, `Expr.opDepth_rename`,
  `Expr.width_rename`, `Atom.size_rename`, `Atom.depth_rename`, `Judgement.weight_rename`,
  `Judgement.depth_rename`; the variable occurrences are mapped (`Expr.vars_rename`,
  `Atom.vars_rename`).
* Restriction commutes with renaming: `Expr.restrict_rename`.
* Every axiom is renamed to an axiom of the same kind, with the renamed judgement
  (`Axiom.judgement_rename`) and the same cost (`Axiom.cost_rename`). The truth-table axiom on
  the list `X` becomes the truth-table axiom on `X.map θ`, a list of the same length.
* **The meta-theorem** `Derives.rename` (label `thm:cert-rename`): a certified derivation of
  `J` from `H` of operation depth `c` and cost `s` is renamed to a certified derivation of
  `J.rename θ` from `Judgement.rename θ '' H`, of the **same** operation depth and the **same**
  cost.
* Corollaries: `Derives.rename_of_hyps` (the renamed hypotheses lie in a given set),
  `Derives.rename_closed` (no hypotheses), `Judgement.rename_lits` (a judgement of literals is
  renamed to the judgement of the renamed literals) and `Derives.rename_clauses` (a derivation
  from the judgements of a list of clauses is renamed to a derivation from the judgements of
  the renamed clauses).

This is the precise form of "substitute the corresponding original variable for every endpoint
in every proof line" in the proof of the sparse case of the paper's main theorem: the
substitution is made in the certified derivation, before it is compiled.
-/

namespace TC0SubExp

namespace Cert

universe u v

/-! ### Expressions -/

namespace Expr

variable {V : Type u} {W : Type v}

mutual
/-- Renaming of the variables of an expression along `θ : V → W`: a table term on the list `xs`
becomes the table term with the same function on the list `xs.map θ`. -/
@[blueprint "def:cert-rename-expr"
  (statement := /-- The \emph{renaming} $e^\theta$ of an integer expression $e$ over $V$ along
    a map $\theta\colon V\to W$ of variables is the expression over $W$ in which every table
    term $\mathrm{Tab}_f(x_1,\dots,x_q)$ is replaced by
    $\mathrm{Tab}_f(\theta x_1,\dots,\theta x_q)$, with the same truth table $f$; constants and
    operations are unchanged. The map $\theta$ need not be injective: if it identifies two
    variables of a table, the table is kept as a function of the list of $q$ variables with
    repetitions. -/)]
def rename (θ : V → W) : Expr V → Expr W
  | const c => const c
  | tab xs f => tab (xs.map θ) f
  | neg a => neg (rename θ a)
  | add a b => add (rename θ a) (rename θ b)
  | mul a b => mul (rename θ a) (rename θ b)
  | sum es => sum (renameList θ es)
  | prod es => prod (renameList θ es)
/-- Renaming of a list of expressions, entry by entry. -/
@[blueprint "def:cert-rename-exprlist"
  (statement := /-- The renaming of a list of expressions, entry by entry (companion of
    $e\mapsto e^\theta$ in the recursion). -/)]
def renameList (θ : V → W) : List (Expr V) → List (Expr W)
  | [] => []
  | e :: es => rename θ e :: renameList θ es
end

@[simp, blueprint "aux:cert-rename-exprlist-map"
  (statement := /-- The renaming of a list of expressions is the list of the renamings of its
    entries. -/)]
theorem renameList_eq_map (θ : V → W) (es : List (Expr V)) :
    renameList θ es = es.map (rename θ) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [renameList, ih]

/-- Renaming is substitution: the value of `e.rename θ` under `σ` is the value of `e` under
`σ ∘ θ`. -/
@[simp, blueprint "aux:cert-rename-eval"
  (statement := /-- \emph{Renaming is substitution.} For $\theta\colon V\to W$, an expression
    $e$ over $V$ and an assignment $\sigma\colon W\to\{0,1\}$:
    $\mathrm{eval}_\sigma(e^\theta)=\mathrm{eval}_{\sigma\circ\theta}(e)$. -/)]
theorem eval_rename (θ : V → W) (σ : W → Bool) (e : Expr V) :
    (e.rename θ).eval σ = e.eval (σ ∘ θ) := by
  induction e with
  | const c => rfl
  | tab xs f => simp only [rename, eval, List.map_map]
  | neg a ih => simp only [rename, eval, ih]
  | add a b iha ihb => simp only [rename, eval, iha, ihb]
  | mul a b iha ihb => simp only [rename, eval, iha, ihb]
  | sum es ih =>
    simp only [rename, eval, evalList_eq_map, renameList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he
  | prod es ih =>
    simp only [rename, eval, evalList_eq_map, renameList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he

mutual
/-- Renaming preserves the size. -/
@[simp, blueprint "aux:cert-rename-size"
  (statement := /-- $|e^\theta|=|e|$: renaming preserves the size of an expression (a table
    term on $q$ variables is charged $2^q$ entries, and the renamed list of variables has the
    same length $q$, also when $\theta$ is not injective). -/)]
theorem size_rename (θ : V → W) : ∀ e : Expr V, (e.rename θ).size = e.size
  | const _ => rfl
  | tab xs f => by simp only [rename, size, List.length_map]
  | neg a => by simp only [rename, size, size_rename θ a]
  | add a b => by simp only [rename, size, size_rename θ a, size_rename θ b]
  | mul a b => by simp only [rename, size, size_rename θ a, size_rename θ b]
  | sum es => by simp only [rename, size, renameList_eq_map, sizeList_map_rename θ es]
  | prod es => by simp only [rename, size, renameList_eq_map, sizeList_map_rename θ es]
/-- Renaming preserves the total size of a list of expressions. -/
@[simp, blueprint "aux:cert-rename-sizelist"
  (statement := /-- Renaming preserves the total size of a list of expressions. -/)]
theorem sizeList_map_rename (θ : V → W) :
    ∀ es : List (Expr V), sizeList (es.map (rename θ)) = sizeList es
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, sizeList, size_rename θ e, sizeList_map_rename θ es]
end

mutual
/-- Renaming preserves the operation depth. -/
@[simp, blueprint "aux:cert-rename-opdepth"
  (statement := /-- $\mathrm{od}(e^\theta)=\mathrm{od}(e)$: renaming preserves the operation
    depth of an expression. -/)]
theorem opDepth_rename (θ : V → W) : ∀ e : Expr V, (e.rename θ).opDepth = e.opDepth
  | const _ => rfl
  | tab _ _ => rfl
  | neg a => by simp only [rename, opDepth, opDepth_rename θ a]
  | add a b => by simp only [rename, opDepth, opDepth_rename θ a, opDepth_rename θ b]
  | mul a b => by simp only [rename, opDepth, opDepth_rename θ a, opDepth_rename θ b]
  | sum es => by simp only [rename, opDepth, renameList_eq_map, opDepthList_map_rename θ es]
  | prod es => by simp only [rename, opDepth, renameList_eq_map, opDepthList_map_rename θ es]
/-- Renaming preserves the largest operation depth of a list of expressions. -/
@[simp, blueprint "aux:cert-rename-opdepthlist"
  (statement := /-- Renaming preserves the largest operation depth of a list of
    expressions. -/)]
theorem opDepthList_map_rename (θ : V → W) :
    ∀ es : List (Expr V), opDepthList (es.map (rename θ)) = opDepthList es
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, opDepthList, opDepth_rename θ e, opDepthList_map_rename θ es]
end

mutual
/-- Renaming preserves the width. -/
@[simp, blueprint "aux:cert-rename-width"
  (statement := /-- $w(e^\theta)=w(e)$: renaming preserves the width of an expression (the
    width of a table term only depends on the truth table and on the number of its
    variables). -/)]
theorem width_rename (θ : V → W) : ∀ e : Expr V, (e.rename θ).width = e.width
  | const _ => rfl
  | tab xs f => by simp only [rename, width, List.length_map]
  | neg a => by simp only [rename, width, width_rename θ a]
  | add a b => by simp only [rename, width, width_rename θ a, width_rename θ b]
  | mul a b => by simp only [rename, width, width_rename θ a, width_rename θ b]
  | sum es => by
    simp only [rename, width, renameList_eq_map, widthList_map_rename θ es, List.length_map]
  | prod es => by
    simp only [rename, width, renameList_eq_map, widthList_map_rename θ es, List.length_map]
/-- Renaming preserves the common width of a list of expressions. -/
@[simp, blueprint "aux:cert-rename-widthlist"
  (statement := /-- Renaming preserves the common width of a list of expressions. -/)]
theorem widthList_map_rename (θ : V → W) :
    ∀ es : List (Expr V), widthList (es.map (rename θ)) = widthList es
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, widthList, width_rename θ e, widthList_map_rename θ es]
end

mutual
/-- The variable occurrences of a renamed expression are the images of the variable
occurrences. -/
@[simp, blueprint "aux:cert-rename-vars"
  (statement := /-- $\mathrm{vars}(e^\theta)=\theta(\mathrm{vars}(e))$: the list of the
    variable occurrences of the renamed expression is the image under $\theta$ of the list of
    the variable occurrences, entry by entry. -/)]
theorem vars_rename (θ : V → W) : ∀ e : Expr V, (e.rename θ).vars = e.vars.map θ
  | const _ => rfl
  | tab _ _ => rfl
  | neg a => by simp only [rename, vars, vars_rename θ a]
  | add a b => by simp only [rename, vars, vars_rename θ a, vars_rename θ b, List.map_append]
  | mul a b => by simp only [rename, vars, vars_rename θ a, vars_rename θ b, List.map_append]
  | sum es => by simp only [rename, vars, renameList_eq_map, varsList_map_rename θ es]
  | prod es => by simp only [rename, vars, renameList_eq_map, varsList_map_rename θ es]
/-- The variable occurrences of a renamed list of expressions. -/
@[simp, blueprint "aux:cert-rename-varslist"
  (statement := /-- The variable occurrences of a renamed list of expressions are the images
    under $\theta$ of the variable occurrences of the list. -/)]
theorem varsList_map_rename (θ : V → W) :
    ∀ es : List (Expr V), varsList (es.map (rename θ)) = (varsList es).map θ
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, varsList, vars_rename θ e, varsList_map_rename θ es,
      List.map_append]
end

@[blueprint "aux:cert-rename-overridelist"
  (statement := /-- For $\theta\colon V\to W$, a partial assignment $\rho$ of $W$, a list
    $\mathbf x$ of variables of $V$ and a list $a$ of truth values:
    $a[\rho]$ computed on the list $\theta(\mathbf x)$ is $a[\rho\circ\theta]$ computed on the
    list $\mathbf x$. -/)]
theorem overrideList_map_left (θ : V → W) (ρ : W → Option Bool) (xs : List V)
    (a : List Bool) : overrideList ρ (xs.map θ) a = overrideList (ρ ∘ θ) xs a := by
  simp only [overrideList, List.zipWith_map_left, Function.comp_apply]

/-- Restriction commutes with renaming: restricting the renamed expression by `ρ` is renaming
the restriction by `ρ ∘ θ`. -/
@[blueprint "aux:cert-rename-restrict"
  (statement := /-- \emph{Restriction commutes with renaming.} For $\theta\colon V\to W$ and a
    partial assignment $\rho$ of $W$: $(e^\theta)^\rho=(e^{\rho\circ\theta})^\theta$. -/)]
theorem restrict_rename (θ : V → W) (ρ : W → Option Bool) (e : Expr V) :
    (e.rename θ).restrict ρ = (e.restrict (ρ ∘ θ)).rename θ := by
  induction e with
  | const c => rfl
  | tab xs f => simp only [rename, restrict, overrideList_map_left]
  | neg a ih => simp only [rename, restrict, ih]
  | add a b iha ihb => simp only [rename, restrict, iha, ihb]
  | mul a b iha ihb => simp only [rename, restrict, iha, ihb]
  | sum es ih =>
    simp only [rename, restrict, restrictList_eq_map, renameList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he
  | prod es ih =>
    simp only [rename, restrict, restrictList_eq_map, renameList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he

end Expr

/-! ### Atoms -/

namespace Atom

variable {V : Type u} {W : Type v}

/-- Renaming of the variables of an atom. -/
@[blueprint "def:cert-rename-atom"
  (statement := /-- The \emph{renaming} $P^\theta$ of an atom along $\theta\colon V\to W$: the
    literal $v=b$ becomes the literal $\theta v=b$; $a=b$ becomes $a^\theta=b^\theta$; and
    $0\le a$ becomes $0\le a^\theta$. -/)]
def rename (θ : V → W) : Atom V → Atom W
  | lit v b => lit (θ v) b
  | eq a b => eq (a.rename θ) (b.rename θ)
  | nonneg a => nonneg (a.rename θ)

@[simp, blueprint "aux:cert-rename-atom-lit"
  (statement := /-- The renaming of the literal $v=b$ is the literal $\theta v=b$. -/)]
theorem rename_lit (θ : V → W) (v : V) (b : Bool) : (lit v b).rename θ = lit (θ v) b := rfl

@[simp, blueprint "aux:cert-rename-atom-eq"
  (statement := /-- The renaming of the atom $a=b$ is the atom $a^\theta=b^\theta$. -/)]
theorem rename_eq (θ : V → W) (a b : Expr V) :
    (eq a b).rename θ = eq (a.rename θ) (b.rename θ) := rfl

@[simp, blueprint "aux:cert-rename-atom-nonneg"
  (statement := /-- The renaming of the atom $0\le a$ is the atom $0\le a^\theta$. -/)]
theorem rename_nonneg (θ : V → W) (a : Expr V) :
    (nonneg a).rename θ = nonneg (a.rename θ) := rfl

/-- A renamed atom holds under `σ` iff the atom holds under `σ ∘ θ`. -/
@[simp, blueprint "aux:cert-rename-atom-holds"
  (statement := /-- For $\theta\colon V\to W$, an atom $P$ over $V$ and an assignment
    $\sigma\colon W\to\{0,1\}$: $P^\theta$ holds under $\sigma$ if and only if $P$ holds under
    $\sigma\circ\theta$. -/)]
theorem holds_rename (θ : V → W) (σ : W → Bool) (P : Atom V) :
    (P.rename θ).Holds σ ↔ P.Holds (σ ∘ θ) := by
  cases P <;> simp only [rename, Holds, Expr.eval_rename, Function.comp_apply]

@[simp, blueprint "aux:cert-rename-atom-size"
  (statement := /-- $|P^\theta|=|P|$: renaming preserves the size of an atom. -/)]
theorem size_rename (θ : V → W) (P : Atom V) : (P.rename θ).size = P.size := by
  cases P <;> simp only [rename, size, Expr.size_rename]

@[simp, blueprint "aux:cert-rename-atom-depth"
  (statement := /-- Renaming preserves the operation depth of an atom. -/)]
theorem depth_rename (θ : V → W) (P : Atom V) : (P.rename θ).depth = P.depth := by
  cases P <;> simp only [rename, depth, Expr.opDepth_rename]

@[simp, blueprint "aux:cert-rename-atom-vars"
  (statement := /-- The variable occurrences of a renamed atom are the images under $\theta$
    of the variable occurrences of the atom. -/)]
theorem vars_rename (θ : V → W) (P : Atom V) : (P.rename θ).vars = P.vars.map θ := by
  cases P <;> simp only [rename, vars, Expr.vars_rename, List.map_append, List.map_cons,
    List.map_nil]

@[simp, blueprint "aux:cert-rename-atoms-size"
  (statement := /-- Renaming preserves the total size of a list of atoms. -/)]
theorem sizeList_map_rename (θ : V → W) (Ps : List (Atom V)) :
    sizeList (Ps.map (rename θ)) = sizeList Ps := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp only [List.map_cons, sizeList_cons, size_rename, ih]

@[simp, blueprint "aux:cert-rename-atoms-depth"
  (statement := /-- Renaming preserves the largest operation depth of a list of atoms. -/)]
theorem depthList_map_rename (θ : V → W) (Ps : List (Atom V)) :
    depthList (Ps.map (rename θ)) = depthList Ps := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp only [List.map_cons, depthList, depth_rename, ih]

/-- The side condition of the truth-table axiom is preserved: if the variables of the atoms of
a list lie in `X`, the variables of the renamed atoms lie in `X.map θ`. -/
@[blueprint "aux:cert-rename-atoms-vars-subset"
  (statement := /-- If all variables of the atoms of a list $\Gamma$ lie in a list $X$ of
    variables, then all variables of the atoms of $\Gamma^\theta$ lie in the list
    $\theta(X)$. -/)]
theorem vars_subset_map_of_mem_map (θ : V → W) {X : List V} {Γ : List (Atom V)}
    (hΓ : ∀ P ∈ Γ, P.vars ⊆ X) : ∀ P ∈ Γ.map (rename θ), P.vars ⊆ X.map θ := by
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  rw [vars_rename]
  exact List.map_subset θ (hΓ Q hQ)

end Atom

/-! ### Judgements -/

namespace Judgement

variable {V : Type u} {W : Type v}

/-- Renaming of the variables of a judgement: every atom is renamed. -/
@[blueprint "def:cert-rename-judgement"
  (statement := /-- The \emph{renaming} $J^\theta$ of a judgement
    $J=(\Gamma\Rightarrow\Delta)$ along $\theta\colon V\to W$ is
    $\Gamma^\theta\Rightarrow\Delta^\theta$: every atom of the two lists is renamed (the lists
    keep their lengths and their order; atoms that become equal are not merged). -/)]
def rename (θ : V → W) (J : Judgement V) : Judgement W :=
  J.ante.map (Atom.rename θ) ⟹ᶜ J.succ.map (Atom.rename θ)

@[simp, blueprint "aux:cert-rename-judgement-mk"
  (statement := /-- $(\Gamma\Rightarrow\Delta)^\theta=\Gamma^\theta\Rightarrow\Delta^\theta$,
    atom by atom. -/)]
theorem rename_mk (θ : V → W) (Γ Δ : List (Atom V)) :
    (Γ ⟹ᶜ Δ).rename θ = (Γ.map (Atom.rename θ) ⟹ᶜ Δ.map (Atom.rename θ)) := rfl

/-- A renamed judgement holds under `σ` iff the judgement holds under `σ ∘ θ`. -/
@[simp, blueprint "aux:cert-rename-judgement-holds"
  (statement := /-- For $\theta\colon V\to W$, a judgement $J$ over $V$ and an assignment
    $\sigma\colon W\to\{0,1\}$: $J^\theta$ holds under $\sigma$ if and only if $J$ holds under
    $\sigma\circ\theta$. -/)]
theorem holds_rename (θ : V → W) (σ : W → Bool) (J : Judgement V) :
    (J.rename θ).Holds σ ↔ J.Holds (σ ∘ θ) := by
  simp only [Holds, rename, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, Atom.holds_rename]

/-- Validity is preserved by renaming (for an arbitrary map of variables). -/
@[blueprint "aux:cert-rename-judgement-valid"
  (statement := /-- \emph{Validity is preserved by renaming.} If $J$ is valid then $J^\theta$
    is valid, for every map $\theta\colon V\to W$ (injective or not): $J^\theta$ holds under
    $\sigma$ because $J$ holds under $\sigma\circ\theta$. -/)]
theorem Valid.rename {J : Judgement V} (h : J.Valid) (θ : V → W) : (J.rename θ).Valid :=
  fun σ => (holds_rename θ σ J).2 (h (σ ∘ θ))

/-- For an injective renaming, validity is also reflected. -/
@[blueprint "aux:cert-rename-judgement-valid-iff"
  (statement := /-- If $\theta\colon V\to W$ is injective then $J^\theta$ is valid if and only
    if $J$ is valid (every assignment of $V$ is $\sigma\circ\theta$ for some assignment
    $\sigma$ of $W$). For a map that is not injective only the implication from $J$ to
    $J^\theta$ holds. -/)]
theorem valid_rename_iff {θ : V → W} (hθ : Function.Injective θ) (J : Judgement V) :
    (J.rename θ).Valid ↔ J.Valid := by
  refine ⟨fun h σ => ?_, fun h => h.rename θ⟩
  have h' := (holds_rename θ (Function.extend θ σ fun _ => false) J).1 (h _)
  rwa [Function.extend_comp hθ] at h'

@[simp, blueprint "aux:cert-rename-judgement-weight"
  (statement := /-- $\mathrm{wt}(J^\theta)=\mathrm{wt}(J)$: renaming preserves the weight of a
    judgement. -/)]
theorem weight_rename (θ : V → W) (J : Judgement V) : (J.rename θ).weight = J.weight := by
  simp only [weight, rename, Atom.sizeList_map_rename]

@[simp, blueprint "aux:cert-rename-judgement-depth"
  (statement := /-- $\mathrm{od}(J^\theta)=\mathrm{od}(J)$: renaming preserves the operation
    depth of a judgement. -/)]
theorem depth_rename (θ : V → W) (J : Judgement V) : (J.rename θ).depth = J.depth := by
  simp only [depth, rename, Atom.depthList_map_rename]

/-- A judgement of literals is renamed to the judgement of the renamed literals. -/
@[blueprint "aux:cert-rename-judgement-lits"
  (statement := /-- \emph{Judgements of literals.} For two lists
    $\Gamma=((v_i,b_i))_i$, $\Delta=((w_j,c_j))_j$ of literals over $V$, the renaming of the
    judgement $(v_i=b_i)_i\Rightarrow(w_j=c_j)_j$ is the judgement of the renamed lists of
    literals, $(\theta v_i=b_i)_i\Rightarrow(\theta w_j=c_j)_j$. In particular the judgement
    $\Rightarrow\ell_1,\dots,\ell_k$ of a clause is renamed to the judgement of the renamed
    clause. -/)]
theorem rename_lits (θ : V → W) (Γ Δ : List (V × Bool)) :
    ((Γ.map fun l => Atom.lit l.1 l.2) ⟹ᶜ (Δ.map fun l => Atom.lit l.1 l.2)).rename θ =
      (((Γ.map (Prod.map θ id)).map fun l => Atom.lit l.1 l.2) ⟹ᶜ
        ((Δ.map (Prod.map θ id)).map fun l => Atom.lit l.1 l.2)) := by
  simp only [rename_mk, List.map_map]
  rfl

end Judgement

/-! ### Axioms -/

namespace Axiom

variable {V : Type u} {W : Type v}

open _root_.TC0SubExp.Cert.Expr _root_.TC0SubExp.Cert.Atom

/-- Renaming of the variables of an axiom: an axiom of the same kind. The truth-table axiom on
the list `X` becomes the truth-table axiom on the list `X.map θ`. -/
@[blueprint "def:cert-rename-axiom"
  (statement := /-- The \emph{renaming} $A^\theta$ of an axiom $A$ of the certified calculus
    along $\theta\colon V\to W$ is the axiom of the same kind for the renamed expressions.
    The truth-table axiom (TT) for a valid judgement $\Gamma\Rightarrow\Delta$ with variables in
    the list $X$ becomes (TT) for $\Gamma^\theta\Rightarrow\Delta^\theta$ with variables in the
    list $\theta(X)$: its side conditions are preserved (the variables of the renamed atoms
    lie in $\theta(X)$, and validity is preserved by renaming). The congruence axioms for
    $\sum$ and $\prod$ keep their side condition (two lists of the same length). -/)]
def rename (θ : V → W) : Axiom V → Axiom W
  | tt X Γ Δ hΓ hΔ hvalid =>
    tt (X.map θ) (Γ.map (Atom.rename θ)) (Δ.map (Atom.rename θ))
      (Atom.vars_subset_map_of_mem_map θ hΓ) (Atom.vars_subset_map_of_mem_map θ hΔ)
      (hvalid.rename θ)
  | refl a => refl (a.rename θ)
  | symm a b => symm (a.rename θ) (b.rename θ)
  | trans a b c => trans (a.rename θ) (b.rename θ) (c.rename θ)
  | congrNeg a a' => congrNeg (a.rename θ) (a'.rename θ)
  | congrAdd a a' b b' => congrAdd (a.rename θ) (a'.rename θ) (b.rename θ) (b'.rename θ)
  | congrMul a a' b b' => congrMul (a.rename θ) (a'.rename θ) (b.rename θ) (b'.rename θ)
  | congrSum es es' h =>
    congrSum (es.map (Expr.rename θ)) (es'.map (Expr.rename θ))
      (by rw [List.length_map, List.length_map, h])
  | congrProd es es' h =>
    congrProd (es.map (Expr.rename θ)) (es'.map (Expr.rename θ))
      (by rw [List.length_map, List.length_map, h])
  | congrNonneg a b => congrNonneg (a.rename θ) (b.rename θ)
  | addComm a b => addComm (a.rename θ) (b.rename θ)
  | addAssoc a b c => addAssoc (a.rename θ) (b.rename θ) (c.rename θ)
  | addZero a => addZero (a.rename θ)
  | addNeg a => addNeg (a.rename θ)
  | mulComm a b => mulComm (a.rename θ) (b.rename θ)
  | mulAssoc a b c => mulAssoc (a.rename θ) (b.rename θ) (c.rename θ)
  | mulOne a => mulOne (a.rename θ)
  | mulAdd a b c => mulAdd (a.rename θ) (b.rename θ) (c.rename θ)
  | sumSnoc es e => sumSnoc (es.map (Expr.rename θ)) (e.rename θ)
  | prodSnoc es e => prodSnoc (es.map (Expr.rename θ)) (e.rename θ)
  | sqNonneg a => sqNonneg (a.rename θ)
  | addNonneg a b => addNonneg (a.rename θ) (b.rename θ)
  | addEqZero a b => addEqZero (a.rename θ) (b.rename θ)
  | mulEqZero a b => mulEqZero (a.rename θ) (b.rename θ)

/-- The judgement of the renamed axiom is the renamed judgement of the axiom. -/
@[blueprint "aux:cert-rename-axiom-judgement"
  (statement := /-- \emph{Axioms are closed under renaming.} For every axiom $A$ and every map
    $\theta\colon V\to W$ of variables (injective or not), the judgement of the axiom
    $A^\theta$ is the renamed judgement $(J_A)^\theta$. -/)]
theorem judgement_rename (θ : V → W) (a : Axiom V) :
    (a.rename θ).judgement = a.judgement.rename θ := by
  cases a <;>
    simp only [rename, judgement, Judgement.rename_mk, List.map_cons, List.map_nil,
      Atom.rename_eq, Atom.rename_nonneg, Expr.rename, renameList_eq_map, List.map_append,
      List.map_zipWith, List.zipWith_map]

/-- The renamed axiom has the same cost. -/
@[blueprint "aux:cert-rename-axiom-cost"
  (statement := /-- $\mathrm{cost}(A^\theta)=\mathrm{cost}(A)$ for every axiom $A$: the weight
    of the judgement is preserved, and for a truth-table axiom on the list $X$ the factor
    $2^{|X|}$ is unchanged because the list $\theta(X)$ has the same length as $X$ (it may
    have repetitions when $\theta$ is not injective). -/)]
theorem cost_rename (θ : V → W) (a : Axiom V) : (a.rename θ).cost = a.cost := by
  cases a with
  | tt X Γ Δ hΓ hΔ hvalid =>
    simp only [rename, cost, List.length_map, Judgement.weight_mk, Atom.sizeList_map_rename]
  | _ =>
    exact (congrArg Judgement.weight (judgement_rename θ _)).trans
      (Judgement.weight_rename θ _)

end Axiom

/-! ### Derivations -/

namespace Derives

variable {V : Type u} {W : Type v}

/-- **Certified derivations are closed under renaming of variables**, with the same operation
depth and the same cost. -/
@[blueprint "thm:cert-rename"
  (statement := /-- \textbf{Renaming of variables in a certified derivation.} Let
    $\theta\colon V\to W$ be an arbitrary map of variables (not necessarily injective). If
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ over $V$, then over $W$
    $$\mathsf{Cert}[c,s]\vdash_{\mathcal H^\theta}J^\theta,\qquad
      \mathcal H^\theta:=\{I^\theta: I\in\mathcal H\},$$
    with the \emph{same} operation depth and the \emph{same} cost. (Paper, proof of the
    sparse case of Theorem \texttt{thm:main}: ``substitute the corresponding original variable
    for every endpoint in every proof line''; here the substitution is made in the certified
    derivation, before it is compiled.) -/)]
theorem rename (θ : V → W) {H : Set (Judgement V)} {c s : ℕ} {J : Judgement V}
    (h : Derives H c s J) : Derives (Judgement.rename θ '' H) c s (J.rename θ) := by
  induction h with
  | @hyp H c J hJ hc =>
    /-- Step 1 (hypothesis). $J\in\mathcal H$ gives $J^\theta\in\mathcal H^\theta$; the
    weight and the operation depth of $J^\theta$ are those of $J$. -/
    have h := hyp (Set.mem_image_of_mem (Judgement.rename θ) hJ) (c := c)
      (by rwa [Judgement.depth_rename])
    rwa [Judgement.weight_rename] at h
  | @ax H c a hc =>
    /-- Step 2 (axiom). The renamed axiom $A^\theta$ is an axiom with the judgement
    $(J_A)^\theta$ and the same cost; (TT) on $X$ becomes (TT) on $\theta(X)$. -/
    have h := ax (H := Judgement.rename θ '' H) (c := c) (a.rename θ)
      (by rwa [Axiom.judgement_rename, Judgement.depth_rename])
    rwa [Axiom.cost_rename, Axiom.judgement_rename] at h
  | @struct H c s Γ Δ Γ' Δ' _ hΓ hΔ hc ih =>
    /-- Step 3 (structural rule). Inclusions of lists of atoms are preserved by renaming
    the atoms. -/
    have h := struct ih (List.map_subset _ hΓ) (List.map_subset _ hΔ)
      (by rwa [← Judgement.rename_mk, Judgement.depth_rename])
    rwa [← Judgement.rename_mk θ Γ' Δ', Judgement.weight_rename] at h
  | @cut H c s₁ s₂ Γ Δ P _ _ ih₁ ih₂ =>
    /-- Step 4 (cut). Cut on the renamed atom $P^\theta$. -/
    have h := cut (P.rename θ) ih₁ ih₂
    rwa [← Judgement.rename_mk θ Γ Δ, Judgement.weight_rename] at h
  | chain _ _ ih₁ ih₂ =>
    /-- Step 5 (chain). The image of $\mathcal H\cup\{J_1\}$ is
    $\mathcal H^\theta\cup\{J_1^\theta\}$. -/
    rw [Set.image_insert_eq] at ih₂
    exact chain ih₁ ih₂
  | mono _ hc hs ih =>
    /-- Step 6 (monotonicity). The bounds are unchanged. -/
    exact mono ih hc hs

/-- Renaming a derivation, with the renamed hypotheses in a given set. -/
@[blueprint "aux:cert-rename-of-hyps"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ over $V$,
    $\theta\colon V\to W$, and $I^\theta\in\mathcal H'$ for every $I\in\mathcal H$, then
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H'}J^\theta$. -/)]
theorem rename_of_hyps (θ : V → W) {H : Set (Judgement V)} {H' : Set (Judgement W)} {c s : ℕ}
    {J : Judgement V} (h : Derives H c s J) (hH : ∀ J' ∈ H, J'.rename θ ∈ H') :
    Derives H' c s (J.rename θ) :=
  (h.rename θ).mono_hyps (Set.image_subset_iff.2 hH)

/-- Renaming a derivation without hypotheses: the renamed judgement is derivable from any set
of hypotheses, with the same operation depth and the same cost. -/
@[blueprint "aux:cert-rename-closed"
  (statement := /-- \emph{Renaming a derivation without hypotheses.} If
    $\mathsf{Cert}[c,s]\vdash J$ over $V$ (no hypotheses) and $\theta\colon V\to W$, then
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H'}J^\theta$ for every set $\mathcal H'$ of judgements
    over $W$, in particular $\mathsf{Cert}[c,s]\vdash J^\theta$. This is the form used to pass
    from the endpoint bits of the incidence network to the variables of the CNF: $\theta$ maps
    both endpoint bits of an occurrence to its variable. -/)]
theorem rename_closed (θ : V → W) {c s : ℕ} {J : Judgement V}
    (h : Derives (∅ : Set (Judgement V)) c s J) (H' : Set (Judgement W)) :
    Derives H' c s (J.rename θ) :=
  h.rename_of_hyps θ fun _ hJ => absurd hJ (Set.notMem_empty _)

/-- Renaming a derivation from the judgements of a list of clauses: a derivation from the
judgements of the renamed clauses. -/
@[blueprint "aux:cert-rename-clauses"
  (statement := /-- \emph{Renaming clause hypotheses.} Let $F$ be a list of clauses over $V$
    (lists of literals $(v,b)$), and $\mathcal H_F$ the set of the judgements
    $\Rightarrow\ell_1,\dots,\ell_k$ of the clauses $(\ell_1,\dots,\ell_k)$ of $F$. If
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H_F}J$ and $\theta\colon V\to W$, then
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H_{F^\theta}}J^\theta$, where $F^\theta$ is the list
    of the renamed clauses (the literal $(v,b)$ becomes $(\theta v,b)$). -/)]
theorem rename_clauses (θ : V → W) {F : List (List (V × Bool))} {c s : ℕ} {J : Judgement V}
    (h : Derives {J' | ∃ C ∈ F, J' = ([] ⟹ᶜ C.map fun l => Atom.lit l.1 l.2)} c s J) :
    Derives {J' | ∃ C ∈ F.map (List.map (Prod.map θ id)),
      J' = ([] ⟹ᶜ C.map fun l => Atom.lit l.1 l.2)} c s (J.rename θ) := by
  refine h.rename_of_hyps θ ?_
  rintro J' ⟨C, hC, rfl⟩
  exact ⟨C.map (Prod.map θ id), List.mem_map_of_mem hC, Judgement.rename_lits θ [] C⟩

end Derives

end Cert

end TC0SubExp
