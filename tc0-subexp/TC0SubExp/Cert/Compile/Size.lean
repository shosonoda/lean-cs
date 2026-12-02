import TC0SubExp.Cert.Compile.Basic

/-!
# Compile: depth and size of the encoding (I0)

`depth_enc_le`, `size_enc_le`, `depth_encJ_le`, `size_encJ_le`.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.

## Organisation

The four statements are proved from auxiliary lemmas, which live in the namespace
`Cert.EncSize` (so that their names cannot clash with those of the sibling modules):

* formulas: literals, table bits, `iffFormula`, and the depth and the size of a mapped list;
* the list `x.bits` of the bit formulas of an interface: membership, `resize`, substitution of
  interfaces for the formal inputs of a template;
* one lemma per constructor of `enc` (constants, tables, `Interface.neg`, the four templates);
* inequalities between natural numbers.

The routine ones are stated with a `-- HINT:` comment and are filled separately. The parts
with content are the induction over expressions for the depth, and for the size the invariant

`∃ K ≥ 2, ∀ e, od(e) ≤ c → |[[e]]| ≤ K |e|^K`,

proved by induction on `c` with `K(0) = 2` and
`K(c + 1) = (c₀ 2^c₀ + 5) K(c) + (c + 2) c₀`: an operation at an expression `e` of size `n`
and operation depth `≤ c + 1` substitutes bits of size `≤ K n^K` into a template of size
`≤ c₀ (m + W)^c₀`, where the number `m` of operands is `≤ n` and their common width `W` is
`≤ w(e) ≤ n^(c+2)` by the length budget (`Expr.width_le_size_pow`).
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

variable {V : Type u}

variable (A : ArithPackage)

namespace EncSize

/-! ### Formulas: literals, mapped lists, table bits, equivalences -/

-- HINT: `rcases l with ⟨v, b⟩`, then `cases b <;> simp [Formula.ofLit]`
-- (`Formula.depth_var`, `Formula.depth_neg` are simp lemmas).
@[blueprint "aux:cert-size-depth-oflit"
  (statement := /-- A literal has depth at most $1$. -/)]
lemma depth_ofLit_le (l : V × Bool) : (Formula.ofLit l).depth ≤ 1 := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [Formula.ofLit]

-- HINT: `rcases l with ⟨v, b⟩`, then `cases b <;> simp [Formula.ofLit]`
-- (`Formula.size_var`, `Formula.size_neg` are simp lemmas).
@[blueprint "aux:cert-size-size-oflit"
  (statement := /-- A literal has size at most $2$. -/)]
lemma size_ofLit_le (l : V × Bool) : (Formula.ofLit l).size ≤ 2 := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [Formula.ofLit]

-- HINT: `rw [Formula.depthList_le_iff]`, `intro F hF`,
-- `obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hF`, `exact h a ha`.
@[blueprint "aux:cert-size-depthlist-map"
  (statement := /-- If $\mathrm{dp}(f(a))\le d$ for every entry $a$ of a list $l$, then the
    list of the formulas $f(a)$, $a\in l$, has depth at most $d$. -/)]
lemma depthList_map_le {α : Type*} (f : α → Formula V) (d : ℕ) (l : List α)
    (h : ∀ a ∈ l, (f a).depth ≤ d) : Formula.depthList (l.map f) ≤ d := by
  rw [Formula.depthList_le_iff]
  intro F hF
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hF
  exact h a ha

-- HINT: `induction l with | nil => simp | cons a l ih => ...`. In the `cons` case
-- `simp only [List.map_cons, Formula.sizeList_cons, List.length_cons, Nat.add_mul, Nat.one_mul]`,
-- `have h1 := h a (by simp)`, `have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)`,
-- then `omega`.
@[blueprint "aux:cert-size-sizelist-map"
  (statement := /-- If $|f(a)|\le M$ for every entry $a$ of a list $l$ of length $m$, then
    the list of the formulas $f(a)$, $a\in l$, has total size at most $m\,M$. -/)]
lemma sizeList_map_le {α : Type*} (f : α → Formula V) (M : ℕ) (l : List α)
    (h : ∀ a ∈ l, (f a).size ≤ M) : Formula.sizeList (l.map f) ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Formula.sizeList_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

-- HINT: `unfold minterm Formula.ofClause`, `rw [Formula.depth_thr]` (`Formula.and As` is an
-- abbreviation of `Formula.thr As.length As`),
-- `have h := depthList_map_le Formula.ofLit 1 (xs.zip a) fun l _ => depth_ofLit_le l`, `omega`.
@[blueprint "aux:cert-size-depth-minterm"
  (statement := /-- An assignment indicator (a conjunction of literals) has depth at most
    $2$. -/)]
lemma depth_minterm_le (xs : List V) (a : List Bool) : (minterm xs a).depth ≤ 2 := by
  unfold minterm Formula.ofClause
  rw [Formula.depth_thr]
  have h := depthList_map_le Formula.ofLit 1 (xs.zip a) fun l _ => depth_ofLit_le l
  omega

-- HINT: `unfold minterm Formula.ofClause`, `rw [Formula.size_thr]`,
-- `have h := sizeList_map_le Formula.ofLit 2 (xs.zip a) fun l _ => size_ofLit_le l`,
-- `have h2 : (xs.zip a).length ≤ xs.length := by rw [List.length_zip]; exact Nat.min_le_left _ _`,
-- then `omega`.
@[blueprint "aux:cert-size-size-minterm"
  (statement := /-- The assignment indicator of an assignment on $q$ variables has size at
    most $2q+1$. -/)]
lemma size_minterm_le (xs : List V) (a : List Bool) :
    (minterm xs a).size ≤ 2 * xs.length + 1 := by
  unfold minterm Formula.ofClause
  rw [Formula.size_thr]
  have h := sizeList_map_le Formula.ofLit 2 (xs.zip a) fun l _ => size_ofLit_le l
  have h2 : (xs.zip a).length ≤ xs.length := by
    rw [List.length_zip]; exact Nat.min_le_left _ _
  omega

-- HINT: `induction q with | zero => rfl | succ q ih => ...`. In the `succ` case
-- `simp only [assignments, List.length_append, List.length_map, ih, pow_succ]`, then `omega`.
@[blueprint "aux:cert-size-length-assignments"
  (statement := /-- There are $2^q$ lists of $q$ truth values. -/)]
lemma length_assignments (q : ℕ) : (assignments q).length = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [assignments, List.length_append, List.length_map, ih, pow_succ]
    omega

-- HINT: `unfold tabBit`, `rw [Formula.depth_thr]` (`Formula.or As` abbreviates
-- `Formula.thr 1 As`), `have h := depthList_map_le (minterm xs) 2`
-- `((assignments xs.length).filter p) fun a _ => depth_minterm_le xs a`, then `omega`.
@[blueprint "aux:cert-size-depth-tabbit"
  (statement := /-- The formula of a Boolean truth table (a disjunction of assignment
    indicators) has depth at most $3$. -/)]
lemma depth_tabBit_le (xs : List V) (p : List Bool → Bool) : (tabBit xs p).depth ≤ 3 := by
  unfold tabBit
  rw [Formula.depth_thr]
  have h := depthList_map_le (minterm xs) 2
    ((assignments xs.length).filter p) fun a _ => depth_minterm_le xs a
  omega

-- HINT: `unfold tabBit`, `rw [Formula.size_thr]`,
-- `have h := sizeList_map_le (minterm xs) (2 * xs.length + 1)`
-- `((assignments xs.length).filter p) fun a _ => size_minterm_le xs a`,
-- `have h2 : ((assignments xs.length).filter p).length ≤ 2 ^ xs.length := by`
-- `rw [← length_assignments xs.length]; exact List.length_filter_le _ _`,
-- `have h3 := Nat.mul_le_mul_right (2 * xs.length + 1) h2`, then `omega`.
@[blueprint "aux:cert-size-size-tabbit"
  (statement := /-- The formula of a Boolean truth table on $q$ variables has size at most
    $2^q(2q+1)+1$. -/)]
lemma size_tabBit_le (xs : List V) (p : List Bool → Bool) :
    (tabBit xs p).size ≤ 2 ^ xs.length * (2 * xs.length + 1) + 1 := by
  unfold tabBit
  rw [Formula.size_thr]
  have h := sizeList_map_le (minterm xs) (2 * xs.length + 1)
    ((assignments xs.length).filter p) fun a _ => size_minterm_le xs a
  have h2 : ((assignments xs.length).filter p).length ≤ 2 ^ xs.length := by
    rw [← length_assignments xs.length]; exact List.length_filter_le _ _
  have h3 := Nat.mul_le_mul_right (2 * xs.length + 1) h2
  omega

-- HINT: `simp only [iffFormula, Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,`
-- `Formula.depthList_nil]`, then `omega` (which knows `max`).
@[blueprint "aux:cert-size-depth-iff"
  (statement := /-- If $F$ and $G$ have depth at most $d$ then $F\leftrightarrow G$ has depth
    at most $d+3$. -/)]
lemma depth_iffFormula_le (F G : Formula V) (d : ℕ) (hF : F.depth ≤ d) (hG : G.depth ≤ d) :
    (iffFormula F G).depth ≤ d + 3 := by
  simp only [iffFormula, Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
    Formula.depthList_nil]
  omega

-- HINT: `simp only [iffFormula, Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,`
-- `Formula.sizeList_nil]`, then `omega`.
@[blueprint "aux:cert-size-size-iff"
  (statement := /-- $|F\leftrightarrow G|=2|F|+2|G|+5$. -/)]
lemma size_iffFormula (F G : Formula V) :
    (iffFormula F G).size = 2 * F.size + 2 * G.size + 5 := by
  simp only [iffFormula, Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
    Formula.sizeList_nil]
  omega

/-! ### The bit formulas of an interface -/

-- HINT: `simp [Interface.bits, Interface.mags, List.mem_ofFn]`.
@[blueprint "aux:cert-size-mem-bits"
  (statement := /-- A formula is a bit of an interface $x$ iff it is the sign bit or one of
    the magnitude bits of $x$. -/)]
lemma mem_bits_iff {B : ℕ} (x : Interface V B) (F : Formula V) :
    F ∈ x.bits ↔ F = x.sign ∨ ∃ i : Fin B, x.mag i = F := by
  simp [Interface.bits, Interface.mags, List.mem_ofFn]

-- HINT: `exact (mem_bits_iff x _).2 (Or.inl rfl)`.
@[blueprint "aux:cert-size-sign-mem-bits"
  (statement := /-- The sign bit is a bit of the interface. -/)]
lemma sign_mem_bits {B : ℕ} (x : Interface V B) : x.sign ∈ x.bits := by
  exact (mem_bits_iff x _).2 (Or.inl rfl)

-- HINT: `exact (mem_bits_iff x _).2 (Or.inr ⟨i, rfl⟩)`.
@[blueprint "aux:cert-size-mag-mem-bits"
  (statement := /-- Every magnitude bit is a bit of the interface. -/)]
lemma mag_mem_bits {B : ℕ} (x : Interface V B) (i : Fin B) : x.mag i ∈ x.bits := by
  exact (mem_bits_iff x _).2 (Or.inr ⟨i, rfl⟩)

-- HINT: `exact Formula.depth_le_depthList hF` (`x.depth` is `Formula.depthList x.bits` by
-- definition; `unfold Interface.depth` first if needed).
@[blueprint "aux:cert-size-depth-le-of-mem-bits"
  (statement := /-- Every bit of an interface has depth at most the depth of the
    interface. -/)]
lemma depth_le_of_mem_bits {B : ℕ} (x : Interface V B) (F : Formula V) (hF : F ∈ x.bits) :
    F.depth ≤ x.depth := by
  exact Formula.depth_le_depthList hF

-- HINT: `unfold Interface.depth`, `exact Formula.depthList_le_iff.2 h`.
@[blueprint "aux:cert-size-depth-le-of-bits"
  (statement := /-- If every bit of an interface has depth at most $d$ then the interface has
    depth at most $d$. -/)]
lemma depth_le_of_bits {B : ℕ} (x : Interface V B) (d : ℕ) (h : ∀ F ∈ x.bits, F.depth ≤ d) :
    x.depth ≤ d := by
  unfold Interface.depth
  exact Formula.depthList_le_iff.2 h

-- HINT: `exact Formula.size_le_sizeList hF` (`x.size` is `Formula.sizeList x.bits` by
-- definition; `unfold Interface.size` first if needed).
@[blueprint "aux:cert-size-size-le-of-mem-bits"
  (statement := /-- Every bit of an interface is at most as large as the interface. -/)]
lemma size_le_of_mem_bits {B : ℕ} (x : Interface V B) (F : Formula V) (hF : F ∈ x.bits) :
    F.size ≤ x.size := by
  unfold Interface.size
  exact Formula.size_le_sizeList hF

-- HINT: `exact le_trans (Formula.size_pos x.sign) (size_le_of_mem_bits x _ (sign_mem_bits x))`.
@[blueprint "aux:cert-size-one-le-size"
  (statement := /-- An interface has size at least $1$. -/)]
lemma one_le_size {B : ℕ} (x : Interface V B) : 1 ≤ x.size := by
  exact le_trans (Formula.size_pos x.sign) (size_le_of_mem_bits x _ (sign_mem_bits x))

-- HINT: `have h := Formula.length_le_sizeList x.bits`, then
-- `simpa [Interface.size, Interface.bits, Interface.mags] using h`
-- (the list `x.bits = x.sign :: List.ofFn x.mag` has length `B + 1`: `List.length_cons`,
-- `List.length_ofFn`).
@[blueprint "aux:cert-size-width-lt-size"
  (statement := /-- A $B$-interface has size at least $B+1$ (every bit has size at least
    $1$). -/)]
lemma width_lt_size {B : ℕ} (x : Interface V B) : B + 1 ≤ x.size := by
  have h := Formula.length_le_sizeList x.bits
  simpa [Interface.size, Interface.bits, Interface.mags] using h

-- HINT: `have h' := sizeList_map_le (fun F : Formula V => F) M x.bits h`,
-- `rw [List.map_id'] at h'`,
-- `have hl : x.bits.length = B + 1 := by simp [Interface.bits, Interface.mags]`,
-- `rw [hl] at h'`, `exact h'` (`x.size` is `Formula.sizeList x.bits` by definition).
@[blueprint "aux:cert-size-size-le-of-bits"
  (statement := /-- If every bit of a $B$-interface has size at most $M$ then the interface
    has size at most $(B+1)M$. -/)]
lemma size_le_of_bits {B : ℕ} (x : Interface V B) (M : ℕ) (h : ∀ F ∈ x.bits, F.size ≤ M) :
    x.size ≤ (B + 1) * M := by
  have h' := sizeList_map_le (fun F : Formula V => F) M x.bits h
  rw [List.map_id'] at h'
  have hl : x.bits.length = B + 1 := by simp [Interface.bits, Interface.mags]
  rw [hl] at h'
  exact h'

-- HINT: `rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩`. First case: `left`,
-- `exact sign_mem_bits x` (the sign of `resize x B'` is `x.sign` by definition). Second case:
-- `simp only [resize]`, `split_ifs with h`; then `left; exact mag_mem_bits x ⟨i, h⟩`,
-- respectively `right; rfl`.
@[blueprint "aux:cert-size-mem-bits-resize"
  (statement := /-- Every bit of a resized interface is a bit of the interface or the
    constant $\bot$. -/)]
lemma mem_bits_resize {B : ℕ} (x : Interface V B) (B' : ℕ) (F : Formula V)
    (hF : F ∈ (resize x B').bits) : F ∈ x.bits ∨ F = Formula.bot := by
  rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩
  · left
    exact sign_mem_bits x
  · simp only [resize]
    split_ifs with h
    · left
      exact mag_mem_bits x ⟨i, h⟩
    · right
      rfl

-- HINT: `intro F hF`, `rcases mem_bits_resize x B' F hF with h | rfl`. First case:
-- `exact le_trans (depth_le_of_mem_bits x F h) hx`. Second case: `simpa using hd`
-- (`Formula.bot = Formula.thr 1 []` has depth `1`: `Formula.depth_thr`, `Formula.depthList_nil`).
@[blueprint "aux:cert-size-depth-bits-resize"
  (statement := /-- If an interface has depth at most $d$ and $d\ge1$, then every bit of the
    resized interface has depth at most $d$. -/)]
lemma depth_bits_resize_le {B : ℕ} (x : Interface V B) (B' d : ℕ) (hd : 1 ≤ d)
    (hx : x.depth ≤ d) : ∀ F ∈ (resize x B').bits, F.depth ≤ d := by
  intro F hF
  rcases mem_bits_resize x B' F hF with h | rfl
  · exact le_trans (depth_le_of_mem_bits x F h) hx
  · simpa using hd

-- HINT: `intro F hF`, `rcases mem_bits_resize x B' F hF with h | rfl`. First case:
-- `exact le_trans (size_le_of_mem_bits x F h) hx`. Second case: `have h1 := one_le_size x`,
-- `have h2 : (Formula.bot : Formula V).size = 1 := by simp`, `omega`.
@[blueprint "aux:cert-size-size-bits-resize"
  (statement := /-- If an interface has size at most $M$, then every bit of the resized
    interface has size at most $M$. -/)]
lemma size_bits_resize_le {B : ℕ} (x : Interface V B) (B' M : ℕ) (hx : x.size ≤ M) :
    ∀ F ∈ (resize x B').bits, F.size ≤ M := by
  intro F hF
  rcases mem_bits_resize x B' F hF with h | rfl
  · exact le_trans (size_le_of_mem_bits x F h) hx
  · have h1 := one_le_size x
    have h2 : (Formula.bot : Formula V).size = 1 := by simp
    omega

-- HINT: `rfl` (both sides are the structure with the sign `x.sign` and the magnitude bits
-- `fun i => if h : (i : ℕ) < B then x.mag ⟨i, h⟩ else Formula.bot`).
@[blueprint "aux:cert-size-pad-eq-resize"
  (statement := /-- For $B\le B'$ the padding of a $B$-interface to the width $B'$ is its
    resizing to the width $B'$. -/)]
lemma pad_eq_resize {B B' : ℕ} (x : Interface V B) (h : B ≤ B') : x.pad h = resize x B' := by
  rfl

-- HINT: `simp [Interface.bits, Interface.mags, Interface.subst, List.map_ofFn,`
-- `Function.comp_def]`. (By hand: both sides are
-- `y.sign.subst θ :: List.ofFn fun i => (y.mag i).subst θ`.)
@[blueprint "aux:cert-size-bits-subst"
  (statement := /-- The bits of a substituted interface $y\theta$ are the bits of $y$ with
    $\theta$ applied. -/)]
lemma bits_subst {V' : Type*} {B : ℕ} (θ : V' → Formula V) (y : Interface V' B) :
    (y.subst θ).bits = y.bits.map (Formula.subst θ) := by
  simp [Interface.bits, Interface.mags, Interface.subst, List.map_ofFn, Function.comp_def]

-- HINT: `cases v with | sign t => exact ⟨t, sign_mem_bits (xs t)⟩`
-- `| bit t i => exact ⟨t, mag_mem_bits (xs t) i⟩` (`ArithVar.assign xs (ArithVar.sign t)` is
-- `(xs t).sign` and `ArithVar.assign xs (ArithVar.bit t i)` is `(xs t).mag i` by definition).
@[blueprint "aux:cert-size-assign-mem-bits"
  (statement := /-- The substitution of interfaces $X_0,\dots,X_{m-1}$ for the formal inputs
    sends every formal input bit to a bit of some $X_t$. -/)]
lemma assign_mem_bits {m B : ℕ} (xs : Fin m → Interface V B) (v : ArithVar m B) :
    ∃ t : Fin m, ArithVar.assign xs v ∈ (xs t).bits := by
  cases v with
  | sign t => exact ⟨t, sign_mem_bits (xs t)⟩
  | bit t i => exact ⟨t, mag_mem_bits (xs t) i⟩

-- HINT: `unfold Interface.depth`, `rw [bits_subst]`, then
-- `exact Formula.depthList_subst_le (fun v => by`
-- `obtain ⟨t, ht⟩ := assign_mem_bits xs v; exact h t _ ht) y.bits`.
@[blueprint "aux:cert-size-depth-subst-assign"
  (statement := /-- Let $y$ be an interface over the formal input bits of $m$ inputs of width
    $B$ and $X_0,\dots,X_{m-1}$ interfaces all of whose bits have depth at most $d$. Then
    $y(X_0,\dots,X_{m-1})$ has depth at most $\mathrm{dp}(y)+d$. -/)]
lemma depth_subst_assign_le {m B W : ℕ} (y : Interface (ArithVar m B) W)
    (xs : Fin m → Interface V B) (d : ℕ) (h : ∀ t, ∀ F ∈ (xs t).bits, F.depth ≤ d) :
    (y.subst (ArithVar.assign xs)).depth ≤ y.depth + d := by
  unfold Interface.depth
  rw [bits_subst]
  exact Formula.depthList_subst_le (fun v => by
    obtain ⟨t, ht⟩ := assign_mem_bits xs v
    exact h t _ ht) y.bits

-- HINT: `unfold Interface.size`, `rw [bits_subst]`, then
-- `exact Formula.sizeList_subst_le (fun v => by`
-- `obtain ⟨t, ht⟩ := assign_mem_bits xs v; exact h t _ ht) h1 y.bits`.
@[blueprint "aux:cert-size-size-subst-assign"
  (statement := /-- Let $y$ be an interface over the formal input bits of $m$ inputs of width
    $B$ and $X_0,\dots,X_{m-1}$ interfaces all of whose bits have size at most $M$, $M\ge1$.
    Then $y(X_0,\dots,X_{m-1})$ has size at most $|y|\cdot M$. -/)]
lemma size_subst_assign_le {m B W : ℕ} (y : Interface (ArithVar m B) W)
    (xs : Fin m → Interface V B) (M : ℕ) (h1 : 1 ≤ M)
    (h : ∀ t, ∀ F ∈ (xs t).bits, F.size ≤ M) :
    (y.subst (ArithVar.assign xs)).size ≤ y.size * M := by
  unfold Interface.size
  rw [bits_subst]
  exact Formula.sizeList_subst_le (fun v => by
    obtain ⟨t, ht⟩ := assign_mem_bits xs v
    exact h t _ ht) h1 y.bits

-- HINT: `exact Fin.forall_fin_two.2 ⟨hx, hy⟩` (`![x, y] 0` is `x` and `![x, y] 1` is `y` by
-- definition); or `intro t`, `fin_cases t`, `exact hx`, `exact hy`.
@[blueprint "aux:cert-size-forall-bits-pair"
  (statement := /-- A property of formulas that holds for all bits of $x$ and of $y$ holds
    for all bits of the two entries of the pair $(x,y)$. -/)]
lemma forall_bits_pair {B : ℕ} (P : Formula V → Prop) (x y : Interface V B)
    (hx : ∀ F ∈ x.bits, P F) (hy : ∀ F ∈ y.bits, P F) :
    ∀ t : Fin 2, ∀ F ∈ (![x, y] t).bits, P F := by
  intro t
  fin_cases t
  · exact hx
  · exact hy

/-! ### Constants, table terms and negation -/

-- HINT: `apply depth_le_of_bits`, `intro F hF`, then
-- `rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩ <;> simp only [Interface.const] <;>`
-- `split_ifs <;> simp` (the bits are `Formula.top = thr 0 []` or `Formula.bot = thr 1 []`, of
-- depth `1`).
@[blueprint "aux:cert-size-depth-const"
  (statement := /-- A constant interface has depth at most $1$ (its bits are $\top$ and
    $\bot$). -/)]
lemma depth_const_le (B : ℕ) (z : ℤ) : (Interface.const B z : Interface V B).depth ≤ 1 := by
  apply depth_le_of_bits
  intro F hF
  rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩ <;>
    simp only [Interface.const] <;> split_ifs <;> simp

-- HINT: `have h := size_le_of_bits (Interface.const B z : Interface V B) 1 (by`
-- `intro F hF`
-- `rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩ <;> simp only [Interface.const] <;>`
-- `split_ifs <;> simp)`, then `simpa using h` (the bits `Formula.top`, `Formula.bot` have
-- size `1`).
@[blueprint "aux:cert-size-size-const"
  (statement := /-- A constant interface of width $B$ has size at most $B+1$. -/)]
lemma size_const_le (B : ℕ) (z : ℤ) : (Interface.const B z : Interface V B).size ≤ B + 1 := by
  have h := size_le_of_bits (Interface.const B z : Interface V B) 1 (by
    intro F hF
    rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩ <;> simp only [Interface.const] <;>
      split_ifs <;> simp)
  simpa using h

-- HINT: `apply depth_le_of_bits`, `intro F hF`,
-- `rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩ <;> exact depth_tabBit_le _ _`
-- (the sign and the magnitude bits of `encTab xs f B` are `tabBit xs _` by definition; use
-- `show (tabBit xs _).depth ≤ 3` if needed).
@[blueprint "aux:cert-size-depth-enctab"
  (statement := /-- The interface of a table term has depth at most $3$. -/)]
lemma depth_encTab_le (xs : List V) (f : List Bool → ℤ) (B : ℕ) :
    (encTab xs f B).depth ≤ 3 := by
  apply depth_le_of_bits
  intro F hF
  rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩
  · exact depth_tabBit_le xs _
  · exact depth_tabBit_le xs _

-- HINT: `apply size_le_of_bits`, `intro F hF`,
-- `rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩ <;> exact size_tabBit_le _ _`
-- (the sign and the magnitude bits of `encTab xs f B` are `tabBit xs _` by definition).
@[blueprint "aux:cert-size-size-enctab"
  (statement := /-- The interface of width $B$ of a table term on $q$ variables has size at
    most $(B+1)(2^q(2q+1)+1)$. -/)]
lemma size_encTab_le (xs : List V) (f : List Bool → ℤ) (B : ℕ) :
    (encTab xs f B).size ≤ (B + 1) * (2 ^ xs.length * (2 * xs.length + 1) + 1) := by
  apply size_le_of_bits
  intro F hF
  rcases (mem_bits_iff _ F).1 hF with rfl | ⟨i, rfl⟩ <;> exact size_tabBit_le _ _

-- HINT: `simp only [Interface.depth, Interface.bits, Interface.mags, Interface.neg,`
-- `Formula.depthList_cons, Formula.depth_thr, Formula.depth_neg, Formula.depthList_nil]`, then
-- `omega`. (The sign of `x.neg` is `Formula.and [Formula.neg x.sign, Formula.or x.mags]`, the
-- magnitude bits are those of `x`.)
@[blueprint "aux:cert-size-depth-neg"
  (statement := /-- $\mathrm{dp}(\mathsf{Neg}(x))\le\mathrm{dp}(x)+2$. -/)]
lemma depth_neg_le {B : ℕ} (x : Interface V B) : x.neg.depth ≤ x.depth + 2 := by
  simp only [Interface.depth, Interface.bits, Interface.mags, Interface.neg,
    Formula.depthList_cons, Formula.depth_thr, Formula.depth_neg, Formula.depthList_nil]
  omega

-- HINT: `simp only [Interface.size, Interface.bits, Interface.mags, Interface.neg,`
-- `Formula.sizeList_cons, Formula.size_thr, Formula.size_neg, Formula.sizeList_nil]`, then
-- `omega`.
@[blueprint "aux:cert-size-size-neg"
  (statement := /-- $|\mathsf{Neg}(x)|\le2|x|+3$. -/)]
lemma size_neg_le {B : ℕ} (x : Interface V B) : x.neg.size ≤ 2 * x.size + 3 := by
  simp only [Interface.size, Interface.bits, Interface.mags, Interface.neg,
    Formula.sizeList_cons, Formula.size_thr, Formula.size_neg, Formula.sizeList_nil]
  omega

/-! ### The four templates: depth -/

-- HINT: `unfold ArithTemplates.addOf`,
-- `have h := depth_subst_assign_le (A.add B) ![x, y] d`
-- `(forall_bits_pair (fun F => F.depth ≤ d) x y hx hy)`,
-- `have h2 := A.depth_add_le B hB`, then `omega`.
@[blueprint "aux:cert-size-depth-addof"
  (statement := /-- For $B\ge1$ and $B$-interfaces $x,y$ whose bits have depth at most $d$:
    $\mathrm{dp}(\mathsf{Add}(x,y))\le d_0+d$. -/)]
lemma depth_addOf_le {B : ℕ} (hB : 1 ≤ B) (x y : Interface V B) (d : ℕ)
    (hx : ∀ F ∈ x.bits, F.depth ≤ d) (hy : ∀ F ∈ y.bits, F.depth ≤ d) :
    (A.toArithTemplates.addOf x y).depth ≤ A.d₀ + d := by
  unfold ArithTemplates.addOf
  have h := depth_subst_assign_le (A.add B) ![x, y] d
    (forall_bits_pair (fun F => F.depth ≤ d) x y hx hy)
  have h2 := A.depth_add_le B hB
  omega

-- HINT: `unfold ArithTemplates.mulOf`,
-- `have h := depth_subst_assign_le (A.mul B) ![x, y] d`
-- `(forall_bits_pair (fun F => F.depth ≤ d) x y hx hy)`,
-- `have h2 := A.depth_mul_le B hB`, then `omega`.
@[blueprint "aux:cert-size-depth-mulof"
  (statement := /-- For $B\ge1$ and $B$-interfaces $x,y$ whose bits have depth at most $d$:
    $\mathrm{dp}(\mathsf{Mul}(x,y))\le d_0+d$. -/)]
lemma depth_mulOf_le {B : ℕ} (hB : 1 ≤ B) (x y : Interface V B) (d : ℕ)
    (hx : ∀ F ∈ x.bits, F.depth ≤ d) (hy : ∀ F ∈ y.bits, F.depth ≤ d) :
    (A.toArithTemplates.mulOf x y).depth ≤ A.d₀ + d := by
  unfold ArithTemplates.mulOf
  have h := depth_subst_assign_le (A.mul B) ![x, y] d
    (forall_bits_pair (fun F => F.depth ≤ d) x y hx hy)
  have h2 := A.depth_mul_le B hB
  omega

-- HINT: `unfold ArithTemplates.sumOf`,
-- `have h1 := depth_subst_assign_le (A.sum m B) xs d h`,
-- `have h2 := A.depth_sum_le m B hB`, then `omega`.
@[blueprint "aux:cert-size-depth-sumof"
  (statement := /-- For $B\ge1$ and $B$-interfaces $x_0,\dots,x_{m-1}$ whose bits have depth
    at most $d$: $\mathrm{dp}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}))\le d_0+d$. -/)]
lemma depth_sumOf_le {m B : ℕ} (hB : 1 ≤ B) (xs : Fin m → Interface V B) (d : ℕ)
    (h : ∀ t, ∀ F ∈ (xs t).bits, F.depth ≤ d) :
    (A.toArithTemplates.sumOf xs).depth ≤ A.d₀ + d := by
  unfold ArithTemplates.sumOf
  have h1 := depth_subst_assign_le (A.sum m B) xs d h
  have h2 := A.depth_sum_le m B hB
  omega

-- HINT: `unfold ArithTemplates.prodOf`,
-- `have h1 := depth_subst_assign_le (A.prod m B) xs d h`,
-- `have h2 := A.depth_prod_le m B hB`, then `omega`.
@[blueprint "aux:cert-size-depth-prodof"
  (statement := /-- For $B\ge1$ and $B$-interfaces $x_0,\dots,x_{m-1}$ whose bits have depth
    at most $d$: $\mathrm{dp}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}))\le d_0+d$. -/)]
lemma depth_prodOf_le {m B : ℕ} (hB : 1 ≤ B) (xs : Fin m → Interface V B) (d : ℕ)
    (h : ∀ t, ∀ F ∈ (xs t).bits, F.depth ≤ d) :
    (A.toArithTemplates.prodOf xs).depth ≤ A.d₀ + d := by
  unfold ArithTemplates.prodOf
  have h1 := depth_subst_assign_le (A.prod m B) xs d h
  have h2 := A.depth_prod_le m B hB
  omega

-- HINT: `unfold ArithTemplates.addPad`, `rw [pad_eq_resize, pad_eq_resize]`, then
-- `exact depth_addOf_le A h _ _ d (depth_bits_resize_le x _ d hd hx)`
-- `(depth_bits_resize_le y _ d hd hy)`.
@[blueprint "aux:cert-size-depth-addpad"
  (statement := /-- For interfaces $x,y$ of depth at most $d$, $d\ge1$, of widths $B,B'$
    with $\max(B,B')\ge1$: the sum $\mathsf{Add}(x,y)$ after padding has depth at most
    $d_0+d$. -/)]
lemma depth_addPad_le {B B' : ℕ} (h : 1 ≤ max B B') (x : Interface V B) (y : Interface V B')
    (d : ℕ) (hd : 1 ≤ d) (hx : x.depth ≤ d) (hy : y.depth ≤ d) :
    (A.toArithTemplates.addPad x y).depth ≤ A.d₀ + d := by
  unfold ArithTemplates.addPad
  rw [pad_eq_resize, pad_eq_resize]
  exact depth_addOf_le A h _ _ d (depth_bits_resize_le x _ d hd hx)
    (depth_bits_resize_le y _ d hd hy)

-- HINT: `unfold ArithTemplates.mulPad`, `rw [pad_eq_resize, pad_eq_resize]`, then
-- `exact depth_mulOf_le A h _ _ d (depth_bits_resize_le x _ d hd hx)`
-- `(depth_bits_resize_le y _ d hd hy)`.
@[blueprint "aux:cert-size-depth-mulpad"
  (statement := /-- For interfaces $x,y$ of depth at most $d$, $d\ge1$, of widths $B,B'$
    with $\max(B,B')\ge1$: the product $\mathsf{Mul}(x,y)$ after padding has depth at most
    $d_0+d$. -/)]
lemma depth_mulPad_le {B B' : ℕ} (h : 1 ≤ max B B') (x : Interface V B) (y : Interface V B')
    (d : ℕ) (hd : 1 ≤ d) (hx : x.depth ≤ d) (hy : y.depth ≤ d) :
    (A.toArithTemplates.mulPad x y).depth ≤ A.d₀ + d := by
  unfold ArithTemplates.mulPad
  rw [pad_eq_resize, pad_eq_resize]
  exact depth_mulOf_le A h _ _ d (depth_bits_resize_le x _ d hd hx)
    (depth_bits_resize_le y _ d hd hy)

/-! ### The four templates: size -/

-- HINT: `unfold ArithTemplates.addOf`,
-- `have h := size_subst_assign_le (A.add B) ![x, y] M h1`
-- `(forall_bits_pair (fun F => F.size ≤ M) x y hx hy)`, then
-- `exact le_trans h (Nat.mul_le_mul_right M (A.size_add_le B hB))`.
@[blueprint "aux:cert-size-size-addof"
  (statement := /-- For $B\ge1$ and $B$-interfaces $x,y$ whose bits have size at most $M$,
    $M\ge1$: $|\mathsf{Add}(x,y)|\le c_0B^{c_0}M$. -/)]
lemma size_addOf_le {B : ℕ} (hB : 1 ≤ B) (x y : Interface V B) (M : ℕ) (h1 : 1 ≤ M)
    (hx : ∀ F ∈ x.bits, F.size ≤ M) (hy : ∀ F ∈ y.bits, F.size ≤ M) :
    (A.toArithTemplates.addOf x y).size ≤ A.c₀ * B ^ A.c₀ * M := by
  unfold ArithTemplates.addOf
  have h := size_subst_assign_le (A.add B) ![x, y] M h1
    (forall_bits_pair (fun F => F.size ≤ M) x y hx hy)
  exact le_trans h (Nat.mul_le_mul_right M (A.size_add_le B hB))

-- HINT: `unfold ArithTemplates.mulOf`,
-- `have h := size_subst_assign_le (A.mul B) ![x, y] M h1`
-- `(forall_bits_pair (fun F => F.size ≤ M) x y hx hy)`, then
-- `exact le_trans h (Nat.mul_le_mul_right M (A.size_mul_le B hB))`.
@[blueprint "aux:cert-size-size-mulof"
  (statement := /-- For $B\ge1$ and $B$-interfaces $x,y$ whose bits have size at most $M$,
    $M\ge1$: $|\mathsf{Mul}(x,y)|\le c_0B^{c_0}M$. -/)]
lemma size_mulOf_le {B : ℕ} (hB : 1 ≤ B) (x y : Interface V B) (M : ℕ) (h1 : 1 ≤ M)
    (hx : ∀ F ∈ x.bits, F.size ≤ M) (hy : ∀ F ∈ y.bits, F.size ≤ M) :
    (A.toArithTemplates.mulOf x y).size ≤ A.c₀ * B ^ A.c₀ * M := by
  unfold ArithTemplates.mulOf
  have h := size_subst_assign_le (A.mul B) ![x, y] M h1
    (forall_bits_pair (fun F => F.size ≤ M) x y hx hy)
  exact le_trans h (Nat.mul_le_mul_right M (A.size_mul_le B hB))

-- HINT: `unfold ArithTemplates.sumOf`,
-- `have h2 := size_subst_assign_le (A.sum m B) xs M h1 h`, then
-- `exact le_trans h2 (Nat.mul_le_mul_right M (A.size_sum_le m B hB))`.
@[blueprint "aux:cert-size-size-sumof"
  (statement := /-- For $B\ge1$ and $B$-interfaces $x_0,\dots,x_{m-1}$ whose bits have size at
    most $M$, $M\ge1$: $|\mathsf{Sum}_m(x_0,\dots,x_{m-1})|\le c_0(m+B)^{c_0}M$. -/)]
lemma size_sumOf_le {m B : ℕ} (hB : 1 ≤ B) (xs : Fin m → Interface V B) (M : ℕ) (h1 : 1 ≤ M)
    (h : ∀ t, ∀ F ∈ (xs t).bits, F.size ≤ M) :
    (A.toArithTemplates.sumOf xs).size ≤ A.c₀ * (m + B) ^ A.c₀ * M := by
  unfold ArithTemplates.sumOf
  have h2 := size_subst_assign_le (A.sum m B) xs M h1 h
  exact le_trans h2 (Nat.mul_le_mul_right M (A.size_sum_le m B hB))

-- HINT: `unfold ArithTemplates.prodOf`,
-- `have h2 := size_subst_assign_le (A.prod m B) xs M h1 h`, then
-- `exact le_trans h2 (Nat.mul_le_mul_right M (A.size_prod_le m B hB))`.
@[blueprint "aux:cert-size-size-prodof"
  (statement := /-- For $B\ge1$ and $B$-interfaces $x_0,\dots,x_{m-1}$ whose bits have size at
    most $M$, $M\ge1$: $|\mathsf{Prod}_m(x_0,\dots,x_{m-1})|\le c_0(m+B)^{c_0}M$. -/)]
lemma size_prodOf_le {m B : ℕ} (hB : 1 ≤ B) (xs : Fin m → Interface V B) (M : ℕ) (h1 : 1 ≤ M)
    (h : ∀ t, ∀ F ∈ (xs t).bits, F.size ≤ M) :
    (A.toArithTemplates.prodOf xs).size ≤ A.c₀ * (m + B) ^ A.c₀ * M := by
  unfold ArithTemplates.prodOf
  have h2 := size_subst_assign_le (A.prod m B) xs M h1 h
  exact le_trans h2 (Nat.mul_le_mul_right M (A.size_prod_le m B hB))

-- HINT: `unfold ArithTemplates.addPad`, `rw [pad_eq_resize, pad_eq_resize]`, then
-- `exact size_addOf_le A h _ _ M (le_trans (one_le_size x) hx)`
-- `(size_bits_resize_le x _ M hx) (size_bits_resize_le y _ M hy)`.
@[blueprint "aux:cert-size-size-addpad"
  (statement := /-- For interfaces $x,y$ of size at most $M$ and of widths $B,B'$ with
    $W=\max(B,B')\ge1$: $|\mathsf{Add}(x,y)|\le c_0W^{c_0}M$ (after padding). -/)]
lemma size_addPad_le {B B' : ℕ} (h : 1 ≤ max B B') (x : Interface V B) (y : Interface V B')
    (M : ℕ) (hx : x.size ≤ M) (hy : y.size ≤ M) :
    (A.toArithTemplates.addPad x y).size ≤ A.c₀ * (max B B') ^ A.c₀ * M := by
  unfold ArithTemplates.addPad
  rw [pad_eq_resize, pad_eq_resize]
  exact size_addOf_le A h _ _ M (le_trans (one_le_size x) hx)
    (size_bits_resize_le x _ M hx) (size_bits_resize_le y _ M hy)

-- HINT: `unfold ArithTemplates.mulPad`, `rw [pad_eq_resize, pad_eq_resize]`, then
-- `exact size_mulOf_le A h _ _ M (le_trans (one_le_size x) hx)`
-- `(size_bits_resize_le x _ M hx) (size_bits_resize_le y _ M hy)`.
@[blueprint "aux:cert-size-size-mulpad"
  (statement := /-- For interfaces $x,y$ of size at most $M$ and of widths $B,B'$ with
    $W=\max(B,B')\ge1$: $|\mathsf{Mul}(x,y)|\le c_0W^{c_0}M$ (after padding). -/)]
lemma size_mulPad_le {B B' : ℕ} (h : 1 ≤ max B B') (x : Interface V B) (y : Interface V B')
    (M : ℕ) (hx : x.size ≤ M) (hy : y.size ≤ M) :
    (A.toArithTemplates.mulPad x y).size ≤ A.c₀ * (max B B') ^ A.c₀ * M := by
  unfold ArithTemplates.mulPad
  rw [pad_eq_resize, pad_eq_resize]
  exact size_mulOf_le A h _ _ M (le_trans (one_le_size x) hx)
    (size_bits_resize_le x _ M hx) (size_bits_resize_le y _ M hy)

/-! ### The depth of the encoding: arithmetic -/

-- HINT: `rw [Nat.add_mul]`, then `omega` (which treats `k * (d₀ + 2)` as an atom).
@[blueprint "aux:cert-size-depth-num-neg"
  (statement := /-- If $x\le3+k(d_0+2)$ then $x+2\le3+(k+1)(d_0+2)$. -/)]
lemma depth_num_neg (d₀ k x : ℕ) (h : x ≤ 3 + k * (d₀ + 2)) :
    x + 2 ≤ 3 + (k + 1) * (d₀ + 2) := by
  rw [Nat.add_mul]
  omega

-- HINT: `have h1 := Nat.mul_le_mul_right (d₀ + 2) hk`, then `omega`.
@[blueprint "aux:cert-size-depth-num-mono"
  (statement := /-- If $k\le k'$ and $x\le3+k(d_0+2)$ then $x\le3+k'(d_0+2)$. -/)]
lemma depth_num_mono (d₀ k k' x : ℕ) (hk : k ≤ k') (h : x ≤ 3 + k * (d₀ + 2)) :
    x ≤ 3 + k' * (d₀ + 2) := by
  have h1 := Nat.mul_le_mul_right (d₀ + 2) hk
  omega

-- HINT: `rw [Nat.add_mul]`, then `omega`.
@[blueprint "aux:cert-size-depth-num-op"
  (statement := /-- $d_0+(3+k(d_0+2))\le3+(k+1)(d_0+2)$. -/)]
lemma depth_num_op (d₀ k : ℕ) : d₀ + (3 + k * (d₀ + 2)) ≤ 3 + (k + 1) * (d₀ + 2) := by
  rw [Nat.add_mul]
  omega

/-! ### The size of the encoding: arithmetic -/

-- HINT: `have h : s + 2 ≤ (s + 2) ^ 2 := Nat.le_self_pow (by norm_num) _`, then `omega`
-- (which knows `max` and treats `(s + 2) ^ 2` as an atom).
@[blueprint "aux:cert-size-leaf-const-num"
  (statement := /-- $\max(1,s)+1\le2(s+2)^2$. -/)]
lemma leaf_const_num (s : ℕ) : max 1 s + 1 ≤ 2 * (s + 2) ^ 2 := by
  have h : s + 2 ≤ (s + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

-- HINT: `have h : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self`,
-- `have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow`, then
-- `nlinarith [Nat.mul_le_mul_left (2 ^ q) h]` (with `t = 2 ^ q`:
-- `2 t² - t (2 q + 1) - 1 = 2 t (t - q - 1) + (t - 1) ≥ 0`).
@[blueprint "aux:cert-size-tab-num-aux"
  (statement := /-- $2^q(2q+1)+1\le2\,(2^q)^2$. -/)]
lemma tab_num_aux (q : ℕ) : 2 ^ q * (2 * q + 1) + 1 ≤ 2 * (2 ^ q) ^ 2 := by
  have h : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  nlinarith [Nat.mul_le_mul_left (2 ^ q) h, h1]

-- HINT: `have h1 : max 1 w + 1 ≤ (w + 2) ^ 2 := by`
-- `have : w + 2 ≤ (w + 2) ^ 2 := Nat.le_self_pow (by norm_num) _; omega`,
-- `have h2 := tab_num_aux q`, then
-- `calc (max 1 w + 1) * (2 ^ q * (2 * q + 1) + 1) ≤ (w + 2) ^ 2 * (2 * (2 ^ q) ^ 2) :=`
-- `Nat.mul_le_mul h1 h2` and `_ = 2 * (2 ^ q * (w + 2)) ^ 2 := by ring`.
@[blueprint "aux:cert-size-leaf-tab-num"
  (statement := /-- $(\max(1,w)+1)(2^q(2q+1)+1)\le2\,(2^q(w+2))^2$. -/)]
lemma leaf_tab_num (q w : ℕ) :
    (max 1 w + 1) * (2 ^ q * (2 * q + 1) + 1) ≤ 2 * (2 ^ q * (w + 2)) ^ 2 := by
  have h1 : max 1 w + 1 ≤ (w + 2) ^ 2 := by
    have : w + 2 ≤ (w + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have h2 := tab_num_aux q
  calc (max 1 w + 1) * (2 ^ q * (2 * q + 1) + 1)
      ≤ (w + 2) ^ 2 * (2 * (2 ^ q) ^ 2) := Nat.mul_le_mul h1 h2
    _ = 2 * (2 ^ q * (w + 2)) ^ 2 := by ring

-- HINT: `exact le_trans hs (Nat.mul_le_mul hK (Nat.pow_le_pow_right hn hK))`.
@[blueprint "aux:cert-size-leaf-bound"
  (statement := /-- If $K\ge2$, $n\ge1$ and $s\le2n^2$ then $s\le Kn^K$. -/)]
lemma leaf_bound (K n s : ℕ) (hK : 2 ≤ K) (hn : 1 ≤ n) (hs : s ≤ 2 * n ^ 2) :
    s ≤ K * n ^ K := by
  refine le_trans hs ?_
  have h2 : 2 ≤ K := hK
  have h3 : n ^ 2 ≤ n ^ K := Nat.pow_le_pow_right hn hK
  have h4 : 2 * n ^ 2 ≤ K * n ^ K := by
    calc 2 * n ^ 2 ≤ K * n ^ 2 := Nat.mul_le_mul_right _ h2
      _ ≤ K * n ^ K := Nat.mul_le_mul_left _ h3
  exact h4

-- HINT: `exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left h K)`.
@[blueprint "aux:cert-size-bound-mono"
  (statement := /-- If $a\le n$ then $Ka^K\le Kn^K$. -/)]
lemma bound_mono (K a n : ℕ) (h : a ≤ n) : K * a ^ K ≤ K * n ^ K := by
  exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left h K)

-- HINT: `exact Nat.mul_pos hK (Nat.one_le_pow K n hn)` (`1 ≤ x` is `0 < x` by definition).
@[blueprint "aux:cert-size-one-le-bound"
  (statement := /-- If $K\ge1$ and $n\ge1$ then $Kn^K\ge1$. -/)]
lemma one_le_bound (K n : ℕ) (hK : 1 ≤ K) (hn : 1 ≤ n) : 1 ≤ K * n ^ K := by
  exact Nat.mul_pos hK (Nat.one_le_pow K n hn)

-- HINT: `rw [Nat.add_mul]`, then `refine ⟨?_, ?_, ?_⟩ <;> omega` (which treats
-- `c₀ * 2 ^ c₀ * K` and `(c + 2) * c₀` as atoms).
@[blueprint "aux:cert-size-step-const"
  (statement := /-- With $K'=(c_02^{c_0}+5)K+(c+2)c_0$: $5K\le K'$, $c_02^{c_0}K\le K'$ and
    $(c+2)c_0+K\le K'$. -/)]
lemma step_const (c₀ c K : ℕ) :
    5 * K ≤ (c₀ * 2 ^ c₀ + 5) * K + (c + 2) * c₀ ∧
      c₀ * 2 ^ c₀ * K ≤ (c₀ * 2 ^ c₀ + 5) * K + (c + 2) * c₀ ∧
      (c + 2) * c₀ + K ≤ (c₀ * 2 ^ c₀ + 5) * K + (c + 2) * c₀ := by
  rw [Nat.add_mul]
  refine ⟨?_, ?_, ?_⟩ <;> omega

-- HINT: `have h1 := bound_mono K a n han`, `have h2 := one_le_bound K n hK hn`, then
-- `calc s ≤ 2 * x + 3 := hs`, `_ ≤ 5 * (K * n ^ K) := by omega`,
-- `_ = 5 * K * n ^ K := by ring`,
-- `_ ≤ K' * n ^ K' := Nat.mul_le_mul h5 (Nat.pow_le_pow_right hn (by omega))`.
@[blueprint "aux:cert-size-neg-step"
  (statement := /-- Let $K\ge1$, $5K\le K'$, $1\le n$, $a\le n$. If $x\le Ka^K$ and
    $s\le2x+3$ then $s\le K'n^{K'}$. -/)]
lemma neg_step (K K' a n x s : ℕ) (hK : 1 ≤ K) (h5 : 5 * K ≤ K') (hn : 1 ≤ n) (han : a ≤ n)
    (hx : x ≤ K * a ^ K) (hs : s ≤ 2 * x + 3) : s ≤ K' * n ^ K' := by
  have h1 := bound_mono K a n han
  have h2 := one_le_bound K n hK hn
  have h3 : 2 * x + 3 ≤ 5 * (K * n ^ K) := by omega
  have h4 : 5 * (K * n ^ K) = 5 * K * n ^ K := by ring
  have h5 : 5 * K * n ^ K ≤ K' * n ^ K' :=
    Nat.mul_le_mul h5 (Nat.pow_le_pow_right hn (by omega))
  calc s ≤ 2 * x + 3 := hs
    _ ≤ 5 * (K * n ^ K) := h3
    _ = 5 * K * n ^ K := h4
    _ ≤ K' * n ^ K' := h5

-- HINT: `have h1 : n ≤ n ^ (c + 2) := Nat.le_self_pow (by omega) n`,
-- `have h2 : m + W ≤ 2 * n ^ (c + 2) := by omega`, then
-- `calc (m + W) ^ c₀ ≤ (2 * n ^ (c + 2)) ^ c₀ := Nat.pow_le_pow_left h2 c₀` and
-- `_ = 2 ^ c₀ * n ^ ((c + 2) * c₀) := by rw [mul_pow, ← pow_mul]`.
@[blueprint "aux:cert-size-pow-add-le"
  (statement := /-- If $m\le n$ and $W\le n^{c+2}$ then
    $(m+W)^{c_0}\le2^{c_0}n^{(c+2)c_0}$. -/)]
lemma pow_add_le (c₀ c m W n : ℕ) (hm : m ≤ n) (hW : W ≤ n ^ (c + 2)) :
    (m + W) ^ c₀ ≤ 2 ^ c₀ * n ^ ((c + 2) * c₀) := by
  have h1 : n ≤ n ^ (c + 2) := Nat.le_self_pow (by omega) n
  have h2 : m + W ≤ 2 * n ^ (c + 2) := by omega
  calc (m + W) ^ c₀ ≤ (2 * n ^ (c + 2)) ^ c₀ := Nat.pow_le_pow_left h2 c₀
    _ = 2 ^ c₀ * n ^ ((c + 2) * c₀) := by rw [mul_pow, ← pow_mul]

-- HINT: `have h1 := pow_add_le c₀ c m W n hm hW`, then
-- `calc s ≤ c₀ * (m + W) ^ c₀ * (K * n ^ K) := hs`,
-- `_ ≤ c₀ * (2 ^ c₀ * n ^ ((c + 2) * c₀)) * (K * n ^ K) :=`
-- `Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)`,
-- `_ = c₀ * 2 ^ c₀ * K * n ^ ((c + 2) * c₀ + K) := by rw [pow_add]; ring`,
-- `_ ≤ K' * n ^ K' := Nat.mul_le_mul hP (Nat.pow_le_pow_right hn hD)`.
@[blueprint "aux:cert-size-op-step"
  (statement := /-- Let $1\le n$, $m\le n$, $W\le n^{c+2}$, $c_02^{c_0}K\le K'$ and
    $(c+2)c_0+K\le K'$. If $s\le c_0(m+W)^{c_0}\cdot Kn^K$ then $s\le K'n^{K'}$. -/)]
lemma op_step (c₀ c K K' m W n s : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) (hW : W ≤ n ^ (c + 2))
    (hP : c₀ * 2 ^ c₀ * K ≤ K') (hD : (c + 2) * c₀ + K ≤ K')
    (hs : s ≤ c₀ * (m + W) ^ c₀ * (K * n ^ K)) : s ≤ K' * n ^ K' := by
  have h1 := pow_add_le c₀ c m W n hm hW
  calc s ≤ c₀ * (m + W) ^ c₀ * (K * n ^ K) := hs
    _ ≤ c₀ * (2 ^ c₀ * n ^ ((c + 2) * c₀)) * (K * n ^ K) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = c₀ * 2 ^ c₀ * K * n ^ ((c + 2) * c₀ + K) := by rw [pow_add]; ring
    _ ≤ K' * n ^ K' := Nat.mul_le_mul hP (Nat.pow_le_pow_right hn hD)

/-! ### The size of the encoding: widths, lengths and sizes of the operands -/

-- HINT: `exact le_trans (Expr.width_le_size_pow e)`
-- `(Nat.pow_le_pow_right (Expr.size_pos e) (by omega))`.
@[blueprint "aux:cert-size-width-le-pow"
  (statement := /-- An expression $e$ of operation depth at most $c+1$ has width at most
    $|e|^{c+2}$ (length budget). -/)]
lemma width_le_pow (e : Expr V) (c : ℕ) (he : e.opDepth ≤ c + 1) :
    e.width ≤ e.size ^ (c + 2) := by
  exact le_trans (Expr.width_le_size_pow e)
    (Nat.pow_le_pow_right (Expr.size_pos e) (by omega))

-- HINT: `show max a.width b.width ≤ max a.width b.width + 1` (or `simp only [width]`), then
-- `omega`.
@[blueprint "aux:cert-size-max-width-le-add"
  (statement := /-- $\max(w(a),w(b))\le w(a+b)$. -/)]
lemma max_width_le_add (a b : Expr V) : max a.width b.width ≤ (Expr.add a b).width := by
  simp only [Expr.width]
  omega

-- HINT: `show max a.width b.width ≤ 2 * max a.width b.width` (or `simp only [width]`), then
-- `omega`.
@[blueprint "aux:cert-size-max-width-le-mul"
  (statement := /-- $\max(w(a),w(b))\le w(a\cdot b)$. -/)]
lemma max_width_le_mul (a b : Expr V) : max a.width b.width ≤ (Expr.mul a b).width := by
  change max a.width b.width ≤ 2 * max a.width b.width
  omega

-- HINT: `show widthList es ≤ widthList es + Nat.clog 2 (es.length + 1)` (or
-- `simp only [width]`), then `omega`.
@[blueprint "aux:cert-size-widthlist-le-sum"
  (statement := /-- The common width of a list $\mathbf e$ is at most
    $w(\sum(\mathbf e))$. -/)]
lemma widthList_le_sum (es : List (Expr V)) : widthList es ≤ (Expr.sum es).width := by
  change widthList es ≤ widthList es + Nat.clog 2 (es.length + 1)
  omega

-- HINT: `show widthList es ≤ es.length * widthList es + 1`, then
-- `cases es with | nil => simp [widthList] | cons e es => ...`; in the `cons` case
-- `have h : widthList (e :: es) ≤ (e :: es).length * widthList (e :: es) :=`
-- `Nat.le_mul_of_pos_left _ (by simp)`, then `omega`.
@[blueprint "aux:cert-size-widthlist-le-prod"
  (statement := /-- The common width of a list $\mathbf e$ is at most
    $w(\prod(\mathbf e))$ (for the empty list both are $1$). -/)]
lemma widthList_le_prod (es : List (Expr V)) : widthList es ≤ (Expr.prod es).width := by
  change widthList es ≤ es.length * widthList es + 1
  cases es with
  | nil => simp [widthList]
  | cons e es =>
    have h : widthList (e :: es) ≤ (e :: es).length * widthList (e :: es) :=
      Nat.le_mul_of_pos_left _ (by simp)
    omega

-- HINT: `have h := Expr.length_le_sizeList es`,
-- `show es.length ≤ sizeList es + 1`, then `omega`.
@[blueprint "aux:cert-size-length-le-size-sum"
  (statement := /-- A list $\mathbf e$ of $m$ expressions satisfies
    $m\le|\sum(\mathbf e)|$. -/)]
lemma length_le_size_sum (es : List (Expr V)) : es.length ≤ (Expr.sum es).size := by
  have h := Expr.length_le_sizeList es
  change es.length ≤ sizeList es + 1
  omega

-- HINT: `have h := Expr.length_le_sizeList es`,
-- `show es.length ≤ sizeList es + 1`, then `omega`.
@[blueprint "aux:cert-size-length-le-size-prod"
  (statement := /-- A list $\mathbf e$ of $m$ expressions satisfies
    $m\le|\prod(\mathbf e)|$. -/)]
lemma length_le_size_prod (es : List (Expr V)) : es.length ≤ (Expr.prod es).size := by
  have h := Expr.length_le_sizeList es
  change es.length ≤ sizeList es + 1
  omega

-- HINT: `have h1 := Expr.size_le_sizeList h`, `show e.size ≤ sizeList es + 1`, then `omega`.
@[blueprint "aux:cert-size-size-le-size-sum"
  (statement := /-- An entry $e$ of a list $\mathbf e$ satisfies
    $|e|\le|\sum(\mathbf e)|$. -/)]
lemma size_le_size_sum (e : Expr V) (es : List (Expr V)) (h : e ∈ es) :
    e.size ≤ (Expr.sum es).size := by
  have h1 := Expr.size_le_sizeList h
  change e.size ≤ sizeList es + 1
  omega

-- HINT: `have h1 := Expr.size_le_sizeList h`, `show e.size ≤ sizeList es + 1`, then `omega`.
@[blueprint "aux:cert-size-size-le-size-prod"
  (statement := /-- An entry $e$ of a list $\mathbf e$ satisfies
    $|e|\le|\prod(\mathbf e)|$. -/)]
lemma size_le_size_prod (e : Expr V) (es : List (Expr V)) (h : e ∈ es) :
    e.size ≤ (Expr.prod es).size := by
  have h1 := Expr.size_le_sizeList h
  change e.size ≤ sizeList es + 1
  omega

/-! ### Equality formulas and atoms -/

-- HINT: `exact depth_iffFormula_le _ _ d`
-- `(le_trans (depth_le_of_mem_bits x _ (sign_mem_bits x)) hx)`
-- `(le_trans (depth_le_of_mem_bits y _ (sign_mem_bits y)) hy)`.
@[blueprint "aux:cert-size-depth-iff-sign"
  (statement := /-- For interfaces $x,y$ of depth at most $d$, the equivalence of the sign
    bits has depth at most $d+3$. -/)]
lemma depth_iff_sign_le {B B' : ℕ} (x : Interface V B) (y : Interface V B') (d : ℕ)
    (hx : x.depth ≤ d) (hy : y.depth ≤ d) : (iffFormula x.sign y.sign).depth ≤ d + 3 := by
  exact depth_iffFormula_le _ _ d
    (le_trans (depth_le_of_mem_bits x _ (sign_mem_bits x)) hx)
    (le_trans (depth_le_of_mem_bits y _ (sign_mem_bits y)) hy)

-- HINT: `exact depth_iffFormula_le _ _ d`
-- `(depth_bits_resize_le x W d hd hx _ (mag_mem_bits _ i))`
-- `(depth_bits_resize_le y W d hd hy _ (mag_mem_bits _ i))`.
@[blueprint "aux:cert-size-depth-iff-resize"
  (statement := /-- For interfaces $x,y$ of depth at most $d$, $d\ge1$, the equivalence of
    the $i$-th magnitude bits of the resized interfaces has depth at most $d+3$. -/)]
lemma depth_iff_resize_le {B B' : ℕ} (x : Interface V B) (y : Interface V B') (W d : ℕ)
    (hd : 1 ≤ d) (hx : x.depth ≤ d) (hy : y.depth ≤ d) (i : Fin W) :
    (iffFormula ((resize x W).mag i) ((resize y W).mag i)).depth ≤ d + 3 := by
  exact depth_iffFormula_le _ _ d
    (depth_bits_resize_le x W d hd hx _ (mag_mem_bits _ i))
    (depth_bits_resize_le y W d hd hy _ (mag_mem_bits _ i))

-- HINT: `unfold eqFormula`, `rw [Formula.depth_thr, Formula.depthList_cons]` (the goal is now
-- `max (iffFormula x.sign y.sign).depth (Formula.depthList (List.map _ _)) + 1 ≤ d + 4`), then
-- `exact Nat.succ_le_succ (max_le (depth_iff_sign_le x y d hx hy)`
-- `(depthList_map_le _ _ _ fun i _ => depth_iff_resize_le x y _ d hd hx hy i))`
-- (or name the two bounds with `have hs := ...`, `have hm := ...` and finish with `omega`).
@[blueprint "aux:cert-size-depth-eqformula"
  (statement := /-- For interfaces $x,y$ of depth at most $d$, $d\ge1$:
    $\mathrm{dp}(\mathrm{Eq}(x,y))\le d+4$. -/)]
lemma depth_eqFormula_le {B B' : ℕ} (x : Interface V B) (y : Interface V B') (d : ℕ)
    (hd : 1 ≤ d) (hx : x.depth ≤ d) (hy : y.depth ≤ d) : (eqFormula x y).depth ≤ d + 4 := by
  unfold eqFormula
  rw [Formula.depth_thr, Formula.depthList_cons]
  have hs := depth_iff_sign_le x y d hx hy
  have hm := depthList_map_le (fun i : Fin (max B B') =>
      iffFormula ((resize x (max B B')).mag i) ((resize y (max B B')).mag i)) (d + 3)
    (List.finRange (max B B')) (fun i _ => depth_iff_resize_le x y (max B B') d hd hx hy i)
  omega

-- HINT: `rw [Formula.depth_neg]`,
-- `have h := depth_le_of_mem_bits x _ (sign_mem_bits x)`, then `omega`.
@[blueprint "aux:cert-size-depth-neg-sign"
  (statement := /-- For an interface $x$ of depth at most $d$, the formula $\neg x^\pm$ has
    depth at most $d+1$. -/)]
lemma depth_neg_sign_le {B : ℕ} (x : Interface V B) (d : ℕ) (hx : x.depth ≤ d) :
    (Formula.neg x.sign).depth ≤ d + 1 := by
  rw [Formula.depth_neg]
  have h := depth_le_of_mem_bits x _ (sign_mem_bits x)
  omega

-- HINT: `unfold compileDepth`, `rw [Nat.add_mul]`, then `omega`.
@[blueprint "aux:cert-size-compiledepth-ge"
  (statement := /-- $3+c(d_0+2)+4\le D(d_0,c)=(c+2)(d_0+2)+8$. -/)]
lemma compileDepth_ge (d₀ c : ℕ) : 3 + c * (d₀ + 2) + 4 ≤ compileDepth d₀ c := by
  unfold compileDepth
  rw [Nat.add_mul]
  omega

-- HINT: `rw [size_iffFormula]`,
-- `have h1 := size_le_of_mem_bits x _ (sign_mem_bits x)`,
-- `have h2 := size_le_of_mem_bits y _ (sign_mem_bits y)`, then `omega`.
@[blueprint "aux:cert-size-size-iff-sign"
  (statement := /-- The equivalence of the sign bits of $x$ and $y$ has size at most
    $2|x|+2|y|+5$. -/)]
lemma size_iff_sign_le {B B' : ℕ} (x : Interface V B) (y : Interface V B') :
    (iffFormula x.sign y.sign).size ≤ 2 * x.size + 2 * y.size + 5 := by
  rw [size_iffFormula]
  have h1 := size_le_of_mem_bits x _ (sign_mem_bits x)
  have h2 := size_le_of_mem_bits y _ (sign_mem_bits y)
  omega

-- HINT: `rw [size_iffFormula]`,
-- `have h1 := size_bits_resize_le x W x.size le_rfl _ (mag_mem_bits _ i)`,
-- `have h2 := size_bits_resize_le y W y.size le_rfl _ (mag_mem_bits _ i)`, then `omega`.
@[blueprint "aux:cert-size-size-iff-resize"
  (statement := /-- The equivalence of the $i$-th magnitude bits of the resized interfaces
    $x$, $y$ has size at most $2|x|+2|y|+5$. -/)]
lemma size_iff_resize_le {B B' : ℕ} (x : Interface V B) (y : Interface V B') (W : ℕ)
    (i : Fin W) :
    (iffFormula ((resize x W).mag i) ((resize y W).mag i)).size ≤
      2 * x.size + 2 * y.size + 5 := by
  rw [size_iffFormula]
  have h1 := size_bits_resize_le x W x.size le_rfl _ (mag_mem_bits (resize x W) i)
  have h2 := size_bits_resize_le y W y.size le_rfl _ (mag_mem_bits (resize y W) i)
  omega

-- HINT: `unfold eqFormula`, `rw [Formula.size_thr, Formula.sizeList_cons]`,
-- `have hs := size_iff_sign_le x y`,
-- `have hm := sizeList_map_le (fun i => iffFormula ((resize x (max B B')).mag i)`
-- `((resize y (max B B')).mag i)) (2 * x.size + 2 * y.size + 5) (List.finRange (max B B'))`
-- `(fun i _ => size_iff_resize_le x y _ i)`, `rw [List.length_finRange] at hm`,
-- `rw [Nat.add_mul, Nat.one_mul]`, then `omega`.
@[blueprint "aux:cert-size-size-eqformula-mul"
  (statement := /-- For a $B$-interface $x$ and a $B'$-interface $y$:
    $|\mathrm{Eq}(x,y)|\le(\max(B,B')+1)(2|x|+2|y|+5)+1$. -/)]
lemma size_eqFormula_le_mul {B B' : ℕ} (x : Interface V B) (y : Interface V B') :
    (eqFormula x y).size ≤ (max B B' + 1) * (2 * x.size + 2 * y.size + 5) + 1 := by
  unfold eqFormula
  rw [Formula.size_thr, Formula.sizeList_cons]
  have hs := size_iff_sign_le x y
  have hm := sizeList_map_le
    (fun i => iffFormula ((resize x (max B B')).mag i) ((resize y (max B B')).mag i))
    (2 * x.size + 2 * y.size + 5) (List.finRange (max B B'))
    (fun i _ => size_iff_resize_le x y _ i)
  rw [List.length_finRange] at hm
  rw [Nat.add_mul, Nat.one_mul]
  omega

-- HINT: `have hW : max B B' + 1 ≤ sx + sy := by omega`,
-- `have h1 := Nat.mul_le_mul_right (2 * sx + 2 * sy + 5) hW`,
-- `have hS : sx + sy ≤ (sx + sy) ^ 2 := Nat.le_self_pow (by norm_num) _`, then
-- `nlinarith [h1, hS]` (with `S = sx + sy ≥ 1`: `S (2 S + 5) + 1 ≤ 8 S²` since `S ≤ S²`).
@[blueprint "aux:cert-size-eq-num"
  (statement := /-- If $B+1\le s_x$ and $B'+1\le s_y$ then
    $(\max(B,B')+1)(2s_x+2s_y+5)+1\le8(s_x+s_y)^2$. -/)]
lemma eq_num (B B' sx sy : ℕ) (hx : B + 1 ≤ sx) (hy : B' + 1 ≤ sy) :
    (max B B' + 1) * (2 * sx + 2 * sy + 5) + 1 ≤ 8 * (sx + sy) ^ 2 := by
  have hW : max B B' + 1 ≤ sx + sy := by omega
  have h1 := Nat.mul_le_mul_right (2 * sx + 2 * sy + 5) hW
  have hS : sx + sy ≤ (sx + sy) ^ 2 := Nat.le_self_pow (by norm_num) _
  nlinarith [h1, hS]

-- HINT: `exact le_trans (size_eqFormula_le_mul x y)`
-- `(eq_num B B' _ _ (width_lt_size x) (width_lt_size y))`.
@[blueprint "aux:cert-size-size-eqformula"
  (statement := /-- $|\mathrm{Eq}(x,y)|\le8(|x|+|y|)^2$. -/)]
lemma size_eqFormula_le {B B' : ℕ} (x : Interface V B) (y : Interface V B') :
    (eqFormula x y).size ≤ 8 * (x.size + y.size) ^ 2 := by
  exact le_trans (size_eqFormula_le_mul x y)
    (eq_num B B' _ _ (width_lt_size x) (width_lt_size y))

-- HINT: `rw [Formula.size_neg]`,
-- `have h := size_le_of_mem_bits x _ (sign_mem_bits x)`, then `omega`.
@[blueprint "aux:cert-size-size-neg-sign"
  (statement := /-- The formula $\neg x^\pm$ has size at most $|x|+1$. -/)]
lemma size_neg_sign_le {B : ℕ} (x : Interface V B) : (Formula.neg x.sign).size ≤ x.size + 1 := by
  rw [Formula.size_neg]
  have h := size_le_of_mem_bits x _ (sign_mem_bits x)
  omega

-- HINT: `rw [one_pow, mul_one]`, `have h := Nat.one_le_pow 2 K hK`, then `omega`.
@[blueprint "aux:cert-size-atom-lit-num"
  (statement := /-- If $K\ge1$ then $2\le32K^2\cdot1^{2K}$. -/)]
lemma atom_lit_num (K : ℕ) (hK : 1 ≤ K) : 2 ≤ 32 * K ^ 2 * 1 ^ (2 * K) := by
  rw [one_pow, mul_one]
  have h := Nat.one_le_pow 2 K hK
  omega

-- HINT: `have h1 : x ≤ K * (a + b + 1) ^ K := le_trans hx (bound_mono K a _ (by omega))`,
-- `have h2 : y ≤ K * (a + b + 1) ^ K := le_trans hy (bound_mono K b _ (by omega))`,
-- `have h3 : x + y ≤ 2 * (K * (a + b + 1) ^ K) := by omega`, then
-- `calc 8 * (x + y) ^ 2 ≤ 8 * (2 * (K * (a + b + 1) ^ K)) ^ 2 :=`
-- `Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h3 2)` and
-- `_ = 32 * K ^ 2 * (a + b + 1) ^ (2 * K) := by ring`
-- (`ring` proves `(p ^ K) ^ 2 = p ^ (2 * K)`; by hand: `pow_mul' : a ^ (m * n) = (a ^ n) ^ m`).
@[blueprint "aux:cert-size-atom-eq-num"
  (statement := /-- If $x\le Ka^K$ and $y\le Kb^K$ then
    $8(x+y)^2\le32K^2(a+b+1)^{2K}$. -/)]
lemma atom_eq_num (K a b x y : ℕ) (hx : x ≤ K * a ^ K) (hy : y ≤ K * b ^ K) :
    8 * (x + y) ^ 2 ≤ 32 * K ^ 2 * (a + b + 1) ^ (2 * K) := by
  have h1 : x ≤ K * (a + b + 1) ^ K :=
    le_trans hx (bound_mono K a _ (by omega))
  have h2 : y ≤ K * (a + b + 1) ^ K :=
    le_trans hy (bound_mono K b _ (by omega))
  have h3 : x + y ≤ 2 * (K * (a + b + 1) ^ K) := by omega
  calc 8 * (x + y) ^ 2
      ≤ 8 * (2 * (K * (a + b + 1) ^ K)) ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h3 2)
    _ = 32 * K ^ 2 * (a + b + 1) ^ (2 * K) := by ring

-- HINT: `have h1 : x ≤ K * (a + 1) ^ K := le_trans hx (bound_mono K a _ (by omega))`,
-- `have h2 : 1 ≤ K * (a + 1) ^ K := one_le_bound K _ hK (by omega)`,
-- `have h3 : K * (a + 1) ^ K ≤ K ^ 2 * (a + 1) ^ (2 * K) :=`
-- `Nat.mul_le_mul (Nat.le_self_pow (by norm_num) K)`
-- `(Nat.pow_le_pow_right (by omega) (by omega))`,
-- `have h4 : 32 * K ^ 2 * (a + 1) ^ (2 * K) = 32 * (K ^ 2 * (a + 1) ^ (2 * K)) :=`
-- `Nat.mul_assoc _ _ _`, then `omega`.
@[blueprint "aux:cert-size-atom-nonneg-num"
  (statement := /-- If $K\ge1$ and $x\le Ka^K$ then $x+1\le32K^2(a+1)^{2K}$. -/)]
lemma atom_nonneg_num (K a x : ℕ) (hK : 1 ≤ K) (hx : x ≤ K * a ^ K) :
    x + 1 ≤ 32 * K ^ 2 * (a + 1) ^ (2 * K) := by
  have h1 : x ≤ K * (a + 1) ^ K := le_trans hx (bound_mono K a _ (by omega))
  have h2 : 1 ≤ K * (a + 1) ^ K := one_le_bound K _ hK (by omega)
  have h3 : K * (a + 1) ^ K ≤ K ^ 2 * (a + 1) ^ (2 * K) :=
    Nat.mul_le_mul (Nat.le_self_pow (by norm_num) K)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : 32 * K ^ 2 * (a + 1) ^ (2 * K) = 32 * (K ^ 2 * (a + 1) ^ (2 * K)) :=
    Nat.mul_assoc _ _ _
  omega

/-! ### Judgements: lists of atoms and the final arithmetic -/

-- HINT: `cases P <;> simp only [Atom.size] <;> omega`.
@[blueprint "aux:cert-size-atom-size-pos"
  (statement := /-- Every atom has size at least $1$. -/)]
lemma atom_size_pos (P : Atom V) : 1 ≤ P.size := by
  cases P <;> simp only [Atom.size] <;> omega

-- HINT: `induction Ps with | nil => simp | cons P Ps ih => ...`; in the `cons` case
-- `have h := atom_size_pos P`, `rw [Atom.sizeList_cons, List.length_cons]`, then `omega`.
@[blueprint "aux:cert-size-atom-length-le"
  (statement := /-- A list of $m$ atoms has total size at least $m$. -/)]
lemma atom_length_le_sizeList (Ps : List (Atom V)) : Ps.length ≤ Atom.sizeList Ps := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    have h := atom_size_pos P
    rw [Atom.sizeList_cons, List.length_cons]
    omega

-- HINT: `unfold Atom.sizeList`, then
-- `exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)`.
@[blueprint "aux:cert-size-atom-size-le"
  (statement := /-- An atom of a list is at most as large as the list. -/)]
lemma atom_size_le_sizeList (P : Atom V) (Ps : List (Atom V)) (h : P ∈ Ps) :
    P.size ≤ Atom.sizeList Ps := by
  unfold Atom.sizeList
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)

-- HINT: `exact sizeList_map_le f (C * w ^ D) Ps fun P hP => le_trans (h P hP)`
-- `(Nat.mul_le_mul_left C (Nat.pow_le_pow_left`
-- `(le_trans (atom_size_le_sizeList P Ps hP) hw) D))`.
@[blueprint "aux:cert-size-sizelist-map-atoms"
  (statement := /-- Let $\Gamma$ be a list of $m$ atoms of total size at most $w$ and $f$ a
    map from atoms to formulas with $|f(P)|\le C|P|^D$ for all $P\in\Gamma$. Then the list of
    the formulas $f(P)$, $P\in\Gamma$, has total size at most $m\cdot Cw^D$. -/)]
lemma sizeList_map_atoms_le (f : Atom V → Formula V) (C D w : ℕ) (Ps : List (Atom V))
    (hw : Atom.sizeList Ps ≤ w) (h : ∀ P ∈ Ps, (f P).size ≤ C * P.size ^ D) :
    Formula.sizeList (Ps.map f) ≤ Ps.length * (C * w ^ D) := by
  refine le_trans (sizeList_map_le f (C * w ^ D) Ps fun P hP => ?_) (le_refl _)
  exact le_trans (h P hP)
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (le_trans (atom_size_le_sizeList P Ps hP) hw) D))

-- HINT: `have h1 := Nat.one_le_pow 2 K hK`, then
-- `exact Nat.mul_pos (by omega) (Nat.one_le_pow (2 * K) w hw)` (`1 ≤ x` is `0 < x` by
-- definition).
@[blueprint "aux:cert-size-one-le-atom-bound"
  (statement := /-- If $K\ge1$ and $w\ge1$ then $32K^2w^{2K}\ge1$. -/)]
lemma one_le_atom_bound (K w : ℕ) (hK : 1 ≤ K) (hw : 1 ≤ w) :
    1 ≤ 32 * K ^ 2 * w ^ (2 * K) := by
  have h1 : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK
  have h2 : 1 ≤ w ^ (2 * K) := Nat.one_le_pow (2 * K) w hw
  have h3 : 1 ≤ 32 * K ^ 2 := by omega
  exact Nat.mul_pos (by omega) (by omega)

-- HINT: `have h := Nat.mul_le_mul_right M hw`,
-- `rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h`, then `omega` (which treats `lA * M`,
-- `lS * M`, `w * M` as atoms).
@[blueprint "aux:cert-size-encj-sum-num"
  (statement := /-- If $M\ge1$, $l_A+l_S+1\le w$, $s_A\le l_AM$ and $s_S\le l_SM$ then
    $s_A+s_S+1\le wM$. -/)]
lemma encJ_sum_num (M lA lS w sA sS : ℕ) (hM : 1 ≤ M) (hw : lA + lS + 1 ≤ w)
    (hA : sA ≤ lA * M) (hS : sS ≤ lS * M) : sA + sS + 1 ≤ w * M := by
  have h := Nat.mul_le_mul_right M hw
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h
  omega

-- HINT: `calc w * (32 * K ^ 2 * w ^ (2 * K)) = 32 * K ^ 2 * w ^ (2 * K + 1) := by ring` and
-- `_ ≤ (32 * K ^ 2 + 2 * K + 1) * w ^ (32 * K ^ 2 + 2 * K + 1) :=`
-- `Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hw (by omega))`
-- (`ring` proves `a * a ^ (2 * n) = a ^ (2 * n + 1)`; `omega` treats `K ^ 2` as an atom).
@[blueprint "aux:cert-size-encj-final-num"
  (statement := /-- If $w\ge1$ then, with $K_J=32K^2+2K+1$:
    $w\cdot32K^2w^{2K}\le K_Jw^{K_J}$. -/)]
lemma encJ_final_num (K w : ℕ) (hw : 1 ≤ w) :
    w * (32 * K ^ 2 * w ^ (2 * K)) ≤
      (32 * K ^ 2 + 2 * K + 1) * w ^ (32 * K ^ 2 + 2 * K + 1) := by
  calc w * (32 * K ^ 2 * w ^ (2 * K))
      = 32 * K ^ 2 * w ^ (2 * K + 1) := by ring
    _ ≤ (32 * K ^ 2 + 2 * K + 1) * w ^ (32 * K ^ 2 + 2 * K + 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hw (by omega))

/-! ### Assembly: the lists of encodings (dependent bookkeeping) -/

@[blueprint "aux:cert-size-forall-enclist"
  (statement := /-- A property of interfaces that holds for the encoding of every entry of a
    list of expressions holds for every entry of the list of the encodings. -/)]
theorem forall_encList (T : ArithTemplates) (es : List (Expr V))
    (P : (Σ B : ℕ, Interface V B) → Prop) (h : ∀ e ∈ es, P (enc T e)) :
    ∀ s ∈ encList T es, P s := by
  induction es with
  | nil =>
    intro s hs
    simp [encList] at hs
  | cons e es ih =>
    intro s hs
    simp only [encList, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h e (by simp)
    · exact ih (fun e' he' => h e' (by simp [he'])) s hs

@[blueprint "aux:cert-size-one-le-maxwidth"
  (statement := /-- The common width of the encodings of a list of expressions is at least
    $1$. -/)]
theorem one_le_maxWidth_encList (T : ArithTemplates) (es : List (Expr V)) :
    1 ≤ maxWidth (encList T es) := by
  rw [maxWidth_encList T es fun e _ => enc_width T e]
  exact (widthList_bounds es).1

@[blueprint "aux:cert-size-one-le-max-enc"
  (statement := /-- The larger of the widths of the encodings of two expressions is at least
    $1$. -/)]
theorem one_le_max_enc (T : ArithTemplates) (a b : Expr V) :
    1 ≤ max (enc T a).1 (enc T b).1 :=
  le_trans (by rw [enc_width]; exact one_le_width a) (le_max_left _ _)

end EncSize

open EncSize

/-- I0 for encodings: depth. -/
@[blueprint "lem:cert-enc-depth"
  (statement := /-- For an arithmetic package with depth constant $d_0$, the bit formulas of
    $[\![e]\!]$ have depth at most $3+\mathrm{od}(e)\,(d_0+2)$: constants and table terms
    have depth $\le3$, and every operation adds at most $\max(d_0,2)$. -/)]
theorem depth_enc_le (e : Expr V) :
    (enc A.toArithTemplates e).2.depth ≤ 3 + e.opDepth * (A.d₀ + 2) := by
  /-- Induction on the expression. Step 1 (leaves): the bits of a constant are $\top$, $\bot$
  (depth $1$), the bits of a table term are disjunctions of conjunctions of literals (depth
  $\le3$). -/
  induction e with
  | const z => exact le_trans (depth_const_le (max 1 z.natAbs.size) z) (by omega)
  | tab xs f =>
    exact le_trans (depth_encTab_le xs f (max 1 (tabWidth xs.length f))) (by omega)
  | neg a ih =>
    /-- Step 2 (negation): $\mathsf{Neg}$ adds $2$ to the depth. -/
    exact le_trans (depth_neg_le (enc A.toArithTemplates a).2) (depth_num_neg _ _ _ ih)
  | add a b iha ihb =>
    /-- Step 3 (templates): the output bits are the bits of a template of depth $\le d_0$
    (the common width is $\ge1$) with bits of the padded operands substituted; padding adds
    bits $\bot$ of depth $1$. -/
    exact le_trans
      (depth_addPad_le A (one_le_max_enc _ a b) (enc A.toArithTemplates a).2
        (enc A.toArithTemplates b).2 (3 + max a.opDepth b.opDepth * (A.d₀ + 2)) (by omega)
        (depth_num_mono _ _ _ _ (le_max_left _ _) iha)
        (depth_num_mono _ _ _ _ (le_max_right _ _) ihb))
      (depth_num_op _ _)
  | mul a b iha ihb =>
    exact le_trans
      (depth_mulPad_le A (one_le_max_enc _ a b) (enc A.toArithTemplates a).2
        (enc A.toArithTemplates b).2 (3 + max a.opDepth b.opDepth * (A.d₀ + 2)) (by omega)
        (depth_num_mono _ _ _ _ (le_max_left _ _) iha)
        (depth_num_mono _ _ _ _ (le_max_right _ _) ihb))
      (depth_num_op _ _)
  | sum es ih =>
    refine le_trans
      (depth_sumOf_le A (one_le_maxWidth_encList _ es) _ (3 + opDepthList es * (A.d₀ + 2))
        fun t => depth_bits_resize_le _ _ _ (by omega) ?_)
      (depth_num_op _ _)
    exact forall_encList _ es (fun s => s.2.depth ≤ 3 + opDepthList es * (A.d₀ + 2))
      (fun e he => depth_num_mono _ _ _ _ (opDepthList_le_iff.1 le_rfl e he) (ih e he))
      _ (List.get_mem _ t)
  | prod es ih =>
    refine le_trans
      (depth_prodOf_le A (one_le_maxWidth_encList _ es) _ (3 + opDepthList es * (A.d₀ + 2))
        fun t => depth_bits_resize_le _ _ _ (by omega) ?_)
      (depth_num_op _ _)
    exact forall_encList _ es (fun s => s.2.depth ≤ 3 + opDepthList es * (A.d₀ + 2))
      (fun e he => depth_num_mono _ _ _ _ (opDepthList_le_iff.1 le_rfl e he) (ih e he))
      _ (List.get_mem _ t)

namespace EncSize

/-! ### Assembly: the size of the encoding -/

@[blueprint "aux:cert-size-enc-leaf-const"
  (statement := /-- $|[\![\underline z]\!]|\le2\,|\underline z|^2$ for an integer constant
    $z$. -/)]
theorem size_enc_leaf_const (T : ArithTemplates) (z : ℤ) :
    (enc T (Expr.const z : Expr V)).2.size ≤ 2 * (Expr.const z : Expr V).size ^ 2 :=
  le_trans (size_const_le (max 1 z.natAbs.size) z) (leaf_const_num z.natAbs.size)

@[blueprint "aux:cert-size-enc-leaf-tab"
  (statement := /-- $|[\![\mathrm{Tab}_f(\mathbf x)]\!]|\le2\,|\mathrm{Tab}_f(\mathbf x)|^2$:
    the $w+1$ bits have size at most $2^q(2q+1)+1$ each, against the size $2^q(w+2)$ of the
    table term. -/)]
theorem size_enc_leaf_tab (T : ArithTemplates) (xs : List V) (f : List Bool → ℤ) :
    (enc T (Expr.tab xs f)).2.size ≤ 2 * (Expr.tab xs f).size ^ 2 :=
  le_trans (size_encTab_le xs f (max 1 (tabWidth xs.length f)))
    (leaf_tab_num xs.length (tabWidth xs.length f))

/-- The inductive step of `size_enc_le_aux`: from operation depth `c` with the constant `K` to
operation depth `c + 1` with any constant `K'` above `5 K`, `c₀ 2^c₀ K` and
`(c + 2) c₀ + K`. -/
@[blueprint "aux:cert-size-enc-step"
  (statement := /-- Let $K\ge2$ be such that $|[\![e]\!]|\le K|e|^K$ for all expressions of
    operation depth $\le c$, and let $K'\ge5K$, $K'\ge c_02^{c_0}K$, $K'\ge(c+2)c_0+K$. Then
    $|[\![e]\!]|\le K'|e|^{K'}$ for all expressions of operation depth $\le c+1$. -/)]
theorem size_enc_step (c K K' : ℕ) (hK2 : 2 ≤ K) (h5 : 5 * K ≤ K')
    (hP : A.c₀ * 2 ^ A.c₀ * K ≤ K') (hD : (c + 2) * A.c₀ + K ≤ K')
    (hK : ∀ (V : Type u) (e : Expr V), e.opDepth ≤ c →
      (enc A.toArithTemplates e).2.size ≤ K * e.size ^ K)
    (V : Type u) (e : Expr V) (he : e.opDepth ≤ c + 1) :
    (enc A.toArithTemplates e).2.size ≤ K' * e.size ^ K' := by
  have hn := size_pos e
  cases e with
  | const z =>
    /-- Leaves: $|[\![e]\!]|\le2|e|^2\le K'|e|^{K'}$. -/
    exact leaf_bound K' _ _ (by omega) hn (size_enc_leaf_const _ z)
  | tab xs f => exact leaf_bound K' _ _ (by omega) hn (size_enc_leaf_tab _ xs f)
  | neg a =>
    /-- Negation: $|\mathsf{Neg}(x)|\le2|x|+3$. -/
    exact neg_step K K' a.size (Expr.neg a).size _ _ (by omega) h5 hn (Nat.le_succ _)
      (hK V a (Nat.le_of_succ_le_succ he)) (size_neg_le (enc A.toArithTemplates a).2)
  | add a b =>
    /-- Templates: the output is a template of size $\le c_0(m+W)^{c_0}$ with bits of size
    $\le K|e|^K$ substituted; $m\le|e|$ and $W\le w(e)\le|e|^{c+2}$. -/
    have hab : max a.opDepth b.opDepth ≤ c := Nat.le_of_succ_le_succ he
    have hs := size_addPad_le A (one_le_max_enc _ a b) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (K * (Expr.add a b).size ^ K)
      (le_trans (hK V a (le_trans (le_max_left _ _) hab))
        (bound_mono K _ _ (Nat.le_succ_of_le (Nat.le_add_right _ _))))
      (le_trans (hK V b (le_trans (le_max_right _ _) hab))
        (bound_mono K _ _ (Nat.le_succ_of_le (Nat.le_add_left _ _))))
    have hW : max (enc A.toArithTemplates a).1 (enc A.toArithTemplates b).1 ≤
        (Expr.add a b).size ^ (c + 2) := by
      rw [enc_width, enc_width]
      exact le_trans (max_width_le_add a b) (width_le_pow _ c he)
    exact op_step A.c₀ c K K' 0 _ _ _ hn (Nat.zero_le _) hW hP hD
      (by rw [Nat.zero_add]; exact hs)
  | mul a b =>
    have hab : max a.opDepth b.opDepth ≤ c := Nat.le_of_succ_le_succ he
    have hs := size_mulPad_le A (one_le_max_enc _ a b) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (K * (Expr.mul a b).size ^ K)
      (le_trans (hK V a (le_trans (le_max_left _ _) hab))
        (bound_mono K _ _ (Nat.le_succ_of_le (Nat.le_add_right _ _))))
      (le_trans (hK V b (le_trans (le_max_right _ _) hab))
        (bound_mono K _ _ (Nat.le_succ_of_le (Nat.le_add_left _ _))))
    have hW : max (enc A.toArithTemplates a).1 (enc A.toArithTemplates b).1 ≤
        (Expr.mul a b).size ^ (c + 2) := by
      rw [enc_width, enc_width]
      exact le_trans (max_width_le_mul a b) (width_le_pow _ c he)
    exact op_step A.c₀ c K K' 0 _ _ _ hn (Nat.zero_le _) hW hP hD
      (by rw [Nat.zero_add]; exact hs)
  | sum es =>
    have hod : opDepthList es ≤ c := Nat.le_of_succ_le_succ he
    have hes : ∀ e ∈ es, (enc A.toArithTemplates e).2.size ≤ K * (Expr.sum es).size ^ K :=
      fun e he' => le_trans (hK V e (opDepthList_le_iff.1 hod e he'))
        (bound_mono K _ _ (size_le_size_sum e es he'))
    have hs := size_sumOf_le A (one_le_maxWidth_encList _ es)
      (fun t : Fin (encList A.toArithTemplates es).length =>
        resize ((encList A.toArithTemplates es).get t).2
          (maxWidth (encList A.toArithTemplates es)))
      (K * (Expr.sum es).size ^ K) (one_le_bound K _ (by omega) hn)
      (fun t => size_bits_resize_le _ _ _
        (forall_encList _ es (fun s => s.2.size ≤ K * (Expr.sum es).size ^ K) hes _
          (List.get_mem _ t)))
    have hm : (encList A.toArithTemplates es).length ≤ (Expr.sum es).size := by
      rw [length_encList]
      exact length_le_size_sum es
    have hW : maxWidth (encList A.toArithTemplates es) ≤ (Expr.sum es).size ^ (c + 2) := by
      rw [maxWidth_encList _ es fun e _ => enc_width _ e]
      exact le_trans (widthList_le_sum es) (width_le_pow _ c he)
    exact op_step A.c₀ c K K' _ _ _ _ hn hm hW hP hD hs
  | prod es =>
    have hod : opDepthList es ≤ c := Nat.le_of_succ_le_succ he
    have hes : ∀ e ∈ es, (enc A.toArithTemplates e).2.size ≤ K * (Expr.prod es).size ^ K :=
      fun e he' => le_trans (hK V e (opDepthList_le_iff.1 hod e he'))
        (bound_mono K _ _ (size_le_size_prod e es he'))
    have hs := size_prodOf_le A (one_le_maxWidth_encList _ es)
      (fun t : Fin (encList A.toArithTemplates es).length =>
        resize ((encList A.toArithTemplates es).get t).2
          (maxWidth (encList A.toArithTemplates es)))
      (K * (Expr.prod es).size ^ K) (one_le_bound K _ (by omega) hn)
      (fun t => size_bits_resize_le _ _ _
        (forall_encList _ es (fun s => s.2.size ≤ K * (Expr.prod es).size ^ K) hes _
          (List.get_mem _ t)))
    have hm : (encList A.toArithTemplates es).length ≤ (Expr.prod es).size := by
      rw [length_encList]
      exact length_le_size_prod es
    have hW : maxWidth (encList A.toArithTemplates es) ≤ (Expr.prod es).size ^ (c + 2) := by
      rw [maxWidth_encList _ es fun e _ => enc_width _ e]
      exact le_trans (widthList_le_prod es) (width_le_pow _ c he)
    exact op_step A.c₀ c K K' _ _ _ _ hn hm hW hP hD hs

/-- The invariant of `size_enc_le`: the constant can be taken `≥ 2`. -/
@[blueprint "aux:cert-size-enc-aux"
  (statement := /-- For every arithmetic package and every $c$ there is $K\ge2$ such that
    $|[\![e]\!]|\le K|e|^K$ for every expression $e$ of operation depth $\le c$: $K(0)=2$ and
    $K(c+1)=(c_02^{c_0}+5)K(c)+(c+2)c_0$. -/)]
theorem size_enc_le_aux (c : ℕ) : ∃ K : ℕ, 2 ≤ K ∧ ∀ (V : Type u) (e : Expr V),
    e.opDepth ≤ c → (enc A.toArithTemplates e).2.size ≤ K * e.size ^ K := by
  induction c with
  | zero =>
    refine ⟨2, le_rfl, fun V e he => ?_⟩
    cases e with
    | const z => exact size_enc_leaf_const _ z
    | tab xs f => exact size_enc_leaf_tab _ xs f
    | neg a => exact absurd he (Nat.not_succ_le_zero _)
    | add a b => exact absurd he (Nat.not_succ_le_zero _)
    | mul a b => exact absurd he (Nat.not_succ_le_zero _)
    | sum es => exact absurd he (Nat.not_succ_le_zero _)
    | prod es => exact absurd he (Nat.not_succ_le_zero _)
  | succ c ih =>
    obtain ⟨K, hK2, hK⟩ := ih
    obtain ⟨h5, hP, hD⟩ := step_const A.c₀ c K
    exact ⟨_, by omega, fun V e he => size_enc_step A c K _ hK2 h5 hP hD hK V e he⟩

end EncSize

/-- I0 for encodings: size, polynomial in the size of the expression for bounded operation
depth. -/
@[blueprint "lem:cert-enc-size"
  (statement := /-- For every arithmetic package and every $c$ there is $K$ such that for
    every expression $e$ of operation depth $\le c$ (over any set of variables) the total size
    of the bit formulas of $[\![e]\!]$ is at most $K\,|e|^K$. -/)]
theorem size_enc_le (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (e : Expr V), e.opDepth ≤ c →
    (enc A.toArithTemplates e).2.size ≤ K * e.size ^ K := by
  /-- By induction on $c$, with the invariant $K\ge2$: the leaves have size $\le2|e|^2$, and
  an operation substitutes bits of size $\le K|e|^K$ into a template of size
  $\le c_0(2|e|^{c+2})^{c_0}$ (the widths are bounded by the length budget). -/
  obtain ⟨K, _, hK⟩ := size_enc_le_aux A c
  exact ⟨K, hK⟩

namespace EncSize

/-! ### Assembly: atoms -/

@[blueprint "aux:cert-size-depth-encatom"
  (statement := /-- The formula of an atom of operation depth $\le c$ has depth at most
    $D(d_0,c)$. -/)]
theorem depth_encAtom_le {c : ℕ} (P : Atom V) (hP : P.depth ≤ c) :
    (encAtom A.toArithTemplates P).depth ≤ compileDepth A.d₀ c := by
  have hc := compileDepth_ge A.d₀ c
  cases P with
  | lit v b => exact le_trans (depth_ofLit_le (v, b)) (by omega)
  | eq a b =>
    have hab : max a.opDepth b.opDepth ≤ c := hP
    exact le_trans
      (depth_eqFormula_le (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2
        (3 + c * (A.d₀ + 2)) (by omega)
        (depth_num_mono _ _ _ _ (le_trans (le_max_left _ _) hab) (depth_enc_le A a))
        (depth_num_mono _ _ _ _ (le_trans (le_max_right _ _) hab) (depth_enc_le A b)))
      hc
  | nonneg a =>
    exact le_trans
      (depth_neg_sign_le (enc A.toArithTemplates a).2 (3 + c * (A.d₀ + 2))
        (depth_num_mono _ _ _ _ hP (depth_enc_le A a)))
      (by omega)

@[blueprint "aux:cert-size-size-encatom"
  (statement := /-- If $K\ge1$ and $|[\![e]\!]|\le K|e|^K$ for all expressions of operation
    depth $\le c$, then the formula of an atom $P$ of operation depth $\le c$ has size at most
    $32K^2|P|^{2K}$. -/)]
theorem size_encAtom_le (T : ArithTemplates) {c K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ e : Expr V, e.opDepth ≤ c → (enc T e).2.size ≤ K * e.size ^ K)
    (P : Atom V) (hP : P.depth ≤ c) :
    (encAtom T P).size ≤ 32 * K ^ 2 * P.size ^ (2 * K) := by
  cases P with
  | lit v b => exact le_trans (size_ofLit_le (v, b)) (atom_lit_num K hK1)
  | eq a b =>
    have hab : max a.opDepth b.opDepth ≤ c := hP
    exact le_trans (size_eqFormula_le (enc T a).2 (enc T b).2)
      (atom_eq_num K a.size b.size _ _ (hK a (le_trans (le_max_left _ _) hab))
        (hK b (le_trans (le_max_right _ _) hab)))
  | nonneg a =>
    exact le_trans (size_neg_sign_le (enc T a).2)
      (atom_nonneg_num K a.size _ hK1 (hK a hP))

end EncSize

/-- The sequent of a judgement of operation depth `≤ c` has depth `≤ compileDepth d₀ c`. -/
@[blueprint "lem:cert-encj-depth"
  (statement := /-- If a judgement $J$ has operation depth $\le c$ then its PTK sequent has
    depth at most $D(d_0,c)$ (an equality formula adds $4$ to the depth of the bits). -/)]
theorem depth_encJ_le {c : ℕ} {J : Judgement V} (h : J.depth ≤ c) :
    (encJ A.toArithTemplates J).depth ≤ compileDepth A.d₀ c := by
  /-- Every formula of the sequent is the formula of an atom of operation depth $\le c$: a
  literal (depth $\le1$), an equality formula (depth of the bits plus $4$) or a negated sign
  bit (depth of the bits plus $1$), and the bits have depth $\le3+c(d_0+2)$. -/
  have h' := Judgement.depth_le_iff.1 h
  exact max_le
    (depthList_map_le _ _ _ fun P hP => depth_encAtom_le A P (h'.1 P hP))
    (depthList_map_le _ _ _ fun P hP => depth_encAtom_le A P (h'.2 P hP))

/-- The sequent of a judgement has size polynomial in its weight. -/
@[blueprint "lem:cert-encj-size"
  (statement := /-- For every arithmetic package and every $c$ there is $K$ such that the PTK
    sequent of every judgement $J$ of operation depth $\le c$ has size at most
    $K\,\mathrm{wt}(J)^K$. -/)]
theorem size_encJ_le (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (J : Judgement V), J.depth ≤ c →
    (encJ A.toArithTemplates J).size ≤ K * J.weight ^ K := by
  /-- Step 1: with $K\ge2$ the constant of the size of the encodings, the formula of an atom
  $P$ has size at most $32K^2|P|^{2K}\le M:=32K^2\,\mathrm{wt}(J)^{2K}$. -/
  obtain ⟨K, hK2, hK⟩ := size_enc_le_aux A c
  refine ⟨32 * K ^ 2 + 2 * K + 1, fun V J hJ => ?_⟩
  have hJ' := Judgement.depth_le_iff.1 hJ
  have hlA := atom_length_le_sizeList J.ante
  have hlS := atom_length_le_sizeList J.succ
  have hw : J.weight = Atom.sizeList J.ante + Atom.sizeList J.succ + 1 := rfl
  have hA := sizeList_map_atoms_le (encAtom A.toArithTemplates) (32 * K ^ 2) (2 * K) J.weight
    J.ante (by omega) fun P hP => size_encAtom_le _ (by omega) (hK V) P (hJ'.1 P hP)
  have hS := sizeList_map_atoms_le (encAtom A.toArithTemplates) (32 * K ^ 2) (2 * K) J.weight
    J.succ (by omega) fun P hP => size_encAtom_le _ (by omega) (hK V) P (hJ'.2 P hP)
  /-- Step 2: the sequent has at most $\mathrm{wt}(J)-1$ formulas, so its size is at most
  $\mathrm{wt}(J)\cdot M\le K_J\,\mathrm{wt}(J)^{K_J}$ with $K_J=32K^2+2K+1$. -/
  have h1 : (encJ A.toArithTemplates J).size ≤ J.weight * (32 * K ^ 2 * J.weight ^ (2 * K)) :=
    encJ_sum_num _ _ _ _ _ _ (one_le_atom_bound K J.weight (by omega) (by omega))
      (by omega) hA hS
  exact le_trans h1 (encJ_final_num K J.weight (by omega))

end Cert

end TC0SubExp
