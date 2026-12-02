import TC0SubExp.Cert.Compile.Congr
import TC0SubExp.Uniform.Compile.Equality
import TC0SubExp.Uniform.Compile.CanB

/-!
# The congruence of the operations as packs, part A (stage U4, part Q3, `Congr`)

The twin of `TC0SubExp/Cert/Compile/Congr.lean`, from the beginning of the file to the
congruence of the four templates at one width: every statement that produces a PTK derivation,
in the order of the file, as a pack (`X.pack`), its generator (`X.gen`), the realized statement
(`Congr.Realizes.x`) and the library statement recovered (an `example`). The conventions are
those of `Uniform/Compile/Equality.lean`; the certificates are in `CongrCertA.lean`.

Forms:
* the bits of an equality formula are numbered as the codes of the formal input bits of one
  operand (`bitAt x 0` the sign bit, `bitAt x (i + 1)` the magnitude bit at `i`); the pair of
  generators of `bits_of_eqFormula` is one function of that number (`bitsOfEq.gen`);
* the template congruence is erased (part P2a): the template is given renamed to the codes of its
  input bits (`eraseI y`), the substitutions are `decodeN` (default `⊥`, never read: every
  variable of an erased template is a code), the premises are a realizer family on the codes;
* a family over `Fin m` is read through `famN`, `famR`, `famApp` (part F), the realizers of the
  equalities of the operands on numbers;
* **bounds**: the flat congruence generator (part E) triples the size of the formula congruence,
  so the size of every statement from `bits_subst_assign_congr` on that uses it is
  `3 * (library bound)` (the library's shape, with the explicit factor).
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace Cert

namespace Congr

variable {V : Type u} {hyps : Set (Sequent V)} {Γ : List (Formula V)} {d s s₁ s₂ s₃ : ℕ}
  {B B' B'' : ℕ}

/-! ### Resizing -/

/-- Generator of `eqFormula_resize_self`: reflexivity at every bit, then the introduction of the
equality formula. -/
@[blueprint "uni:congr-resize-self-gen"
  (statement := /-- The generator of $\Rightarrow\mathrm{Eq}(x,\mathrm{pad}_U(x))$: the
    initial sequents $x^\pm\Rightarrow x^\pm$ and $x_{[i]}\Rightarrow x_{[i]}$, then the
    introduction of the equality formula. -/)]
def resizeSelf.gen [DecidableEq V] (x : Interface V B) (U : ℕ) : PTK.Derivation V :=
  PTK.eqFormulaIntro.gen x (resize x U) [] [] (PTK.impRefl.gen x.sign [] [])
    (PTK.impRefl.gen x.sign [] []) (fun i => PTK.impRefl.gen (magAt x i) [] [])
    (fun i => PTK.impRefl.gen (magAt x i) [] [])

/-- Pack of `Cert.Congr.eqFormula_resize_self`. -/
@[blueprint "uni:congr-resize-self-pack"
  (statement := /-- \emph{An interface is provably equal to its paddings, as a generator.}
    For $B\le U$ the generator realizes
    $\mathsf{PTK}[\max(\mathrm{dp}(x),1)+4,\ 39\,(2|x|+U)^2]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(x,\mathrm{pad}_U(x))$. -/)]
def resizeSelf.pack [DecidableEq V] (x : Interface V B) (U : ℕ) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)}, B ≤ U →
      PTK.Realizes ρ hyps (max x.depth 1 + 4) (39 * (2 * x.size + U) ^ 2)
        ([] ⟹ [eqFormula x (resize x U)])} :=
  ⟨resizeSelf.gen x U, fun {hyps} h => by
    have hr := size_depth_resize_le x h
    have hE := depth_eqFormula_le x (resize x U)
    have hsd := depth_sign_le x
    have hss := size_sign_le x
    have hx1 := EncSize.one_le_size x
    have key := PTK.Realizes.eqFormula_intro (hyps := hyps) (d := max x.depth 1)
      (s := 4 * x.size + 2) x (resize x U) [] []
      ⟨(PTK.Realizes.imp_refl x.sign [] []).mono_bounds (by seq_arith) (by seq_arith),
        (PTK.Realizes.imp_refl x.sign [] []).mono_bounds (by seq_arith) (by seq_arith)⟩
      (σ₁ := fun i => PTK.impRefl.gen (magAt x i) [] [])
      (σ₂ := fun i => PTK.impRefl.gen (magAt x i) [] [])
      (fun i _ => by
        rw [magAt_resize x h i]
        have hd := depth_magAt_le x i
        have hs := size_magAt_le x i
        exact ⟨(PTK.Realizes.imp_refl (magAt x i) [] []).mono_bounds (by seq_arith)
          (by seq_arith),
          (PTK.Realizes.imp_refl (magAt x i) [] []).mono_bounds (by seq_arith) (by seq_arith)⟩)
    refine key.mono_bounds (by omega) ?_
    rw [sizeList_nil]
    calc (x.size + (resize x U).size) *
          (2 * (4 * x.size + 2) + 8 * (x.size + (resize x U).size + 0 + 0) + 23) ≤
        (2 * x.size + U) * (39 * (2 * x.size + U)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 39 * (2 * x.size + U) ^ 2 := by ring⟩

theorem Realizes.eqFormula_resize_self [DecidableEq V] (x : Interface V B) {U : ℕ}
    (h : B ≤ U) :
    PTK.Realizes (resizeSelf.gen x U) hyps (max x.depth 1 + 4) (39 * (2 * x.size + U) ^ 2)
      ([] ⟹ [eqFormula x (resize x U)]) :=
  (resizeSelf.pack x U).2 h

example : type_of% @eqFormula_resize_self.{u} := fun x _ h => by
  classical
  exact (Realizes.eqFormula_resize_self x h).derives

/-! ### Equality formulas as succedents: cut, symmetry, transitivity, elimination -/

/-- Generator of `derives_of_mem`: the initial sequent, weakened. -/
@[blueprint "uni:congr-derives-of-mem-gen"
  (statement := /-- The generator of $\Gamma\Rightarrow E$ for $E\in\Gamma$: the initial
    sequent $E\Rightarrow E$ weakened to the context. -/)]
def derivesOfMem.gen (E : Formula V) (Γ : List (Formula V)) : PTK.Derivation V :=
  PTK.weakenLe.gen [E] [E] Γ [E] (PTK.ax.gen E)

/-- Pack of `Cert.Congr.derives_of_mem`. -/
@[blueprint "uni:congr-derives-of-mem-pack"
  (statement := /-- If $E\in\Gamma$ and $\mathrm{dp}(\Gamma)\le d$, the generator realizes
    $\mathsf{PTK}[d,\ 3|E|+|\Gamma|+2]\vdash_{\mathcal H}\Gamma\Rightarrow E$. -/)]
def derivesOfMem.pack (E : Formula V) (Γ : List (Formula V)) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d : ℕ}, E ∈ Γ →
      Formula.depthList Γ ≤ d →
      PTK.Realizes ρ hyps d (3 * E.size + Formula.sizeList Γ + 2) (Γ ⟹ [E])} :=
  ⟨derivesOfMem.gen E Γ, fun {hyps d} hE hd => by
    have hE' := Formula.depth_le_depthList hE
    refine (((PTK.Realizes.ax (hyps := hyps) E).mono_bounds (hE'.trans hd) le_rfl).weaken_le
      (Γ' := Γ) (Δ' := [E]) (L := Formula.sizeList Γ + E.size + 1)
      (List.cons_subset.2 ⟨hE, List.nil_subset _⟩) (List.Subset.refl _) ?_ ?_).mono_bounds
      le_rfl (by omega)
    · seq_arith
    · seq_arith⟩

theorem Realizes.derives_of_mem {E : Formula V} (hE : E ∈ Γ)
    (hd : Formula.depthList Γ ≤ d) :
    PTK.Realizes (derivesOfMem.gen E Γ) hyps d (3 * E.size + Formula.sizeList Γ + 2)
      (Γ ⟹ [E]) :=
  (derivesOfMem.pack E Γ).2 hE hd

example : type_of% @derives_of_mem.{u} := fun hE hd => (Realizes.derives_of_mem hE hd).derives

/-- Generator of `cut_ctx`. -/
@[blueprint "uni:congr-cut-ctx-gen"
  (statement := /-- The generator of the cut of $\Gamma\Rightarrow E$ against
    $E,F\Rightarrow G$, with conclusion $F,\Gamma\Rightarrow G$. -/)]
def cutCtx.gen (E F G : Formula V) (Γ : List (Formula V)) (π₁ π₂ : PTK.Derivation V) :
    PTK.Derivation V :=
  PTK.cutOfSubset.gen E Γ [F] [] [G] (F :: Γ) [G] π₁ π₂

/-- Pack of `Cert.Congr.cut_ctx`. -/
@[blueprint "uni:congr-cut-ctx-pack"
  (statement := /-- If $\pi_1$ realizes $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma
    \Rightarrow E$ and $\pi_2$ realizes $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}E,F\Rightarrow
    G$, the cut realizes $\mathsf{PTK}[d,\ s_1+s_2+3(|F|+|\Gamma|+|G|+1)+2|E|]
    \vdash_{\mathcal H}F,\Gamma\Rightarrow G$. -/)]
def cutCtx.pack (E F G : Formula V) (Γ : List (Formula V)) (π₁ π₂ : PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      PTK.Realizes π₁ hyps d s₁ (Γ ⟹ [E]) → PTK.Realizes π₂ hyps d s₂ ([E, F] ⟹ [G]) →
      PTK.Realizes ρ hyps d
        (s₁ + s₂ + 3 * (F.size + Formula.sizeList Γ + G.size + 1) + 2 * E.size)
        (F :: Γ ⟹ [G])} :=
  ⟨cutCtx.gen E F G Γ π₁ π₂, fun {hyps d s₁ s₂} h h' => by
    have h1 := h.depth_le
    have h2 := h'.depth_le
    refine (h.cut_of_subset h' (Γ := F :: Γ) (Δ := [G]) (List.subset_cons_self _ _)
      (List.cons_subset_cons _ (List.nil_subset _)) (List.nil_subset _)
      (List.Subset.refl _)).mono_bounds (max_le le_rfl ?_) ?_
    · seq_arith
    · seq_arith⟩

theorem Realizes.cut_ctx {E F G : Formula V} {π₁ π₂ : PTK.Derivation V}
    (h : PTK.Realizes π₁ hyps d s₁ (Γ ⟹ [E])) (h' : PTK.Realizes π₂ hyps d s₂ ([E, F] ⟹ [G])) :
    PTK.Realizes (cutCtx.gen E F G Γ π₁ π₂) hyps d
      (s₁ + s₂ + 3 * (F.size + Formula.sizeList Γ + G.size + 1) + 2 * E.size)
      (F :: Γ ⟹ [G]) :=
  (cutCtx.pack E F G Γ π₁ π₂).2 h h'

example : type_of% @cut_ctx.{u} := fun h h' => by
  obtain ⟨_, h⟩ := h.exists_realizes
  obtain ⟨_, h'⟩ := h'.exists_realizes
  exact (Realizes.cut_ctx h h').derives

/-- Generator of `mp_ctx`. -/
@[blueprint "uni:congr-mp-ctx-gen"
  (statement := /-- The generator of the cut of $\Gamma\Rightarrow E$ against $E\Rightarrow F$,
    with conclusion $\Gamma\Rightarrow F$. -/)]
def mpCtx.gen (E F : Formula V) (Γ : List (Formula V)) (π₁ π₂ : PTK.Derivation V) :
    PTK.Derivation V :=
  PTK.cutOfSubset.gen E Γ [] [] [F] Γ [F] π₁ π₂

/-- Pack of `Cert.Congr.mp_ctx`. -/
@[blueprint "uni:congr-mp-ctx-pack"
  (statement := /-- If $\pi_1$ realizes $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma
    \Rightarrow E$ and $\pi_2$ realizes $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}E\Rightarrow F$,
    the cut realizes $\mathsf{PTK}[d,\ s_1+s_2+3(|\Gamma|+|F|+1)+2|E|]\vdash_{\mathcal H}
    \Gamma\Rightarrow F$. -/)]
def mpCtx.pack (E F : Formula V) (Γ : List (Formula V)) (π₁ π₂ : PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      PTK.Realizes π₁ hyps d s₁ (Γ ⟹ [E]) → PTK.Realizes π₂ hyps d s₂ ([E] ⟹ [F]) →
      PTK.Realizes ρ hyps d (s₁ + s₂ + 3 * (Formula.sizeList Γ + F.size + 1) + 2 * E.size)
        (Γ ⟹ [F])} :=
  ⟨mpCtx.gen E F Γ π₁ π₂, fun {hyps d s₁ s₂} h h' => by
    have h1 := h.depth_le
    have h2 := h'.depth_le
    refine (h.cut_of_subset h' (Γ := Γ) (Δ := [F]) (List.Subset.refl _) (List.nil_subset _)
      (List.nil_subset _) (List.Subset.refl _)).mono_bounds (max_le le_rfl ?_) ?_
    · seq_arith
    · seq_arith⟩

theorem Realizes.mp_ctx {E F : Formula V} {π₁ π₂ : PTK.Derivation V}
    (h : PTK.Realizes π₁ hyps d s₁ (Γ ⟹ [E])) (h' : PTK.Realizes π₂ hyps d s₂ ([E] ⟹ [F])) :
    PTK.Realizes (mpCtx.gen E F Γ π₁ π₂) hyps d
      (s₁ + s₂ + 3 * (Formula.sizeList Γ + F.size + 1) + 2 * E.size) (Γ ⟹ [F]) :=
  (mpCtx.pack E F Γ π₁ π₂).2 h h'

example : type_of% @mp_ctx.{u} := fun h h' => by
  obtain ⟨_, h⟩ := h.exists_realizes
  obtain ⟨_, h'⟩ := h'.exists_realizes
  exact (Realizes.mp_ctx h h').derives

/-- The bit number `k` of an interface: the sign bit at `0`, the magnitude bit at `k - 1`
above (the numbering of the codes of the formal input bits of one operand). -/
@[blueprint "uni:congr-bit-at"
  (statement := /-- The bit number $k$ of an interface $x$: $x^\pm$ for $k=0$ and $x_{[k-1]}$
    for $k\ge1$. -/)]
def bitAt (x : Interface V B) (k : ℕ) : Formula V :=
  if k = 0 then x.sign else magAt x (k - 1)

@[blueprint "uni:congr-bit-at-zero"
  (statement := /-- The bit number $0$ is the sign bit. -/)]
theorem bitAt_zero (x : Interface V B) : bitAt x 0 = x.sign := rfl

@[blueprint "uni:congr-bit-at-succ"
  (statement := /-- The bit number $i+1$ is the magnitude bit at $i$. -/)]
theorem bitAt_succ (x : Interface V B) (i : ℕ) : bitAt x (i + 1) = magAt x i := rfl

/-- The pair of generators of `bits_of_eqFormula` at the bit number `k`: the elimination of the
equality formula at that bit, cut against the given derivation. -/
@[blueprint "uni:congr-bits-of-eq-gen"
  (statement := /-- The pair of generators of the bits of a provable equality at the bit
    number $k$: the two eliminations of $\mathrm{Eq}(x,y)$ at the bit, each cut against the
    derivation of $\Gamma\Rightarrow\mathrm{Eq}(x,y)$. -/)]
def bitsOfEq.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') (Γ : List (Formula V))
    (π : PTK.Derivation V) (k : ℕ) : PTK.Derivation V × PTK.Derivation V :=
  if k = 0 then
    (cutCtx.gen (eqFormula x y) x.sign y.sign Γ π (PTK.eqFormulaElimSign.gen x y).1,
      cutCtx.gen (eqFormula x y) y.sign x.sign Γ π (PTK.eqFormulaElimSign.gen x y).2)
  else
    (cutCtx.gen (eqFormula x y) (magAt x (k - 1)) (magAt y (k - 1)) Γ π
        (PTK.eqFormulaElimMag.gen x y (k - 1)).1,
      cutCtx.gen (eqFormula x y) (magAt y (k - 1)) (magAt x (k - 1)) Γ π
        (PTK.eqFormulaElimMag.gen x y (k - 1)).2)

/-- Pack of `Cert.Congr.bits_of_eqFormula`, in the numbering of `bitAt`. -/
@[blueprint "uni:congr-bits-of-eq-pack"
  (statement := /-- \emph{Bits of a provable equality, as a family of pairs of generators.} If
    $\pi$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y)$, then
    for every bit number $k$ the pair at $k$ realizes, with $s'=s+69(N+1)^2+3|\Gamma|$,
    $\mathsf{PTK}[d,s']\vdash_{\mathcal H}x_k,\Gamma\Rightarrow y_k$ and the converse. -/)]
def bitsOfEq.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ : List (Formula V)) (π : PTK.Derivation V) :
    {ρ : ℕ → PTK.Derivation V × PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      PTK.Realizes π hyps d s (Γ ⟹ [eqFormula x y]) → ∀ k : ℕ,
      PTK.Realizes (ρ k).1 hyps d (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
          (bitAt x k :: Γ ⟹ [bitAt y k]) ∧
        PTK.Realizes (ρ k).2 hyps d
          (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
          (bitAt y k :: Γ ⟹ [bitAt x k])} :=
  ⟨bitsOfEq.gen x y Γ π, fun {hyps d s} h k => by
    have hE : (eqFormula x y).depth ≤ d := by
      have := h.depth_le
      seq_arith
    have hEs := size_eqFormula_le x y
    have hq : x.size + y.size + 1 ≤ (x.size + y.size + 1) ^ 2 :=
      Nat.le_self_pow (by norm_num) _
    have hxs := size_sign_le x
    have hys := size_sign_le y
    unfold bitsOfEq.gen bitAt
    split_ifs with hk
    · have es := PTK.Realizes.eqFormula_elim_sign (hyps := hyps) x y
      exact ⟨(Realizes.cut_ctx h (es.1.mono_bounds hE le_rfl)).mono_bounds le_rfl (by omega),
        (Realizes.cut_ctx h (es.2.mono_bounds hE le_rfl)).mono_bounds le_rfl (by omega)⟩
    · have em := PTK.Realizes.eqFormula_elim_mag (hyps := hyps) x y (k - 1)
      have hxm := size_magAt_le x (k - 1)
      have hym := size_magAt_le y (k - 1)
      exact ⟨(Realizes.cut_ctx h (em.1.mono_bounds hE le_rfl)).mono_bounds le_rfl (by omega),
        (Realizes.cut_ctx h (em.2.mono_bounds hE le_rfl)).mono_bounds le_rfl (by omega)⟩⟩

theorem Realizes.bits_of_eqFormula_at [DecidableEq V] {x : Interface V B} {y : Interface V B'}
    {π : PTK.Derivation V} (h : PTK.Realizes π hyps d s (Γ ⟹ [eqFormula x y])) (k : ℕ) :
    PTK.Realizes (bitsOfEq.gen x y Γ π k).1 hyps d
        (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (bitAt x k :: Γ ⟹ [bitAt y k]) ∧
      PTK.Realizes (bitsOfEq.gen x y Γ π k).2 hyps d
        (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (bitAt y k :: Γ ⟹ [bitAt x k]) :=
  (bitsOfEq.pack x y Γ π).2 h k

/-- The realized form of `Cert.Congr.bits_of_eqFormula`, in the form of the library. -/
theorem Realizes.bits_of_eqFormula [DecidableEq V] {x : Interface V B} {y : Interface V B'}
    {π : PTK.Derivation V} (h : PTK.Realizes π hyps d s (Γ ⟹ [eqFormula x y])) :
    (PTK.Realizes (bitsOfEq.gen x y Γ π 0).1 hyps d
        (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (x.sign :: Γ ⟹ [y.sign]) ∧
      PTK.Realizes (bitsOfEq.gen x y Γ π 0).2 hyps d
        (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (y.sign :: Γ ⟹ [x.sign])) ∧
    ∀ i : ℕ,
      PTK.Realizes (bitsOfEq.gen x y Γ π (i + 1)).1 hyps d
        (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (magAt x i :: Γ ⟹ [magAt y i]) ∧
      PTK.Realizes (bitsOfEq.gen x y Γ π (i + 1)).2 hyps d
        (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (magAt y i :: Γ ⟹ [magAt x i]) :=
  ⟨Realizes.bits_of_eqFormula_at h 0, fun i => Realizes.bits_of_eqFormula_at h (i + 1)⟩

example : type_of% @bits_of_eqFormula.{u} := fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizes
  have k := Realizes.bits_of_eqFormula h
  exact ⟨⟨k.1.1.derives, k.1.2.derives⟩, fun i => ⟨(k.2 i).1.derives, (k.2 i).2.derives⟩⟩

/-- Generator of `eqFormula_symm_of`. -/
@[blueprint "uni:congr-symm-of-gen"
  (statement := /-- The generator of the symmetry of a provable equality: the cut of the given
    derivation against the symmetry of the equality formula. -/)]
def symmOf.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') (Γ : List (Formula V))
    (π : PTK.Derivation V) : PTK.Derivation V :=
  mpCtx.gen (eqFormula x y) (eqFormula y x) Γ π (PTK.eqFormulaSymm.gen x y)

/-- Pack of `Cert.Congr.eqFormula_symm_of`. -/
@[blueprint "uni:congr-symm-of-pack"
  (statement := /-- \emph{Symmetry of a provable equality, as a generator.} If $\pi$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y)$ and
    $d\ge\max(\mathrm{dp}(x),\mathrm{dp}(y),1)+4$, the generator realizes
    $\mathsf{PTK}[d,\ s+201(N+1)^3+3|\Gamma|]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(y,x)$. -/)]
def symmOf.pack [DecidableEq V] (x : Interface V B) (y : Interface V B') (Γ : List (Formula V))
    (π : PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      PTK.Realizes π hyps d s (Γ ⟹ [eqFormula x y]) → max (max x.depth y.depth) 1 + 4 ≤ d →
      PTK.Realizes ρ hyps d (s + 201 * (x.size + y.size + 1) ^ 3 + 3 * Formula.sizeList Γ)
        (Γ ⟹ [eqFormula y x])} :=
  ⟨symmOf.gen x y Γ π, fun {hyps d s} h hd => by
    have h1 := size_eqFormula_le x y
    have h2 := size_eqFormula_le y x
    rw [Nat.add_comm y.size x.size] at h2
    have hq : (x.size + y.size + 1) ^ 2 ≤ (x.size + y.size + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    have hc : 1 ≤ (x.size + y.size + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    exact (Realizes.mp_ctx h ((PTK.Realizes.eqFormula_symm (hyps := hyps) x y).mono_bounds hd
      le_rfl)).mono_bounds le_rfl (by omega)⟩

theorem Realizes.eqFormula_symm_of [DecidableEq V] {x : Interface V B} {y : Interface V B'}
    {π : PTK.Derivation V} (h : PTK.Realizes π hyps d s (Γ ⟹ [eqFormula x y]))
    (hd : max (max x.depth y.depth) 1 + 4 ≤ d) :
    PTK.Realizes (symmOf.gen x y Γ π) hyps d
      (s + 201 * (x.size + y.size + 1) ^ 3 + 3 * Formula.sizeList Γ) (Γ ⟹ [eqFormula y x]) :=
  (symmOf.pack x y Γ π).2 h hd

example : type_of% @eqFormula_symm_of.{u} := fun h hd => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizes
  exact (Realizes.eqFormula_symm_of h hd).derives

/-- Generator of `eqFormula_trans_of`. -/
@[blueprint "uni:congr-trans-of-gen"
  (statement := /-- The generator of the transitivity of provable equalities: the first
    derivation cut against the transitivity of the equality formula, then the second. -/)]
def transOf.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') (z : Interface V B'')
    (Γ : List (Formula V)) (π₁ π₂ : PTK.Derivation V) : PTK.Derivation V :=
  PTK.mp.gen (eqFormula y z) (eqFormula x z) Γ π₂
    (PTK.cutOfSubset.gen (eqFormula x y) Γ [eqFormula y z] [] [eqFormula x z]
      (eqFormula y z :: Γ) [eqFormula x z] π₁ (PTK.eqFormulaTrans.gen x y z))

/-- Pack of `Cert.Congr.eqFormula_trans_of`. -/
@[blueprint "uni:congr-trans-of-pack"
  (statement := /-- \emph{Transitivity of provable equalities, as a generator.} If $\pi_1$,
    $\pi_2$ realize $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y)$
    and $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(y,z)$ and
    $d\ge\max(\mathrm{dp}(x),\mathrm{dp}(y),\mathrm{dp}(z),1)+4$, the generator realizes
    $\mathsf{PTK}[d,\ s_1+s_2+438(N+1)^3+5|\Gamma|]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(x,z)$. -/)]
def transOf.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (z : Interface V B'') (Γ : List (Formula V)) (π₁ π₂ : PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      PTK.Realizes π₁ hyps d s₁ (Γ ⟹ [eqFormula x y]) →
      PTK.Realizes π₂ hyps d s₂ (Γ ⟹ [eqFormula y z]) →
      max (max (max x.depth y.depth) z.depth) 1 + 4 ≤ d →
      PTK.Realizes ρ hyps d
        (s₁ + s₂ + 438 * (x.size + y.size + z.size + 1) ^ 3 + 5 * Formula.sizeList Γ)
        (Γ ⟹ [eqFormula x z])} :=
  ⟨transOf.gen x y z Γ π₁ π₂, fun {hyps d s₁ s₂} h₁ h₂ hd => by
    have e1 := (size_eqFormula_le x y).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
      (show x.size + y.size + 1 ≤ x.size + y.size + z.size + 1 by omega) 2))
    have e2 := (size_eqFormula_le y z).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
      (show y.size + z.size + 1 ≤ x.size + y.size + z.size + 1 by omega) 2))
    have e3 := (size_eqFormula_le x z).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
      (show x.size + z.size + 1 ≤ x.size + y.size + z.size + 1 by omega) 2))
    have hq : (x.size + y.size + z.size + 1) ^ 2 ≤ (x.size + y.size + z.size + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    have hc : 1 ≤ (x.size + y.size + z.size + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have t := (PTK.Realizes.eqFormula_trans (hyps := hyps) x y z).mono_bounds hd le_rfl
    have d1 := h₁.depth_le
    have d2 := h₂.depth_le
    have d3 := t.depth_le
    have step := (h₁.cut_of_subset t (Γ := eqFormula y z :: Γ) (Δ := [eqFormula x z])
      (List.subset_cons_self _ _) (List.cons_subset_cons _ (List.nil_subset _))
      (List.nil_subset _) (List.Subset.refl _)).mono_bounds (d' := d)
      (max_le le_rfl (by seq_arith)) le_rfl
    exact (h₂.mp step).mono_bounds le_rfl (by seq_arith)⟩

theorem Realizes.eqFormula_trans_of [DecidableEq V] {x : Interface V B} {y : Interface V B'}
    {z : Interface V B''} {π₁ π₂ : PTK.Derivation V}
    (h₁ : PTK.Realizes π₁ hyps d s₁ (Γ ⟹ [eqFormula x y]))
    (h₂ : PTK.Realizes π₂ hyps d s₂ (Γ ⟹ [eqFormula y z]))
    (hd : max (max (max x.depth y.depth) z.depth) 1 + 4 ≤ d) :
    PTK.Realizes (transOf.gen x y z Γ π₁ π₂) hyps d
      (s₁ + s₂ + 438 * (x.size + y.size + z.size + 1) ^ 3 + 5 * Formula.sizeList Γ)
      (Γ ⟹ [eqFormula x z]) :=
  (transOf.pack x y z Γ π₁ π₂).2 h₁ h₂ hd

example : type_of% @eqFormula_trans_of.{u} := fun h₁ h₂ hd => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (Realizes.eqFormula_trans_of h₁ h₂ hd).derives

/-! ### Template congruence at one width, erased -/

/-- A template with its formal input bits renamed to their codes (part P2a). -/
@[blueprint "uni:congr-erase-i"
  (statement := /-- The erasure of a template $y$ over the formal input bits of $m$ inputs of
    width $U$: every input bit renamed to its code, a variable in $\mathbb N$. -/)]
abbrev eraseI {m U W : ℕ} (y : Interface (ArithVar m U) W) : Interface ℕ W :=
  y.subst fun v => .var v.code

/-- The code of a formal input bit, divided and reduced by `U + 1`. -/
@[blueprint "uni:congr-code-div-mod"
  (statement := /-- The code of a formal input bit of the input $t$ has quotient $t$ by $U+1$,
    and remainder $0$ (sign bit) or $i+1$ (magnitude bit $i$). -/)]
theorem code_div_mod {m U : ℕ} (w : ArithVar m U) :
    ∃ t : Fin m, w.code / (U + 1) = t ∧
      (w = .sign t ∧ w.code % (U + 1) = 0 ∨
        ∃ i : Fin U, w = .bit t i ∧ w.code % (U + 1) = i + 1) := by
  cases w with
  | sign t =>
    refine ⟨t, Nat.mul_div_cancel _ (Nat.succ_pos U), Or.inl ⟨rfl, Nat.mul_mod_left _ _⟩⟩
  | bit t i =>
    have hlt : i.val + 1 < U + 1 := by omega
    refine ⟨t, ?_, Or.inr ⟨i, rfl, ?_⟩⟩
    · simp only [ArithVar.code]
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos U), Nat.div_eq_of_lt hlt,
        Nat.add_zero]
    · simp only [ArithVar.code]
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

@[blueprint "uni:congr-code-injective"
  (statement := /-- Different formal input bits have different codes. -/)]
theorem code_injective {m U : ℕ} : Function.Injective (ArithVar.code : ArithVar m U → ℕ) := by
  intro w w' h
  obtain ⟨t, ht, hw⟩ := code_div_mod w
  obtain ⟨t', ht', hw'⟩ := code_div_mod w'
  have htt : t = t' := Fin.ext (by rw [← ht, ← ht', h])
  subst htt
  rcases hw with ⟨rfl, hr⟩ | ⟨i, rfl, hr⟩ <;> rcases hw' with ⟨rfl, hr'⟩ | ⟨i', rfl, hr'⟩
  · rfl
  · rw [h] at hr
    omega
  · rw [h] at hr
    omega
  · rw [h] at hr
    rw [Fin.ext (show i.val = i'.val by omega)]

/-- A family indexed by the formal input bits is a family on their codes (for the recovery of
library statements; the choice is in a proof). -/
@[blueprint "uni:congr-exists-code-fam"
  (statement := /-- If for every formal input bit $w$ some $b$ has the property $P(w,b)$, then
    some family $\varsigma$ on numbers has $P(w,\varsigma(\mathrm{code}(w)))$ for all $w$. -/)]
theorem exists_codeFam {m U : ℕ} {β : Type*} [Inhabited β] {P : ArithVar m U → β → Prop}
    (h : ∀ w, ∃ b, P w b) : ∃ ς : ℕ → β, ∀ w, P w (ς w.code) := by
  classical
  choose f hf using h
  refine ⟨fun n => if hn : ∃ w : ArithVar m U, w.code = n then f hn.choose else default,
    fun w => ?_⟩
  have hn : ∃ w' : ArithVar m U, w'.code = w.code := ⟨w, rfl⟩
  simp only [hn, ↓reduceDIte]
  rw [code_injective hn.choose_spec]
  exact hf w

/-- The premises of the template congruence at the codes, from the premises at the bit numbers
of every operand. -/
@[blueprint "uni:congr-prem-of-bits"
  (statement := /-- If for every input $t$ and every bit number $k\le U$ the pair
    $\varsigma(t(U+1)+k)$ realizes the two directions of the equivalence of the bits number $k$
    of $X_t$ and $X'_t$ under $\Gamma$, then for every formal input bit $w$ the pair
    $\varsigma(\mathrm{code}(w))$ realizes the two directions of $w[\vec X]\Leftrightarrow
    w[\vec X']$ under $\Gamma$. -/)]
theorem prem_of_bits {m U : ℕ} (xs xs' : Fin m → Interface V U)
    {ς : ℕ → PTK.Derivation V × PTK.Derivation V}
    (P : ∀ (t : Fin m) (k : ℕ), k ≤ U →
      PTK.Realizes (ς (t * (U + 1) + k)).1 hyps d s (bitAt (xs t) k :: Γ ⟹ [bitAt (xs' t) k]) ∧
        PTK.Realizes (ς (t * (U + 1) + k)).2 hyps d s
          (bitAt (xs' t) k :: Γ ⟹ [bitAt (xs t) k])) (w : ArithVar m U) :
    PTK.Realizes (ς w.code).1 hyps d s
        (ArithVar.assign xs w :: Γ ⟹ [ArithVar.assign xs' w]) ∧
      PTK.Realizes (ς w.code).2 hyps d s
        (ArithVar.assign xs' w :: Γ ⟹ [ArithVar.assign xs w]) := by
  cases w with
  | sign t => exact P t 0 (Nat.zero_le _)
  | bit t i =>
    have h := P t (i + 1) i.2
    rw [bitAt_succ, bitAt_succ, magAt_of_lt _ i.2, magAt_of_lt _ i.2] at h
    exact h

/-- Generator of `bits_subst_assign_congr`, erased: the flat congruence generator of part E at
the erased bit `C`, the substitutions `decodeN`, the premises on the codes. -/
@[blueprint "uni:congr-bits-subst-gen"
  (statement := /-- The pair of generators of the congruence of an erased bit $C$ of a template:
    the flat congruence generator for the substitutions decoding the codes into the bits of
    $\vec X$ and of $\vec X'$, with the pairs $\varsigma$ of premises on the codes. -/)]
def bitsSubstCongr.gen [DecidableEq V] (m U : ℕ) (XN XN' : ℕ → Interface V U)
    (Γ : List (Formula V)) (ς : ℕ → PTK.Derivation V × PTK.Derivation V) (C : Formula ℕ) :
    PTK.Derivation V × PTK.Derivation V :=
  PTK.substCongrFlat.gen (decodeN m U XN .bot) (decodeN m U XN' .bot) Γ (fun n => (ς n).1)
    (fun n => (ς n).2) C

/-- Decoding the erasure of a formula is the substitution of the library. -/
@[blueprint "uni:congr-subst-erase-decode"
  (statement := /-- For a formula $C$ over the formal input bits and families $X$ on numbers
    with $X(t)=X_t$ for $t<m$: decoding the erasure of $C$ is $C[\vec X]$. -/)]
theorem subst_erase_decodeN {m U : ℕ} (C : Formula (ArithVar m U)) (xs : Fin m → Interface V U)
    (XN : ℕ → Interface V U) (hX : ∀ t : Fin m, XN t = xs t) (z : Formula V) :
    (C.subst fun v => .var v.code).subst (decodeN m U XN z) = C.subst (ArithVar.assign xs) := by
  rw [Formula.subst_subst]
  congr 1
  funext w
  rw [Formula.subst_var, decodeN_code xs XN hX]

@[blueprint "uni:congr-subst-erase-decode-iface"
  (statement := /-- The same for an interface: decoding the erasure of a template $y$ is
    $y[\vec X]$. -/)]
theorem subst_eraseI_decodeN {m U W : ℕ} (y : Interface (ArithVar m U) W)
    (xs : Fin m → Interface V U) (XN : ℕ → Interface V U) (hX : ∀ t : Fin m, XN t = xs t)
    (z : Formula V) : (eraseI y).subst (decodeN m U XN z) = y.subst (ArithVar.assign xs) := by
  rw [eraseI, Interface.subst_subst]
  congr 1
  funext w
  rw [Formula.subst_var, decodeN_code xs XN hX]

/-- The variables of an erased formula are codes. -/
@[blueprint "uni:congr-vars-erase"
  (statement := /-- Every variable of the erasure of a formula is the code of a formal input
    bit. -/)]
theorem vars_erase {m U : ℕ} (C : Formula (ArithVar m U)) :
    ∀ v ∈ (C.subst fun v => Formula.var v.code).vars, ∃ w : ArithVar m U, v = w.code := by
  intro v hv
  obtain ⟨w, -, hw⟩ := mem_vars_subst.1 hv
  exact ⟨w, by simpa [vars_var] using hw⟩

@[blueprint "uni:congr-size-depth-erase"
  (statement := /-- Erasing a formula does not increase its size and depth. -/)]
theorem size_depth_erase {m U : ℕ} (C : Formula (ArithVar m U)) :
    (C.subst fun v => Formula.var v.code).size ≤ C.size ∧
      (C.subst fun v => Formula.var v.code).depth ≤ C.depth := by
  have h1 := Formula.size_subst_le (θ := fun v : ArithVar m U => Formula.var v.code) (M := 1)
    (fun _ => le_rfl) le_rfl C
  have h2 := Formula.depth_subst_le (θ := fun v : ArithVar m U => Formula.var v.code) (e := 0)
    (fun _ => le_rfl) C
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- The realized form of `Cert.Congr.bits_subst_assign_congr`, erased (the generator reads the
erased bit); the size is three times the library's (the flat congruence generator). -/
@[blueprint "uni:congr-bits-subst-assign"
  (statement := /-- \emph{Template congruence at one width, bits, as a generator.} Under the
    hypotheses of the library statement, the premises realized on the codes of the input bits,
    for every bit $C$ of the template $y$ the pair of the erased generator at the erasure of
    $C$ realizes $\mathsf{PTK}[\max(d,\mathrm{dp}(y)+e),\ 3\,(|y|\,s+3840\,|y|^6
    (M(|\Gamma|+1))^5)]\vdash_{\mathcal H}C[\vec X],\Gamma\Rightarrow C[\vec X']$ and
    conversely (three times the library's size). -/)]
theorem Realizes.bits_subst_assign_congr [DecidableEq V] {m U W : ℕ}
    (y : Interface (ArithVar m U) W) (xs xs' : Fin m → Interface V U) (XN XN' : ℕ → Interface V U)
    (hX : ∀ t : Fin m, XN t = xs t) (hX' : ∀ t : Fin m, XN' t = xs' t) (Γ : List (Formula V))
    {d s M e : ℕ} {ς : ℕ → PTK.Derivation V × PTK.Derivation V}
    (hς : ∀ w : ArithVar m U,
      PTK.Realizes (ς w.code).1 hyps d s (ArithVar.assign xs w :: Γ ⟹ [ArithVar.assign xs' w]) ∧
        PTK.Realizes (ς w.code).2 hyps d s
          (ArithVar.assign xs' w :: Γ ⟹ [ArithVar.assign xs w]))
    (hM : ∀ t, (xs t).size ≤ M) (hM' : ∀ t, (xs' t).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ t, (xs t).depth ≤ e) (he' : ∀ t, (xs' t).depth ≤ e)
    (hΓ : Formula.depthList Γ ≤ d) :
    ∀ C ∈ y.bits,
      PTK.Realizes (bitsSubstCongr.gen m U XN XN' Γ ς (C.subst fun v => .var v.code)).1 hyps
          (max d (y.depth + e))
          (3 * (y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5))
          (C.subst (ArithVar.assign xs) :: Γ ⟹ [C.subst (ArithVar.assign xs')]) ∧
        PTK.Realizes (bitsSubstCongr.gen m U XN XN' Γ ς (C.subst fun v => .var v.code)).2 hyps
          (max d (y.depth + e))
          (3 * (y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5))
          (C.subst (ArithVar.assign xs') :: Γ ⟹ [C.subst (ArithVar.assign xs)]) := by
  intro C hC
  have hCd := EncSize.depth_le_of_mem_bits y C hC
  have hCs := EncSize.size_le_of_mem_bits y C hC
  have hθ : ∀ w : ArithVar m U, decodeN m U XN .bot w.code = ArithVar.assign xs w :=
    decodeN_code xs XN hX _
  have hθ' : ∀ w : ArithVar m U, decodeN m U XN' .bot w.code = ArithVar.assign xs' w :=
    decodeN_code xs' XN' hX' _
  have hvars := vars_erase C
  have hE := size_depth_erase C
  have c := PTK.Realizes.subst_congr (hyps := hyps) (ς₁ := fun n => (ς n).1)
    (ς₂ := fun n => (ς n).2) (decodeN m U XN .bot) (decodeN m U XN' .bot) Γ (d := d) (s := s)
    (M := M) (e := e) (C.subst fun v => .var v.code)
    (fun v hv => by
      obtain ⟨w, rfl⟩ := hvars v hv
      rw [hθ, hθ']
      exact hς w)
    (fun v hv => by
      obtain ⟨w, rfl⟩ := hvars v hv
      rw [hθ]
      exact ArithVar.size_assign_le hM w)
    (fun v hv => by
      obtain ⟨w, rfl⟩ := hvars v hv
      rw [hθ']
      exact ArithVar.size_assign_le hM' w)
    h1
    (fun v hv => by
      obtain ⟨w, rfl⟩ := hvars v hv
      rw [hθ]
      exact ArithVar.depth_assign_le he w)
    (fun v hv => by
      obtain ⟨w, rfl⟩ := hvars v hv
      rw [hθ']
      exact ArithVar.depth_assign_le he' w) hΓ
  rw [subst_erase_decodeN C xs XN hX, subst_erase_decodeN C xs' XN' hX'] at c
  have hCS : (C.subst fun v : ArithVar m U => Formula.var v.code).size ≤ y.size := hE.1.trans hCs
  have hs : 3 * ((C.subst fun v : ArithVar m U => Formula.var v.code).size * s +
      3840 * (C.subst fun v : ArithVar m U => Formula.var v.code).size ^ 6 *
        (M * (Formula.sizeList Γ + 1)) ^ 5) ≤
      3 * (y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5) :=
    Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.mul_le_mul_right _ hCS)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCS 6))))
  exact ⟨c.1.mono_bounds (max_le_max le_rfl (by omega)) hs,
    c.2.mono_bounds (max_le_max le_rfl (by omega)) hs⟩

/-- `Cert.Congr.bits_subst_assign_congr` recovered with the factor `3` of the flat congruence
generator. -/
example [DecidableEq V] {m U W : ℕ} (y : Interface (ArithVar m U) W)
    (xs xs' : Fin m → Interface V U) (Γ : List (Formula V)) {d s M e : ℕ}
    (hsign : ∀ t, PTK.Derives hyps d s ((xs t).sign :: Γ ⟹ [(xs' t).sign]) ∧
      PTK.Derives hyps d s ((xs' t).sign :: Γ ⟹ [(xs t).sign]))
    (hmag : ∀ t (i : Fin U), PTK.Derives hyps d s ((xs t).mag i :: Γ ⟹ [(xs' t).mag i]) ∧
      PTK.Derives hyps d s ((xs' t).mag i :: Γ ⟹ [(xs t).mag i]))
    (hM : ∀ t, (xs t).size ≤ M) (hM' : ∀ t, (xs' t).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ t, (xs t).depth ≤ e) (he' : ∀ t, (xs' t).depth ≤ e)
    (hΓ : Formula.depthList Γ ≤ d) :
    ∀ C ∈ y.bits,
      PTK.Derives hyps (max d (y.depth + e))
          (3 * (y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5))
          (C.subst (ArithVar.assign xs) :: Γ ⟹ [C.subst (ArithVar.assign xs')]) ∧
        PTK.Derives hyps (max d (y.depth + e))
          (3 * (y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5))
          (C.subst (ArithVar.assign xs') :: Γ ⟹ [C.subst (ArithVar.assign xs)]) := by
  obtain ⟨ς, hς⟩ := exists_codeFam (m := m) (U := U)
    (P := fun w (p : PTK.Derivation V × PTK.Derivation V) =>
      PTK.Realizes p.1 hyps d s (ArithVar.assign xs w :: Γ ⟹ [ArithVar.assign xs' w]) ∧
        PTK.Realizes p.2 hyps d s (ArithVar.assign xs' w :: Γ ⟹ [ArithVar.assign xs w]))
    fun w => by
      have hw : PTK.Derives hyps d s (ArithVar.assign xs w :: Γ ⟹ [ArithVar.assign xs' w]) ∧
          PTK.Derives hyps d s (ArithVar.assign xs' w :: Γ ⟹ [ArithVar.assign xs w]) := by
        cases w with
        | sign t => exact hsign t
        | bit t i => exact hmag t i
      obtain ⟨π₁, h₁⟩ := hw.1.exists_realizes
      obtain ⟨π₂, h₂⟩ := hw.2.exists_realizes
      exact ⟨(π₁, π₂), h₁, h₂⟩
  intro C hC
  have k := Realizes.bits_subst_assign_congr y xs xs' (finExt m xs (ifaceBot U))
    (finExt m xs' (ifaceBot U)) (finExt_val _ _) (finExt_val _ _) Γ hς hM hM' h1 he he' hΓ C hC
  exact ⟨k.1.derives, k.2.derives⟩

/-- Generator of `eqFormula_subst_assign_congr`, erased: the congruence at every bit of the
erased template, then the introduction of the equality formula. -/
@[blueprint "uni:congr-eq-subst-gen"
  (statement := /-- The generator of the equality of a template at two tuples of operands: the
    pairs of the erased congruence generator at the sign bit and at every magnitude bit of the
    erased template, then the introduction of the equality formula. -/)]
def substCongrEq.gen [DecidableEq V] (m U : ℕ) {W : ℕ} (yN : Interface ℕ W)
    (XN XN' : ℕ → Interface V U) (Γ : List (Formula V))
    (ς : ℕ → PTK.Derivation V × PTK.Derivation V) : PTK.Derivation V :=
  PTK.eqFormulaIntro.gen (yN.subst (decodeN m U XN .bot)) (yN.subst (decodeN m U XN' .bot)) Γ []
    (bitsSubstCongr.gen m U XN XN' Γ ς yN.sign).1 (bitsSubstCongr.gen m U XN XN' Γ ς yN.sign).2
    (fun i => (bitsSubstCongr.gen m U XN XN' Γ ς (magAt yN i)).1)
    (fun i => (bitsSubstCongr.gen m U XN XN' Γ ς (magAt yN i)).2)

/-- The size bound with the factor `3` of the flat congruence generator. -/
@[blueprint "uni:congr-size-triple"
  (statement := /-- If $|X|,|X'|\le SM$ and $Q=S\,s+3840\,S^6(M(g+1))^5$, then the size of the
    introduction of the equality formula from premises of size $3Q$ is at most
    $3\gamma(S,M,g,s)$. -/)]
theorem intro_size_le_three (X X' S M g s : ℕ) (hX : X + X' ≤ 2 * (S * M)) :
    (X + X') * (2 * (3 * (S * s + 3840 * S ^ 6 * (M * (g + 1)) ^ 5)) + 8 * (X + X' + g + 0) + 23)
      ≤ 3 * congrSize S M g s := by
  rw [congrSize]
  set Q := S * s + 3840 * S ^ 6 * (M * (g + 1)) ^ 5
  calc (X + X') * (2 * (3 * Q) + 8 * (X + X' + g + 0) + 23)
      ≤ 2 * (S * M) * (2 * (3 * Q) + 8 * (2 * (S * M) + g) + 23) :=
        Nat.mul_le_mul hX (by omega)
    _ ≤ 2 * (S * M) * (3 * (2 * Q + 8 * (2 * (S * M) + g) + 23)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (2 * (S * M) * (2 * Q + 8 * (2 * (S * M) + g) + 23)) := by ring

/-- Pack of `Cert.Congr.eqFormula_subst_assign_congr` (erased; size `3 * congrSize`). -/
@[blueprint "uni:congr-eq-subst-pack"
  (statement := /-- \emph{Template congruence at one width, equality formula, as a generator.}
    Under the hypotheses of the library statement, the premises realized on the codes, the
    generator at the erased template realizes $\mathsf{PTK}[D,\ 3\gamma(S,M,|\Gamma|,s)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(y[\vec X],y[\vec X'])$ (three times the
    library's size). -/)]
def substCongrEq.pack [DecidableEq V] {m U W : ℕ} (y : Interface (ArithVar m U) W)
    (XN XN' : ℕ → Interface V U) (Γ : List (Formula V))
    (ς : ℕ → PTK.Derivation V × PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} (xs xs' : Fin m → Interface V U)
      {d s M e S d₀ D : ℕ}, (∀ t : Fin m, XN t = xs t) → (∀ t : Fin m, XN' t = xs' t) →
      (∀ w : ArithVar m U,
        PTK.Realizes (ς w.code).1 hyps d s (ArithVar.assign xs w :: Γ ⟹ [ArithVar.assign xs' w]) ∧
          PTK.Realizes (ς w.code).2 hyps d s
            (ArithVar.assign xs' w :: Γ ⟹ [ArithVar.assign xs w])) →
      (∀ t, (xs t).size ≤ M) → (∀ t, (xs' t).size ≤ M) → 1 ≤ M →
      (∀ t, (xs t).depth ≤ e) → (∀ t, (xs' t).depth ≤ e) → Formula.depthList Γ ≤ d →
      y.size ≤ S → y.depth ≤ d₀ → 1 ≤ e → d ≤ D → d₀ + e + 4 ≤ D →
      PTK.Realizes ρ hyps D (3 * congrSize S M (Formula.sizeList Γ) s)
        (Γ ⟹ [eqFormula (y.subst (ArithVar.assign xs)) (y.subst (ArithVar.assign xs'))])} :=
  ⟨substCongrEq.gen m U (eraseI y) XN XN' Γ ς,
    fun {hyps} xs xs' {d s M e S d₀ D} hX hX' hς hM hM' h1 he he' hΓ hS hd₀ he1 hd hD => by
    have key := Realizes.bits_subst_assign_congr y xs xs' XN XN' hX hX' Γ hς hM hM' h1 he he' hΓ
    have hXs := (Interface.size_subst_le (ArithVar.size_assign_le hM) h1 y).trans
      (Nat.mul_le_mul_right _ hS)
    have hXs' := (Interface.size_subst_le (ArithVar.size_assign_le hM') h1 y).trans
      (Nat.mul_le_mul_right _ hS)
    have hXd := Interface.depth_subst_le (ArithVar.depth_assign_le he) y
    have hXd' := Interface.depth_subst_le (ArithVar.depth_assign_le he') y
    have hE := depth_eqFormula_le (y.subst (ArithVar.assign xs))
      (y.subst (ArithVar.assign xs'))
    have hgen : substCongrEq.gen m U (eraseI y) XN XN' Γ ς =
        PTK.eqFormulaIntro.gen (y.subst (ArithVar.assign xs)) (y.subst (ArithVar.assign xs')) Γ []
          (bitsSubstCongr.gen m U XN XN' Γ ς (eraseI y).sign).1
          (bitsSubstCongr.gen m U XN XN' Γ ς (eraseI y).sign).2
          (fun i => (bitsSubstCongr.gen m U XN XN' Γ ς (magAt (eraseI y) i)).1)
          (fun i => (bitsSubstCongr.gen m U XN XN' Γ ς (magAt (eraseI y) i)).2) := by
      rw [substCongrEq.gen, subst_eraseI_decodeN y xs XN hX, subst_eraseI_decodeN y xs' XN' hX']
    rw [hgen]
    have intro := PTK.Realizes.eqFormula_intro (hyps := hyps) (y.subst (ArithVar.assign xs))
      (y.subst (ArithVar.assign xs')) Γ []
      (σ₁ := fun i => (bitsSubstCongr.gen m U XN XN' Γ ς (magAt (eraseI y) i)).1)
      (σ₂ := fun i => (bitsSubstCongr.gen m U XN XN' Γ ς (magAt (eraseI y) i)).2)
      (key _ (EncSize.sign_mem_bits y))
      (fun i hi => by
        have hi' : i < W := by simpa using hi
        simp only [magAt_of_lt _ hi']
        exact key _ (EncSize.mag_mem_bits y ⟨i, hi'⟩))
    refine intro.mono_bounds (by omega) ?_
    rw [sizeList_nil]
    have hs3 : 3 * (y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5) ≤
        3 * (S * s + 3840 * S ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5) :=
      Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.mul_le_mul_right _ hS)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS 6))))
    refine le_trans (Nat.mul_le_mul_left _ (by omega)) (intro_size_le_three _ _ S M _ s
      (by omega))⟩

theorem Realizes.eqFormula_subst_assign_congr [DecidableEq V] {m U W : ℕ}
    (y : Interface (ArithVar m U) W) (xs xs' : Fin m → Interface V U)
    (XN XN' : ℕ → Interface V U) (hX : ∀ t : Fin m, XN t = xs t)
    (hX' : ∀ t : Fin m, XN' t = xs' t) (Γ : List (Formula V)) {d s M e S d₀ D : ℕ}
    {ς : ℕ → PTK.Derivation V × PTK.Derivation V}
    (hς : ∀ w : ArithVar m U,
      PTK.Realizes (ς w.code).1 hyps d s (ArithVar.assign xs w :: Γ ⟹ [ArithVar.assign xs' w]) ∧
        PTK.Realizes (ς w.code).2 hyps d s
          (ArithVar.assign xs' w :: Γ ⟹ [ArithVar.assign xs w]))
    (hM : ∀ t, (xs t).size ≤ M) (hM' : ∀ t, (xs' t).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ t, (xs t).depth ≤ e) (he' : ∀ t, (xs' t).depth ≤ e)
    (hΓ : Formula.depthList Γ ≤ d) (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) (he1 : 1 ≤ e)
    (hd : d ≤ D) (hD : d₀ + e + 4 ≤ D) :
    PTK.Realizes (substCongrEq.gen m U (eraseI y) XN XN' Γ ς) hyps D
      (3 * congrSize S M (Formula.sizeList Γ) s)
      (Γ ⟹ [eqFormula (y.subst (ArithVar.assign xs)) (y.subst (ArithVar.assign xs'))]) :=
  (substCongrEq.pack y XN XN' Γ ς).2 xs xs' hX hX' hς hM hM' h1 he he' hΓ hS hd₀ he1 hd hD

/-! ### Bits of the paddings of provably equal interfaces (the generator of the bits) -/

/-- The realized form of `Cert.Congr.bits_resize_of_eqFormula`: the generator is the one of the
bits of the equality (`bitsOfEq.gen`, bit `i + 1` for the magnitude bit `i`). -/
@[blueprint "uni:congr-bits-resize"
  (statement := /-- \emph{Bits of the paddings, as generators.} If $\pi$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,x')$, the pairs of the
    bits of the equality realize the equivalences of the sign bits and of the magnitude bits of
    $\mathrm{resize}_U(x)$ and $\mathrm{resize}_U(x')$ with the library's bounds. -/)]
theorem Realizes.bits_resize_of_eqFormula [DecidableEq V] {x : Interface V B}
    {x' : Interface V B'} (U : ℕ) {π : PTK.Derivation V}
    (h : PTK.Realizes π hyps d s (Γ ⟹ [eqFormula x x'])) :
    (PTK.Realizes (bitsOfEq.gen x x' Γ π 0).1 hyps d
        (s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x U).sign :: Γ ⟹ [(resize x' U).sign]) ∧
      PTK.Realizes (bitsOfEq.gen x x' Γ π 0).2 hyps d
        (s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x' U).sign :: Γ ⟹ [(resize x U).sign])) ∧
    ∀ i : Fin U,
      PTK.Realizes (bitsOfEq.gen x x' Γ π (i + 1)).1 hyps d
        (s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x U).mag i :: Γ ⟹ [(resize x' U).mag i]) ∧
      PTK.Realizes (bitsOfEq.gen x x' Γ π (i + 1)).2 hyps d
        (s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x' U).mag i :: Γ ⟹ [(resize x U).mag i]) := by
  obtain ⟨hs, hm⟩ := Realizes.bits_of_eqFormula h
  refine ⟨hs, fun i => ?_⟩
  rw [resize_mag, resize_mag]
  exact hm i

example : type_of% @bits_resize_of_eqFormula.{u} := fun U h => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizes
  have k := Realizes.bits_resize_of_eqFormula U h
  exact ⟨⟨k.1.1.derives, k.1.2.derives⟩, fun i => ⟨(k.2 i).1.derives, (k.2 i).2.derives⟩⟩

/-- The realized form of `Cert.Congr.bits_resize_of_eqFormula_le` (the same generator). -/
@[blueprint "uni:congr-bits-resize-le"
  (statement := /-- The same with the uniform size $s+69(2M+1)^2+3|\Gamma|$ when
    $|x|,|x'|\le M$, at every bit number $k$ (with $k\le U$ for the magnitude bits). -/)]
theorem Realizes.bits_resize_of_eqFormula_le [DecidableEq V] {x : Interface V B}
    {x' : Interface V B'} {M : ℕ} {π : PTK.Derivation V}
    (h : PTK.Realizes π hyps d s (Γ ⟹ [eqFormula x x'])) (hM : x.size ≤ M) (hM' : x'.size ≤ M)
    (k : ℕ) :
    PTK.Realizes (bitsOfEq.gen x x' Γ π k).1 hyps d
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ) (bitAt x k :: Γ ⟹ [bitAt x' k]) ∧
      PTK.Realizes (bitsOfEq.gen x x' Γ π k).2 hyps d
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ) (bitAt x' k :: Γ ⟹ [bitAt x k]) := by
  have hb := Realizes.bits_of_eqFormula_at h k
  have hle : s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ ≤
      s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ := by
    have := Nat.pow_le_pow_left (show x.size + x'.size + 1 ≤ 2 * M + 1 by omega) 2
    omega
  exact ⟨hb.1.mono_bounds le_rfl hle, hb.2.mono_bounds le_rfl hle⟩

example : type_of% @bits_resize_of_eqFormula_le.{u} := fun U _ h hM hM' => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizes
  refine ⟨⟨(Realizes.bits_resize_of_eqFormula_le h hM hM' 0).1.derives,
    (Realizes.bits_resize_of_eqFormula_le h hM hM' 0).2.derives⟩, fun i => ?_⟩
  have k := Realizes.bits_resize_of_eqFormula_le h hM hM' (i + 1)
  rw [bitAt_succ, bitAt_succ, ← resize_mag, ← resize_mag] at k
  exact ⟨k.1.derives, k.2.derives⟩

/-- The bits of a padding are the bits of the interface (bit numbers `k ≤ U`). -/
@[blueprint "uni:congr-bit-at-resize"
  (statement := /-- For $B\le U$ and $k\le U$: the bit number $k$ of $\mathrm{pad}_U(x)$ is the
    bit number $k$ of $x$. -/)]
theorem bitAt_resize (x : Interface V B) {U : ℕ} (h : B ≤ U) (k : ℕ) :
    bitAt (resize x U) k = bitAt x k := by
  rcases k with _ | i
  · rfl
  · rw [bitAt_succ, bitAt_succ, magAt_resize x h]

/-! ### Congruence of a template, operands of arbitrary widths -/

/-- The quotient and the remainder of `t (U + 1) + k` by `U + 1`, for `k ≤ U`. -/
theorem div_mod_code (t U k : ℕ) (hk : k ≤ U) :
    (t * (U + 1) + k) / (U + 1) = t ∧ (t * (U + 1) + k) % (U + 1) = k := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos U), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The premise pair at the code `n` of a family congruence: the bits of the equality of the
operands number `n / (U + 1)`, at the bit number `n % (U + 1)`. -/
@[blueprint "uni:congr-fam-prem-gen"
  (statement := /-- The pair of premises at the code $n$ of the congruence of a family: the
    pair of the bits of the equality of the operands $x_t,x'_t$, $t=\lfloor n/(U+1)\rfloor$,
    at the bit number $n\bmod(U+1)$, from the realizer $\sigma(t)$ of that equality. -/)]
def famPrem.gen [DecidableEq V] (U : ℕ) {m m' : ℕ} {Bs : Fin m → ℕ} {Bs' : Fin m' → ℕ}
    (x : (t : Fin m) → Interface V (Bs t)) (x' : (t : Fin m') → Interface V (Bs' t))
    (Γ : List (Formula V)) (σ : ℕ → PTK.Derivation V) (n : ℕ) :
    PTK.Derivation V × PTK.Derivation V :=
  bitsOfEq.gen (famN x (n / (U + 1))).2 (famN x' (n / (U + 1))).2 Γ (famApp σ (n / (U + 1)))
    (n % (U + 1))

/-- Generator of `eqFormula_subst_family_congr`: the erased congruence generator at the padded
families, read through `famR`. -/
@[blueprint "uni:congr-subst-family-gen"
  (statement := /-- The generator of the congruence of an erased template at two families of
    operands padded to the width $U$, with the premise pairs of the bits of the equalities of
    the operands. -/)]
def substFamilyCongr.gen [DecidableEq V] (m U : ℕ) {W : ℕ} (yN : Interface ℕ W) {m' : ℕ}
    {Bs : Fin m → ℕ} {Bs' : Fin m' → ℕ} (x : (t : Fin m) → Interface V (Bs t))
    (x' : (t : Fin m') → Interface V (Bs' t)) (Γ : List (Formula V)) (σ : ℕ → PTK.Derivation V) :
    PTK.Derivation V :=
  substCongrEq.gen m U yN (famR x U) (famR x' U) Γ (famPrem.gen U x x' Γ σ)

/-- Pack of `Cert.Congr.eqFormula_subst_family_congr` (size `3 * congrSize`). -/
@[blueprint "uni:congr-subst-family-pack"
  (statement := /-- \emph{Congruence of a template, operands of arbitrary widths, as a
    generator.} Under the hypotheses of the library statement, with realizers $\sigma(t)$ of
    $\Gamma\Rightarrow\mathrm{Eq}(x_t,x'_t)$, the generator at the erased template realizes
    $\mathsf{PTK}[D,\ 3\gamma(S,M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Eq}(y[\mathrm{pad}_U\vec x],y[\mathrm{pad}_U\vec x'])$. -/)]
def substFamilyCongr.pack [DecidableEq V] {m U W : ℕ} (y : Interface (ArithVar m U) W)
    {Bs Bs' : Fin m → ℕ} (x : (t : Fin m) → Interface V (Bs t))
    (x' : (t : Fin m) → Interface V (Bs' t)) (Γ : List (Formula V)) (σ : ℕ → PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d s M e S d₀ D : ℕ},
      1 ≤ U → (∀ t, Bs t ≤ U) → (∀ t, Bs' t ≤ U) →
      (∀ t : Fin m, PTK.Realizes (σ t) hyps d s (Γ ⟹ [eqFormula (x t) (x' t)])) →
      (∀ t, (x t).size ≤ M) → (∀ t, (x' t).size ≤ M) → (∀ t, (x t).depth ≤ e) →
      (∀ t, (x' t).depth ≤ e) → 1 ≤ e → Formula.depthList Γ ≤ d → y.size ≤ S → y.depth ≤ d₀ →
      d ≤ D → d₀ + e + 4 ≤ D →
      PTK.Realizes ρ hyps D
        (3 * congrSize S (M + U) (Formula.sizeList Γ)
          (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
        (Γ ⟹ [eqFormula (y.subst (ArithVar.assign fun t => resize (x t) U))
          (y.subst (ArithVar.assign fun t => resize (x' t) U))])} :=
  ⟨substFamilyCongr.gen m U (eraseI y) x x' Γ σ,
    fun {hyps d s M e S d₀ D} hU hB hB' h hM hM' he he' he1 hΓ hS hd₀ hd hD => by
    have hprem := prem_of_bits (hyps := hyps) (d := d) (Γ := Γ)
      (s := s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ)
      (fun t => resize (x t) U) (fun t => resize (x' t) U) (ς := famPrem.gen U x x' Γ σ)
      (fun t k hk => by
        obtain ⟨hdiv, hmod⟩ := div_mod_code t U k hk
        unfold famPrem.gen
        rw [hdiv, hmod, famN_val, famN_val, bitAt_resize _ (hB t), bitAt_resize _ (hB' t)]
        exact Realizes.bits_resize_of_eqFormula_le (h t) (hM t) (hM' t) k)
    exact Realizes.eqFormula_subst_assign_congr y _ _ (famR x U) (famR x' U) (famR_val x U)
      (famR_val x' U) Γ (M := M + U) (e := e) hprem
      (fun t => (size_depth_resize_le (x t) (hB t)).1.trans (Nat.add_le_add_right (hM t) U))
      (fun t => (size_depth_resize_le (x' t) (hB' t)).1.trans (Nat.add_le_add_right (hM' t) U))
      (by omega)
      (fun t => (size_depth_resize_le (x t) (hB t)).2.trans (max_le (he t) he1))
      (fun t => (size_depth_resize_le (x' t) (hB' t)).2.trans (max_le (he' t) he1))
      hΓ hS hd₀ he1 hd hD⟩

theorem Realizes.eqFormula_subst_family_congr [DecidableEq V] {m U W : ℕ}
    (y : Interface (ArithVar m U) W) {Bs Bs' : Fin m → ℕ} (x : ∀ t, Interface V (Bs t))
    (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U)
    (Γ : List (Formula V)) {d s M e S d₀ D : ℕ} {σ : ℕ → PTK.Derivation V}
    (h : ∀ t : Fin m, PTK.Realizes (σ t) hyps d s (Γ ⟹ [eqFormula (x t) (x' t)]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d)
    (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) (hd : d ≤ D) (hD : d₀ + e + 4 ≤ D) :
    PTK.Realizes (substFamilyCongr.gen m U (eraseI y) x x' Γ σ) hyps D
      (3 * congrSize S (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (y.subst (ArithVar.assign fun t => resize (x t) U))
        (y.subst (ArithVar.assign fun t => resize (x' t) U))]) :=
  (substFamilyCongr.pack y x x' Γ σ).2 hU hB hB' h hM hM' he he' he1 hΓ hS hd₀ hd hD

/-- `Cert.Congr.eqFormula_subst_family_congr` recovered with the factor `3`. -/
example [DecidableEq V] {m U W : ℕ} (y : Interface (ArithVar m U) W) {Bs Bs' : Fin m → ℕ}
    (x : ∀ t, Interface V (Bs t)) (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U)
    (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U) (Γ : List (Formula V)) {d s M e S d₀ D : ℕ}
    (h : ∀ t, PTK.Derives hyps d s (Γ ⟹ [eqFormula (x t) (x' t)]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d)
    (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) (hd : d ≤ D) (hD : d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (3 * congrSize S (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (y.subst (ArithVar.assign fun t => resize (x t) U))
        (y.subst (ArithVar.assign fun t => resize (x' t) U))]) := by
  obtain ⟨σ, hσ⟩ := PTK.exists_fam_of_derives fun t => (h t).exists_realizes
  exact (Realizes.eqFormula_subst_family_congr y x x' hU hB hB' Γ hσ hM hM' he he' he1 hΓ hS
    hd₀ hd hD).derives

/-- The premise pair at the code `n` of a binary congruence: the bits of the first equality
for the operand `0`, of the second for the operand `1`. -/
@[blueprint "uni:congr-pair-prem-gen"
  (statement := /-- The pair of premises at the code $n$ of the congruence of a binary
    template: the pair of the bits of the first equality ($\lfloor n/(U+1)\rfloor=0$) or of the
    second, at the bit number $n\bmod(U+1)$. -/)]
def pairPrem.gen [DecidableEq V] (U : ℕ) {B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁)
    (x₂ : Interface V B₂) (x₁' : Interface V B₁') (x₂' : Interface V B₂') (Γ : List (Formula V))
    (π₁ π₂ : PTK.Derivation V) (n : ℕ) : PTK.Derivation V × PTK.Derivation V :=
  if n / (U + 1) = 0 then bitsOfEq.gen x₁ x₁' Γ π₁ (n % (U + 1))
  else bitsOfEq.gen x₂ x₂' Γ π₂ (n % (U + 1))

/-- Generator of `eqFormula_subst_pair_congr`. -/
@[blueprint "uni:congr-subst-pair-gen"
  (statement := /-- The generator of the congruence of an erased binary template at two pairs
    of operands padded to the width $U$. -/)]
def substPairCongr.gen [DecidableEq V] (U : ℕ) {W : ℕ} (yN : Interface ℕ W)
    {B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁) (x₂ : Interface V B₂) (x₁' : Interface V B₁')
    (x₂' : Interface V B₂') (Γ : List (Formula V)) (π₁ π₂ : PTK.Derivation V) :
    PTK.Derivation V :=
  substCongrEq.gen 2 U yN (pairN (resize x₁ U) (resize x₂ U)) (pairN (resize x₁' U) (resize x₂' U))
    Γ (pairPrem.gen U x₁ x₂ x₁' x₂' Γ π₁ π₂)

/-- Pack of `Cert.Congr.eqFormula_subst_pair_congr` (size `3 * congrSize`). -/
@[blueprint "uni:congr-subst-pair-pack"
  (statement := /-- \emph{Congruence of a binary template, operands of arbitrary widths, as a
    generator.} Under the hypotheses of the library statement, with realizers $\pi_1,\pi_2$ of
    the two equalities, the generator realizes
    $\mathsf{PTK}[D,\ 3\gamma(S,M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Eq}(y[\mathrm{pad}_Ux_1,\mathrm{pad}_Ux_2],
    y[\mathrm{pad}_Ux_1',\mathrm{pad}_Ux_2'])$. -/)]
def substPairCongr.pack [DecidableEq V] {U W : ℕ} (y : Interface (ArithVar 2 U) W)
    {B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁) (x₂ : Interface V B₂) (x₁' : Interface V B₁')
    (x₂' : Interface V B₂') (Γ : List (Formula V)) (π₁ π₂ : PTK.Derivation V) :
    {ρ : PTK.Derivation V // ∀ {hyps : Set (Sequent V)} {d s M e S d₀ D : ℕ},
      1 ≤ U → B₁ ≤ U → B₂ ≤ U → B₁' ≤ U → B₂' ≤ U →
      PTK.Realizes π₁ hyps d s (Γ ⟹ [eqFormula x₁ x₁']) →
      PTK.Realizes π₂ hyps d s (Γ ⟹ [eqFormula x₂ x₂']) →
      x₁.size ≤ M → x₂.size ≤ M → x₁'.size ≤ M → x₂'.size ≤ M →
      x₁.depth ≤ e → x₂.depth ≤ e → x₁'.depth ≤ e → x₂'.depth ≤ e → 1 ≤ e →
      y.size ≤ S → y.depth ≤ d₀ → d ≤ D → d₀ + e + 4 ≤ D →
      PTK.Realizes ρ hyps D
        (3 * congrSize S (M + U) (Formula.sizeList Γ)
          (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
        (Γ ⟹ [eqFormula (y.subst (ArithVar.assign ![resize x₁ U, resize x₂ U]))
          (y.subst (ArithVar.assign ![resize x₁' U, resize x₂' U]))])} :=
  ⟨substPairCongr.gen U (eraseI y) x₁ x₂ x₁' x₂' Γ π₁ π₂,
    fun {hyps d s M e S d₀ D} hU hB₁ hB₂ hB₁' hB₂' h₁ h₂ hM₁ hM₂ hM₁' hM₂' he₁ he₂ he₁' he₂'
      he1 hS hd₀ hd hD => by
    have hΓ : Formula.depthList Γ ≤ d := by
      have := h₁.depth_le
      seq_arith
    have hprem := prem_of_bits (hyps := hyps) (d := d) (Γ := Γ)
      (s := s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ)
      ![resize x₁ U, resize x₂ U] ![resize x₁' U, resize x₂' U]
      (ς := pairPrem.gen U x₁ x₂ x₁' x₂' Γ π₁ π₂)
      (fun t k hk => by
        obtain ⟨hdiv, hmod⟩ := div_mod_code t U k hk
        unfold pairPrem.gen
        rw [hdiv, hmod]
        fin_cases t
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero]
          rw [bitAt_resize _ hB₁, bitAt_resize _ hB₁']
          exact Realizes.bits_resize_of_eqFormula_le h₁ hM₁ hM₁' k
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [bitAt_resize _ hB₂, bitAt_resize _ hB₂']
          exact Realizes.bits_resize_of_eqFormula_le h₂ hM₂ hM₂' k)
    exact Realizes.eqFormula_subst_assign_congr y _ _ (pairN (resize x₁ U) (resize x₂ U))
      (pairN (resize x₁' U) (resize x₂' U)) (pairN_fin2 _ _) (pairN_fin2 _ _) Γ (M := M + U)
      (e := e) hprem
      (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁ hB₁).1.trans
        (Nat.add_le_add_right hM₁ U),
        (size_depth_resize_le x₂ hB₂).1.trans (Nat.add_le_add_right hM₂ U)⟩)
      (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁' hB₁').1.trans
        (Nat.add_le_add_right hM₁' U),
        (size_depth_resize_le x₂' hB₂').1.trans (Nat.add_le_add_right hM₂' U)⟩)
      (by omega)
      (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁ hB₁).2.trans (max_le he₁ he1),
        (size_depth_resize_le x₂ hB₂).2.trans (max_le he₂ he1)⟩)
      (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁' hB₁').2.trans (max_le he₁' he1),
        (size_depth_resize_le x₂' hB₂').2.trans (max_le he₂' he1)⟩)
      hΓ hS hd₀ he1 hd hD⟩

theorem Realizes.eqFormula_subst_pair_congr [DecidableEq V] {U W : ℕ}
    (y : Interface (ArithVar 2 U) W) {B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁)
    (x₂ : Interface V B₂) (x₁' : Interface V B₁') (x₂' : Interface V B₂') (hU : 1 ≤ U)
    (hB₁ : B₁ ≤ U) (hB₂ : B₂ ≤ U) (hB₁' : B₁' ≤ U) (hB₂' : B₂' ≤ U) (Γ : List (Formula V))
    {d s M e S d₀ D : ℕ} {π₁ π₂ : PTK.Derivation V}
    (h₁ : PTK.Realizes π₁ hyps d s (Γ ⟹ [eqFormula x₁ x₁']))
    (h₂ : PTK.Realizes π₂ hyps d s (Γ ⟹ [eqFormula x₂ x₂']))
    (hM₁ : x₁.size ≤ M) (hM₂ : x₂.size ≤ M) (hM₁' : x₁'.size ≤ M) (hM₂' : x₂'.size ≤ M)
    (he₁ : x₁.depth ≤ e) (he₂ : x₂.depth ≤ e) (he₁' : x₁'.depth ≤ e) (he₂' : x₂'.depth ≤ e)
    (he1 : 1 ≤ e) (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) (hd : d ≤ D)
    (hD : d₀ + e + 4 ≤ D) :
    PTK.Realizes (substPairCongr.gen U (eraseI y) x₁ x₂ x₁' x₂' Γ π₁ π₂) hyps D
      (3 * congrSize S (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (y.subst (ArithVar.assign ![resize x₁ U, resize x₂ U]))
        (y.subst (ArithVar.assign ![resize x₁' U, resize x₂' U]))]) :=
  (substPairCongr.pack y x₁ x₂ x₁' x₂' Γ π₁ π₂).2 hU hB₁ hB₂ hB₁' hB₂' h₁ h₂ hM₁ hM₂ hM₁' hM₂'
    he₁ he₂ he₁' he₂' he1 hS hd₀ hd hD

/-! ### Congruence of the four templates of the package -/

section Templates

variable (A : ArithPackage)

/-- Generator of `eqFormula_addOf_congr`. -/
@[blueprint "uni:congr-addof-gen"
  (statement := /-- The generator of the congruence of $\mathsf{Add}_U$: the binary congruence
    generator at the erased template $\mathsf{Add}_U$. -/)]
def addOfCongr.gen [DecidableEq V] (U : ℕ) {B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁)
    (x₂ : Interface V B₂) (x₁' : Interface V B₁') (x₂' : Interface V B₂') (Γ : List (Formula V))
    (π₁ π₂ : PTK.Derivation V) : PTK.Derivation V :=
  substPairCongr.gen U (eraseI (A.add U)) x₁ x₂ x₁' x₂' Γ π₁ π₂

/-- Generator of `eqFormula_mulOf_congr`. -/
@[blueprint "uni:congr-mulof-gen"
  (statement := /-- The generator of the congruence of $\mathsf{Mul}_U$. -/)]
def mulOfCongr.gen [DecidableEq V] (U : ℕ) {B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁)
    (x₂ : Interface V B₂) (x₁' : Interface V B₁') (x₂' : Interface V B₂') (Γ : List (Formula V))
    (π₁ π₂ : PTK.Derivation V) : PTK.Derivation V :=
  substPairCongr.gen U (eraseI (A.mul U)) x₁ x₂ x₁' x₂' Γ π₁ π₂

/-- Generator of `eqFormula_sumOf_congr`. -/
@[blueprint "uni:congr-sumof-gen"
  (statement := /-- The generator of the congruence of $\mathsf{Sum}_{m,U}$: the family
    congruence generator at the erased template $\mathsf{Sum}_{m,U}$. -/)]
def sumOfCongr.gen [DecidableEq V] (m U : ℕ) {m' : ℕ} {Bs : Fin m → ℕ} {Bs' : Fin m' → ℕ}
    (x : (t : Fin m) → Interface V (Bs t)) (x' : (t : Fin m') → Interface V (Bs' t))
    (Γ : List (Formula V)) (σ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  substFamilyCongr.gen m U (eraseI (A.sum m U)) x x' Γ σ

/-- Generator of `eqFormula_prodOf_congr`. -/
@[blueprint "uni:congr-prodof-gen"
  (statement := /-- The generator of the congruence of $\mathsf{Prod}_{m,U}$. -/)]
def prodOfCongr.gen [DecidableEq V] (m U : ℕ) {m' : ℕ} {Bs : Fin m → ℕ} {Bs' : Fin m' → ℕ}
    (x : (t : Fin m) → Interface V (Bs t)) (x' : (t : Fin m') → Interface V (Bs' t))
    (Γ : List (Formula V)) (σ : ℕ → PTK.Derivation V) : PTK.Derivation V :=
  substFamilyCongr.gen m U (eraseI (A.prod m U)) x x' Γ σ

/-- The realized form of `Cert.Congr.eqFormula_addOf_congr` (size `3 * congrSize`). -/
@[blueprint "uni:congr-addof"
  (statement := /-- \emph{Congruence of $\mathsf{Add}_U$, as a generator.} Under the hypotheses
    of the library statement, with realizers of the two equalities, the generator realizes
    $\mathsf{PTK}[D,\ 3\gamma(c_0U^{c_0},M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(\mathsf{Add}_U(\mathrm{pad}_Ux_1,
    \mathrm{pad}_Ux_2),\mathsf{Add}_U(\mathrm{pad}_Ux_1',\mathrm{pad}_Ux_2'))$ (three times the
    library's size). -/)]
theorem Realizes.eqFormula_addOf_congr [DecidableEq V] {U B₁ B₂ B₁' B₂' : ℕ}
    (x₁ : Interface V B₁) (x₂ : Interface V B₂) (x₁' : Interface V B₁') (x₂' : Interface V B₂')
    (hU : 1 ≤ U) (hB₁ : B₁ ≤ U) (hB₂ : B₂ ≤ U) (hB₁' : B₁' ≤ U) (hB₂' : B₂' ≤ U)
    (Γ : List (Formula V)) {d s M e D : ℕ} {π₁ π₂ : PTK.Derivation V}
    (h₁ : PTK.Realizes π₁ hyps d s (Γ ⟹ [eqFormula x₁ x₁']))
    (h₂ : PTK.Realizes π₂ hyps d s (Γ ⟹ [eqFormula x₂ x₂']))
    (hM₁ : x₁.size ≤ M) (hM₂ : x₂.size ≤ M) (hM₁' : x₁'.size ≤ M) (hM₂' : x₂'.size ≤ M)
    (he₁ : x₁.depth ≤ e) (he₂ : x₂.depth ≤ e) (he₁' : x₁'.depth ≤ e) (he₂' : x₂'.depth ≤ e)
    (he1 : 1 ≤ e) (hd : d ≤ D) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (addOfCongr.gen A U x₁ x₂ x₁' x₂' Γ π₁ π₂) hyps D
      (3 * congrSize (A.c₀ * U ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.addOf (resize x₁ U) (resize x₂ U))
        (A.toArithTemplates.addOf (resize x₁' U) (resize x₂' U))]) :=
  Realizes.eqFormula_subst_pair_congr (A.add U) x₁ x₂ x₁' x₂' hU hB₁ hB₂ hB₁' hB₂' Γ h₁ h₂ hM₁
    hM₂ hM₁' hM₂' he₁ he₂ he₁' he₂' he1 (A.size_add_le U hU) (A.depth_add_le U hU) hd hD

/-- The realized form of `Cert.Congr.eqFormula_mulOf_congr` (size `3 * congrSize`). -/
@[blueprint "uni:congr-mulof"
  (statement := /-- \emph{Congruence of $\mathsf{Mul}_U$, as a generator}, with three times the
    library's size. -/)]
theorem Realizes.eqFormula_mulOf_congr [DecidableEq V] {U B₁ B₂ B₁' B₂' : ℕ}
    (x₁ : Interface V B₁) (x₂ : Interface V B₂) (x₁' : Interface V B₁') (x₂' : Interface V B₂')
    (hU : 1 ≤ U) (hB₁ : B₁ ≤ U) (hB₂ : B₂ ≤ U) (hB₁' : B₁' ≤ U) (hB₂' : B₂' ≤ U)
    (Γ : List (Formula V)) {d s M e D : ℕ} {π₁ π₂ : PTK.Derivation V}
    (h₁ : PTK.Realizes π₁ hyps d s (Γ ⟹ [eqFormula x₁ x₁']))
    (h₂ : PTK.Realizes π₂ hyps d s (Γ ⟹ [eqFormula x₂ x₂']))
    (hM₁ : x₁.size ≤ M) (hM₂ : x₂.size ≤ M) (hM₁' : x₁'.size ≤ M) (hM₂' : x₂'.size ≤ M)
    (he₁ : x₁.depth ≤ e) (he₂ : x₂.depth ≤ e) (he₁' : x₁'.depth ≤ e) (he₂' : x₂'.depth ≤ e)
    (he1 : 1 ≤ e) (hd : d ≤ D) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (mulOfCongr.gen A U x₁ x₂ x₁' x₂' Γ π₁ π₂) hyps D
      (3 * congrSize (A.c₀ * U ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.mulOf (resize x₁ U) (resize x₂ U))
        (A.toArithTemplates.mulOf (resize x₁' U) (resize x₂' U))]) :=
  Realizes.eqFormula_subst_pair_congr (A.mul U) x₁ x₂ x₁' x₂' hU hB₁ hB₂ hB₁' hB₂' Γ h₁ h₂ hM₁
    hM₂ hM₁' hM₂' he₁ he₂ he₁' he₂' he1 (A.size_mul_le U hU) (A.depth_mul_le U hU) hd hD

/-- The realized form of `Cert.Congr.eqFormula_sumOf_congr` (size `3 * congrSize`). -/
@[blueprint "uni:congr-sumof"
  (statement := /-- \emph{Congruence of $\mathsf{Sum}_{m,U}$, as a generator.} Under the
    hypotheses of the library statement, with realizers $\sigma(t)$ of the equalities of the
    operands, the generator realizes
    $\mathsf{PTK}[D,\ 3\gamma(c_0(m+U)^{c_0},M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x),
    \mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x'))$. -/)]
theorem Realizes.eqFormula_sumOf_congr [DecidableEq V] {m U : ℕ} {Bs Bs' : Fin m → ℕ}
    (x : ∀ t, Interface V (Bs t)) (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U)
    (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U) (Γ : List (Formula V)) {d s M e D : ℕ}
    {σ : ℕ → PTK.Derivation V}
    (h : ∀ t : Fin m, PTK.Realizes (σ t) hyps d s (Γ ⟹ [eqFormula (x t) (x' t)]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (sumOfCongr.gen A m U x x' Γ σ) hyps D
      (3 * congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.sumOf fun t => resize (x t) U)
        (A.toArithTemplates.sumOf fun t => resize (x' t) U)]) :=
  Realizes.eqFormula_subst_family_congr (A.sum m U) x x' hU hB hB' Γ h hM hM' he he' he1 hΓ
    (A.size_sum_le m U hU) (A.depth_sum_le m U hU) hd hD

/-- The realized form of `Cert.Congr.eqFormula_prodOf_congr` (size `3 * congrSize`). -/
@[blueprint "uni:congr-prodof"
  (statement := /-- \emph{Congruence of $\mathsf{Prod}_{m,U}$, as a generator}, with three
    times the library's size. -/)]
theorem Realizes.eqFormula_prodOf_congr [DecidableEq V] {m U : ℕ} {Bs Bs' : Fin m → ℕ}
    (x : ∀ t, Interface V (Bs t)) (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U)
    (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U) (Γ : List (Formula V)) {d s M e D : ℕ}
    {σ : ℕ → PTK.Derivation V}
    (h : ∀ t : Fin m, PTK.Realizes (σ t) hyps d s (Γ ⟹ [eqFormula (x t) (x' t)]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Realizes (prodOfCongr.gen A m U x x' Γ σ) hyps D
      (3 * congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.prodOf fun t => resize (x t) U)
        (A.toArithTemplates.prodOf fun t => resize (x' t) U)]) :=
  Realizes.eqFormula_subst_family_congr (A.prod m U) x x' hU hB hB' Γ h hM hM' he he' he1 hΓ
    (A.size_prod_le m U hU) (A.depth_prod_le m U hU) hd hD

/-- `Cert.Congr.eqFormula_sumOf_congr` recovered with the factor `3`. -/
example [DecidableEq V] {m U : ℕ} {Bs Bs' : Fin m → ℕ} (x : ∀ t, Interface V (Bs t))
    (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U)
    (Γ : List (Formula V)) {d s M e D : ℕ}
    (h : ∀ t, PTK.Derives hyps d s (Γ ⟹ [eqFormula (x t) (x' t)]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (3 * congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.sumOf fun t => resize (x t) U)
        (A.toArithTemplates.sumOf fun t => resize (x' t) U)]) := by
  obtain ⟨σ, hσ⟩ := PTK.exists_fam_of_derives fun t => (h t).exists_realizes
  exact (Realizes.eqFormula_sumOf_congr A x x' hU hB hB' Γ hσ hM hM' he he' he1 hΓ hd
    hD).derives

/-- `Cert.Congr.eqFormula_addOf_congr` recovered with the factor `3`. -/
example [DecidableEq V] {U B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁) (x₂ : Interface V B₂)
    (x₁' : Interface V B₁') (x₂' : Interface V B₂') (hU : 1 ≤ U) (hB₁ : B₁ ≤ U)
    (hB₂ : B₂ ≤ U) (hB₁' : B₁' ≤ U) (hB₂' : B₂' ≤ U) (Γ : List (Formula V))
    {d s M e D : ℕ} (h₁ : PTK.Derives hyps d s (Γ ⟹ [eqFormula x₁ x₁']))
    (h₂ : PTK.Derives hyps d s (Γ ⟹ [eqFormula x₂ x₂']))
    (hM₁ : x₁.size ≤ M) (hM₂ : x₂.size ≤ M) (hM₁' : x₁'.size ≤ M) (hM₂' : x₂'.size ≤ M)
    (he₁ : x₁.depth ≤ e) (he₂ : x₂.depth ≤ e) (he₁' : x₁'.depth ≤ e) (he₂' : x₂'.depth ≤ e)
    (he1 : 1 ≤ e) (hd : d ≤ D) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (3 * congrSize (A.c₀ * U ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.addOf (resize x₁ U) (resize x₂ U))
        (A.toArithTemplates.addOf (resize x₁' U) (resize x₂' U))]) := by
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (Realizes.eqFormula_addOf_congr A x₁ x₂ x₁' x₂' hU hB₁ hB₂ hB₁' hB₂' Γ h₁ h₂ hM₁ hM₂
    hM₁' hM₂' he₁ he₂ he₁' he₂' he1 hd hD).derives

end Templates

end Congr

end Cert

end TC0SubExp
