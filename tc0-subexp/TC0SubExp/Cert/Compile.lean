import TC0SubExp.Cert.Compile.Basic
import TC0SubExp.Cert.Compile.Size
import TC0SubExp.Cert.Compile.Val
import TC0SubExp.Cert.Compile.Can
import TC0SubExp.Cert.Compile.TT
import TC0SubExp.Cert.Compile.Equality
import TC0SubExp.Cert.Compile.Congr
import TC0SubExp.Cert.Compile.Ring
import TC0SubExp.Cert.Compile.Snoc
import TC0SubExp.Cert.Compile.Order

/-!
# The compile theorem of the certified arithmetic calculus (`lem:arith`)

The per-rule lemmas are in the modules `TC0SubExp.Cert.Compile.*` (all proved). Proved here: the
assembly of the compile theorem from them (`Cert.compile_axiom`, and `Cert.compile`, the precise
form of the paper's Lemma `lem:arith`) and the corollary `Cert.compile_eqSeqs`.

## The theorem

`Cert.compile`: for an arithmetic package `A` and an operation depth `c` there is a constant
`K` such that every certified derivation `Derives H c s J` gives a PTK derivation

`PTK.Derives (encJ A '' H) (compileDepth A.d₀ c) (K * s ^ K) (encJ A J)`,

of the sequent of `J` from the sequents of the hypotheses, of depth
`compileDepth A.d₀ c = (c + 2) (A.d₀ + 2) + 8` and size `K s^K`. `K` depends on `A` and on `c`
only (not on the variables, the hypotheses, or the derivation).

## The lemmas it is assembled from

* encoding: `depth_enc_le` (I0), `size_enc_le` (I0), `val_enc` (I1), `holds_iff_eval_encJ`
  (I1), `depth_encJ_le`, `size_encJ_le`, `derives_canSeq_enc` (I2);
* one lemma per group of axioms, of the form `∃ K, ∀ …, AxiomCompiles A c K (axiom)`:
  `compile_tt` (I0, I1 and the small-tautology lemma), `compile_equality` (generic PTK),
  `compile_congr` (I2 padding laws and formula congruence), `compile_ring` (I3),
  `compile_snoc` (I4), `compile_order` (I3 order laws and the deduction theorem).

No lemma needs a law that is not a field of `ArithPackage`, and `ArithPackage` was not changed.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

variable {V : Type u}

variable (A : ArithPackage)

/-! ### Assembly -/

@[blueprint "aux:cert-poly-mono"
  (statement := /-- For $1\le s$ and $K_1\le K$: $K_1s^{K_1}\le Ks^K$. -/)]
theorem mul_pow_le_mul_pow {s K₁ K : ℕ} (hs : 1 ≤ s) (hK : K₁ ≤ K) :
    K₁ * s ^ K₁ ≤ K * s ^ K :=
  Nat.mul_le_mul hK (Nat.pow_le_pow_right hs hK)

@[blueprint "aux:cert-one-le-cost"
  (statement := /-- Every axiom has cost at least $1$. -/)]
theorem one_le_cost (a : Axiom V) : 1 ≤ a.cost := by
  cases a with
  | tt X Γ Δ _ _ _ => exact Nat.mul_pos (by positivity) (Nat.succ_pos _)
  | _ => exact Nat.succ_pos _

/-- Every axiom compiles, with one constant. -/
@[blueprint "lem:cert-compile-axiom"
  (statement := /-- For every arithmetic package and every $c$ there is $K$ such that every
    axiom of the certified calculus compiles with constant $K$ (the sum of the constants of
    the six groups (TT), (E) structural, (E) congruence, (R), (I), (O)). -/)]
theorem compile_axiom (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (a : Axiom V), AxiomCompiles A c K a := by
  obtain ⟨K₁, h₁⟩ := compile_tt A c
  obtain ⟨K₂, h₂⟩ := compile_equality A c
  obtain ⟨K₃, h₃⟩ := compile_congr A c
  obtain ⟨K₄, h₄⟩ := compile_ring A c
  obtain ⟨K₅, h₅⟩ := compile_snoc A c
  obtain ⟨K₆, h₆⟩ := compile_order A c
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅ + K₆, fun V a => ?_⟩
  have up : ∀ {K' : ℕ} {a : Axiom V}, K' ≤ K₁ + K₂ + K₃ + K₄ + K₅ + K₆ →
      AxiomCompiles A c K' a → AxiomCompiles A c (K₁ + K₂ + K₃ + K₄ + K₅ + K₆) a :=
    fun {_ a} hK h hd => (h hd).mono_bounds le_rfl (mul_pow_le_mul_pow (one_le_cost a) hK)
  cases a with
  | tt X Γ Δ hΓ hΔ hv => exact up (by omega) (h₁ V X Γ Δ hΓ hΔ hv)
  | refl a => exact up (by omega) (h₂ V a a a).1
  | symm a b => exact up (by omega) (h₂ V a b a).2.1
  | trans a b d => exact up (by omega) (h₂ V a b d).2.2.1
  | congrNeg a a' => exact up (by omega) (h₂ V a a' a).2.2.2.1
  | congrNonneg a b => exact up (by omega) (h₂ V a b a).2.2.2.2
  | congrAdd a a' b b' => exact up (by omega) ((h₃ V).1 a a' b b').1
  | congrMul a a' b b' => exact up (by omega) ((h₃ V).1 a a' b b').2
  | congrSum es es' h => exact up (by omega) ((h₃ V).2 es es' h).1
  | congrProd es es' h => exact up (by omega) ((h₃ V).2 es es' h).2
  | addComm a b => exact up (by omega) (h₄ V a b a).1
  | addAssoc a b d => exact up (by omega) (h₄ V a b d).2.1
  | addZero a => exact up (by omega) (h₄ V a a a).2.2.1
  | addNeg a => exact up (by omega) (h₄ V a a a).2.2.2.1
  | mulComm a b => exact up (by omega) (h₄ V a b a).2.2.2.2.1
  | mulAssoc a b d => exact up (by omega) (h₄ V a b d).2.2.2.2.2.1
  | mulOne a => exact up (by omega) (h₄ V a a a).2.2.2.2.2.2.1
  | mulAdd a b d => exact up (by omega) (h₄ V a b d).2.2.2.2.2.2.2
  | sumSnoc es e => exact up (by omega) (h₅ V es e).1
  | prodSnoc es e => exact up (by omega) (h₅ V es e).2
  | sqNonneg a => exact up (by omega) (h₆ V a a).1
  | addNonneg a b => exact up (by omega) (h₆ V a b).2.1
  | addEqZero a b => exact up (by omega) (h₆ V a b).2.2.1
  | mulEqZero a b => exact up (by omega) (h₆ V a b).2.2.2

/-! ### The compile theorem -/

@[blueprint "aux:cert-pow-add-le"
  (statement := /-- For natural numbers and $K\ge1$: $a^K+b^K\le(a+b)^K$. -/)]
theorem pow_add_pow_le (a b : ℕ) {K : ℕ} (hK : 1 ≤ K) : a ^ K + b ^ K ≤ (a + b) ^ K := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K _ ih =>
    calc a ^ (K + 1) + b ^ (K + 1) = a ^ K * a + b ^ K * b := by ring
      _ ≤ a ^ K * (a + b) + b ^ K * (a + b) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
          (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      _ = (a ^ K + b ^ K) * (a + b) := by ring
      _ ≤ (a + b) ^ K * (a + b) := Nat.mul_le_mul_right _ ih
      _ = (a + b) ^ (K + 1) := by ring

/-- **The compile theorem** (the precise form of the paper's Lemma `lem:arith`): a certified
derivation of operation depth `c` and cost `s` gives a PTK derivation of depth
`compileDepth A.d₀ c` and size `K s^K`, with `K` depending on the package and on `c` only. -/
@[blueprint "lem:arith"
  (statement := /-- \textbf{Arithmetic templates (compile theorem).} Let
    $(\mathsf{Add},\mathsf{Mul},\mathsf{Sum},\mathsf{Prod};d_0,c_0)$ be an arithmetic package
    and $c\in\mathbb N$. There is a constant $K$, depending only on the package and on $c$,
    such that for every set $V$ of variables, every set $\mathcal H$ of judgements and every
    judgement $J$ of the certified calculus over $V$:
    \[ \mathsf{Cert}[c,s]\vdash_{\mathcal H}J\quad\Longrightarrow\quad
       \mathsf{PTK}\bigl[(c+2)(d_0+2)+8,\ K\,s^K\bigr]\vdash_{[\![\mathcal H]\!]}[\![J]\!]. \]
    Here $[\![J]\!]$ is the PTK sequent of $J$: literals are literals, an equality $a=b$ is the
    formula $\mathrm{Eq}([\![a]\!],[\![b]\!])$ on the sign--magnitude bit formulas of the two
    expressions, and $0\le a$ is the negated sign bit. The depth depends only on the operation
    depth $c$ of the expressions of the derivation and on the templates, not on the number of
    steps, on the lengths of the sums and products, or on the bit lengths; the size is
    polynomial in the cost $s$, which counts the total size of the displayed expressions and
    $2^q$ for each truth table on $q$ variables. (Paper, Lemma \texttt{lem:arith}: ``If the
    total array/expression description and the derivation have size at most $s$, and all
    intermediate magnitudes have at most $s$ bits, the derivation has a
    $\mathrm{poly}(s)$-size threshold-Frege implementation of fixed depth depending only on
    $c$ and the fixed templates.'' The hypothesis on the magnitudes is automatic here: the
    width of an expression of operation depth $c$ is at most $|e|^{c+1}$, see
    \texttt{Expr.width\_le\_size\_pow}.) -/)]
theorem compile (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (H : Set (Judgement V)) (s : ℕ)
    (J : Judgement V), Derives H c s J →
      PTK.Derives (encJ A.toArithTemplates '' H) (compileDepth A.d₀ c) (K * s ^ K)
        (encJ A.toArithTemplates J) := by
  obtain ⟨K₁, hK₁⟩ := size_encJ_le A c
  obtain ⟨K₂, hK₂⟩ := compile_axiom A c
  refine ⟨max K₁ K₂ + 1, fun V H s J h => ?_⟩
  set K := max K₁ K₂ + 1 with hK
  have hK1 : 1 ≤ K := by omega
  have hsize : ∀ J' : Judgement V, J'.depth ≤ c →
      (encJ A.toArithTemplates J').size ≤ K * J'.weight ^ K := fun J' hJ' =>
    le_trans (hK₁ V J' hJ') (mul_pow_le_mul_pow (by simp [Judgement.weight]) (by omega))
  have key : ∀ {H : Set (Judgement V)} {c' s : ℕ} {J : Judgement V}, Derives H c' s J →
      c' ≤ c → PTK.Derives (encJ A.toArithTemplates '' H) (compileDepth A.d₀ c) (K * s ^ K)
        (encJ A.toArithTemplates J) := by
    intro H c' s J h
    induction h with
    | hyp hJ hc =>
      intro hc'
      exact PTK.Derives.hyp_le (Set.mem_image_of_mem _ hJ)
        (depth_encJ_le A (le_trans hc hc')) (hsize _ (le_trans hc hc'))
    | ax a hc =>
      intro hc'
      exact ((hK₂ V a (le_trans hc hc')).mono_hyps (Set.empty_subset _)).mono_bounds le_rfl
        (mul_pow_le_mul_pow (one_le_cost a) (by omega))
    | @struct H c' s Γ Δ Γ' Δ' _ hΓ hΔ hc ih =>
      intro hc'
      have hd := depth_encJ_le A (le_trans hc hc')
      refine (PTK.Derives.weaken_of_depth_le (ih hc') (List.map_subset _ hΓ)
        (List.map_subset _ hΔ) hd).mono_bounds le_rfl ?_
      calc K * s ^ K + (encJ A.toArithTemplates (Γ' ⟹ᶜ Δ')).size
          ≤ K * s ^ K + K * (Γ' ⟹ᶜ Δ').weight ^ K :=
            Nat.add_le_add_left (hsize _ (le_trans hc hc')) _
        _ = K * (s ^ K + (Γ' ⟹ᶜ Δ').weight ^ K) := by ring
        _ ≤ K * (s + (Γ' ⟹ᶜ Δ').weight) ^ K :=
            Nat.mul_le_mul_left _ (pow_add_pow_le _ _ hK1)
    | @cut H c' s₁ s₂ Γ Δ P h₁ _ ih₁ ih₂ =>
      intro hc'
      have hd : (Γ ⟹ᶜ Δ).depth ≤ c := by
        have h := Judgement.depth_le_iff.1 (le_trans h₁.depth_le hc')
        exact Judgement.depth_le_iff.2 ⟨h.1, fun Q hQ => h.2 Q (List.mem_cons_of_mem _ hQ)⟩
      refine (PTK.Derives.cut (ih₁ hc') (ih₂ hc')).mono_bounds le_rfl ?_
      calc K * s₁ ^ K + K * s₂ ^ K + (encJ A.toArithTemplates (Γ ⟹ᶜ Δ)).size
          ≤ K * s₁ ^ K + K * s₂ ^ K + K * (Γ ⟹ᶜ Δ).weight ^ K :=
            Nat.add_le_add_left (hsize _ hd) _
        _ = K * (s₁ ^ K + s₂ ^ K + (Γ ⟹ᶜ Δ).weight ^ K) := by ring
        _ ≤ K * ((s₁ + s₂) ^ K + (Γ ⟹ᶜ Δ).weight ^ K) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right (pow_add_pow_le _ _ hK1) _)
        _ ≤ K * (s₁ + s₂ + (Γ ⟹ᶜ Δ).weight) ^ K :=
            Nat.mul_le_mul_left _ (pow_add_pow_le _ _ hK1)
    | @chain H c' s₁ s₂ J₁ J₂ _ _ ih₁ ih₂ =>
      intro hc'
      have h2 := ih₂ hc'
      rw [Set.image_insert_eq] at h2
      refine (PTK.Derives.chain (ih₁ hc') h2).mono_bounds le_rfl ?_
      calc K * s₁ ^ K + K * s₂ ^ K = K * (s₁ ^ K + s₂ ^ K) := by ring
        _ ≤ K * (s₁ + s₂) ^ K := Nat.mul_le_mul_left _ (pow_add_pow_le _ _ hK1)
    | mono _ hc hs ih =>
      intro hc'
      exact (ih (le_trans hc hc')).mono_bounds le_rfl
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
  exact key h le_rfl

/-! ### Compiled identities -/

namespace Snoc

@[blueprint "aux:cert-snoc-weight-le-cost"
  (statement := /-- \emph{The cost dominates the weight of the conclusion.} If
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ then $\mathrm{wt}(J)\le s$ (every rule pays at
    least the weight of its conclusion; for the chain rule the second premise does). -/)]
theorem weight_le_cost {H : Set (Judgement V)} {c s : ℕ} {J : Judgement V}
    (h : Derives H c s J) : J.weight ≤ s := by
  induction h with
  | hyp _ _ => exact le_rfl
  | ax a _ =>
    cases a with
    | tt X Γ Δ _ _ _ => exact Nat.le_mul_of_pos_left _ (by positivity)
    | _ => exact le_rfl
  | struct _ _ _ _ _ => exact Nat.le_add_left _ _
  | cut _ _ _ _ _ => exact Nat.le_add_left _ _
  | chain _ _ _ ih₂ => exact ih₂.trans (Nat.le_add_left _ _)
  | mono _ _ hs ih => exact ih.trans hs

@[blueprint "aux:cert-snoc-eqseqs-of-formula"
  (statement := /-- \emph{From the equality formula to the equality judgement, without
    context.} If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(x,y)$ then
    every sequent $S$ of the equality judgement $x\doteq y$ satisfies
    $\mathsf{PTK}[d,\ s+69(|x|+|y|+1)^2]\vdash_{\mathcal H}S$. -/)]
theorem eqSeqs_of_eqFormula_nil {hyps : Set (Sequent V)} {B B' d s : ℕ} {x : Interface V B}
    {y : Interface V B'} (h : PTK.Derives hyps d s ([] ⟹ [eqFormula x y])) :
    ∀ S ∈ (x ≐ y), PTK.Derives hyps d (s + 69 * (x.size + y.size + 1) ^ 2) S := by
  obtain ⟨hs, hm⟩ := Congr.bits_of_eqFormula h
  rw [Formula.sizeList_nil] at hs hm
  intro S hS
  rcases mem_eqSeqs_iff.1 hS with (rfl | rfl) | ⟨i, -, rfl | rfl⟩
  · exact hs.1
  · exact hs.2
  · exact (hm i).1
  · exact (hm i).2

/-- The size of the derivation of a sequent of `[[a]] ≐ [[b]]` from a certified derivation of
cost `s`: `K₁` is the constant of the compile theorem, `K₀` the constant of the size of the
encodings. -/
@[blueprint "def:cert-snoc-elimsize"
  (statement := /-- $\varepsilon'(K_0,K_1,s):=K_1s^{K_1}+69\,(2K_0s^{K_0}+1)^2$: the size of
    the compiled derivation of $\Rightarrow\mathrm{Eq}([\![a]\!],[\![b]\!])$ plus the
    elimination of the equality formula, for encodings of size $\le K_0s^{K_0}$. -/)]
def elimSize (K₀ K₁ s : ℕ) : ℕ := K₁ * s ^ K₁ + 69 * (2 * (K₀ * s ^ K₀) + 1) ^ 2

@[blueprint "aux:cert-snoc-polybdd-elimsize"
  (statement := /-- $s\mapsto\varepsilon'(K_0,K_1,s)$ is polynomially bounded. -/)]
theorem polyBdd_elimSize (K₀ K₁ : ℕ) : Order.PolyBdd fun s => elimSize K₀ K₁ s :=
  ((Order.PolyBdd.const K₁).mul (Order.PolyBdd.id.pow K₁)).add
    ((Order.PolyBdd.const 69).mul
      ((((Order.PolyBdd.const 2).mul
        ((Order.PolyBdd.const K₀).mul (Order.PolyBdd.id.pow K₀))).add
          (Order.PolyBdd.const 1)).pow 2))

@[blueprint "aux:cert-snoc-eqseqs-of-formula-le"
  (statement := /-- If $\mathsf{PTK}[d,\ K_1s^{K_1}]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(x,y)$ and $|x|,|y|\le K_0s^{K_0}$, then every sequent $S$ of $x\doteq y$
    satisfies $\mathsf{PTK}[d,\ \varepsilon'(K_0,K_1,s)]\vdash_{\mathcal H}S$. -/)]
theorem eqSeqs_of_eqFormula_le {hyps : Set (Sequent V)} {B B' d s K₀ K₁ : ℕ}
    {x : Interface V B} {y : Interface V B'}
    (h : PTK.Derives hyps d (K₁ * s ^ K₁) ([] ⟹ [eqFormula x y]))
    (hx : x.size ≤ K₀ * s ^ K₀) (hy : y.size ≤ K₀ * s ^ K₀) :
    ∀ S ∈ (x ≐ y), PTK.Derives hyps d (elimSize K₀ K₁ s) S := fun S hS =>
  (eqSeqs_of_eqFormula_nil h S hS).mono_bounds le_rfl
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) _)

end Snoc

/-- Soundness of the compiled statement: what is derived in PTK is the judgement. -/
@[blueprint "cor:cert-compile-identity"
  (statement := /-- \emph{Compiled identities.} Let $a,b$ be expressions with a certified
    derivation of $\Rightarrow a=b$ without hypotheses, of operation depth $c$ and cost $s$.
    Then every sequent of the equality judgement $[\![a]\!]\doteq[\![b]\!]$ (bitwise
    equivalence of the two tuples of bit formulas, after padding) has a PTK derivation of
    depth $\le D(d_0,c)$ and size $\le K\,s^K$, with $K$ depending only on the package and on
    $c$. -/)]
theorem compile_eqSeqs (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (s : ℕ) (a b : Expr V),
    Derives (∅ : Set (Judgement V)) c s ([] ⟹ᶜ [.eq a b]) →
      ∀ S ∈ (enc A.toArithTemplates a).2 ≐ (enc A.toArithTemplates b).2,
        PTK.Derives (∅ : Set (Sequent V)) (compileDepth A.d₀ c) (K * s ^ K) S := by
  /-- Step 0 (constants). $K_1$ is the constant of the compile theorem, $K_0$ the constant
  of the size of the encodings; the derivation below has size at most
  $\varepsilon'(K_0,K_1,s)=K_1s^{K_1}+69(2K_0s^{K_0}+1)^2\le K\,s^K$. -/
  obtain ⟨K₁, hK₁⟩ := compile A c
  obtain ⟨K₀, hK₀⟩ := size_enc_le A c
  obtain ⟨K, hK⟩ := Snoc.polyBdd_elimSize K₀ K₁
  refine ⟨K, fun V s a b h S hS => ?_⟩
  /-- Step 1. The two expressions have operation depth $\le c$, and their sizes are at most
  the weight of the judgement, which is at most the cost $s$ of the derivation; hence
  $|[\![a]\!]|,|[\![b]\!]|\le K_0s^{K_0}$ and $s\ge1$. -/
  obtain ⟨-, ha, hb⟩ := h.depth_eq
  have hw := Snoc.weight_le_cost h
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size] at hw
  /-- Step 2. The compile theorem gives
  $\Rightarrow\mathrm{Eq}([\![a]\!],[\![b]\!])$ without hypotheses. -/
  have h₁ := hK₁ V ∅ s _ h
  rw [Set.image_empty] at h₁
  have h₂ : PTK.Derives (∅ : Set (Sequent V)) (compileDepth A.d₀ c) (K₁ * s ^ K₁)
      ([] ⟹ [eqFormula (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2]) := h₁
  /-- Step 3. Every sequent of $[\![a]\!]\doteq[\![b]\!]$ follows from the equality formula
  by the elimination of the conjunction and of one equivalence, and a cut
  (\texttt{Congr.bits\_of\_eqFormula}). -/
  exact (Snoc.eqSeqs_of_eqFormula_le h₂
    ((hK₀ V a ha).trans (EncSize.bound_mono K₀ _ _ (by omega)))
    ((hK₀ V b hb).trans (EncSize.bound_mono K₀ _ _ (by omega))) S hS).mono_bounds le_rfl
    (hK s (by omega))

end Cert

end TC0SubExp
