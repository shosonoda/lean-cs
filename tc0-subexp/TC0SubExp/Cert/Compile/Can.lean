import TC0SubExp.Cert.Compile.Size
import TC0SubExp.Cert.Compile.Val

/-!
# Compile: every encoding is provably canonical (I2)

`derives_canSeq_enc`.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.

The file has three parts. The first two are generic: they are the tools with which the other
compile lemmas (congruence, ring axioms, recurrences, order axioms) instantiate a law of the
arithmetic package, so that `Law` never has to be unfolded by hand.

## 1. The substitution algebra of interfaces

Substitution commutes with every construction on interfaces. All of these are `simp` lemmas
that push the substitution inwards:

* composition: `Formula.subst_subst`, `Sequent.subst_subst`, `Interface.subst_subst`;
* `Interface.subst_pad`, `Interface.subst_neg`, `Interface.subst_const`, `Cert.subst_resize`;
* `ArithTemplates.subst_addOf`, `subst_mulOf`, `subst_sumOf`, `subst_prodOf`, `subst_addPad`,
  `subst_mulPad`;
* sequents and formulas: `Interface.canSeq_subst`, `nnSeq_subst`, `nzSeq_subst`,
  `eqSeqs_subst`, `Formula.iffSeqs_map_subst`, `Cert.iffFormula_subst`, `Cert.eqFormula_subst`;
* formal inputs: `ArithVar.input_subst_assign` (sanity module; the base case),
  `ArithVar.subst_assign`, `ArithVar.canSeqs_subst_assign`.

Sizes and depths: `Interface.size_bit_le`, `width_lt_size`, `size_depth_canSeq`, `mags_pad`,
`size_pad`, `depth_pad_le`, `size_subst_le`, `depth_subst_le`; `ArithVar.size_assign_le`,
`depth_assign_le`; `Cert.resize_of_le` (`resize x B' = x.pad h` for `h : B ≤ B'`, by `rfl`).

## 2. The instance of a law at given interfaces

* `Law.subst θ L`: the law with `θ` applied to all hypotheses and conclusions.
* `Law.Derivable.subst`: `L.Derivable d s → (L.subst θ).Derivable (d + e) (s * M)` if every
  `θ v` has size `≤ M` (and `1 ≤ M`) and depth `≤ e`: the form of `PTK.Derives.subst`.
* `Law.Derivable.assign`: the same for `θ = ArithVar.assign xs`, where `M` and `e` bound the
  sizes and the depths of the interfaces `xs t`.
* `Law.Derivable.assign_chain`: for a law whose hypotheses are the canonicality sequents of
  its formal inputs (`hL : L.hyps = canSeqs m B`, by `rfl`), and derivations of `Can(xs i)`
  from `hyps` of depth `D ≥ d + e` and sizes `t i`: every conclusion of the instance is
  derivable **from `hyps`** with depth `D` and size `∑ i, t i + s * M`.
  `Law.Derivable.assign_chain_append` is the form for the three laws with further hypotheses
  (`hL : L.hyps = canSeqs m B ++ Hs`; the instances of `Hs` stay hypotheses).
* `Law.Derivable.chain`: discharging all hypotheses of a law (list form).
* `PTK.Derives.chain_fin`: lemma chaining for a family of sequents indexed by `Fin m`, with
  one size per index.

How to instantiate a law (checked on `addCommLaw`, `addAssocLaw`, `addNegLaw`, `sumSuccLaw`,
`addPaddingLaw`, `addNonnegLaw`, `mulEqZeroLaw`):
```
have key := (A.addCommLaw_derivable B hB).assign_chain rfl ![x, y] (t := ![sx, sy])
  (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1 (Fin.forall_fin_two.2 ⟨hex, hey⟩) hD
  (Fin.forall_fin_two.2 ⟨hx, hy⟩)
-- key : ∀ S ∈ ((A.addCommLaw B).subst (assign ![x, y])).concl, PTK.Derives hyps D _ S
simpa [Law.subst, ArithTemplates.addCommLaw, ArithVar.input_subst_assign,
  Fin.sum_univ_two] using key
-- : ∀ S ∈ (A.addOf x y ≐ A.addOf y x), PTK.Derives hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M) S
```

For the canonicality laws this is done here: `ArithPackage.derives_canSeq_addOf`,
`derives_canSeq_mulOf`, `derives_canSeq_sumOf`, `derives_canSeq_prodOf` (operands of one
width) and `derives_canSeq_addPad`, `derives_canSeq_mulPad` (two widths), with the weakening
`PTK.Derives.canSeq_pad` (`Can(x) ⊢ Can(pad x)`).

## 3. Canonicality of the encodings

`PTK.Derives.canSeq_neg` (`Neg x` is provably canonical for every `x`),
`PTK.Derives.canSeq_of_isCan` (the leaves, by the small-tautology lemma), one lemma per
constructor and the induction on the operation depth in the namespace `Cert.Can`
(`Can.step`, `Can.exists_bound`: depth `3 + e.opDepth * (d₀ + 2)`), and `derives_canSeq_enc`.
-/

namespace TC0SubExp

universe u v w

/-! ## 1. The substitution algebra of interfaces -/

/-! ### Formulas and sequents -/

namespace Formula

variable {V : Type u} {W : Type v} {X : Type w}

@[blueprint "aux:cert-can-formula-subst-subst"
  (statement := /-- Substitutions compose: $(A\theta)\eta=A(\theta\eta)$ for every formula $A$,
    where $(\theta\eta)(v):=\theta(v)\eta$. -/)]
theorem subst_subst (θ : V → Formula W) (η : W → Formula X) (A : Formula V) :
    (A.subst θ).subst η = A.subst fun v => (θ v).subst η := by
  induction A with
  | var v => simp
  | neg A ih => simp [ih]
  | thr j As ih =>
    simp only [subst_thr, List.map_map]
    exact congrArg (thr j) (List.map_congr_left fun B hB => ih B hB)

@[blueprint "aux:cert-can-formula-subst-const"
  (statement := /-- The constants are not changed by a substitution: $\top\theta=\top$ and
    $\bot\theta=\bot$. -/)]
theorem subst_top_bot (θ : V → Formula W) :
    (top : Formula V).subst θ = top ∧ (bot : Formula V).subst θ = bot := by
  simp

@[simp, blueprint "aux:cert-can-iffseqs-subst"
  (statement := /-- The pair of sequents $F\Rightarrow G$, $G\Rightarrow F$ commutes with
    substitution. -/)]
theorem iffSeqs_map_subst (θ : V → Formula W) (F G : Formula V) :
    (F.iffSeqs G).map (Sequent.subst θ) = (F.subst θ).iffSeqs (G.subst θ) := by
  simp [iffSeqs, Sequent.subst]

end Formula

namespace Sequent

variable {V : Type u} {W : Type v} {X : Type w}

@[blueprint "aux:cert-can-sequent-subst-subst"
  (statement := /-- Substitutions compose on sequents: $(S\theta)\eta=S(\theta\eta)$. -/)]
theorem subst_subst (θ : V → Formula W) (η : W → Formula X) (S : Sequent V) :
    (S.subst θ).subst η = S.subst fun v => (θ v).subst η := by
  simp [Sequent.subst, List.map_map, Function.comp_def, Formula.subst_subst]

end Sequent

/-! ### Interfaces -/

namespace Interface

variable {V : Type u} {W : Type v} {X : Type w} {B B' : ℕ}

@[simp, blueprint "aux:cert-can-subst-sign"
  (statement := /-- The sign bit of $x\theta$ is $x^\pm\theta$. -/)]
theorem subst_sign (θ : V → Formula W) (x : Interface V B) :
    (x.subst θ).sign = x.sign.subst θ := rfl

@[simp, blueprint "aux:cert-can-subst-mag"
  (statement := /-- The $i$-th magnitude bit of $x\theta$ is $x_i\theta$. -/)]
theorem subst_mag (θ : V → Formula W) (x : Interface V B) (i : Fin B) :
    (x.subst θ).mag i = (x.mag i).subst θ := rfl

@[blueprint "aux:cert-can-mags-subst"
  (statement := /-- The list of the magnitude bits of $x\theta$ is the image under $\theta$ of
    the list of the magnitude bits of $x$. -/)]
theorem mags_subst (θ : V → Formula W) (x : Interface V B) :
    (x.subst θ).mags = x.mags.map (Formula.subst θ) := by
  rw [mags, mags, List.map_ofFn]
  rfl

@[blueprint "aux:cert-can-bits-subst"
  (statement := /-- The list of all bits of $x\theta$ is the image under $\theta$ of the list
    of all bits of $x$. -/)]
theorem bits_subst (θ : V → Formula W) (x : Interface V B) :
    (x.subst θ).bits = x.bits.map (Formula.subst θ) := by
  simp [bits, mags_subst]

@[blueprint "aux:cert-can-interface-subst-subst"
  (statement := /-- Substitutions compose on interfaces: $(x\theta)\eta=x(\theta\eta)$. -/)]
theorem subst_subst (θ : V → Formula W) (η : W → Formula X) (x : Interface V B) :
    (x.subst θ).subst η = x.subst fun v => (θ v).subst η := by
  ext i <;> simp [subst, Formula.subst_subst]

@[simp, blueprint "aux:cert-can-subst-pad"
  (statement := /-- Padding commutes with substitution:
    $\mathrm{pad}_{B'}(x)\theta=\mathrm{pad}_{B'}(x\theta)$. -/)]
theorem subst_pad (θ : V → Formula W) (x : Interface V B) (h : B ≤ B') :
    (x.pad h).subst θ = (x.subst θ).pad h := by
  ext i
  · rfl
  · simp only [subst, pad]
    split_ifs <;> simp

@[simp, blueprint "aux:cert-can-subst-neg"
  (statement := /-- Negation commutes with substitution:
    $\mathsf{Neg}(x)\theta=\mathsf{Neg}(x\theta)$. -/)]
theorem subst_neg (θ : V → Formula W) (x : Interface V B) :
    x.neg.subst θ = (x.subst θ).neg := by
  ext i
  · simp [neg, mags_subst]
  · rfl

@[simp, blueprint "aux:cert-can-subst-const"
  (statement := /-- A constant interface is not changed by a substitution:
    $\underline c\,\theta=\underline c$. -/)]
theorem subst_const (θ : V → Formula W) (B : ℕ) (c : ℤ) :
    (const B c : Interface V B).subst θ = const B c := by
  ext i
  · simp only [subst, const]
    split_ifs <;> simp
  · simp only [subst, const]
    split_ifs <;> simp

@[simp, blueprint "aux:cert-can-canseq-subst"
  (statement := /-- The canonicality sequent commutes with substitution:
    $\mathrm{Can}(x)\theta=\mathrm{Can}(x\theta)$. -/)]
theorem canSeq_subst (θ : V → Formula W) (x : Interface V B) :
    x.canSeq.subst θ = (x.subst θ).canSeq := by
  simp [canSeq, Sequent.subst, mags_subst]

@[simp, blueprint "aux:cert-can-nnseq-subst"
  (statement := /-- The nonnegativity sequent commutes with substitution. -/)]
theorem nnSeq_subst (θ : V → Formula W) (x : Interface V B) :
    x.nnSeq.subst θ = (x.subst θ).nnSeq := by
  simp [nnSeq, Sequent.subst]

@[simp, blueprint "aux:cert-can-nzseq-subst"
  (statement := /-- The nonvanishing sequent commutes with substitution. -/)]
theorem nzSeq_subst (θ : V → Formula W) (x : Interface V B) :
    x.nzSeq.subst θ = (x.subst θ).nzSeq := by
  simp [nzSeq, Sequent.subst, mags_subst]

@[simp, blueprint "aux:cert-can-eqseqs-subst"
  (statement := /-- The equality judgement commutes with substitution: the list of the
    sequents of $x\doteq y$, with $\theta$ applied to each, is the list of the sequents of
    $x\theta\doteq y\theta$. -/)]
theorem eqSeqs_subst (θ : V → Formula W) (x : Interface V B) (y : Interface V B') :
    (x ≐ y).map (Sequent.subst θ) = (x.subst θ ≐ y.subst θ) := by
  simp only [eqSeqs, List.map_append, List.map_flatMap, Formula.iffSeqs_map_subst, ← subst_mag,
    subst_pad, subst_sign]

/-! #### Sizes and depths -/

@[blueprint "aux:cert-can-size-bit-le"
  (statement := /-- Every bit formula of an interface is at most as large as the interface:
    $|x^\pm|\le|x|$ and $|x_i|\le|x|$. -/)]
theorem size_bit_le (x : Interface V B) :
    x.sign.size ≤ x.size ∧ ∀ i : Fin B, (x.mag i).size ≤ x.size := by
  rw [size_eq]
  refine ⟨Nat.le_add_right _ _, fun i => ?_⟩
  have := Finset.single_le_sum (f := fun i : Fin B => (x.mag i).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact this.trans (Nat.le_add_left _ _)

@[blueprint "aux:cert-can-width-lt-size"
  (statement := /-- A $B$-interface has $B+1$ bit formulas, so its size is at least $B+1$. -/)]
theorem width_lt_size (x : Interface V B) : B + 1 ≤ x.size := by
  have := Formula.length_le_sizeList x.bits
  simpa [size, bits, mags, Nat.add_comm] using this

@[blueprint "aux:cert-can-size-canseq"
  (statement := /-- The canonicality sequent of $x$ has size $|x|+1$ and the depth of $x$. -/)]
theorem size_depth_canSeq (x : Interface V B) :
    x.canSeq.size = x.size + 1 ∧ x.canSeq.depth = x.depth := by
  simp [canSeq, size, depth, bits]

@[blueprint "aux:cert-can-mags-pad"
  (statement := /-- The magnitude bits of $\mathrm{pad}_{B'}(x)$ are those of $x$ followed by
    $B'-B$ copies of $\bot$. -/)]
theorem mags_pad (x : Interface V B) (h : B ≤ B') :
    (x.pad h).mags = x.mags ++ List.replicate (B' - B) Formula.bot := by
  apply List.ext_getElem
  · simp [mags]
    omega
  · intro i h₁ h₂
    simp only [mags, List.getElem_ofFn, pad]
    by_cases hi : i < B
    · simp only [hi, ↓reduceDIte]
      rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
    · simp only [hi, ↓reduceDIte]
      rw [List.getElem_append_right (by simpa using hi), List.getElem_replicate]

@[blueprint "aux:cert-can-size-pad"
  (statement := /-- $|\mathrm{pad}_{B'}(x)|=|x|+(B'-B)$: each new bit $\bot$ has size $1$. -/)]
theorem size_pad (x : Interface V B) (h : B ≤ B') : (x.pad h).size = x.size + (B' - B) := by
  have hrep : ∀ n : ℕ, Formula.sizeList (List.replicate n (Formula.bot : Formula V)) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih, Nat.add_comm]
  simp only [size, bits, mags_pad, Formula.sizeList_cons, Formula.sizeList_append, hrep]
  exact (Nat.add_assoc _ _ _).symm

@[blueprint "aux:cert-can-depth-pad"
  (statement := /-- $\mathrm{dp}(\mathrm{pad}_{B'}(x))\le\max(\mathrm{dp}(x),1)$: the new bits
    $\bot$ have depth $1$. -/)]
theorem depth_pad_le (x : Interface V B) (h : B ≤ B') : (x.pad h).depth ≤ max x.depth 1 := by
  rw [depth_le_iff]
  have hx := (depth_le_iff x x.depth).1 le_rfl
  refine ⟨hx.1.trans (le_max_left _ _), fun i => ?_⟩
  simp only [pad]
  split_ifs
  · exact (hx.2 _).trans (le_max_left _ _)
  · simp

@[blueprint "aux:cert-can-interface-size-subst"
  (statement := /-- If $|\theta(v)|\le M$ for every variable $v$ and $M\ge1$, then
    $|x\theta|\le|x|\cdot M$. -/)]
theorem size_subst_le {θ : V → Formula W} {M : ℕ} (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M)
    (x : Interface V B) : (x.subst θ).size ≤ x.size * M := by
  rw [size, bits_subst]
  exact Formula.sizeList_subst_le hM h1 _

@[blueprint "aux:cert-can-interface-depth-subst"
  (statement := /-- If $\mathrm{dp}(\theta(v))\le e$ for every variable $v$, then
    $\mathrm{dp}(x\theta)\le\mathrm{dp}(x)+e$. -/)]
theorem depth_subst_le {θ : V → Formula W} {e : ℕ} (he : ∀ v, (θ v).depth ≤ e)
    (x : Interface V B) : (x.subst θ).depth ≤ x.depth + e := by
  rw [depth, bits_subst]
  exact Formula.depthList_subst_le he _

end Interface

/-! ### Formal inputs -/

namespace ArithVar

variable {V : Type u} {W : Type v} {m B : ℕ}

@[simp, blueprint "aux:cert-can-subst-assign-apply"
  (statement := /-- For a formal input bit $v$: the formula substituted for $v$ by
    $X_0,\dots,X_{m-1}$, with $\theta$ applied, is the formula substituted for $v$ by
    $X_0\theta,\dots,X_{m-1}\theta$. -/)]
theorem subst_assign_apply (θ : V → Formula W) (xs : Fin m → Interface V B)
    (v : ArithVar m B) : (assign xs v).subst θ = assign (fun t => (xs t).subst θ) v := by
  cases v <;> rfl

@[blueprint "aux:cert-can-subst-assign"
  (statement := /-- Substituting $\theta$ after the substitution of the interfaces
    $X_0,\dots,X_{m-1}$ for the formal inputs is the substitution of
    $X_0\theta,\dots,X_{m-1}\theta$. -/)]
theorem subst_assign (θ : V → Formula W) (xs : Fin m → Interface V B) :
    (fun v => (assign xs v).subst θ) = assign fun t => (xs t).subst θ :=
  funext (subst_assign_apply θ xs)

@[simp, blueprint "aux:cert-can-canseqs-subst"
  (statement := /-- Substituting the interfaces $X_0,\dots,X_{m-1}$ for the formal inputs
    turns the canonicality sequents of the formal inputs into
    $\mathrm{Can}(X_0),\dots,\mathrm{Can}(X_{m-1})$. -/)]
theorem canSeqs_subst_assign (xs : Fin m → Interface V B) :
    (canSeqs m B).map (Sequent.subst (assign xs)) = List.ofFn fun t => (xs t).canSeq := by
  simp [canSeqs, List.map_ofFn, Function.comp_def, input_subst_assign]

@[blueprint "aux:cert-can-map-tuple"
  (statement := /-- Applying a map $f$ to the entries of the pair $(x,y)$, of the triple
    $(x,y,z)$ or of the $1$-tuple $(x)$ of interfaces gives $(fx,fy)$, $(fx,fy,fz)$, $(fx)$
    (these tuples are the arguments of the substitutions of the laws on two, three and one
    formal inputs). -/)]
theorem map_tuple (f : Interface V B → Interface W B) (x y z : Interface V B) :
    ((fun t => f (![x, y] t)) = ![f x, f y]) ∧
      ((fun t => f (![x, y, z] t)) = ![f x, f y, f z]) ∧
      ((fun t => f (![x] t)) = ![f x]) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext t
    fin_cases t <;> rfl

@[blueprint "aux:cert-can-size-assign"
  (statement := /-- If all interfaces $X_t$ have size $\le M$, then every formula substituted
    for a formal input bit has size $\le M$. -/)]
theorem size_assign_le {xs : Fin m → Interface V B} {M : ℕ} (hM : ∀ t, (xs t).size ≤ M)
    (v : ArithVar m B) : (assign xs v).size ≤ M := by
  cases v with
  | sign t => exact (xs t).size_bit_le.1.trans (hM t)
  | bit t i => exact ((xs t).size_bit_le.2 i).trans (hM t)

@[blueprint "aux:cert-can-depth-assign"
  (statement := /-- If all interfaces $X_t$ have depth $\le e$, then every formula substituted
    for a formal input bit has depth $\le e$. -/)]
theorem depth_assign_le {xs : Fin m → Interface V B} {e : ℕ} (he : ∀ t, (xs t).depth ≤ e)
    (v : ArithVar m B) : (assign xs v).depth ≤ e := by
  cases v with
  | sign t => exact (((xs t).depth_le_iff e).1 (he t)).1
  | bit t i => exact (((xs t).depth_le_iff e).1 (he t)).2 i

end ArithVar

/-! ### Templates -/

namespace ArithTemplates

variable {V : Type u} {W : Type v} {B B' : ℕ} (T : ArithTemplates)

@[simp, blueprint "aux:cert-can-subst-sumof"
  (statement := /-- $\mathsf{Sum}_m(x_0,\dots,x_{m-1})\theta
    =\mathsf{Sum}_m(x_0\theta,\dots,x_{m-1}\theta)$. -/)]
theorem subst_sumOf (θ : V → Formula W) {m : ℕ} (xs : Fin m → Interface V B) :
    (T.sumOf xs).subst θ = T.sumOf fun t => (xs t).subst θ := by
  rw [sumOf, sumOf, Interface.subst_subst, ArithVar.subst_assign]

@[simp, blueprint "aux:cert-can-subst-prodof"
  (statement := /-- $\mathsf{Prod}_m(x_0,\dots,x_{m-1})\theta
    =\mathsf{Prod}_m(x_0\theta,\dots,x_{m-1}\theta)$. -/)]
theorem subst_prodOf (θ : V → Formula W) {m : ℕ} (xs : Fin m → Interface V B) :
    (T.prodOf xs).subst θ = T.prodOf fun t => (xs t).subst θ := by
  rw [prodOf, prodOf, Interface.subst_subst, ArithVar.subst_assign]

@[simp, blueprint "aux:cert-can-subst-addof"
  (statement := /-- $\mathsf{Add}(x,y)\theta=\mathsf{Add}(x\theta,y\theta)$ for two interfaces
    of the same width. -/)]
theorem subst_addOf (θ : V → Formula W) (x y : Interface V B) :
    (T.addOf x y).subst θ = T.addOf (x.subst θ) (y.subst θ) := by
  rw [addOf, addOf, Interface.subst_subst, ArithVar.subst_assign,
    (ArithVar.map_tuple (Interface.subst θ) x y x).1]

@[simp, blueprint "aux:cert-can-subst-mulof"
  (statement := /-- $\mathsf{Mul}(x,y)\theta=\mathsf{Mul}(x\theta,y\theta)$ for two interfaces
    of the same width. -/)]
theorem subst_mulOf (θ : V → Formula W) (x y : Interface V B) :
    (T.mulOf x y).subst θ = T.mulOf (x.subst θ) (y.subst θ) := by
  rw [mulOf, mulOf, Interface.subst_subst, ArithVar.subst_assign,
    (ArithVar.map_tuple (Interface.subst θ) x y x).1]

@[simp, blueprint "aux:cert-can-subst-addpad"
  (statement := /-- $\mathsf{Add}(x,y)\theta=\mathsf{Add}(x\theta,y\theta)$ for interfaces of
    two widths (padding commutes with substitution). -/)]
theorem subst_addPad (θ : V → Formula W) (x : Interface V B) (y : Interface V B') :
    (T.addPad x y).subst θ = T.addPad (x.subst θ) (y.subst θ) := by
  simp [addPad]

@[simp, blueprint "aux:cert-can-subst-mulpad"
  (statement := /-- $\mathsf{Mul}(x,y)\theta=\mathsf{Mul}(x\theta,y\theta)$ for interfaces of
    two widths. -/)]
theorem subst_mulPad (θ : V → Formula W) (x : Interface V B) (y : Interface V B') :
    (T.mulPad x y).subst θ = T.mulPad (x.subst θ) (y.subst θ) := by
  simp [mulPad]

end ArithTemplates

/-! ### Resizing and the equality formula -/

namespace Cert

variable {V : Type u} {W : Type v} {B B' : ℕ}

@[blueprint "aux:cert-can-resize-of-le"
  (statement := /-- For $B\le B'$ the resized interface is the padding:
    $\mathrm{resize}_{B'}(x)=\mathrm{pad}_{B'}(x)$. -/)]
theorem resize_of_le (x : Interface V B) (h : B ≤ B') : resize x B' = x.pad h := rfl

@[simp, blueprint "aux:cert-can-subst-resize"
  (statement := /-- Resizing commutes with substitution:
    $\mathrm{resize}_{B'}(x)\theta=\mathrm{resize}_{B'}(x\theta)$. -/)]
theorem subst_resize (θ : V → Formula W) (x : Interface V B) (B' : ℕ) :
    (resize x B').subst θ = resize (x.subst θ) B' := by
  ext i
  · rfl
  · simp only [Interface.subst, resize]
    split_ifs <;> simp

@[simp, blueprint "aux:cert-can-iffformula-subst"
  (statement := /-- $(F\leftrightarrow G)\theta=(F\theta\leftrightarrow G\theta)$. -/)]
theorem iffFormula_subst (θ : V → Formula W) (F G : Formula V) :
    (iffFormula F G).subst θ = iffFormula (F.subst θ) (G.subst θ) := by
  simp [iffFormula]

@[simp, blueprint "aux:cert-can-eqformula-subst"
  (statement := /-- The equality formula commutes with substitution:
    $\mathrm{Eq}(x,y)\theta=\mathrm{Eq}(x\theta,y\theta)$. -/)]
theorem eqFormula_subst (θ : V → Formula W) (x : Interface V B) (y : Interface V B') :
    (eqFormula x y).subst θ = eqFormula (x.subst θ) (y.subst θ) := by
  simp [eqFormula, List.map_map, Function.comp_def, ← subst_resize]

end Cert

/-! ## 2. The instance of a law at given interfaces -/

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {S : Sequent V}

@[blueprint "aux:cert-can-chain-fin"
  (statement := /-- \emph{Lemma chaining, indexed family.} Let $P_0,\dots,P_{m-1}$ be sequents
    with $\mathsf{PTK}[d,t_i]\vdash_{\mathcal H}P_i$ for every $i<m$. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H\cup\{P_0,\dots,P_{m-1}\}}S$, then
    $\mathsf{PTK}[d,\ \sum_{i<m}t_i+s]\vdash_{\mathcal H}S$. (The list form
    \texttt{chain\_list} has one size per sequent; here there is one size per index.) -/)]
theorem Derives.chain_fin {m : ℕ} (P : Fin m → Sequent V) {t : Fin m → ℕ}
    (hP : ∀ i, Derives hyps d (t i) (P i)) (h : Derives (hyps ∪ Set.range P) d s S) :
    Derives hyps d (∑ i, t i + s) S := by
  induction m generalizing hyps with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_add]
    refine h.mono_hyps ?_
    rintro H (hH | ⟨i, -⟩)
    · exact hH
    · exact i.elim0
  | succ m ih =>
    rw [Fin.sum_univ_succ, Nat.add_assoc]
    refine (hP 0).chain (ih (fun i => P i.succ)
      (fun i => (hP i.succ).mono_hyps (Set.subset_insert _ _)) (h.mono_hyps ?_))
    rintro H (hH | ⟨i, rfl⟩)
    · exact Or.inl (Or.inr hH)
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨j, rfl⟩

end PTK

namespace Law

variable {V : Type u} {W : Type v}

/-- The instance of a law under a substitution: `θ` is applied to every hypothesis sequent and
to every conclusion sequent. -/
@[blueprint "def:cert-can-law-subst"
  (statement := /-- For a law $L=(H_1,\dots,H_r\vdash S_1,\dots,S_t)$ over $V$ and a
    substitution $\theta\colon V\to\mathrm{Formula}(W)$, the \emph{instance} $L\theta$ is the
    law $H_1\theta,\dots,H_r\theta\vdash S_1\theta,\dots,S_t\theta$ over $W$. -/)]
def subst (θ : V → Formula W) (L : Law V) : Law W where
  hyps := L.hyps.map (Sequent.subst θ)
  concl := L.concl.map (Sequent.subst θ)

@[simp, blueprint "aux:cert-can-law-subst-hyps"
  (statement := /-- The hypotheses of $L\theta$ are the $H\theta$ and its conclusions the
    $S\theta$. -/)]
theorem subst_hyps_concl (θ : V → Formula W) (L : Law V) :
    (L.subst θ).hyps = L.hyps.map (Sequent.subst θ) ∧
      (L.subst θ).concl = L.concl.map (Sequent.subst θ) :=
  ⟨rfl, rfl⟩

@[blueprint "aux:cert-can-law-derivable-subst"
  (statement := /-- \emph{Instance of a derivable law.} Let $\theta$ be a substitution with
    $|\theta(v)|\le M$ and $\mathrm{dp}(\theta(v))\le e$ for all $v$, $M\ge1$. If the law $L$
    is derivable with depth $d$ and size $s$, then $L\theta$ is derivable with depth $d+e$ and
    size $s\cdot M$: every $S_j\theta$ has such a derivation from the hypotheses
    $H_1\theta,\dots,H_r\theta$. -/)]
theorem Derivable.subst {L : Law V} {d s : ℕ} (h : L.Derivable d s) {θ : V → Formula W}
    {M e : ℕ} (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M) (he : ∀ v, (θ v).depth ≤ e) :
    (L.subst θ).Derivable (d + e) (s * M) := by
  intro S hS
  obtain ⟨S₀, hS₀, rfl⟩ := List.mem_map.1 hS
  exact (h S₀ hS₀).subst_of_forall_mem hM h1 he fun H hH => List.mem_map_of_mem hH

@[blueprint "aux:cert-can-law-chain"
  (statement := /-- \emph{Discharging the hypotheses of a law.} If the law
    $H_1,\dots,H_r\vdash S_1,\dots,S_t$ is derivable with depth $d$ and size $s$ and
    $\mathsf{PTK}[d,t_H]\vdash_{\mathcal H}H$ for each of its hypotheses, then
    $\mathsf{PTK}[d,\ \sum_Ht_H+s]\vdash_{\mathcal H}S_j$ for every $j$. -/)]
theorem Derivable.chain {L : Law V} {d s : ℕ} (h : L.Derivable d s) {hyps : Set (Sequent V)}
    {t : Sequent V → ℕ} (hH : ∀ H ∈ L.hyps, PTK.Derives hyps d (t H) H) {S : Sequent V}
    (hS : S ∈ L.concl) : PTK.Derives hyps d ((L.hyps.map t).sum + s) S :=
  PTK.Derives.chain_list L.hyps hH ((h S hS).mono_hyps Set.subset_union_right)

variable {m B : ℕ}

@[blueprint "aux:cert-can-law-assign"
  (statement := /-- \emph{Instance of a law of the package at given interfaces.} Let $L$ be a
    law on $m$ formal inputs of width $B$, derivable with depth $d$ and size $s$, and let
    $X_0,\dots,X_{m-1}$ be $B$-interfaces over any set $V$ of variables, each of size $\le M$
    and depth $\le e$ ($M\ge1$). Then the instance $L[X_0,\dots,X_{m-1}]$ is derivable with
    depth $d+e$ and size $s\cdot M$. -/)]
theorem Derivable.assign {L : Law (ArithVar m B)} {d s : ℕ} (h : L.Derivable d s)
    (xs : Fin m → Interface V B) {M e : ℕ} (hM : ∀ t, (xs t).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ t, (xs t).depth ≤ e) :
    (L.subst (ArithVar.assign xs)).Derivable (d + e) (s * M) :=
  h.subst (ArithVar.size_assign_le hM) h1 (ArithVar.depth_assign_le he)

@[blueprint "aux:cert-can-law-assign-chain-append"
  (statement := /-- \emph{Instance of a law with provably canonical operands, further
    hypotheses.} Let $L$ be a law on $m$ formal inputs of width $B$ with hypotheses
    $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1}),H_1,\dots,H_r$, derivable with depth $d$
    and size $s$. Let $X_0,\dots,X_{m-1}$ be $B$-interfaces of size $\le M$ and depth $\le e$
    ($M\ge1$) with $\mathsf{PTK}[D,t_i]\vdash_{\mathcal H}\mathrm{Can}(X_i)$, where
    $D\ge d+e$. Then for every conclusion $S$ of $L$:
    $\mathsf{PTK}[D,\ \sum_it_i+s\,M]\vdash_{\mathcal H\cup\{H_1[\vec X],\dots,H_r[\vec X]\}}
    S[\vec X]$. -/)]
theorem Derivable.assign_chain_append {L : Law (ArithVar m B)} {d s : ℕ}
    (h : L.Derivable d s) (Hs : List (Sequent (ArithVar m B)))
    (hL : L.hyps = ArithVar.canSeqs m B ++ Hs) {hyps : Set (Sequent V)}
    (xs : Fin m → Interface V B) {M e D : ℕ} {t : Fin m → ℕ} (hM : ∀ i, (xs i).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e) (hD : d + e ≤ D)
    (hcan : ∀ i, PTK.Derives hyps D (t i) (xs i).canSeq) :
    ∀ S ∈ (L.subst (ArithVar.assign xs)).concl,
      PTK.Derives (hyps ∪ {H | H ∈ Hs.map (Sequent.subst (ArithVar.assign xs))}) D
        (∑ i, t i + s * M) S := by
  intro S hS
  have key := (h.assign xs hM h1 he) S hS
  refine PTK.Derives.chain_fin (fun i => (xs i).canSeq)
    (fun i => (hcan i).mono_hyps Set.subset_union_left) (key.mono hD le_rfl ?_)
  intro H hH
  have hH' : H ∈ (ArithVar.canSeqs m B ++ Hs).map (Sequent.subst (ArithVar.assign xs)) := by
    rw [← hL]
    exact hH
  rw [List.map_append, ArithVar.canSeqs_subst_assign, List.mem_append, List.mem_ofFn] at hH'
  rcases hH' with ⟨i, rfl⟩ | hH'
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl (Or.inr hH')

@[blueprint "aux:cert-can-law-assign-chain"
  (statement := /-- \emph{Instance of a law with provably canonical operands.} Let $L$ be a
    law on $m$ formal inputs of width $B$ whose hypotheses are exactly
    $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})$, derivable with depth $d$ and size $s$.
    Let $X_0,\dots,X_{m-1}$ be $B$-interfaces of size $\le M$ and depth $\le e$ ($M\ge1$)
    with $\mathsf{PTK}[D,t_i]\vdash_{\mathcal H}\mathrm{Can}(X_i)$, where $D\ge d+e$. Then
    for every conclusion $S$ of $L$:
    $\mathsf{PTK}[D,\ \sum_it_i+s\,M]\vdash_{\mathcal H}S[X_0,\dots,X_{m-1}]$. -/)]
theorem Derivable.assign_chain {L : Law (ArithVar m B)} {d s : ℕ} (h : L.Derivable d s)
    (hL : L.hyps = ArithVar.canSeqs m B) {hyps : Set (Sequent V)}
    (xs : Fin m → Interface V B) {M e D : ℕ} {t : Fin m → ℕ} (hM : ∀ i, (xs i).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e) (hD : d + e ≤ D)
    (hcan : ∀ i, PTK.Derives hyps D (t i) (xs i).canSeq) :
    ∀ S ∈ (L.subst (ArithVar.assign xs)).concl,
      PTK.Derives hyps D (∑ i, t i + s * M) S := by
  intro S hS
  refine (h.assign_chain_append [] (by simpa using hL) xs hM h1 he hD hcan S hS).mono_hyps ?_
  rintro H (hH | hH)
  · exact hH
  · simp at hH

end Law

/-! ### The canonicality laws of the package -/

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {B B' : ℕ}

@[blueprint "aux:cert-can-canseq-pad"
  (statement := /-- \emph{Canonicality of a padding.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\mathrm{Can}(x)$ with $d\ge1$, then
    $\mathsf{PTK}[d,\ s+|x|+(B'-B)+1]\vdash_{\mathcal H}\mathrm{Can}(\mathrm{pad}_{B'}(x))$:
    one structural step, since the magnitude bits of $x$ are magnitude bits of the padding. -/)]
theorem Derives.canSeq_pad {x : Interface V B} (h : B ≤ B') (hd : 1 ≤ d)
    (hx : Derives hyps d s x.canSeq) :
    Derives hyps d (s + (x.size + (B' - B) + 1)) (x.pad h).canSeq := by
  have hdx : x.depth ≤ d := by
    have := hx.depth_le
    rwa [x.size_depth_canSeq.2] at this
  refine Derives.weaken_le (Γ := [x.sign]) (Δ := x.mags) (Γ' := [(x.pad h).sign])
    (Δ' := (x.pad h).mags) hx (List.Subset.refl _) ?_ ?_ ?_
  · rw [Interface.mags_pad]
    exact List.subset_append_left _ _
  · have h1 := (x.pad h).size_depth_canSeq.2
    have h2 := x.depth_pad_le h
    rw [Interface.canSeq] at h1
    omega
  · have h1 := (x.pad h).size_depth_canSeq.1
    rw [Interface.canSeq, x.size_pad h] at h1
    exact h1.le

end PTK

namespace ArithPackage

variable {V : Type u} {hyps : Set (Sequent V)} {B B' : ℕ} (A : ArithPackage)

@[blueprint "aux:cert-can-sumof"
  (statement := /-- \emph{Canonicality of a sum.} Let $B\ge1$ and let $X_0,\dots,X_{m-1}$ be
    $B$-interfaces of size $\le M$ and depth $\le e$ ($M\ge1$) with
    $\mathsf{PTK}[D,t_i]\vdash_{\mathcal H}\mathrm{Can}(X_i)$, where $D\ge d_0+e$. Then
    $\mathsf{PTK}[D,\ \sum_it_i+c_0(m+B)^{c_0}M]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Sum}_m(X_0,\dots,X_{m-1}))$. -/)]
theorem derives_canSeq_sumOf {m : ℕ} (hB : 1 ≤ B) (xs : Fin m → Interface V B) {M e D : ℕ}
    {t : Fin m → ℕ} (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e)
    (hD : A.d₀ + e ≤ D) (hcan : ∀ i, PTK.Derives hyps D (t i) (xs i).canSeq) :
    PTK.Derives hyps D (∑ i, t i + A.c₀ * (m + B) ^ A.c₀ * M)
      (A.toArithTemplates.sumOf xs).canSeq := by
  have key := (A.sumCanLaw_derivable m B hB).assign_chain rfl xs hM h1 he hD hcan _
    (List.mem_singleton_self _)
  simpa [ArithVar.input_subst_assign] using key

@[blueprint "aux:cert-can-prodof"
  (statement := /-- \emph{Canonicality of a product.} Under the hypotheses of the lemma on
    sums: $\mathsf{PTK}[D,\ \sum_it_i+c_0(m+B)^{c_0}M]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Prod}_m(X_0,\dots,X_{m-1}))$. -/)]
theorem derives_canSeq_prodOf {m : ℕ} (hB : 1 ≤ B) (xs : Fin m → Interface V B) {M e D : ℕ}
    {t : Fin m → ℕ} (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e)
    (hD : A.d₀ + e ≤ D) (hcan : ∀ i, PTK.Derives hyps D (t i) (xs i).canSeq) :
    PTK.Derives hyps D (∑ i, t i + A.c₀ * (m + B) ^ A.c₀ * M)
      (A.toArithTemplates.prodOf xs).canSeq := by
  have key := (A.prodCanLaw_derivable m B hB).assign_chain rfl xs hM h1 he hD hcan _
    (List.mem_singleton_self _)
  simpa [ArithVar.input_subst_assign] using key

@[blueprint "aux:cert-can-addof"
  (statement := /-- \emph{Canonicality of a binary sum, one width.} Let $B\ge1$ and let $x,y$
    be $B$-interfaces of size $\le M$ and depth $\le e$ with
    $\mathsf{PTK}[D,s_x]\vdash_{\mathcal H}\mathrm{Can}(x)$ and
    $\mathsf{PTK}[D,s_y]\vdash_{\mathcal H}\mathrm{Can}(y)$, where $D\ge d_0+e$. Then
    $\mathsf{PTK}[D,\ s_x+s_y+c_0B^{c_0}M]\vdash_{\mathcal H}\mathrm{Can}(\mathsf{Add}(x,y))$. -/)]
theorem derives_canSeq_addOf (hB : 1 ≤ B) (x y : Interface V B) {M e D sx sy : ℕ}
    (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e)
    (hD : A.d₀ + e ≤ D) (hx : PTK.Derives hyps D sx x.canSeq)
    (hy : PTK.Derives hyps D sy y.canSeq) :
    PTK.Derives hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M) (A.toArithTemplates.addOf x y).canSeq := by
  have h1 : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le B)).trans (x.width_lt_size.trans hMx)
  have key := (A.addCanLaw_derivable B hB).assign_chain rfl ![x, y] (t := ![sx, sy])
    (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1 (Fin.forall_fin_two.2 ⟨hex, hey⟩) hD
    (Fin.forall_fin_two.2 ⟨hx, hy⟩) _ (List.mem_singleton_self _)
  simpa [ArithVar.input_subst_assign, Fin.sum_univ_two] using key

@[blueprint "aux:cert-can-mulof"
  (statement := /-- \emph{Canonicality of a binary product, one width.} Under the hypotheses
    of the lemma on binary sums:
    $\mathsf{PTK}[D,\ s_x+s_y+c_0B^{c_0}M]\vdash_{\mathcal H}\mathrm{Can}(\mathsf{Mul}(x,y))$. -/)]
theorem derives_canSeq_mulOf (hB : 1 ≤ B) (x y : Interface V B) {M e D sx sy : ℕ}
    (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e)
    (hD : A.d₀ + e ≤ D) (hx : PTK.Derives hyps D sx x.canSeq)
    (hy : PTK.Derives hyps D sy y.canSeq) :
    PTK.Derives hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M) (A.toArithTemplates.mulOf x y).canSeq := by
  have h1 : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le B)).trans (x.width_lt_size.trans hMx)
  have key := (A.mulCanLaw_derivable B hB).assign_chain rfl ![x, y] (t := ![sx, sy])
    (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1 (Fin.forall_fin_two.2 ⟨hex, hey⟩) hD
    (Fin.forall_fin_two.2 ⟨hx, hy⟩) _ (List.mem_singleton_self _)
  simpa [ArithVar.input_subst_assign, Fin.sum_univ_two] using key

@[blueprint "aux:cert-can-addpad"
  (statement := /-- \emph{Canonicality of a binary sum, two widths.} Let $x$ be a
    $B$-interface and $y$ a $B'$-interface, $W=\max(B,B')\ge1$, both of size $\le M$ and depth
    $\le e$ with $e\ge1$, and let $\mathsf{PTK}[D,s_x]\vdash_{\mathcal H}\mathrm{Can}(x)$ and
    $\mathsf{PTK}[D,s_y]\vdash_{\mathcal H}\mathrm{Can}(y)$ with $D\ge d_0+e$. Then
    $\mathsf{PTK}[D,\ s_x+s_y+2(M+W+1)+c_0W^{c_0}(M+W)]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Add}(x,y))$ (the operands are padded first). -/)]
theorem derives_canSeq_addPad (hB : 1 ≤ max B B') (x : Interface V B) (y : Interface V B')
    {M e D sx sy : ℕ} (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e)
    (hey : y.depth ≤ e) (he : 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (hx : PTK.Derives hyps D sx x.canSeq) (hy : PTK.Derives hyps D sy y.canSeq) :
    PTK.Derives hyps D
      (sx + sy + 2 * (M + max B B' + 1) + A.c₀ * max B B' ^ A.c₀ * (M + max B B'))
      (A.toArithTemplates.addPad x y).canSeq := by
  have h1 := x.size_pad (le_max_left B B')
  have h2 := y.size_pad (le_max_right B B')
  have h3 := x.depth_pad_le (le_max_left B B')
  have h4 := y.depth_pad_le (le_max_right B B')
  refine (A.derives_canSeq_addOf hB (x.pad (le_max_left B B')) (y.pad (le_max_right B B'))
    (M := M + max B B') (e := e) (by omega) (by omega) (by omega) (by omega) hD
    (hx.canSeq_pad _ (by omega)) (hy.canSeq_pad _ (by omega))).mono_bounds le_rfl ?_
  omega

@[blueprint "aux:cert-can-mulpad"
  (statement := /-- \emph{Canonicality of a binary product, two widths.} Under the hypotheses
    of the lemma on binary sums of two widths:
    $\mathsf{PTK}[D,\ s_x+s_y+2(M+W+1)+c_0W^{c_0}(M+W)]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Mul}(x,y))$. -/)]
theorem derives_canSeq_mulPad (hB : 1 ≤ max B B') (x : Interface V B) (y : Interface V B')
    {M e D sx sy : ℕ} (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e)
    (hey : y.depth ≤ e) (he : 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (hx : PTK.Derives hyps D sx x.canSeq) (hy : PTK.Derives hyps D sy y.canSeq) :
    PTK.Derives hyps D
      (sx + sy + 2 * (M + max B B' + 1) + A.c₀ * max B B' ^ A.c₀ * (M + max B B'))
      (A.toArithTemplates.mulPad x y).canSeq := by
  have h1 := x.size_pad (le_max_left B B')
  have h2 := y.size_pad (le_max_right B B')
  have h3 := x.depth_pad_le (le_max_left B B')
  have h4 := y.depth_pad_le (le_max_right B B')
  refine (A.derives_canSeq_mulOf hB (x.pad (le_max_left B B')) (y.pad (le_max_right B B'))
    (M := M + max B B') (e := e) (by omega) (by omega) (by omega) (by omega) hD
    (hx.canSeq_pad _ (by omega)) (hy.canSeq_pad _ (by omega))).mono_bounds le_rfl ?_
  omega

end ArithPackage

/-! ## 3. Canonicality of the encodings -/

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {B : ℕ}

@[blueprint "aux:cert-can-neg"
  (statement := /-- \emph{$\mathsf{Neg}(x)$ is provably canonical}, for every interface $x$
    (canonical or not):
    $\mathsf{PTK}[\mathrm{dp}(x)+2,\ 4(|x|+2)^2]\vdash_{\mathcal H}\mathrm{Can}(\mathsf{Neg}(x))$.
    The sequent is $\neg x^\pm\wedge\bigvee_ix_i\Rightarrow x_0,\dots,x_{B-1}$: disjunction
    elimination, weakening and conjunction left. -/)]
theorem Derives.canSeq_neg (x : Interface V B) :
    Derives hyps (x.depth + 2) (4 * (x.size + 2) ^ 2) x.neg.canSeq := by
  have hdep : x.depth = max x.sign.depth (Formula.depthList x.mags) := by
    simp [Interface.depth, Interface.bits]
  have hsz : x.size = x.sign.size + Formula.sizeList x.mags := by
    simp [Interface.size, Interface.bits]
  have hlen := Formula.length_le_sizeList x.mags
  have h0 := Derives.or_elim (hyps := hyps) x.mags
  have h1 : Derives hyps (x.depth + 2)
      (x.mags.length * (4 * Formula.sizeList x.mags + 2) + (2 * Formula.sizeList x.mags + 2) +
        (x.sign.size + 2 * Formula.sizeList x.mags + 3))
      ([Formula.neg x.sign, Formula.or x.mags] ⟹ x.mags) :=
    (h0.mono_bounds (by omega) le_rfl).weaken_le (by simp) (List.Subset.refl _) (by seq_arith)
      (by seq_arith)
  have h2 : Derives hyps (x.depth + 2)
      (x.mags.length * (4 * Formula.sizeList x.mags + 2) + (2 * Formula.sizeList x.mags + 2) +
        (x.sign.size + 2 * Formula.sizeList x.mags + 3) +
        (x.sign.size + 2 * Formula.sizeList x.mags + 4))
      ([Formula.and [Formula.neg x.sign, Formula.or x.mags]] ⟹ x.mags) :=
    Derives.rule₁_le (.andL [Formula.neg x.sign, Formula.or x.mags] [] x.mags) rfl rfl h1
      (by seq_arith) (by seq_arith)
  refine Derives.mono_bounds (d := x.depth + 2) h2 le_rfl ?_
  have h3 := Nat.mul_le_mul_right (4 * Formula.sizeList x.mags + 2) hlen
  rw [hsz]
  nlinarith [h3, Nat.zero_le (x.sign.size * Formula.sizeList x.mags),
    Nat.zero_le (x.sign.size * x.sign.size)]

@[blueprint "aux:cert-can-of-iscan"
  (statement := /-- \emph{Canonicality by evaluation.} Let $x$ be an interface that is
    canonical under every assignment and whose variables lie in a list $y_1,\dots,y_q$. Then
    $\mathsf{PTK}[\mathrm{dp}(x),\ 2^q\cdot89\,(|x|+1)^5(q+1)]\vdash_{\mathcal H}
    \mathrm{Can}(x)$ (the small-tautology lemma; no new depth). -/)]
theorem Derives.canSeq_of_isCan (ys : List V) (x : Interface V B) (hs : x.sign.vars ⊆ ys)
    (hm : ∀ i : Fin B, (x.mag i).vars ⊆ ys) (hcan : ∀ σ : V → Bool, x.IsCan σ) :
    Derives hyps x.depth (2 ^ ys.length * (89 * (x.size + 1) ^ 5 * (ys.length + 1)))
      x.canSeq := by
  have hlist : ∀ As : List (Formula V), (∀ F ∈ As, F.vars ⊆ ys) → Formula.varsList As ⊆ ys := by
    intro As
    induction As with
    | nil => simp
    | cons F As ih =>
      intro h
      rw [Formula.varsList_cons]
      exact List.append_subset.2 ⟨h F (by simp), ih fun G hG => h G (by simp [hG])⟩
  have key := Derives.of_valid (hyps := hyps) ys (Γ := [x.sign]) (Δ := x.mags)
    (hlist _ (by simpa using hs))
    (hlist _ (by simpa [Interface.mags, List.mem_ofFn] using hm))
    (fun σ => (x.eval_canSeq σ).2 (hcan σ))
  have h1 := x.size_depth_canSeq
  rw [Interface.canSeq] at h1
  rwa [h1.1, h1.2] at key

end PTK

namespace Cert

open _root_.TC0SubExp.Cert.Expr

/-! ### Auxiliary facts on lists of encodings and on polynomial bounds

The declarations of this section are in the namespace `Cert.Can`. -/

namespace Can

variable {V : Type u}

@[blueprint "aux:cert-can-mem-enclist"
  (statement := /-- Every entry of the list of the encodings of a list of expressions is the
    encoding of an entry of the list. -/)]
theorem mem_encList (T : ArithTemplates) {es : List (Expr V)} {x : Σ B : ℕ, Interface V B}
    (hx : x ∈ encList T es) : ∃ e ∈ es, x = enc T e := by
  induction es with
  | nil => simp [encList] at hx
  | cons e es ih =>
    rw [encList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨e, by simp, rfl⟩
    · obtain ⟨e', he', rfl⟩ := ih hx
      exact ⟨e', by simp [he'], rfl⟩

@[blueprint "aux:cert-can-maxwidth-bounds"
  (statement := /-- The largest width of a list of interfaces is at least $1$ and at least
    the width of every entry; it is at most $T$ if $T\ge1$ and every entry has width
    $\le T$. -/)]
theorem maxWidth_bounds (l : List (Σ B : ℕ, Interface V B)) :
    1 ≤ maxWidth l ∧ (∀ x ∈ l, x.1 ≤ maxWidth l) ∧
      ∀ T : ℕ, 1 ≤ T → (∀ x ∈ l, x.1 ≤ T) → maxWidth l ≤ T := by
  induction l with
  | nil => simp [maxWidth]
  | cons y l ih =>
    refine ⟨le_trans ih.1 (by simp [maxWidth]), ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [maxWidth]
      · exact le_trans (ih.2.1 x hx) (by simp [maxWidth])
    · intro T hT h
      rw [maxWidth]
      exact max_le (h y (by simp)) (ih.2.2 T hT fun x hx => h x (by simp [hx]))

/-- The size bound of one step of the proof that the encodings are provably canonical. -/
@[blueprint "def:cert-can-bound"
  (statement := /-- $\beta(c_0,T):=(2848+c_0\,2^{c_0+1})\,T^{c_0+7}$: if the encodings of an
    expression and of its arguments have size $\le T$ and the canonicality sequents of the
    arguments have derivations of size $\le T$, then the canonicality sequent of the
    expression has a derivation of size $\le\beta(c_0,T)$. -/)]
def bound (c₀ T : ℕ) : ℕ := (2848 + c₀ * 2 ^ (c₀ + 1)) * T ^ (c₀ + 7)

@[blueprint "aux:cert-can-le-bound"
  (statement := /-- For $T\ge1$, $k\le7$ and $C\le2848$: if $a\le C\,T^k$ and
    $b\le c_0(2T)^{c_0}\cdot2T$ then $a+b\le\beta(c_0,T)$. -/)]
theorem le_bound {c₀ T a b C k : ℕ} (hT : 1 ≤ T) (hk : k ≤ 7) (hC : C ≤ 2848)
    (ha : a ≤ C * T ^ k) (hb : b ≤ c₀ * (2 * T) ^ c₀ * (2 * T)) : a + b ≤ bound c₀ T := by
  have h1 : C * T ^ k ≤ 2848 * T ^ (c₀ + 7) :=
    Nat.mul_le_mul hC (Nat.pow_le_pow_right hT (by omega))
  have h2 : c₀ * (2 * T) ^ c₀ * (2 * T) = c₀ * 2 ^ (c₀ + 1) * T ^ (c₀ + 1) := by
    rw [Nat.mul_pow, Nat.pow_succ, Nat.pow_succ]
    ring
  have h3 : c₀ * 2 ^ (c₀ + 1) * T ^ (c₀ + 1) ≤ c₀ * 2 ^ (c₀ + 1) * T ^ (c₀ + 7) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by omega))
  rw [bound, Nat.add_mul]
  exact Nat.add_le_add (ha.trans h1) (hb.trans (h2.le.trans h3))

@[blueprint "aux:cert-can-poly-mono"
  (statement := /-- For $K\le Q$ and $s\le S$ with $S\ge1$: $K\,s^K\le Q\,S^Q$. -/)]
theorem poly_mono {K Q s S : ℕ} (hK : K ≤ Q) (hs : s ≤ S) (hS : 1 ≤ S) :
    K * s ^ K ≤ Q * S ^ Q :=
  Nat.mul_le_mul hK ((Nat.pow_le_pow_left hs K).trans (Nat.pow_le_pow_right hS hK))

@[blueprint "aux:cert-can-varslist-subset"
  (statement := /-- If the variables of every entry of a list of formulas lie in a list $Y$,
    then all variables of the list lie in $Y$. -/)]
theorem varsList_subset {As : List (Formula V)} {ys : List V} (h : ∀ F ∈ As, F.vars ⊆ ys) :
    Formula.varsList As ⊆ ys := by
  induction As with
  | nil => simp
  | cons F As ih =>
    rw [Formula.varsList_cons]
    exact List.append_subset.2 ⟨h F (by simp), ih fun G hG => h G (by simp [hG])⟩

@[blueprint "aux:cert-can-vars-tabbit"
  (statement := /-- The variables of the formula of a Boolean truth table on the variables
    $\mathbf x$ are among $\mathbf x$. -/)]
theorem vars_tabBit (xs : List V) (p : List Bool → Bool) : (tabBit xs p).vars ⊆ xs := by
  rw [tabBit, Formula.vars_thr]
  refine varsList_subset fun F hF => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hF
  rw [minterm, Formula.vars_thr]
  refine varsList_subset fun G hG => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hG
  obtain ⟨v, b⟩ := l
  have hv : v ∈ xs := (List.of_mem_zip hl).1
  cases b <;> simpa [Formula.ofLit] using hv

variable (A : ArithPackage)

/-! ### One lemma per constructor -/

@[blueprint "aux:cert-can-enc-leaf"
  (statement := /-- \emph{Leaves.} Let $e$ be a constant or a table term, and let
    $T\ge|e|$ bound the size of $[\![e]\!]$. Then
    $\mathsf{PTK}[3,\ \beta(c_0,T)]\vdash\mathrm{Can}([\![e]\!])$: the sequent is valid and
    its variables are those of the table (none for a constant), so the small-tautology lemma
    applies with $2^q\le|e|$. -/)]
theorem enc_leaf (e : Expr V) (he : e.opDepth = 0) {T : ℕ} (hS : e.size ≤ T)
    (hT : (enc A.toArithTemplates e).2.size ≤ T) :
    PTK.Derives (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2)) (bound A.c₀ T)
      (enc A.toArithTemplates e).2.canSeq := by
  have hT1 : 1 ≤ T := (Expr.size_pos e).trans_le hS
  have hdep := depth_enc_le A e
  have hcan : ∀ σ : V → Bool, (enc A.toArithTemplates e).2.IsCan σ := fun σ =>
    (val_enc A σ e).2
  obtain ⟨ys, hq, hs, hm⟩ : ∃ ys : List V, 2 ^ ys.length ≤ e.size ∧
      (enc A.toArithTemplates e).2.sign.vars ⊆ ys ∧
      ∀ i, ((enc A.toArithTemplates e).2.mag i).vars ⊆ ys := by
    cases e with
    | const c =>
      refine ⟨[], by simp [Expr.size], ?_, fun i => ?_⟩
      · simp only [enc, Interface.const]
        split_ifs <;> simp
      · simp only [enc, Interface.const]
        split_ifs <;> simp
    | tab xs f =>
      refine ⟨xs, ?_, vars_tabBit xs _, fun i => vars_tabBit xs _⟩
      rw [Expr.size]
      exact Nat.le_mul_of_pos_right _ (by omega)
    | neg a => simp [opDepth] at he
    | add a b => simp [opDepth] at he
    | mul a b => simp [opDepth] at he
    | sum es => simp [opDepth] at he
    | prod es => simp [opDepth] at he
  have key := PTK.Derives.canSeq_of_isCan (hyps := ∅) ys _ hs hm hcan
  refine key.mono_bounds (by omega) ?_
  have hq1 : ys.length + 1 ≤ T := (Nat.lt_two_pow_self).trans_le (hq.trans hS)
  have h5 : ((enc A.toArithTemplates e).2.size + 1) ^ 5 ≤ 32 * T ^ 5 := by
    calc ((enc A.toArithTemplates e).2.size + 1) ^ 5 ≤ (2 * T) ^ 5 :=
          Nat.pow_le_pow_left (by omega) 5
      _ = 32 * T ^ 5 := by ring
  have h7 : 2 ^ ys.length * (89 * ((enc A.toArithTemplates e).2.size + 1) ^ 5 *
      (ys.length + 1)) ≤ 2848 * T ^ 7 := by
    calc 2 ^ ys.length * (89 * ((enc A.toArithTemplates e).2.size + 1) ^ 5 * (ys.length + 1))
        ≤ T * (89 * (32 * T ^ 5) * T) :=
          Nat.mul_le_mul (hq.trans hS) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) hq1)
      _ = 2848 * T ^ 7 := by ring
  exact (Nat.le_add_right _ 0).trans (le_bound hT1 le_rfl le_rfl h7 (Nat.zero_le _))

@[blueprint "aux:cert-can-enc-neg"
  (statement := /-- \emph{Negation.} If $[\![a]\!]$ has size $\le T$, then
    $\mathsf{PTK}[3+\mathrm{od}(-a)(d_0+2),\ \beta(c_0,T)]\vdash\mathrm{Can}([\![-a]\!])$
    (no hypothesis on $a$ is needed). -/)]
theorem enc_neg (a : Expr V) {T : ℕ} (hT : (enc A.toArithTemplates a).2.size ≤ T) :
    PTK.Derives (∅ : Set (Sequent V)) (3 + (Expr.neg a).opDepth * (A.d₀ + 2)) (bound A.c₀ T)
      (enc A.toArithTemplates (.neg a)).2.canSeq := by
  have hdep := depth_enc_le A a
  have hw := (enc A.toArithTemplates a).2.width_lt_size
  have key := PTK.Derives.canSeq_neg (hyps := ∅) (enc A.toArithTemplates a).2
  simp only [enc, opDepth, Nat.add_mul]
  refine key.mono_bounds (by omega) ?_
  have h2 : 4 * ((enc A.toArithTemplates a).2.size + 2) ^ 2 ≤ 36 * T ^ 2 := by
    calc 4 * ((enc A.toArithTemplates a).2.size + 2) ^ 2 ≤ 4 * (3 * T) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 36 * T ^ 2 := by ring
  exact (Nat.le_add_right _ 0).trans
    (le_bound (C := 36) (k := 2) (by omega) (by omega) (by omega) h2 (Nat.zero_le _))

@[blueprint "aux:cert-can-enc-add"
  (statement := /-- \emph{Binary sum.} Let $T\ge1$ bound the sizes of $[\![a]\!]$ and
    $[\![b]\!]$, and let the canonicality sequents of $[\![a]\!]$, $[\![b]\!]$ have
    derivations of depth $3+\mathrm{od}(\cdot)(d_0+2)$ and size $\le T$. Then
    $\mathsf{PTK}[3+\mathrm{od}(a+b)(d_0+2),\ \beta(c_0,T)]\vdash\mathrm{Can}([\![a+b]\!])$. -/)]
theorem enc_add (a b : Expr V) {T : ℕ} (hT1 : 1 ≤ T)
    (hTa : (enc A.toArithTemplates a).2.size ≤ T) (hTb : (enc A.toArithTemplates b).2.size ≤ T)
    (ha : PTK.Derives (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates a).2.canSeq)
    (hb : PTK.Derives (∅ : Set (Sequent V)) (3 + b.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates b).2.canSeq) :
    PTK.Derives (∅ : Set (Sequent V)) (3 + (Expr.add a b).opDepth * (A.d₀ + 2))
      (bound A.c₀ T) (enc A.toArithTemplates (.add a b)).2.canSeq := by
  have hda := depth_enc_le A a
  have hdb := depth_enc_le A b
  have hwa : 1 ≤ (enc A.toArithTemplates a).1 := by
    rw [enc_width]
    exact one_le_width a
  have hWa := (enc A.toArithTemplates a).2.width_lt_size
  have hWb := (enc A.toArithTemplates b).2.width_lt_size
  have hmula := Nat.mul_le_mul_right (A.d₀ + 2) (le_max_left a.opDepth b.opDepth)
  have hmulb := Nat.mul_le_mul_right (A.d₀ + 2) (le_max_right a.opDepth b.opDepth)
  have key := A.derives_canSeq_addPad (hyps := ∅) (le_max_of_le_left hwa)
    (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2 (M := T)
    (e := 3 + max a.opDepth b.opDepth * (A.d₀ + 2))
    (D := 3 + (max a.opDepth b.opDepth + 1) * (A.d₀ + 2)) hTa hTb (by omega) (by omega)
    (by omega) (by rw [Nat.add_mul]; omega)
    (ha.mono_bounds (by rw [Nat.add_mul]; omega) le_rfl)
    (hb.mono_bounds (by rw [Nat.add_mul]; omega) le_rfl)
  simp only [enc, opDepth]
  refine key.mono_bounds le_rfl ?_
  have hW : max (enc A.toArithTemplates a).1 (enc A.toArithTemplates b).1 ≤ T :=
    max_le (by omega) (by omega)
  refine le_bound (C := 8) (k := 1) hT1 (by omega) (by omega) (by rw [Nat.pow_one]; omega) ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)

@[blueprint "aux:cert-can-enc-mul"
  (statement := /-- \emph{Binary product.} Under the hypotheses of the lemma on binary sums:
    $\mathsf{PTK}[3+\mathrm{od}(a\cdot b)(d_0+2),\ \beta(c_0,T)]\vdash
    \mathrm{Can}([\![a\cdot b]\!])$. -/)]
theorem enc_mul (a b : Expr V) {T : ℕ} (hT1 : 1 ≤ T)
    (hTa : (enc A.toArithTemplates a).2.size ≤ T) (hTb : (enc A.toArithTemplates b).2.size ≤ T)
    (ha : PTK.Derives (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates a).2.canSeq)
    (hb : PTK.Derives (∅ : Set (Sequent V)) (3 + b.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates b).2.canSeq) :
    PTK.Derives (∅ : Set (Sequent V)) (3 + (Expr.mul a b).opDepth * (A.d₀ + 2))
      (bound A.c₀ T) (enc A.toArithTemplates (.mul a b)).2.canSeq := by
  have hda := depth_enc_le A a
  have hdb := depth_enc_le A b
  have hwa : 1 ≤ (enc A.toArithTemplates a).1 := by
    rw [enc_width]
    exact one_le_width a
  have hWa := (enc A.toArithTemplates a).2.width_lt_size
  have hWb := (enc A.toArithTemplates b).2.width_lt_size
  have hmula := Nat.mul_le_mul_right (A.d₀ + 2) (le_max_left a.opDepth b.opDepth)
  have hmulb := Nat.mul_le_mul_right (A.d₀ + 2) (le_max_right a.opDepth b.opDepth)
  have key := A.derives_canSeq_mulPad (hyps := ∅) (le_max_of_le_left hwa)
    (enc A.toArithTemplates a).2 (enc A.toArithTemplates b).2 (M := T)
    (e := 3 + max a.opDepth b.opDepth * (A.d₀ + 2))
    (D := 3 + (max a.opDepth b.opDepth + 1) * (A.d₀ + 2)) hTa hTb (by omega) (by omega)
    (by omega) (by rw [Nat.add_mul]; omega)
    (ha.mono_bounds (by rw [Nat.add_mul]; omega) le_rfl)
    (hb.mono_bounds (by rw [Nat.add_mul]; omega) le_rfl)
  simp only [enc, opDepth]
  refine key.mono_bounds le_rfl ?_
  have hW : max (enc A.toArithTemplates a).1 (enc A.toArithTemplates b).1 ≤ T :=
    max_le (by omega) (by omega)
  refine le_bound (C := 8) (k := 1) hT1 (by omega) (by omega) (by rw [Nat.pow_one]; omega) ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)

@[blueprint "aux:cert-can-resize-enclist"
  (statement := /-- \emph{The operands of an iterated operation.} Let $e_1,\dots,e_m$ be
    expressions whose encodings have size $\le T$ ($T\ge1$) and whose canonicality sequents
    have derivations of depth $3+\mathrm{od}(e_i)(d_0+2)$ and size $\le T$, and let $W$ be
    the common width of the encodings. Then $1\le W\le T$, and each operand
    $\mathrm{pad}_W[\![e_i]\!]$ has size $\le2T$, depth $\le3+c\,(d_0+2)$ and a derivation of
    its canonicality sequent of depth $3+(c+1)(d_0+2)$ and size $\le4T$, where
    $c=\max_i\mathrm{od}(e_i)$. -/)]
theorem resize_encList (es : List (Expr V)) {T : ℕ} (hT1 : 1 ≤ T)
    (hT : ∀ e ∈ es, (enc A.toArithTemplates e).2.size ≤ T)
    (h : ∀ e ∈ es, PTK.Derives (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates e).2.canSeq) :
    1 ≤ maxWidth (encList A.toArithTemplates es) ∧
      maxWidth (encList A.toArithTemplates es) ≤ T ∧
      ∀ x ∈ encList A.toArithTemplates es,
        (resize x.2 (maxWidth (encList A.toArithTemplates es))).size ≤ 2 * T ∧
        (resize x.2 (maxWidth (encList A.toArithTemplates es))).depth ≤
          3 + opDepthList es * (A.d₀ + 2) ∧
        PTK.Derives (∅ : Set (Sequent V)) (3 + (opDepthList es + 1) * (A.d₀ + 2)) (4 * T)
          (resize x.2 (maxWidth (encList A.toArithTemplates es))).canSeq := by
  obtain ⟨hW1, hWle, hWT⟩ := maxWidth_bounds (encList A.toArithTemplates es)
  have hWT' : maxWidth (encList A.toArithTemplates es) ≤ T := by
    refine hWT T hT1 fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := mem_encList _ hx
    have := (enc A.toArithTemplates e).2.width_lt_size
    have := hT e he
    omega
  refine ⟨hW1, hWT', fun x hx => ?_⟩
  have hxw := hWle x hx
  obtain ⟨e, he, rfl⟩ := mem_encList _ hx
  have hdep := depth_enc_le A e
  have hmul := Nat.mul_le_mul_right (A.d₀ + 2) (opDepthList_le_iff.1 le_rfl e he)
  have hsz := hT e he
  have h1 := (enc A.toArithTemplates e).2.size_pad hxw
  have h2 := (enc A.toArithTemplates e).2.depth_pad_le hxw
  rw [resize_of_le _ hxw]
  refine ⟨by omega, by omega, ?_⟩
  refine (((h e he).mono_bounds (d' := 3 + (opDepthList es + 1) * (A.d₀ + 2))
    (by rw [Nat.add_mul]; omega) le_rfl).canSeq_pad hxw (by omega)).mono_bounds le_rfl ?_
  omega

@[blueprint "aux:cert-can-enc-sum"
  (statement := /-- \emph{Iterated sum.} Let $T\ge1$ bound the number $m$ of the expressions
    $e_1,\dots,e_m$ and the sizes of their encodings, and let the canonicality sequents of the
    $[\![e_i]\!]$ have derivations of depth $3+\mathrm{od}(e_i)(d_0+2)$ and size $\le T$. Then
    $\mathsf{PTK}[3+\mathrm{od}(\sum\mathbf e)(d_0+2),\ \beta(c_0,T)]\vdash
    \mathrm{Can}([\![\sum(e_1,\dots,e_m)]\!])$. -/)]
theorem enc_sum (es : List (Expr V)) {T : ℕ} (hT1 : 1 ≤ T) (hlen : es.length ≤ T)
    (hT : ∀ e ∈ es, (enc A.toArithTemplates e).2.size ≤ T)
    (h : ∀ e ∈ es, PTK.Derives (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates e).2.canSeq) :
    PTK.Derives (∅ : Set (Sequent V)) (3 + (Expr.sum es).opDepth * (A.d₀ + 2))
      (bound A.c₀ T) (enc A.toArithTemplates (.sum es)).2.canSeq := by
  obtain ⟨hW1, hWT, hres⟩ := resize_encList A es hT1 hT h
  have hm : (encList A.toArithTemplates es).length ≤ T := by
    rw [length_encList]
    exact hlen
  have key := A.derives_canSeq_sumOf (hyps := ∅) hW1
    (fun t : Fin (encList A.toArithTemplates es).length =>
      resize ((encList A.toArithTemplates es).get t).2 (maxWidth (encList A.toArithTemplates es)))
    (M := 2 * T) (e := 3 + opDepthList es * (A.d₀ + 2))
    (D := 3 + (opDepthList es + 1) * (A.d₀ + 2)) (t := fun _ => 4 * T)
    (fun i => (hres _ (List.get_mem _ i)).1) (by omega)
    (fun i => (hres _ (List.get_mem _ i)).2.1) (by rw [Nat.add_mul]; omega)
    (fun i => (hres _ (List.get_mem _ i)).2.2)
  simp only [enc, opDepth]
  refine key.mono_bounds le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine le_bound (C := 4) (k := 2) hT1 (by omega) (by omega) ?_ ?_
  · calc (encList A.toArithTemplates es).length * (4 * T) ≤ T * (4 * T) :=
          Nat.mul_le_mul_right _ hm
      _ = 4 * T ^ 2 := by ring
  · exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

@[blueprint "aux:cert-can-enc-prod"
  (statement := /-- \emph{Iterated product.} Under the hypotheses of the lemma on iterated
    sums: $\mathsf{PTK}[3+\mathrm{od}(\prod\mathbf e)(d_0+2),\ \beta(c_0,T)]\vdash
    \mathrm{Can}([\![\prod(e_1,\dots,e_m)]\!])$. -/)]
theorem enc_prod (es : List (Expr V)) {T : ℕ} (hT1 : 1 ≤ T) (hlen : es.length ≤ T)
    (hT : ∀ e ∈ es, (enc A.toArithTemplates e).2.size ≤ T)
    (h : ∀ e ∈ es, PTK.Derives (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates e).2.canSeq) :
    PTK.Derives (∅ : Set (Sequent V)) (3 + (Expr.prod es).opDepth * (A.d₀ + 2))
      (bound A.c₀ T) (enc A.toArithTemplates (.prod es)).2.canSeq := by
  obtain ⟨hW1, hWT, hres⟩ := resize_encList A es hT1 hT h
  have hm : (encList A.toArithTemplates es).length ≤ T := by
    rw [length_encList]
    exact hlen
  have key := A.derives_canSeq_prodOf (hyps := ∅) hW1
    (fun t : Fin (encList A.toArithTemplates es).length =>
      resize ((encList A.toArithTemplates es).get t).2 (maxWidth (encList A.toArithTemplates es)))
    (M := 2 * T) (e := 3 + opDepthList es * (A.d₀ + 2))
    (D := 3 + (opDepthList es + 1) * (A.d₀ + 2)) (t := fun _ => 4 * T)
    (fun i => (hres _ (List.get_mem _ i)).1) (by omega)
    (fun i => (hres _ (List.get_mem _ i)).2.1) (by rw [Nat.add_mul]; omega)
    (fun i => (hres _ (List.get_mem _ i)).2.2)
  simp only [enc, opDepth]
  refine key.mono_bounds le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine le_bound (C := 4) (k := 2) hT1 (by omega) (by omega) ?_ ?_
  · calc (encList A.toArithTemplates es).length * (4 * T) ≤ T * (4 * T) :=
          Nat.mul_le_mul_right _ hm
      _ = 4 * T ^ 2 := by ring
  · exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-! ### The induction -/

@[blueprint "aux:cert-can-step"
  (statement := /-- \emph{One step.} Let $e$ be an expression and $T\ge|e|$ such that the
    encoding of every expression $a$ with $|a|\le|e|$ and $\mathrm{od}(a)\le\mathrm{od}(e)$
    has size $\le T$, and such that for every $a$ with $|a|\le|e|$ and
    $\mathrm{od}(a)<\mathrm{od}(e)$:
    $\mathsf{PTK}[3+\mathrm{od}(a)(d_0+2),\ T]\vdash\mathrm{Can}([\![a]\!])$. Then
    $\mathsf{PTK}[3+\mathrm{od}(e)(d_0+2),\ \beta(c_0,T)]\vdash\mathrm{Can}([\![e]\!])$. -/)]
theorem step (e : Expr V) {T : ℕ} (hS : e.size ≤ T)
    (hsz : ∀ a : Expr V, a.size ≤ e.size → a.opDepth ≤ e.opDepth →
      (enc A.toArithTemplates a).2.size ≤ T)
    (ih : ∀ a : Expr V, a.size ≤ e.size → a.opDepth < e.opDepth →
      PTK.Derives (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
        (enc A.toArithTemplates a).2.canSeq) :
    PTK.Derives (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2)) (bound A.c₀ T)
      (enc A.toArithTemplates e).2.canSeq := by
  have hT1 : 1 ≤ T := (Expr.size_pos e).trans_le hS
  cases e with
  | const c => exact enc_leaf A _ rfl hS (hsz _ le_rfl le_rfl)
  | tab xs f => exact enc_leaf A _ rfl hS (hsz _ le_rfl le_rfl)
  | neg a => exact enc_neg A a (hsz a (by simp [Expr.size]) (by simp [opDepth]))
  | add a b =>
    have h1 : a.size ≤ (Expr.add a b).size := by simp only [Expr.size]; omega
    have h2 : b.size ≤ (Expr.add a b).size := by simp only [Expr.size]; omega
    have h3 : a.opDepth < (Expr.add a b).opDepth := by simp only [opDepth]; omega
    have h4 : b.opDepth < (Expr.add a b).opDepth := by simp only [opDepth]; omega
    exact enc_add A a b hT1 (hsz a h1 h3.le) (hsz b h2 h4.le) (ih a h1 h3) (ih b h2 h4)
  | mul a b =>
    have h1 : a.size ≤ (Expr.mul a b).size := by simp only [Expr.size]; omega
    have h2 : b.size ≤ (Expr.mul a b).size := by simp only [Expr.size]; omega
    have h3 : a.opDepth < (Expr.mul a b).opDepth := by simp only [opDepth]; omega
    have h4 : b.opDepth < (Expr.mul a b).opDepth := by simp only [opDepth]; omega
    exact enc_mul A a b hT1 (hsz a h1 h3.le) (hsz b h2 h4.le) (ih a h1 h3) (ih b h2 h4)
  | sum es =>
    have h1 : ∀ e ∈ es, e.size ≤ (Expr.sum es).size := fun e he => by
      have := Expr.size_le_sizeList he
      simp only [Expr.size]
      omega
    have h2 : ∀ e ∈ es, e.opDepth < (Expr.sum es).opDepth := fun e he => by
      have := opDepthList_le_iff.1 le_rfl e he
      simp only [opDepth]
      omega
    have h3 : es.length ≤ T := by
      have := Expr.length_le_sizeList es
      simp only [Expr.size] at hS
      omega
    exact enc_sum A es hT1 h3 (fun e he => hsz e (h1 e he) (h2 e he).le)
      fun e he => ih e (h1 e he) (h2 e he)
  | prod es =>
    have h1 : ∀ e ∈ es, e.size ≤ (Expr.prod es).size := fun e he => by
      have := Expr.size_le_sizeList he
      simp only [Expr.size]
      omega
    have h2 : ∀ e ∈ es, e.opDepth < (Expr.prod es).opDepth := fun e he => by
      have := opDepthList_le_iff.1 le_rfl e he
      simp only [opDepth]
      omega
    have h3 : es.length ≤ T := by
      have := Expr.length_le_sizeList es
      simp only [Expr.size] at hS
      omega
    exact enc_prod A es hT1 h3 (fun e he => hsz e (h1 e he) (h2 e he).le)
      fun e he => ih e (h1 e he) (h2 e he)

@[blueprint "aux:cert-can-exists-bound-of-lt"
  (statement := /-- \emph{From operation depth $<c$ to operation depth $\le c$.} Suppose that
    for some $K'$ every expression $a$ of operation depth $<c$ satisfies
    $\mathsf{PTK}[3+\mathrm{od}(a)(d_0+2),\ K'|a|^{K'}]\vdash\mathrm{Can}([\![a]\!])$. Then
    there is $K$ such that every expression $e$ of operation depth $\le c$ satisfies
    $\mathsf{PTK}[3+\mathrm{od}(e)(d_0+2),\ K|e|^{K}]\vdash\mathrm{Can}([\![e]\!])$. With
    $K_s$ the constant of the size bound of the encodings and $Q=\max(K',K_s,1)$, one may
    take $K=\max\bigl((2848+c_02^{c_0+1})Q^{c_0+7},\ Q(c_0+7)\bigr)$. -/)]
theorem exists_bound_of_lt (c K' : ℕ)
    (ih : ∀ (V : Type u) (a : Expr V), a.opDepth < c →
      PTK.Derives (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) (K' * a.size ^ K')
        (enc A.toArithTemplates a).2.canSeq) :
    ∃ K : ℕ, ∀ (V : Type u) (e : Expr V), e.opDepth ≤ c →
      PTK.Derives (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2)) (K * e.size ^ K)
        (enc A.toArithTemplates e).2.canSeq := by
  obtain ⟨Ks, hKs⟩ := size_enc_le A c
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (max K' Ks) 1 := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ le_max_right _ _
  have hK'Q : K' ≤ Q := hQ ▸ le_max_of_le_left (le_max_left _ _)
  have hKsQ : Ks ≤ Q := hQ ▸ le_max_of_le_left (le_max_right _ _)
  refine ⟨max ((2848 + A.c₀ * 2 ^ (A.c₀ + 1)) * Q ^ (A.c₀ + 7)) (Q * (A.c₀ + 7)),
    fun V e he => ?_⟩
  have hS1 : 1 ≤ e.size := Expr.size_pos e
  have hS : e.size ≤ Q * e.size ^ Q := by
    calc e.size = 1 * e.size ^ 1 := by simp
      _ ≤ Q * e.size ^ Q := poly_mono hQ1 le_rfl hS1
  refine (step A e hS
    (fun a has hao => (hKs V a (hao.trans he)).trans (poly_mono hKsQ has hS1))
    (fun a has hao => (ih V a (lt_of_lt_of_le hao he)).mono_bounds le_rfl
      (poly_mono hK'Q has hS1))).mono_bounds le_rfl ?_
  rw [bound, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hS1 (le_max_right _ _))

@[blueprint "aux:cert-can-exists-bound"
  (statement := /-- \emph{Canonicality of the encodings, with the depth of the expression.}
    For every arithmetic package and every $c$ there is $K$ such that every expression $e$ of
    operation depth $\le c$ satisfies
    $\mathsf{PTK}[3+\mathrm{od}(e)(d_0+2),\ K|e|^{K}]\vdash\mathrm{Can}([\![e]\!])$. -/)]
theorem exists_bound (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (e : Expr V), e.opDepth ≤ c →
    PTK.Derives (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2)) (K * e.size ^ K)
      (enc A.toArithTemplates e).2.canSeq := by
  induction c with
  | zero => exact exists_bound_of_lt A 0 0 fun V a ha => absurd ha (Nat.not_lt_zero _)
  | succ c ih =>
    obtain ⟨K', hK'⟩ := ih
    exact exists_bound_of_lt A (c + 1) K' fun V a ha => hK' V a (Nat.lt_succ_iff.1 ha)

end Can

variable {V : Type u}

variable (A : ArithPackage)

/-- I2 for encodings: every encoding is PTK-provably canonical. -/
@[blueprint "lem:cert-enc-can"
  (statement := /-- For every arithmetic package and every $c$ there is $K$ such that for
    every expression $e$ of operation depth $\le c$ the canonicality sequent of $[\![e]\!]$
    has a PTK derivation without hypotheses of depth $\le D(d_0,c)$ and size
    $\le K\,|e|^K$. (Paper, Lemma \texttt{lem:canonical}: ``composing these leaf certificates
    and the output canonicality implications proves $\mathrm{Can}$ for every integer
    expression used by the compiler''.) -/)]
theorem derives_canSeq_enc (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (e : Expr V), e.opDepth ≤ c →
    PTK.Derives (∅ : Set (Sequent V)) (compileDepth A.d₀ c) (K * e.size ^ K)
      (enc A.toArithTemplates e).2.canSeq := by
  /-- Step 1 (the induction). The sharper statement with the depth
  $3+\mathrm{od}(e)(d_0+2)$ in place of $D(d_0,c)$ is proved by induction on $c$
  (\texttt{Can.exists\_bound}). In the induction step, $T=Q\,|e|^Q$ is a common bound for
  the sizes of the encodings of $e$ and of its arguments (\texttt{size\_enc\_le}) and for the
  derivations given by the induction hypothesis, and the seven constructors are treated with
  a derivation of size $(2848+c_02^{c_0+1})\,T^{c_0+7}$ (\texttt{Can.step}). -/
  obtain ⟨K, hK⟩ := Can.exists_bound A c
  /-- Step 2 (the constructors). A constant or a table term: the canonicality sequent is
  valid (\texttt{val\_enc}) and has only the variables of the table, so the small-tautology
  lemma gives a derivation of size $2^q\cdot89\,N^5(q+1)$ with $2^q\le|e|$ and no new depth.
  $-a$: $\mathsf{Neg}(x)$ is canonical for every $x$, by disjunction elimination and
  conjunction left. $a+b$, $a\cdot b$, $\sum$, $\prod$: the canonicality law of the package
  is instantiated at the padded encodings of the arguments
  (\texttt{Law.Derivable.assign\_chain}: the substitution adds the depth of the operands to
  $d_0$ and multiplies the size $c_0(m+W)^{c_0}$ of the law by the size of an operand); its
  hypotheses $\mathrm{Can}(\mathrm{pad}\,x)$ follow from $\mathrm{Can}(x)$ by one structural
  step and are discharged by chaining with the induction hypotheses. -/
  refine ⟨K, fun V e he => (hK V e he).mono_bounds ?_ le_rfl⟩
  /-- Step 3 (the depth). $3+\mathrm{od}(e)(d_0+2)\le3+c\,(d_0+2)\le(c+2)(d_0+2)+8$. -/
  have h := Nat.mul_le_mul_right (A.d₀ + 2) he
  rw [compileDepth, Nat.add_mul]
  omega

end Cert

end TC0SubExp
