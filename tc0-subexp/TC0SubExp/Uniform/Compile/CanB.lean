import TC0SubExp.Uniform.Compile.CanA

/-!
# The canonical encodings of the compile layer as packs, part B (stage U4, part Q2)

The second half of the twin of `TC0SubExp/Cert/Compile/Can.lean` (the first half is
`CanA.lean`): the statements per constructor of an expression, the step and the induction on
the operation depth. The recursion over expressions is a generator on first-order expressions
(`FExpr V`) by recursion on a depth bound `k` (`Cert.Can.canGen A k`), with the encodings at
depth `k` for the templates of the package (`Cert.encNT`); the library statements about
`Cert.Expr` are recovered through the first-order form `CertFO.ofExpr`.
-/

namespace TC0SubExp

universe u v

open Formula Cert ArithImpl

/-! ### One statement per constructor -/

namespace Cert

namespace Can

open CertFO PTK _root_.TC0SubExp.Cert.Expr

variable {V : Type u}

/-- The variables of a leaf for the small-tautology generator: the variables of a full table
without repetitions (nothing for a constant, and nothing for a table that is not full: the
generator must stay polynomial on every input, and the statements assume full tables). -/
@[blueprint "uni:can-leaf-vars"
  (statement := /-- The variables of a leaf: for a table term on $x_1,\dots,x_q$ with exactly
    $2^q$ values, the list $x_1,\dots,x_q$ without repetitions; otherwise the empty list. -/)]
def leafVars [DecidableEq V] : FExpr V → List V
  | .tab xs vals => if vals.length = 2 ^ xs.length then nubL xs else []
  | _ => []

theorem nodup_leafVars [DecidableEq V] (e : FExpr V) : (leafVars e).Nodup := by
  cases e with
  | tab xs vals =>
    simp only [leafVars]
    split_ifs
    · exact nodup_nubL xs
    · exact List.nodup_nil
  | _ => exact List.nodup_nil

/-- The leaves: the variables of the canonicality sequent lie in `leafVars e`, and
`2 ^ |leafVars e| ≤ |e|`. -/
theorem leafVars_spec [DecidableEq V] (T : ArithTemplates) (e : FExpr V) (he : e.opDepth = 0)
    (hf : e.full = true) :
    2 ^ (leafVars e).length ≤ e.size ∧ (enc T e.toExpr).2.sign.vars ⊆ leafVars e ∧
      ∀ i, ((enc T e.toExpr).2.mag i).vars ⊆ leafVars e := by
  cases e with
  | const c =>
    refine ⟨by simp [leafVars, FExpr.size], ?_, fun i => ?_⟩
    · simp only [FExpr.toExpr, enc, Interface.const]
      split_ifs <;> simp
    · simp only [FExpr.toExpr, enc, Interface.const]
      split_ifs <;> simp
  | tab xs vals =>
    have hv : vals.length = 2 ^ xs.length := by simpa [FExpr.full] using hf
    have hl : leafVars (FExpr.tab xs vals) = nubL xs := by simp [leafVars, hv]
    rw [hl]
    refine ⟨?_, List.Subset.trans (vars_tabBit xs _) (subset_nubL xs),
      fun i => List.Subset.trans (vars_tabBit xs _) (subset_nubL xs)⟩
    calc 2 ^ (nubL xs).length ≤ 2 ^ xs.length :=
          Nat.pow_le_pow_right (by norm_num) (length_nubL_le xs)
      _ ≤ _ := by
          rw [FExpr.size]
          exact Nat.le_mul_of_pos_right _ (by omega)
  | neg a => simp [FExpr.opDepth] at he
  | add a b => simp [FExpr.opDepth] at he
  | mul a b => simp [FExpr.opDepth] at he
  | sum es => simp [FExpr.opDepth] at he
  | prod es => simp [FExpr.opDepth] at he

/-- Pack of `Cert.Can.enc_leaf`, for a first-order leaf with a full table: the flat
small-tautology generator on `leafVars e` at the encoding `encNT T 0 e`. -/
@[blueprint "uni:can-enc-leaf-pack"
  (statement := /-- \emph{Leaves, as a generator.} Let $e$ be a first-order constant or a
    table term with a full table, and $T\ge|e|$ a bound on the size of $[\![e]\!]$. The flat
    small-tautology generator on the variables of $e$ without repetitions realizes
    $\mathsf{PTK}[3,\ \beta(c_0,T)]\vdash\mathrm{Can}([\![e]\!])$. -/)]
def encLeaf.pack [DecidableEq V] (A : ArithPackage) (e : FExpr V) :
    {ρ : Derivation V // ∀ {T : ℕ}, e.opDepth = 0 → e.full = true → e.size ≤ T →
      (enc A.toArithTemplates e.toExpr).2.size ≤ T →
      PTK.Realizes ρ (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2)) (bound A.c₀ T)
        (enc A.toArithTemplates e.toExpr).2.canSeq} :=
  ⟨canSeqOfIsCanFlat.gen (leafVars e) (encNT A.toArithTemplates 0 e).2,
    fun {T} he hf hS hT => by
    rw [encNT_eq _ 0 e (by omega)]
    have hS' : e.toExpr.size ≤ T := by rwa [FExpr.size_toExpr]
    have hT1 : 1 ≤ T := (Expr.size_pos e.toExpr).trans_le hS'
    have hdep := depth_enc_le A e.toExpr
    rw [FExpr.opDepth_toExpr, he] at hdep
    have hcan : ∀ σ : V → Bool, (enc A.toArithTemplates e.toExpr).2.IsCan σ := fun σ =>
      (val_enc A σ e.toExpr).2
    obtain ⟨hq, hs, hm⟩ := leafVars_spec A.toArithTemplates e he hf
    have key := PTK.Realizes.canSeq_of_isCan_flat (hyps := ∅) _ (nodup_leafVars e) hs hm hcan
    refine key.mono_bounds (by rw [he]; omega) ?_
    have hq1 : (leafVars e).length + 1 ≤ T := (Nat.lt_two_pow_self).trans_le (hq.trans hS)
    have h5 : ((enc A.toArithTemplates e.toExpr).2.size + 1) ^ 5 ≤ 32 * T ^ 5 := by
      calc ((enc A.toArithTemplates e.toExpr).2.size + 1) ^ 5 ≤ (2 * T) ^ 5 :=
            Nat.pow_le_pow_left (by omega) 5
        _ = 32 * T ^ 5 := by ring
    have h7 : 2 ^ (leafVars e).length * (89 * ((enc A.toArithTemplates e.toExpr).2.size + 1) ^ 5 *
        ((leafVars e).length + 1)) ≤ 2848 * T ^ 7 := by
      calc 2 ^ (leafVars e).length *
            (89 * ((enc A.toArithTemplates e.toExpr).2.size + 1) ^ 5 * ((leafVars e).length + 1))
          ≤ T * (89 * (32 * T ^ 5) * T) :=
            Nat.mul_le_mul (hq.trans hS) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) hq1)
        _ = 2848 * T ^ 7 := by ring
    exact (Nat.le_add_right _ 0).trans (le_bound hT1 le_rfl le_rfl h7 (Nat.zero_le _))⟩

/-- The generator of `encLeaf.pack`. -/
def encLeaf.gen [DecidableEq V] (A : ArithPackage) (e : FExpr V) : Derivation V :=
  (encLeaf.pack A e).1

theorem Realizes.enc_leaf [DecidableEq V] (A : ArithPackage) (e : FExpr V) (he : e.opDepth = 0)
    (hf : e.full = true) {T : ℕ} (hS : e.size ≤ T)
    (hT : (enc A.toArithTemplates e.toExpr).2.size ≤ T) :
    PTK.Realizes (encLeaf.gen A e) (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2))
      (bound A.c₀ T) (enc A.toArithTemplates e.toExpr).2.canSeq :=
  (encLeaf.pack A e).2 he hf hS hT

/-- `Cert.Can.enc_leaf`, recovered through the first-order form `ofExpr` (full by
construction). -/
example {V : Type u} (A : ArithPackage) : type_of% (@enc_leaf.{u} V A) := by
  intro e he T hS hT
  classical
  have h := Realizes.enc_leaf A (ofExpr e) (by rw [opDepth_ofExpr, he]) (FExpr.full_ofExpr e)
    (T := T) (by rwa [size_ofExpr]) (by rwa [enc_toExpr_ofExpr])
  rw [enc_toExpr_ofExpr, opDepth_ofExpr] at h
  exact h.derives

/-- `Cert.Can.enc_neg` with the generator named (`canSeqNeg.gen` at the encoding of `a`). -/
@[blueprint "uni:can-enc-neg"
  (statement := /-- \emph{Negation, with a generator.} If $[\![a]\!]$ has size $\le T$, the
    generator of the canonicality of $\mathsf{Neg}$ at $[\![a]\!]$ realizes
    $\mathsf{PTK}[3+\mathrm{od}(-a)(d_0+2),\ \beta(c_0,T)]\vdash\mathrm{Can}([\![-a]\!])$. -/)]
theorem Realizes.enc_neg [DecidableEq V] (A : ArithPackage) (a : Expr V) {T : ℕ}
    (hT : (enc A.toArithTemplates a).2.size ≤ T) :
    PTK.Realizes (canSeqNeg.gen (enc A.toArithTemplates a).2) (∅ : Set (Sequent V))
      (3 + (Expr.neg a).opDepth * (A.d₀ + 2)) (bound A.c₀ T)
      (enc A.toArithTemplates (.neg a)).2.canSeq := by
  have hdep := depth_enc_le A a
  have hw := (enc A.toArithTemplates a).2.width_lt_size
  have key := PTK.Realizes.canSeq_neg (hyps := ∅) (enc A.toArithTemplates a).2
  simp only [enc, opDepth, Nat.add_mul]
  refine key.mono_bounds (by omega) ?_
  have h2 : 4 * ((enc A.toArithTemplates a).2.size + 2) ^ 2 ≤ 36 * T ^ 2 := by
    calc 4 * ((enc A.toArithTemplates a).2.size + 2) ^ 2 ≤ 4 * (3 * T) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 36 * T ^ 2 := by ring
  exact (Nat.le_add_right _ 0).trans
    (le_bound (C := 36) (k := 2) (by omega) (by omega) (by omega) h2 (Nat.zero_le _))

example {V : Type u} (A : ArithPackage) : type_of% (@enc_neg.{u} V A) := by
  intro a T hT
  classical
  exact (Realizes.enc_neg A a hT).derives

/-- `Cert.Can.enc_add` with the generator named (`addPadCan.gen` at the encodings). -/
@[blueprint "uni:can-enc-add"
  (statement := /-- \emph{Binary sum, with a generator.} Under the hypotheses of the library
    statement, with $\pi_a,\pi_b$ realizing the canonicality of $[\![a]\!]$, $[\![b]\!]$: the
    generator of the canonicality of $\mathsf{Add}$ of two widths at the encodings realizes
    $\mathsf{PTK}[3+\mathrm{od}(a+b)(d_0+2),\ \beta(c_0,T)]\vdash\mathrm{Can}([\![a+b]\!])$. -/)]
theorem Realizes.enc_add (A : ArithPackageGen) (a b : Expr V) {T : ℕ} {πa πb : Derivation V}
    (hT1 : 1 ≤ T) (hTa : (enc A.toArithTemplates a).2.size ≤ T)
    (hTb : (enc A.toArithTemplates b).2.size ≤ T)
    (ha : PTK.Realizes πa (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates a).2.canSeq)
    (hb : PTK.Realizes πb (∅ : Set (Sequent V)) (3 + b.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates b).2.canSeq) :
    PTK.Realizes (ArithPackageGen.addPadCan.gen A (enc A.toArithTemplates a).2
        (enc A.toArithTemplates b).2 πa πb) (∅ : Set (Sequent V))
      (3 + (Expr.add a b).opDepth * (A.d₀ + 2)) (bound A.c₀ T)
      (enc A.toArithTemplates (.add a b)).2.canSeq := by
  have hda := depth_enc_le A.toArithPackage a
  have hdb := depth_enc_le A.toArithPackage b
  have hwa : 1 ≤ (enc A.toArithTemplates a).1 := by
    rw [enc_width]
    exact one_le_width a
  have hWa := (enc A.toArithTemplates a).2.width_lt_size
  have hWb := (enc A.toArithTemplates b).2.width_lt_size
  have hmula := Nat.mul_le_mul_right (A.d₀ + 2) (le_max_left a.opDepth b.opDepth)
  have hmulb := Nat.mul_le_mul_right (A.d₀ + 2) (le_max_right a.opDepth b.opDepth)
  have key := ArithPackageGen.Realizes.canSeq_addPad A (hyps := ∅) (le_max_of_le_left hwa)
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

example {V : Type u} (A : ArithPackageGen) : type_of% (@enc_add.{u} V A.toArithPackage) := by
  intro a b T hT1 hTa hTb ha hb
  classical
  obtain ⟨πa, hπa⟩ := ha.exists_realizes
  obtain ⟨πb, hπb⟩ := hb.exists_realizes
  exact (Realizes.enc_add A a b hT1 hTa hTb hπa hπb).derives

/-- `Cert.Can.enc_mul` with the generator named (`mulPadCan.gen` at the encodings). -/
@[blueprint "uni:can-enc-mul"
  (statement := /-- \emph{Binary product, with a generator.} As for binary sums: the generator
    of the canonicality of $\mathsf{Mul}$ of two widths at the encodings realizes
    $\mathsf{PTK}[3+\mathrm{od}(a\cdot b)(d_0+2),\ \beta(c_0,T)]\vdash
    \mathrm{Can}([\![a\cdot b]\!])$. -/)]
theorem Realizes.enc_mul (A : ArithPackageGen) (a b : Expr V) {T : ℕ} {πa πb : Derivation V}
    (hT1 : 1 ≤ T) (hTa : (enc A.toArithTemplates a).2.size ≤ T)
    (hTb : (enc A.toArithTemplates b).2.size ≤ T)
    (ha : PTK.Realizes πa (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates a).2.canSeq)
    (hb : PTK.Realizes πb (∅ : Set (Sequent V)) (3 + b.opDepth * (A.d₀ + 2)) T
      (enc A.toArithTemplates b).2.canSeq) :
    PTK.Realizes (ArithPackageGen.mulPadCan.gen A (enc A.toArithTemplates a).2
        (enc A.toArithTemplates b).2 πa πb) (∅ : Set (Sequent V))
      (3 + (Expr.mul a b).opDepth * (A.d₀ + 2)) (bound A.c₀ T)
      (enc A.toArithTemplates (.mul a b)).2.canSeq := by
  have hda := depth_enc_le A.toArithPackage a
  have hdb := depth_enc_le A.toArithPackage b
  have hwa : 1 ≤ (enc A.toArithTemplates a).1 := by
    rw [enc_width]
    exact one_le_width a
  have hWa := (enc A.toArithTemplates a).2.width_lt_size
  have hWb := (enc A.toArithTemplates b).2.width_lt_size
  have hmula := Nat.mul_le_mul_right (A.d₀ + 2) (le_max_left a.opDepth b.opDepth)
  have hmulb := Nat.mul_le_mul_right (A.d₀ + 2) (le_max_right a.opDepth b.opDepth)
  have key := ArithPackageGen.Realizes.canSeq_mulPad A (hyps := ∅) (le_max_of_le_left hwa)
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

example {V : Type u} (A : ArithPackageGen) : type_of% (@enc_mul.{u} V A.toArithPackage) := by
  intro a b T hT1 hTa hTb ha hb
  classical
  obtain ⟨πa, hπa⟩ := ha.exists_realizes
  obtain ⟨πb, hπb⟩ := hb.exists_realizes
  exact (Realizes.enc_mul A a b hT1 hTa hTb hπa hπb).derives

/-- Realizers chosen for the first-order expressions with a property (for the recovery of
library statements; the choice is inside a proof). -/
theorem exists_gen_of_derives {P : FExpr V → Prop} {d s : FExpr V → ℕ}
    {S : FExpr V → Sequent V}
    (h : ∀ a, P a → PTK.Derives (∅ : Set (Sequent V)) (d a) (s a) (S a)) :
    ∃ G : FExpr V → Derivation V, ∀ a, P a →
      PTK.Realizes (G a) (∅ : Set (Sequent V)) (d a) (s a) (S a) := by
  classical
  have hex : ∀ a, ∃ π, P a → PTK.Realizes π (∅ : Set (Sequent V)) (d a) (s a) (S a) :=
    fun a => by
      by_cases ha : P a
      · obtain ⟨π, hπ⟩ := (h a ha).exists_realizes
        exact ⟨π, fun _ => hπ⟩
      · exact ⟨[], fun h' => absurd h' ha⟩
  choose G hG using hex
  exact ⟨G, hG⟩

theorem mem_ofExprList {es : List (Expr V)} {a : FExpr V} (ha : a ∈ ofExprList es) :
    ∃ e ∈ es, a = ofExpr e := by
  rw [ofExprList_eq_map] at ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  exact ⟨e, he, rfl⟩

theorem map_enc_ofExprList (T : ArithTemplates) (es : List (Expr V)) :
    (ofExprList es).map (fun a => enc T a.toExpr) = encList T es := by
  rw [ofExprList_eq_map, List.map_map, encList_eq_map]
  exact List.map_congr_left fun e _ => enc_toExpr_ofExpr T e

theorem opDepthList_ofExprList' (es : List (Expr V)) :
    FExpr.opDepthList (ofExprList es) = Expr.opDepthList es :=
  opDepthList_ofExprList fun e _ => opDepth_ofExpr e

/-- `Cert.Can.resize_encList` for first-order expressions with the realizers named: the
operands of an iterated operation, encoded by `E` (the library's encoding on the list), are
padded to the common width by `canSeqPad`. -/
@[blueprint "uni:can-resize-enclist"
  (statement := /-- \emph{The operands of an iterated operation, with generators.} Let
    $e_1,\dots,e_m$ be first-order expressions whose encodings have size $\le T$ ($T\ge1$), and
    let $\sigma(e_i)$ realize the canonicality of $[\![e_i]\!]$ with depth
    $3+\mathrm{od}(e_i)(d_0+2)$ and size $\le T$; let $W$ be the common width. Then
    $1\le W\le T$, each $\mathrm{pad}_W[\![e_i]\!]$ has size $\le2T$ and depth
    $\le3+c\,(d_0+2)$, and the padding of $\sigma(e_i)$ realizes its canonicality with depth
    $3+(c+1)(d_0+2)$ and size $\le4T$, $c=\max_i\mathrm{od}(e_i)$. -/)]
theorem Realizes.resize_encList (A : ArithPackage) (es : List (FExpr V)) {T : ℕ} (hT1 : 1 ≤ T)
    {E : FExpr V → Σ B : ℕ, Interface V B} {G : FExpr V → Derivation V}
    (hE : ∀ a ∈ es, E a = enc A.toArithTemplates a.toExpr) (hT : ∀ a ∈ es, (E a).2.size ≤ T)
    (h : ∀ a ∈ es, PTK.Realizes (G a) (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
      (E a).2.canSeq) :
    1 ≤ maxWidth (es.map E) ∧ maxWidth (es.map E) ≤ T ∧
      ∀ a ∈ es, (resize (E a).2 (maxWidth (es.map E))).size ≤ 2 * T ∧
        (resize (E a).2 (maxWidth (es.map E))).depth ≤ 3 + FExpr.opDepthList es * (A.d₀ + 2) ∧
        PTK.Realizes (canSeqPad.gen (E a).2 (maxWidth (es.map E)) (G a))
          (∅ : Set (Sequent V)) (3 + (FExpr.opDepthList es + 1) * (A.d₀ + 2)) (4 * T)
          (resize (E a).2 (maxWidth (es.map E))).canSeq := by
  obtain ⟨hW1, hWle, hWT⟩ := maxWidth_bounds (es.map E)
  have hWT' : maxWidth (es.map E) ≤ T := by
    refine hWT T hT1 fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := (E a).2.width_lt_size
    have := hT a ha
    omega
  refine ⟨hW1, hWT', fun a ha => ?_⟩
  have hxw := hWle (E a) (List.mem_map_of_mem ha)
  have hdep : (E a).2.depth ≤ 3 + a.opDepth * (A.d₀ + 2) := by
    rw [hE a ha, ← FExpr.opDepth_toExpr]
    exact depth_enc_le A a.toExpr
  have hmul := Nat.mul_le_mul_right (A.d₀ + 2) (FExpr.opDepth_le_of_mem ha)
  have hsz := hT a ha
  have h1 := (E a).2.size_pad hxw
  have h2 := (E a).2.depth_pad_le hxw
  rw [resize_of_le _ hxw]
  refine ⟨by omega, by omega, ?_⟩
  refine (((h a ha).mono_bounds (d' := 3 + (FExpr.opDepthList es + 1) * (A.d₀ + 2))
    (by rw [Nat.add_mul]; omega) le_rfl).canSeq_pad hxw (by omega)).mono_bounds le_rfl ?_
  omega

/-- `Cert.Can.resize_encList` recovered through `ofExprList`. -/
example (A : ArithPackage) : type_of% (@resize_encList.{u} V A) := by
  intro es T hT1 hT h
  have hE : ∀ a ∈ ofExprList es, (fun a => enc A.toArithTemplates a.toExpr) a =
      enc A.toArithTemplates a.toExpr := fun _ _ => rfl
  obtain ⟨G, hG⟩ := exists_gen_of_derives (P := fun a => a ∈ ofExprList es)
    (d := fun a => 3 + a.opDepth * (A.d₀ + 2)) (s := fun _ => T)
    (S := fun a => (enc A.toArithTemplates a.toExpr).2.canSeq) fun a ha => by
      obtain ⟨e, he, rfl⟩ := mem_ofExprList ha
      rw [enc_toExpr_ofExpr, opDepth_ofExpr]
      exact h e he
  obtain ⟨h1, h2, h3⟩ := Realizes.resize_encList A (ofExprList es) hT1 hE
    (fun a ha => by
      obtain ⟨e, he, rfl⟩ := mem_ofExprList ha
      rw [enc_toExpr_ofExpr]
      exact hT e he) hG
  rw [map_enc_ofExprList] at h1 h2 h3
  rw [opDepthList_ofExprList'] at h3
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_encList _ hx
  have hm : ofExpr e ∈ ofExprList es := by
    rw [ofExprList_eq_map]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  have := h3 (ofExpr e) hm
  rw [enc_toExpr_ofExpr] at this
  exact ⟨this.1, this.2.1, this.2.2.derives⟩

/-- The generator of an iterated sum: the canonicality law of `Sum` at the padded encodings
(`E`), after the paddings of the realizers `G` of the operands. -/
@[blueprint "uni:can-enc-sum-gen"
  (statement := /-- The generator of the canonicality of an iterated sum
    $\sum(e_1,\dots,e_m)$, for an encoding $E$ of the operands and realizers $G(e_i)$ of their
    canonicality: the generator of the canonicality of $\mathsf{Sum}_m$ at
    $\mathrm{pad}_W E(e_i)$, after the paddings of the $G(e_i)$. -/)]
def encSumCan.gen [DecidableEq V] (A : ArithPackageGen) (E : FExpr V → Σ B : ℕ, Interface V B)
    (G : FExpr V → Derivation V) (es : List (FExpr V)) : Derivation V :=
  ArithPackageGen.sumOfCan.gen A
    (fun t : Fin (es.map E).length => resize ((es.map E).get t).2 (maxWidth (es.map E)))
    fun n => canSeqPad.gen (E (es.getD n (.const 0))).2 (maxWidth (es.map E))
      (G (es.getD n (.const 0)))

/-- The generator of an iterated product (as `encSumCan.gen`). -/
@[blueprint "uni:can-enc-prod-gen"
  (statement := /-- The generator of the canonicality of an iterated product, as for
    sums, with the canonicality law of $\mathsf{Prod}_m$. -/)]
def encProdCan.gen [DecidableEq V] (A : ArithPackageGen) (E : FExpr V → Σ B : ℕ, Interface V B)
    (G : FExpr V → Derivation V) (es : List (FExpr V)) : Derivation V :=
  ArithPackageGen.prodOfCan.gen A
    (fun t : Fin (es.map E).length => resize ((es.map E).get t).2 (maxWidth (es.map E)))
    fun n => canSeqPad.gen (E (es.getD n (.const 0))).2 (maxWidth (es.map E))
      (G (es.getD n (.const 0)))

/-- An entry of the encodings of a list, read at an index of the list. -/
theorem get_map_getD (E : FExpr V → Σ B : ℕ, Interface V B) (es : List (FExpr V))
    (i : Fin (es.map E).length) :
    es.getD i (.const 0) ∈ es ∧ (es.map E).get i = E (es.getD i (.const 0)) := by
  have hi : (i : ℕ) < es.length := by simpa using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact ⟨List.getElem_mem hi, by simp⟩


/-- `Cert.Can.enc_sum` for first-order expressions, with the generator `encSumCan.gen`
(the encoding `E` of the operands is the library's encoding on the list). -/
@[blueprint "uni:can-enc-sum"
  (statement := /-- \emph{Iterated sum, with a generator.} Let $T\ge1$ bound the number
    $m$ of the first-order expressions $e_1,\dots,e_m$ and the sizes of their encodings, and
    let $G(e_i)$ realize the canonicality of $[\![e_i]\!]$ with depth
    $3+\mathrm{od}(e_i)(d_0+2)$ and size $\le T$. Then the generator of the iterated
    sum realizes $\mathsf{PTK}[3+\mathrm{od}(\sum\mathbf e)(d_0+2),\ \beta(c_0,T)]
    \vdash\mathrm{Can}([\![\sum(e_1,\dots,e_m)]\!])$. -/)]
theorem Realizes.enc_sum [DecidableEq V] (A : ArithPackageGen) (es : List (FExpr V)) {T : ℕ}
    (hT1 : 1 ≤ T) (hlen : es.length ≤ T) {E : FExpr V → Σ B : ℕ, Interface V B}
    {G : FExpr V → Derivation V}
    (hE : ∀ a ∈ es, E a = enc A.toArithTemplates a.toExpr) (hT : ∀ a ∈ es, (E a).2.size ≤ T)
    (h : ∀ a ∈ es, PTK.Realizes (G a) (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
      (E a).2.canSeq) :
    PTK.Realizes (encSumCan.gen A E G es) (∅ : Set (Sequent V))
      (3 + (FExpr.sum es).opDepth * (A.d₀ + 2)) (bound A.c₀ T)
      (enc A.toArithTemplates (FExpr.sum es).toExpr).2.canSeq := by
  obtain ⟨hW1, hWT, hres⟩ := Realizes.resize_encList A.toArithPackage es hT1 hE hT h
  have hm : (es.map E).length ≤ T := by
    rw [List.length_map]
    exact hlen
  have key := ArithPackageGen.Realizes.canSeq_sumOf A (hyps := ∅) hW1
    (fun t : Fin (es.map E).length => resize ((es.map E).get t).2 (maxWidth (es.map E)))
    (M := 2 * T) (e := 3 + FExpr.opDepthList es * (A.d₀ + 2))
    (D := 3 + (FExpr.opDepthList es + 1) * (A.d₀ + 2)) (t := fun _ => 4 * T)
    (σ := fun n => canSeqPad.gen (E (es.getD n (.const 0))).2 (maxWidth (es.map E))
      (G (es.getD n (.const 0))))
    (fun i => by
      obtain ⟨hm, hg⟩ := get_map_getD E es i
      rw [hg]
      exact (hres _ hm).1)
    (by omega)
    (fun i => by
      obtain ⟨hm, hg⟩ := get_map_getD E es i
      rw [hg]
      exact (hres _ hm).2.1)
    (fun _ => by omega) (by rw [Nat.add_mul]; omega)
    (fun i => by
      obtain ⟨hm, hg⟩ := get_map_getD E es i
      rw [hg]
      exact (hres _ hm).2.2)
  have hL : es.map E = encList A.toArithTemplates (FExpr.toExprList es) := by
    rw [encList_eq_map, FExpr.toExprList_eq_map, List.map_map]
    exact List.map_congr_left fun a ha => hE a ha
  have hgoal : (enc A.toArithTemplates (FExpr.sum es).toExpr).2.canSeq =
      (A.toArithTemplates.sumOf fun t : Fin (es.map E).length =>
        resize ((es.map E).get t).2 (maxWidth (es.map E))).canSeq := by
    rw [hL]
    rfl
  rw [hgoal, FExpr.opDepth]
  refine key.mono_bounds le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine le_bound (C := 4) (k := 2) hT1 (by omega) (by omega) ?_ ?_
  · calc (es.map E).length * (4 * T) ≤ T * (4 * T) := Nat.mul_le_mul_right _ hm
      _ = 4 * T ^ 2 := by ring
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- `Cert.Can.enc_prod` for first-order expressions, with the generator `encProdCan.gen`
(the encoding `E` of the operands is the library's encoding on the list). -/
@[blueprint "uni:can-enc-prod"
  (statement := /-- \emph{Iterated product, with a generator.} Let $T\ge1$ bound the number
    $m$ of the first-order expressions $e_1,\dots,e_m$ and the sizes of their encodings, and
    let $G(e_i)$ realize the canonicality of $[\![e_i]\!]$ with depth
    $3+\mathrm{od}(e_i)(d_0+2)$ and size $\le T$. Then the generator of the iterated
    product realizes $\mathsf{PTK}[3+\mathrm{od}(\prod\mathbf e)(d_0+2),\ \beta(c_0,T)]
    \vdash\mathrm{Can}([\![\prod(e_1,\dots,e_m)]\!])$. -/)]
theorem Realizes.enc_prod [DecidableEq V] (A : ArithPackageGen) (es : List (FExpr V)) {T : ℕ}
    (hT1 : 1 ≤ T) (hlen : es.length ≤ T) {E : FExpr V → Σ B : ℕ, Interface V B}
    {G : FExpr V → Derivation V}
    (hE : ∀ a ∈ es, E a = enc A.toArithTemplates a.toExpr) (hT : ∀ a ∈ es, (E a).2.size ≤ T)
    (h : ∀ a ∈ es, PTK.Realizes (G a) (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
      (E a).2.canSeq) :
    PTK.Realizes (encProdCan.gen A E G es) (∅ : Set (Sequent V))
      (3 + (FExpr.prod es).opDepth * (A.d₀ + 2)) (bound A.c₀ T)
      (enc A.toArithTemplates (FExpr.prod es).toExpr).2.canSeq := by
  obtain ⟨hW1, hWT, hres⟩ := Realizes.resize_encList A.toArithPackage es hT1 hE hT h
  have hm : (es.map E).length ≤ T := by
    rw [List.length_map]
    exact hlen
  have key := ArithPackageGen.Realizes.canSeq_prodOf A (hyps := ∅) hW1
    (fun t : Fin (es.map E).length => resize ((es.map E).get t).2 (maxWidth (es.map E)))
    (M := 2 * T) (e := 3 + FExpr.opDepthList es * (A.d₀ + 2))
    (D := 3 + (FExpr.opDepthList es + 1) * (A.d₀ + 2)) (t := fun _ => 4 * T)
    (σ := fun n => canSeqPad.gen (E (es.getD n (.const 0))).2 (maxWidth (es.map E))
      (G (es.getD n (.const 0))))
    (fun i => by
      obtain ⟨hm, hg⟩ := get_map_getD E es i
      rw [hg]
      exact (hres _ hm).1)
    (by omega)
    (fun i => by
      obtain ⟨hm, hg⟩ := get_map_getD E es i
      rw [hg]
      exact (hres _ hm).2.1)
    (fun _ => by omega) (by rw [Nat.add_mul]; omega)
    (fun i => by
      obtain ⟨hm, hg⟩ := get_map_getD E es i
      rw [hg]
      exact (hres _ hm).2.2)
  have hL : es.map E = encList A.toArithTemplates (FExpr.toExprList es) := by
    rw [encList_eq_map, FExpr.toExprList_eq_map, List.map_map]
    exact List.map_congr_left fun a ha => hE a ha
  have hgoal : (enc A.toArithTemplates (FExpr.prod es).toExpr).2.canSeq =
      (A.toArithTemplates.prodOf fun t : Fin (es.map E).length =>
        resize ((es.map E).get t).2 (maxWidth (es.map E))).canSeq := by
    rw [hL]
    rfl
  rw [hgoal, FExpr.opDepth]
  refine key.mono_bounds le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine le_bound (C := 4) (k := 2) hT1 (by omega) (by omega) ?_ ?_
  · calc (es.map E).length * (4 * T) ≤ T * (4 * T) := Nat.mul_le_mul_right _ hm
      _ = 4 * T ^ 2 := by ring
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- `Cert.Can.enc_sum` recovered through `ofExprList`. -/
example (A : ArithPackageGen) : type_of% (@enc_sum.{u} V A.toArithPackage) := by
  intro es T hT1 hlen hT h
  classical
  obtain ⟨G, hG⟩ := exists_gen_of_derives (P := fun a => a ∈ ofExprList es)
    (d := fun a => 3 + a.opDepth * (A.d₀ + 2)) (s := fun _ => T)
    (S := fun a => (enc A.toArithTemplates a.toExpr).2.canSeq) fun a ha => by
      obtain ⟨e, he, rfl⟩ := mem_ofExprList ha
      rw [enc_toExpr_ofExpr, opDepth_ofExpr]
      exact h e he
  have key := Realizes.enc_sum A (ofExprList es) hT1
    (by rwa [ofExprList_eq_map, List.length_map])
    (E := fun a => enc A.toArithTemplates a.toExpr) (fun _ _ => rfl)
    (fun a ha => by
      obtain ⟨e, he, rfl⟩ := mem_ofExprList ha
      rw [enc_toExpr_ofExpr]
      exact hT e he) hG
  have h1 : FExpr.sum (ofExprList es) = ofExpr (Expr.sum es) := rfl
  rw [h1, enc_toExpr_ofExpr, opDepth_ofExpr] at key
  exact key.derives

/-- `Cert.Can.enc_prod` recovered through `ofExprList`. -/
example (A : ArithPackageGen) : type_of% (@enc_prod.{u} V A.toArithPackage) := by
  intro es T hT1 hlen hT h
  classical
  obtain ⟨G, hG⟩ := exists_gen_of_derives (P := fun a => a ∈ ofExprList es)
    (d := fun a => 3 + a.opDepth * (A.d₀ + 2)) (s := fun _ => T)
    (S := fun a => (enc A.toArithTemplates a.toExpr).2.canSeq) fun a ha => by
      obtain ⟨e, he, rfl⟩ := mem_ofExprList ha
      rw [enc_toExpr_ofExpr, opDepth_ofExpr]
      exact h e he
  have key := Realizes.enc_prod A (ofExprList es) hT1
    (by rwa [ofExprList_eq_map, List.length_map])
    (E := fun a => enc A.toArithTemplates a.toExpr) (fun _ _ => rfl)
    (fun a ha => by
      obtain ⟨e, he, rfl⟩ := mem_ofExprList ha
      rw [enc_toExpr_ofExpr]
      exact hT e he) hG
  have h1 : FExpr.prod (ofExprList es) = ofExpr (Expr.prod es) := rfl
  rw [h1, enc_toExpr_ofExpr, opDepth_ofExpr] at key
  exact key.derives

/-! ### The induction -/

/-- An entry of a list of first-order expressions is not larger than the list. -/
theorem size_le_sizeList_of_mem {a : FExpr V} {es : List (FExpr V)} (h : a ∈ es) :
    a.size ≤ FExpr.sizeList es := by
  induction es with
  | nil => simp at h
  | cons b es ih =>
    rw [FExpr.sizeList]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

/-- A list of first-order expressions is not longer than its size. -/
theorem length_le_sizeList (es : List (FExpr V)) : es.length ≤ FExpr.sizeList es := by
  induction es with
  | nil => simp [FExpr.sizeList]
  | cons b es ih =>
    have := Expr.size_pos b.toExpr
    rw [FExpr.size_toExpr] at this
    simp only [List.length_cons, FExpr.sizeList]
    omega

/-- One step of the generator of the canonicality of the encodings: a leaf by evaluation, an
operation by the canonicality law of the package at the encodings `E` of its arguments, after
the realizers `G` of their canonicality. -/
@[blueprint "uni:can-step-gen"
  (statement := /-- One step of the generator of the canonicality of the encodings, for an
    encoding $E$ of the arguments and realizers $G$ of their canonicality: for a leaf the flat
    small-tautology generator; for $-a$ the generator of the canonicality of $\mathsf{Neg}$ at
    $E(a)$; for $a+b$, $a\cdot b$, $\sum$, $\prod$ the generators of the canonicality laws of
    the package at the (padded) $E$ of the arguments, after the (padded) $G$ of the
    arguments. -/)]
def canStep.gen [DecidableEq V] (A : ArithPackageGen) (E : FExpr V → Σ B : ℕ, Interface V B)
    (G : FExpr V → Derivation V) : FExpr V → Derivation V
  | .const c => encLeaf.gen A.toArithPackage (.const c)
  | .tab xs vals => encLeaf.gen A.toArithPackage (.tab xs vals)
  | .neg a => canSeqNeg.gen (E a).2
  | .add a b => ArithPackageGen.addPadCan.gen A (E a).2 (E b).2 (G a) (G b)
  | .mul a b => ArithPackageGen.mulPadCan.gen A (E a).2 (E b).2 (G a) (G b)
  | .sum es => encSumCan.gen A E G es
  | .prod es => encProdCan.gen A E G es

/-- `Cert.Can.step` for first-order expressions with full tables, with the generator
`canStep.gen`. -/
@[blueprint "uni:can-step"
  (statement := /-- \emph{One step, with a generator.} Let $e$ be a first-order expression
    with full tables and $T\ge|e|$ such that the encoding of every $a$ with $|a|\le|e|$ and
    $\mathrm{od}(a)\le\mathrm{od}(e)$ has size $\le T$; let $E(a)=[\![a]\!]$ and let $G(a)$
    realize $\mathsf{PTK}[3+\mathrm{od}(a)(d_0+2),\ T]\vdash\mathrm{Can}([\![a]\!])$ for
    every $a$ with full tables, $|a|\le|e|$ and $\mathrm{od}(a)<\mathrm{od}(e)$. Then the step
    generator realizes
    $\mathsf{PTK}[3+\mathrm{od}(e)(d_0+2),\ \beta(c_0,T)]\vdash\mathrm{Can}([\![e]\!])$. -/)]
theorem Realizes.step [DecidableEq V] (A : ArithPackageGen) (e : FExpr V) (hf : e.full = true)
    {T : ℕ} (hS : e.size ≤ T) {E : FExpr V → Σ B : ℕ, Interface V B}
    {G : FExpr V → Derivation V}
    (hE : ∀ a : FExpr V, a.opDepth < e.opDepth → E a = enc A.toArithTemplates a.toExpr)
    (hsz : ∀ a : FExpr V, a.size ≤ e.size → a.opDepth ≤ e.opDepth →
      (enc A.toArithTemplates a.toExpr).2.size ≤ T)
    (ih : ∀ a : FExpr V, a.size ≤ e.size → a.opDepth < e.opDepth → a.full = true →
      PTK.Realizes (G a) (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) T
        (enc A.toArithTemplates a.toExpr).2.canSeq) :
    PTK.Realizes (canStep.gen A E G e) (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2))
      (bound A.c₀ T) (enc A.toArithTemplates e.toExpr).2.canSeq := by
  have hT1 : 1 ≤ T := by
    have := Expr.size_pos e.toExpr
    rw [FExpr.size_toExpr] at this
    omega
  have hih : ∀ a : FExpr V, a.size ≤ e.size → a.opDepth < e.opDepth → a.full = true →
      PTK.Realizes (G a) (∅ : Set (Sequent V)) (3 + a.toExpr.opDepth * (A.d₀ + 2)) T
        (enc A.toArithTemplates a.toExpr).2.canSeq := fun a h1 h2 h3 => by
    rw [FExpr.opDepth_toExpr]
    exact ih a h1 h2 h3
  cases e with
  | const c => exact Realizes.enc_leaf A.toArithPackage _ rfl hf hS (hsz _ le_rfl le_rfl)
  | tab xs vals => exact Realizes.enc_leaf A.toArithPackage _ rfl hf hS (hsz _ le_rfl le_rfl)
  | neg a =>
    have h1 : a.size ≤ (FExpr.neg a).size := by simp only [FExpr.size]; omega
    have h3 : a.opDepth < (FExpr.neg a).opDepth := by simp only [FExpr.opDepth]; omega
    have key := Realizes.enc_neg A.toArithPackage a.toExpr (hsz a h1 h3.le)
    have hd : (Expr.neg a.toExpr).opDepth = (FExpr.neg a).opDepth :=
      FExpr.opDepth_toExpr (FExpr.neg a)
    rw [hd] at key
    simp only [canStep.gen]
    rw [hE a h3]
    exact key
  | add a b =>
    have hf' : a.full = true ∧ b.full = true := by simpa [FExpr.full] using hf
    have h1 : a.size ≤ (FExpr.add a b).size := by simp only [FExpr.size]; omega
    have h2 : b.size ≤ (FExpr.add a b).size := by simp only [FExpr.size]; omega
    have h3 : a.opDepth < (FExpr.add a b).opDepth := by simp only [FExpr.opDepth]; omega
    have h4 : b.opDepth < (FExpr.add a b).opDepth := by simp only [FExpr.opDepth]; omega
    have key := Realizes.enc_add A a.toExpr b.toExpr hT1 (hsz a h1 h3.le) (hsz b h2 h4.le)
      (hih a h1 h3 hf'.1) (hih b h2 h4 hf'.2)
    have hd : (Expr.add a.toExpr b.toExpr).opDepth = (FExpr.add a b).opDepth :=
      FExpr.opDepth_toExpr (FExpr.add a b)
    rw [hd] at key
    simp only [canStep.gen]
    rw [hE a h3, hE b h4]
    exact key
  | mul a b =>
    have hf' : a.full = true ∧ b.full = true := by simpa [FExpr.full] using hf
    have h1 : a.size ≤ (FExpr.mul a b).size := by simp only [FExpr.size]; omega
    have h2 : b.size ≤ (FExpr.mul a b).size := by simp only [FExpr.size]; omega
    have h3 : a.opDepth < (FExpr.mul a b).opDepth := by simp only [FExpr.opDepth]; omega
    have h4 : b.opDepth < (FExpr.mul a b).opDepth := by simp only [FExpr.opDepth]; omega
    have key := Realizes.enc_mul A a.toExpr b.toExpr hT1 (hsz a h1 h3.le) (hsz b h2 h4.le)
      (hih a h1 h3 hf'.1) (hih b h2 h4 hf'.2)
    have hd : (Expr.mul a.toExpr b.toExpr).opDepth = (FExpr.mul a b).opDepth :=
      FExpr.opDepth_toExpr (FExpr.mul a b)
    rw [hd] at key
    simp only [canStep.gen]
    rw [hE a h3, hE b h4]
    exact key
  | sum es =>
    have hf' : ∀ a ∈ es, a.full = true := by
      simpa [FExpr.full, FExpr.fullList_eq_all] using hf
    have h1 : ∀ a ∈ es, a.size ≤ (FExpr.sum es).size := fun a ha => by
      have := size_le_sizeList_of_mem ha
      simp only [FExpr.size]
      omega
    have h2 : ∀ a ∈ es, a.opDepth < (FExpr.sum es).opDepth := fun a ha => by
      have := FExpr.opDepth_le_of_mem ha
      simp only [FExpr.opDepth]
      omega
    have h3 : es.length ≤ T := by
      have := length_le_sizeList es
      simp only [FExpr.size] at hS
      omega
    exact Realizes.enc_sum A es hT1 h3 (fun a ha => hE a (h2 a ha))
      (fun a ha => by rw [hE a (h2 a ha)]; exact hsz a (h1 a ha) (h2 a ha).le)
      (fun a ha => by rw [hE a (h2 a ha)]; exact ih a (h1 a ha) (h2 a ha) (hf' a ha))
  | prod es =>
    have hf' : ∀ a ∈ es, a.full = true := by
      simpa [FExpr.full, FExpr.fullList_eq_all] using hf
    have h1 : ∀ a ∈ es, a.size ≤ (FExpr.prod es).size := fun a ha => by
      have := size_le_sizeList_of_mem ha
      simp only [FExpr.size]
      omega
    have h2 : ∀ a ∈ es, a.opDepth < (FExpr.prod es).opDepth := fun a ha => by
      have := FExpr.opDepth_le_of_mem ha
      simp only [FExpr.opDepth]
      omega
    have h3 : es.length ≤ T := by
      have := length_le_sizeList es
      simp only [FExpr.size] at hS
      omega
    exact Realizes.enc_prod A es hT1 h3 (fun a ha => hE a (h2 a ha))
      (fun a ha => by rw [hE a (h2 a ha)]; exact hsz a (h1 a ha) (h2 a ha).le)
      (fun a ha => by rw [hE a (h2 a ha)]; exact ih a (h1 a ha) (h2 a ha) (hf' a ha))

/-- `Cert.Can.step` recovered through `ofExpr`. -/
example (A : ArithPackageGen) : type_of% (@step.{u} V A.toArithPackage) := by
  intro e T hS hsz ih
  classical
  obtain ⟨G, hG⟩ := exists_gen_of_derives
    (P := fun a => a.size ≤ (ofExpr e).size ∧ a.opDepth < (ofExpr e).opDepth)
    (d := fun a => 3 + a.opDepth * (A.d₀ + 2)) (s := fun _ => T)
    (S := fun a => (enc A.toArithTemplates a.toExpr).2.canSeq) fun a ha => by
      rw [size_ofExpr, opDepth_ofExpr] at ha
      rw [← FExpr.opDepth_toExpr]
      exact ih a.toExpr (by rw [FExpr.size_toExpr]; exact ha.1)
        (by rw [FExpr.opDepth_toExpr]; exact ha.2)
  have key := Realizes.step A (ofExpr e) (FExpr.full_ofExpr e) (by rwa [size_ofExpr])
    (E := fun a => enc A.toArithTemplates a.toExpr) (fun _ _ => rfl)
    (fun a h1 h2 => by
      rw [size_ofExpr] at h1
      rw [opDepth_ofExpr] at h2
      exact hsz a.toExpr (by rwa [FExpr.size_toExpr]) (by rwa [FExpr.opDepth_toExpr]))
    (fun a h1 h2 _ => hG a ⟨h1, h2⟩)
  rw [enc_toExpr_ofExpr, opDepth_ofExpr] at key
  exact key.derives

/-- **The generator of the canonicality of the encodings**, by recursion on a depth bound `k`:
the step generator with the encodings at depth `k - 1` and the generator at depth `k - 1` for
the arguments (at `k = 0`, the leaves; the operations are outside every statement). -/
@[blueprint "uni:can-gen"
  (statement := /-- The generator of the canonicality of the encodings at depth $k$: at
    $k=0$ the step generator with no arguments (the leaves); at $k+1$ the step generator with
    the encodings at depth $k$ for the templates of the package and the generator at depth $k$
    for the arguments. -/)]
def canGen [DecidableEq V] (A : ArithPackageGen) : ℕ → FExpr V → Derivation V
  | 0 => canStep.gen A (encNT A.toArithTemplates 0) fun _ => []
  | k + 1 => canStep.gen A (encNT A.toArithTemplates k) (canGen A k)

/-- `Cert.Can.exists_bound_of_lt` for first-order expressions with full tables, for the step
generator with encodings `E` and realizers `G` of the arguments. -/
@[blueprint "uni:can-exists-bound-of-lt"
  (statement := /-- \emph{From operation depth $<c$ to $\le c$, with a generator.} If $E$ is the
    encoding on expressions of operation depth $<c$ and for some $K'$ the generator $G$
    realizes $\mathsf{PTK}[3+\mathrm{od}(a)(d_0+2),\ K'|a|^{K'}]\vdash\mathrm{Can}([\![a]\!])$
    for every first-order $a$ with full tables and $\mathrm{od}(a)<c$, then there is $K$ such
    that the step generator realizes
    $\mathsf{PTK}[3+\mathrm{od}(e)(d_0+2),\ K|e|^{K}]\vdash\mathrm{Can}([\![e]\!])$ for every
    $e$ with full tables and $\mathrm{od}(e)\le c$. -/)]
theorem Realizes.exists_bound_of_lt (A : ArithPackageGen) (c K' : ℕ)
    (E : ∀ V : Type u, FExpr V → Σ B : ℕ, Interface V B)
    (G : ∀ (V : Type u) [DecidableEq V], FExpr V → Derivation V)
    (hE : ∀ (V : Type u) (a : FExpr V), a.opDepth < c → E V a = enc A.toArithTemplates a.toExpr)
    (ih : ∀ (V : Type u) [DecidableEq V] (a : FExpr V), a.opDepth < c → a.full = true →
      PTK.Realizes (G V a) (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) (K' * a.size ^ K')
        (enc A.toArithTemplates a.toExpr).2.canSeq) :
    ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (e : FExpr V), e.opDepth ≤ c → e.full = true →
      PTK.Realizes (canStep.gen A (E V) (G V) e) (∅ : Set (Sequent V))
        (3 + e.opDepth * (A.d₀ + 2)) (K * e.size ^ K)
        (enc A.toArithTemplates e.toExpr).2.canSeq := by
  obtain ⟨Ks, hKs⟩ := size_enc_le A.toArithPackage c
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (max K' Ks) 1 := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ le_max_right _ _
  have hK'Q : K' ≤ Q := hQ ▸ le_max_of_le_left (le_max_left _ _)
  have hKsQ : Ks ≤ Q := hQ ▸ le_max_of_le_left (le_max_right _ _)
  refine ⟨max ((2848 + A.c₀ * 2 ^ (A.c₀ + 1)) * Q ^ (A.c₀ + 7)) (Q * (A.c₀ + 7)),
    fun V _ e he hf => ?_⟩
  have hS1 : 1 ≤ e.size := by
    have := Expr.size_pos e.toExpr
    rw [FExpr.size_toExpr] at this
    omega
  have hS : e.size ≤ Q * e.size ^ Q := by
    calc e.size = 1 * e.size ^ 1 := by simp
      _ ≤ Q * e.size ^ Q := poly_mono hQ1 le_rfl hS1
  refine (Realizes.step A e hf hS (fun a ha => hE V a (lt_of_lt_of_le ha he))
    (fun a has hao => by
      have := hKs V a.toExpr (by rw [FExpr.opDepth_toExpr]; exact hao.trans he)
      rw [FExpr.size_toExpr] at this
      exact this.trans (poly_mono hKsQ has hS1))
    (fun a has hao haf => (ih V a (lt_of_lt_of_le hao he) haf).mono_bounds le_rfl
      (poly_mono hK'Q has hS1))).mono_bounds le_rfl ?_
  rw [bound, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hS1 (le_max_right _ _))

/-- `Cert.Can.exists_bound_of_lt` recovered through `ofExpr`. -/
example (A : ArithPackageGen) : type_of% (@exists_bound_of_lt.{u} A.toArithPackage) := by
  intro c K' ih
  have hG : ∀ V : Type u, ∃ G : FExpr V → Derivation V, ∀ a : FExpr V, a.opDepth < c →
      PTK.Realizes (G a) (∅ : Set (Sequent V)) (3 + a.opDepth * (A.d₀ + 2)) (K' * a.size ^ K')
        (enc A.toArithTemplates a.toExpr).2.canSeq := fun V =>
    exists_gen_of_derives fun a ha => by
      have := ih V a.toExpr (by rwa [FExpr.opDepth_toExpr])
      rwa [FExpr.opDepth_toExpr, FExpr.size_toExpr] at this
  choose G hG using hG
  obtain ⟨K, hK⟩ := Realizes.exists_bound_of_lt A c K'
    (fun V a => enc A.toArithTemplates a.toExpr) (fun V _ => G V) (fun _ _ _ => rfl)
    (fun V _ a ha _ => hG V a ha)
  refine ⟨K, fun V e he => ?_⟩
  classical
  have key := hK V (ofExpr e) (by rwa [opDepth_ofExpr]) (FExpr.full_ofExpr e)
  rw [enc_toExpr_ofExpr, opDepth_ofExpr, size_ofExpr] at key
  exact key.derives

/-- `Cert.Can.exists_bound` for first-order expressions with full tables, with the generator
`canGen A c`. -/
@[blueprint "uni:can-exists-bound"
  (statement := /-- \emph{Canonicality of the encodings, with the depth of the expression, as a
    generator.} For every package with law generators and every $c$ there is $K$ such that the
    generator at depth $c$ realizes
    $\mathsf{PTK}[3+\mathrm{od}(e)(d_0+2),\ K|e|^{K}]\vdash\mathrm{Can}([\![e]\!])$ for every
    first-order expression $e$ with full tables and $\mathrm{od}(e)\le c$. -/)]
theorem Realizes.exists_bound (A : ArithPackageGen) (c : ℕ) :
    ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (e : FExpr V), e.opDepth ≤ c → e.full = true →
      PTK.Realizes (canGen A c e) (∅ : Set (Sequent V)) (3 + e.opDepth * (A.d₀ + 2))
        (K * e.size ^ K) (enc A.toArithTemplates e.toExpr).2.canSeq := by
  induction c with
  | zero =>
    exact Realizes.exists_bound_of_lt A 0 0 (fun V => encNT A.toArithTemplates 0)
      (fun V _ _ => []) (fun V a ha => absurd ha (Nat.not_lt_zero _))
      (fun V _ a ha => absurd ha (Nat.not_lt_zero _))
  | succ c ih =>
    obtain ⟨K', hK'⟩ := ih
    exact Realizes.exists_bound_of_lt A (c + 1) K' (fun V => encNT A.toArithTemplates c)
      (fun V _ => canGen A c) (fun V a ha => encNT_eq _ c a (Nat.lt_succ_iff.1 ha))
      (fun V _ a ha hf => hK' V a (Nat.lt_succ_iff.1 ha) hf)

/-- `Cert.Can.exists_bound` recovered through `ofExpr`. -/
example (A : ArithPackageGen) : type_of% (@exists_bound.{u} A.toArithPackage) := by
  intro c
  obtain ⟨K, hK⟩ := Realizes.exists_bound A c
  refine ⟨K, fun V e he => ?_⟩
  classical
  have key := hK V (ofExpr e) (by rwa [opDepth_ofExpr]) (FExpr.full_ofExpr e)
  rw [enc_toExpr_ofExpr, opDepth_ofExpr, size_ofExpr] at key
  exact key.derives

end Can

variable {V : Type u}

/-- `Cert.derives_canSeq_enc` for first-order expressions with full tables, with the generator
`Can.canGen A c` (I2 for encodings, uniform). -/
@[blueprint "uni:can-realizes-canseq-enc"
  (statement := /-- \emph{Every encoding is provably canonical, with a generator.} For every
    arithmetic package with law generators and every $c$ there is $K$ such that for every
    first-order expression $e$ with full tables and $\mathrm{od}(e)\le c$ the generator at
    depth $c$ realizes the canonicality sequent of $[\![e]\!]$ without hypotheses, with depth
    $D(d_0,c)$ and size $\le K|e|^K$. -/)]
theorem Realizes.canSeq_enc (A : ArithPackageGen) (c : ℕ) :
    ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (e : CertFO.FExpr V), e.opDepth ≤ c →
      e.full = true →
      PTK.Realizes (Can.canGen A c e) (∅ : Set (Sequent V)) (compileDepth A.d₀ c)
        (K * e.size ^ K) (enc A.toArithTemplates e.toExpr).2.canSeq := by
  obtain ⟨K, hK⟩ := Can.Realizes.exists_bound A c
  refine ⟨K, fun V _ e he hf => (hK V e he hf).mono_bounds ?_ le_rfl⟩
  have h := Nat.mul_le_mul_right (A.d₀ + 2) he
  rw [compileDepth, Nat.add_mul]
  omega

/-- `Cert.derives_canSeq_enc` recovered, for the package of a package with law generators,
through the first-order form `ofExpr` (full by construction). -/
example (A : ArithPackageGen) : type_of% (@derives_canSeq_enc.{u} A.toArithPackage) := by
  intro c
  obtain ⟨K, hK⟩ := Realizes.canSeq_enc A c
  refine ⟨K, fun V e he => ?_⟩
  classical
  have h := hK V (CertFO.ofExpr e) (by rwa [CertFO.opDepth_ofExpr])
    (CertFO.FExpr.full_ofExpr e)
  rw [CertFO.enc_toExpr_ofExpr, CertFO.size_ofExpr] at h
  exact h.derives

end Cert

end TC0SubExp
