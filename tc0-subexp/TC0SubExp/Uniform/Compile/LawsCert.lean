import TC0SubExp.Uniform.Compile.LawsN
import TC0SubExp.Uniform.Arith

/-!
# Certificates of the erased law tools and of the three template laws (stage U4, part P2a)

In every model of polynomial-time computation for formulas (`PolyTimeFormulaModel`):

* the erased formal inputs `inputN B t` (sign and magnitude bits) and the families of them;
* the decoding substitution `decodeN` as a function of the data and of the variable (the
  interfaces as families of bits, numbers in unary);
* the generators of the instance of an erased law, `eraseAssign.gen` and `eraseChain.gen`;
* the erased generators of the three template laws, `addCanLawN.gen`, `sumSuccLawN.gen` and
  `mulEqZeroLawN.gen`, and the corresponding fields of `arithPackageGen`.

Each generator is certified as a function of its data (one hypothesis per argument; the widths
and the numbers of inputs in unary), from the certificates of the twins
(`addI_can.gen_polyTime`, `sumI_succ.gen_polyTime`, `mulI_eqZero.gen_polyTime`) at `U = ℕ`.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

/-- A list of the values of a function on `Fin n` that reads only the index as a number is the
list of its values on `0, …, n - 1`. -/
theorem ofFn_val_eq_map_range {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.ofFn fun i : Fin n => f i.val) = (List.range n).map f := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

section

variable [PolyTimeFormulaModel] {α : Type} [HasCode α]

/-! ### The erased formal inputs -/

/-- The sign bit of an erased formal input. -/
@[fun_prop, blueprint "uni:input-n-sign-poly-time"
  (statement := /-- The sign bit of the erased formal input $(B,t)\mapsto x_t$ over $\mathbb N$
    is a polynomial-time function of $B$ and $t$ (in unary). -/)]
theorem inputN_sign_polyTime {B t : α → ℕ} (hB : PolyTime B) (ht : PolyTime t) :
    PolyTime fun ξ => (inputN (B ξ) (t ξ)).sign := by
  simp only [inputN]
  fun_prop

/-- The magnitude bits of an erased formal input. -/
@[fun_prop, blueprint "uni:input-n-mags-poly-time"
  (statement := /-- The list of the magnitude bits of the erased formal input $x_t$ of width
    $B$ is a polynomial-time function of $B$ and $t$ (in unary). -/)]
theorem inputN_mags_polyTime {B t : α → ℕ} (hB : PolyTime B) (ht : PolyTime t) :
    PolyTime fun ξ => (inputN (B ξ) (t ξ)).mags := by
  simp only [inputN_mags]
  fun_prop

/-- The sign bits of the first `n` erased formal inputs, as a list over `Fin n`. -/
theorem ofFn_inputN_sign_polyTime {n B : α → ℕ} (hn : PolyTime n) (hB : PolyTime B) :
    PolyTime fun ξ => List.ofFn fun i : Fin (n ξ) => (inputN (B ξ) i).sign := by
  have h : PolyTime fun ξ => (List.range (n ξ)).map fun t => (inputN (B ξ) t).sign := by
    fun_prop
  exact h.congr fun ξ => (ofFn_val_eq_map_range _ fun t => (inputN (B ξ) t).sign).symm

/-- The magnitude bits of the first `n` erased formal inputs, as a list over `Fin n`. -/
theorem ofFn_inputN_mags_polyTime {n B : α → ℕ} (hn : PolyTime n) (hB : PolyTime B) :
    PolyTime fun ξ => List.ofFn fun i : Fin (n ξ) => (inputN (B ξ) i).mags := by
  have h : PolyTime fun ξ => (List.range (n ξ)).map fun t => (inputN (B ξ) t).mags := by
    fun_prop
  exact h.congr fun ξ => (ofFn_val_eq_map_range _ fun t => (inputN (B ξ) t).mags).symm

/-! ### Decoding and the instance of an erased law -/

/-- The decoding substitution, as a function of the data and of the variable. -/
@[fun_prop, blueprint "uni:decode-n-poly-time"
  (statement := /-- The decoding substitution is polynomial-time as a function of $m$, $B$ (in
    unary), the interfaces (given by the polynomial-time maps from the input and an index $t$
    in unary to the sign bit and to the list of magnitude bits of $X_t$), the formula $z$ and the
    variable $n$ (in unary). -/)]
theorem decodeN_polyTime {V : Type} [HasCode V] {m B : α → ℕ}
    {xs : (ξ : α) → ℕ → Interface V (B ξ)} {z : α → Formula V} {n : α → ℕ} (hm : PolyTime m)
    (hB : PolyTime B) (hs : PolyTime fun p : α × ℕ => (xs p.1 p.2).sign)
    (hmags : PolyTime fun p : α × ℕ => (xs p.1 p.2).mags) (hz : PolyTime z)
    (hn : PolyTime n) :
    PolyTime fun ξ => decodeN (m ξ) (B ξ) (xs ξ) (z ξ) (n ξ) := by
  have hq : PolyTime fun ξ => n ξ / (B ξ + 1) := by fun_prop
  have hs' : PolyTime fun ξ => (xs ξ (n ξ / (B ξ + 1))).sign :=
    hs.comp (PolyTime.prodMk PolyTime.id' hq)
  have hm' : PolyTime fun ξ => (xs ξ (n ξ / (B ξ + 1))).mags :=
    hmags.comp (PolyTime.prodMk PolyTime.id' hq)
  unfold decodeN
  refine PolyTime.ite (by fun_prop) (PolyTime.ite (by fun_prop) hs' ?_) hz
  exact PolyTime.getD hm' (by fun_prop) hz

/-- Certificate of `eraseAssign.gen`. -/
@[fun_prop, blueprint "uni:erase-assign-gen-poly-time"
  (statement := /-- The generator of the instance of an erased law is polynomial-time as a
    function of $m$, $B$, the interfaces, the formula $z$ and the generator of the erased
    law. -/)]
theorem eraseAssign.gen_polyTime {V : Type} [HasCode V] {m B : α → ℕ}
    {xs : (ξ : α) → ℕ → Interface V (B ξ)} {z : α → Formula V} {πs : α → List (Derivation ℕ)}
    (hm : PolyTime m) (hB : PolyTime B) (hs : PolyTime fun p : α × ℕ => (xs p.1 p.2).sign)
    (hmags : PolyTime fun p : α × ℕ => (xs p.1 p.2).mags) (hz : PolyTime z)
    (hπs : PolyTime πs) :
    PolyTime fun ξ => eraseAssign.gen (m ξ) (B ξ) (xs ξ) (z ξ) (πs ξ) := by
  have hs' : PolyTime fun p : (((α × Derivation ℕ) × Sequent ℕ) × ℕ) × ℕ =>
      (xs p.1.1.1.1 p.2).sign :=
    hs.comp (f := fun p : α × ℕ => (xs p.1 p.2).sign)
      (PolyTime.prodMk (by fun_prop) (by fun_prop))
  have hm' : PolyTime fun p : (((α × Derivation ℕ) × Sequent ℕ) × ℕ) × ℕ =>
      (xs p.1.1.1.1 p.2).mags :=
    hmags.comp (f := fun p : α × ℕ => (xs p.1 p.2).mags)
      (PolyTime.prodMk (by fun_prop) (by fun_prop))
  have hdec : PolyTime fun p : ((α × Derivation ℕ) × Sequent ℕ) × ℕ =>
      decodeN (m p.1.1.1) (B p.1.1.1) (xs p.1.1.1) (z p.1.1.1) p.2 :=
    decodeN_polyTime (xs := fun p : ((α × Derivation ℕ) × Sequent ℕ) × ℕ => xs p.1.1.1)
      (by fun_prop) (by fun_prop) hs' hm' (by fun_prop) (by fun_prop)
  have hline : PolyTime fun q : (α × Derivation ℕ) × Sequent ℕ =>
      q.2.subst (decodeN (m q.1.1) (B q.1.1) (xs q.1.1) (z q.1.1)) :=
    PolyTime.seqSubst hdec (by fun_prop)
  have hder : PolyTime fun p : α × Derivation ℕ =>
      p.2.map (Sequent.subst (decodeN (m p.1) (B p.1) (xs p.1) (z p.1))) :=
    PolyTime.map hline (by fun_prop)
  unfold eraseAssign.gen
  exact PolyTime.map hder hπs

/-- Certificate of `eraseChain.gen`. -/
@[fun_prop, blueprint "uni:erase-chain-gen-poly-time"
  (statement := /-- The generator of the instance of an erased law with discharged
    canonicality hypotheses is polynomial-time as a function of its data, the derivations of
    the canonicality sequents given by a polynomial-time map from the input and an index in
    unary. -/)]
theorem eraseChain.gen_polyTime {V : Type} [HasCode V] {m B : α → ℕ}
    {xs : (ξ : α) → ℕ → Interface V (B ξ)} {z : α → Formula V} {σ : α → ℕ → Derivation V}
    {πs : α → List (Derivation ℕ)} (hm : PolyTime m) (hB : PolyTime B)
    (hs : PolyTime fun p : α × ℕ => (xs p.1 p.2).sign)
    (hmags : PolyTime fun p : α × ℕ => (xs p.1 p.2).mags) (hz : PolyTime z)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) (hπs : PolyTime πs) :
    PolyTime fun ξ => eraseChain.gen (m ξ) (B ξ) (xs ξ) (z ξ) (σ ξ) (πs ξ) := by
  have h₁ := eraseAssign.gen_polyTime hm hB hs hmags hz hπs
  have h₂ : PolyTime fun ξ => (List.range (m ξ)).flatMap (σ ξ) := PolyTime.flatMap hσ (by fun_prop)
  unfold eraseChain.gen
  fun_prop

/-! ### The three template laws -/

/-- Certificate of the erased generator of `addCanLaw`. -/
@[fun_prop, blueprint "uni:addcanlaw-n-gen-poly-time"
  (statement := /-- The erased generator of the law
    $\mathrm{Can}(x),\mathrm{Can}(y)\vdash\mathrm{Can}(\mathsf{Add}(x,y))$ is polynomial-time
    as a function of $B$ (in unary). -/)]
theorem addCanLawN.gen_polyTime {B : α → ℕ} (hB : PolyTime B) :
    PolyTime fun ξ => addCanLawN.gen (B ξ) := by
  unfold addCanLawN.gen
  fun_prop

/-- Certificate of the erased generator of `sumSuccLaw`. -/
@[fun_prop, blueprint "uni:sumsucclaw-n-gen-poly-time"
  (statement := /-- The erased generator of the recurrence law of the iterated-addition
    template is polynomial-time as a function of $m$ and $B$ (in unary). -/)]
theorem sumSuccLawN.gen_polyTime {m B : α → ℕ} (hm : PolyTime m) (hB : PolyTime B) :
    PolyTime fun ξ => sumSuccLawN.gen (m ξ) (B ξ) := by
  unfold sumSuccLawN.gen
  exact sumI_succ.gen_polyTime tautFam hm hB
    (ofFn_inputN_sign_polyTime (n := fun ξ => m ξ + 1) (by fun_prop) hB)
    (ofFn_inputN_mags_polyTime (n := fun ξ => m ξ + 1) (by fun_prop) hB)

/-- Certificate of the erased generator of `mulEqZeroLaw`. -/
@[fun_prop, blueprint "uni:muleqzerolaw-n-gen-poly-time"
  (statement := /-- The erased generator of the law of no zero divisors of the multiplication
    template is polynomial-time as a function of $B$ (in unary). -/)]
theorem mulEqZeroLawN.gen_polyTime {B : α → ℕ} (hB : PolyTime B) :
    PolyTime fun ξ => mulEqZeroLawN.gen (B ξ) := by
  unfold mulEqZeroLawN.gen
  fun_prop

/-- The fields of `arithPackageGen` for the three template laws are polynomial-time. -/
theorem arithPackageGen_templates_polyTime {m B : α → ℕ} (hm : PolyTime m) (hB : PolyTime B) :
    (PolyTime fun ξ => arithPackageGen.addCanGen (B ξ)) ∧
      (PolyTime fun ξ => arithPackageGen.sumSuccGen (m ξ) (B ξ)) ∧
      PolyTime fun ξ => arithPackageGen.mulEqZeroGen (B ξ) :=
  ⟨by rw [arithPackageGen_addCanGen]; exact addCanLawN.gen_polyTime hB,
    by rw [arithPackageGen_sumSuccGen]; exact sumSuccLawN.gen_polyTime hm hB,
    by rw [arithPackageGen_mulEqZeroGen]; exact mulEqZeroLawN.gen_polyTime hB⟩

end

end ArithImpl

end TC0SubExp
