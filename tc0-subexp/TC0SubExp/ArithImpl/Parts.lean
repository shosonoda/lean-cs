import TC0SubExp.Defs.ArithParts

/-!
# The arithmetic package in four parts: basic facts

Theorem module on the definitions of `TC0SubExp.Defs.ArithParts`.

* The laws of a completion of partial templates are the laws of the full templates, by
  definition (`ArithTemplates.ofAdd_laws`, `ofAddSum_laws`, `ofAddSumMul_laws`): the dummy
  templates do not occur in them. This is the fact that makes `ArithPackage.ofParts` a
  repackaging.
* `ArithPackage.ofParts_templates`, `ofParts_d₀`, `ofParts_c₀`: the data of the assembled
  package.
* Larger constants: `AddPackage.relax`, `SumPackage.relax`, `MulPackage.relax` (a package with
  constants `d ≥ d₀`, `c ≥ c₀`; the templates are unchanged). A constructed addition package
  becomes the parent of an iterated-addition package with larger constants in this way.
* The converse splitting: `ArithPackage.toMulPackage`, `ArithPackage.toProdExtension`, and
  `ArithPackage.ofParts_toParts` (the round trip gives back the templates and the constants).
  Hence lemmas proved over a `SumPackage` or a `MulPackage` apply to every `ArithPackage`.
* `ArithPackage.nonempty_iff`: an arithmetic package exists iff a multiplication package with
  an iterated-multiplication extension exists.
-/

namespace TC0SubExp

/-! ### The laws do not depend on the dummy templates -/

namespace ArithTemplates

@[blueprint "lem:arith-parts-ofadd-laws"
  (statement := /-- For arithmetic templates $T$ and the completion $T'$ of the addition
    template of $T$ by dummy templates, each of the eight laws of $\mathsf{Add}$ (canonical
    output, padding, commutativity, associativity, zero, negative, O2, O3) is the same law for
    $T'$ and for $T$ (by definition: only $\mathsf{Add}$ occurs in them). -/)]
theorem ofAdd_laws (T : ArithTemplates) (B : ℕ) :
    (ofAdd T.add).addCanLaw B = T.addCanLaw B ∧
    (∀ (B' : ℕ) (h : B ≤ B'), (ofAdd T.add).addPaddingLaw B B' h = T.addPaddingLaw B B' h) ∧
    (ofAdd T.add).addCommLaw B = T.addCommLaw B ∧
    (ofAdd T.add).addAssocLaw B = T.addAssocLaw B ∧
    (ofAdd T.add).addZeroLaw B = T.addZeroLaw B ∧
    (ofAdd T.add).addNegLaw B = T.addNegLaw B ∧
    (ofAdd T.add).addNonnegLaw B = T.addNonnegLaw B ∧
    (ofAdd T.add).addEqZeroLaw B = T.addEqZeroLaw B :=
  ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[blueprint "lem:arith-parts-ofaddsum-laws"
  (statement := /-- For arithmetic templates $T$ and the completion $T'$ of its templates
    $\mathsf{Add}$, $\mathsf{Sum}$ by dummy templates, the three laws of $\mathsf{Sum}$
    (canonical output, padding, recurrence) are the same laws for $T'$ and for $T$. -/)]
theorem ofAddSum_laws (T : ArithTemplates) (m B : ℕ) :
    (ofAddSum T.add T.sum).sumCanLaw m B = T.sumCanLaw m B ∧
    (∀ (B' : ℕ) (h : B ≤ B'),
      (ofAddSum T.add T.sum).sumPaddingLaw m B B' h = T.sumPaddingLaw m B B' h) ∧
    (ofAddSum T.add T.sum).sumSuccLaw m B = T.sumSuccLaw m B :=
  ⟨rfl, fun _ _ => rfl, rfl⟩

@[blueprint "lem:arith-parts-ofaddsummul-laws"
  (statement := /-- For arithmetic templates $T$ and the completion $T'$ of its templates
    $\mathsf{Add}$, $\mathsf{Sum}$, $\mathsf{Mul}$ by a dummy template for $\mathsf{Prod}$, the
    eight laws of $\mathsf{Mul}$ (canonical output, padding, commutativity, associativity, one,
    distributivity, O1, O4) are the same laws for $T'$ and for $T$. -/)]
theorem ofAddSumMul_laws (T : ArithTemplates) (B : ℕ) :
    (ofAddSumMul T.add T.sum T.mul).mulCanLaw B = T.mulCanLaw B ∧
    (∀ (B' : ℕ) (h : B ≤ B'),
      (ofAddSumMul T.add T.sum T.mul).mulPaddingLaw B B' h = T.mulPaddingLaw B B' h) ∧
    (ofAddSumMul T.add T.sum T.mul).mulCommLaw B = T.mulCommLaw B ∧
    (ofAddSumMul T.add T.sum T.mul).mulAssocLaw B = T.mulAssocLaw B ∧
    (ofAddSumMul T.add T.sum T.mul).mulOneLaw B = T.mulOneLaw B ∧
    (ofAddSumMul T.add T.sum T.mul).mulAddLaw B = T.mulAddLaw B ∧
    (ofAddSumMul T.add T.sum T.mul).sqNonnegLaw B = T.sqNonnegLaw B ∧
    (ofAddSumMul T.add T.sum T.mul).mulEqZeroLaw B = T.mulEqZeroLaw B :=
  ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ArithTemplates

/-! ### The assembled package -/

@[blueprint "lem:arith-parts-ofparts-data"
  (statement := /-- The package assembled from a multiplication package $M$ and an extension
    $E$ has the templates of $M$ and $E$ and the constants $\max(d_M,d_E)$,
    $\max(c_M,c_E)$. -/)]
theorem ArithPackage.ofParts_data (M : MulPackage) (E : ProdExtension M) :
    (ArithPackage.ofParts M E).toArithTemplates = E.templates ∧
      (ArithPackage.ofParts M E).d₀ = max M.d₀ E.d₀ ∧
      (ArithPackage.ofParts M E).c₀ = max M.c₀ E.c₀ :=
  ⟨rfl, rfl, rfl⟩

/-! ### Larger constants -/

/-- An addition package with larger constants (the same template). -/
@[blueprint "def:arith-parts-add-relax"
  (statement := /-- An addition package with constants $(d_0,c_0)$ is an addition package
    with any constants $d\ge d_0$, $c\ge c_0$ (the same template; derivability is monotone in
    the bounds and $c_0B^{c_0}\le c\,B^c$ for $B\ge1$). -/)]
def AddPackage.relax (P : AddPackage) {d c : ℕ} (hd : P.d₀ ≤ d) (hc : P.c₀ ≤ c) :
    AddPackage where
  add := P.add
  d₀ := d
  c₀ := c
  depth_add_le := fun B hB => (P.depth_add_le B hB).trans hd
  size_add_le := fun B hB => (P.size_add_le B hB).trans (ArithParts.bound_mono hc hB)
  val_add := P.val_add
  isCan_add := P.isCan_add
  addCanLaw_derivable := fun B hB =>
    (P.addCanLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  addPaddingLaw_derivable := fun B B' h hB =>
    (P.addPaddingLaw_derivable B B' h hB).of_le hd (ArithParts.bound_mono hc (hB.trans h))
  addCommLaw_derivable := fun B hB =>
    (P.addCommLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  addAssocLaw_derivable := fun B hB =>
    (P.addAssocLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  addZeroLaw_derivable := fun B hB =>
    (P.addZeroLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  addNegLaw_derivable := fun B hB =>
    (P.addNegLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  addNonnegLaw_derivable := fun B hB =>
    (P.addNonnegLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  addEqZeroLaw_derivable := fun B hB =>
    (P.addEqZeroLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)

/-- An iterated-addition package with larger constants (the same templates). -/
@[blueprint "def:arith-parts-sum-relax"
  (statement := /-- An iterated-addition package with constants $(d_0,c_0)$ is an
    iterated-addition package with any constants $d\ge d_0$, $c\ge c_0$ (the same
    templates). -/)]
def SumPackage.relax (P : SumPackage) {d c : ℕ} (hd : P.d₀ ≤ d) (hc : P.c₀ ≤ c) :
    SumPackage where
  toAddPackage := P.toAddPackage.relax hd hc
  sum := P.sum
  depth_sum_le := fun m B hB => (P.depth_sum_le m B hB).trans hd
  size_sum_le := fun m B hB =>
    (P.size_sum_le m B hB).trans (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))
  val_sum := P.val_sum
  isCan_sum := P.isCan_sum
  sumCanLaw_derivable := fun m B hB =>
    (P.sumCanLaw_derivable m B hB).of_le hd
      (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))
  sumPaddingLaw_derivable := fun m B B' h hB =>
    (P.sumPaddingLaw_derivable m B B' h hB).of_le hd
      (ArithParts.bound_mono hc ((hB.trans h).trans (Nat.le_add_left _ _)))
  sumSuccLaw_derivable := fun m B hB =>
    (P.sumSuccLaw_derivable m B hB).of_le hd
      (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))

/-- A multiplication package with larger constants (the same templates). -/
@[blueprint "def:arith-parts-mul-relax"
  (statement := /-- A multiplication package with constants $(d_0,c_0)$ is a multiplication
    package with any constants $d\ge d_0$, $c\ge c_0$ (the same templates). -/)]
def MulPackage.relax (P : MulPackage) {d c : ℕ} (hd : P.d₀ ≤ d) (hc : P.c₀ ≤ c) :
    MulPackage where
  toSumPackage := P.toSumPackage.relax hd hc
  mul := P.mul
  depth_mul_le := fun B hB => (P.depth_mul_le B hB).trans hd
  size_mul_le := fun B hB => (P.size_mul_le B hB).trans (ArithParts.bound_mono hc hB)
  val_mul := P.val_mul
  isCan_mul := P.isCan_mul
  mulCanLaw_derivable := fun B hB =>
    (P.mulCanLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  mulPaddingLaw_derivable := fun B B' h hB =>
    (P.mulPaddingLaw_derivable B B' h hB).of_le hd (ArithParts.bound_mono hc (hB.trans h))
  mulCommLaw_derivable := fun B hB =>
    (P.mulCommLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  mulAssocLaw_derivable := fun B hB =>
    (P.mulAssocLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  mulOneLaw_derivable := fun B hB =>
    (P.mulOneLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  mulAddLaw_derivable := fun B hB =>
    (P.mulAddLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  sqNonnegLaw_derivable := fun B hB =>
    (P.sqNonnegLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
  mulEqZeroLaw_derivable := fun B hB =>
    (P.mulEqZeroLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)

/-! ### Splitting an arithmetic package -/

/-- The multiplication package contained in an arithmetic package: its templates `add`, `sum`,
`mul`, its constants, and its 31 proof fields that do not mention `prod`. -/
@[blueprint "def:arith-parts-tomul"
  (statement := /-- Every arithmetic package contains a multiplication package: the templates
    $\mathsf{Add}$, $\mathsf{Sum}$, $\mathsf{Mul}$, the constants $d_0,c_0$ and the $31$ proof
    fields that do not mention $\mathsf{Prod}$. -/)]
def ArithPackage.toMulPackage (A : ArithPackage) : MulPackage where
  add := A.add
  d₀ := A.d₀
  c₀ := A.c₀
  depth_add_le := A.depth_add_le
  size_add_le := A.size_add_le
  val_add := A.val_add
  isCan_add := A.isCan_add
  addCanLaw_derivable := A.addCanLaw_derivable
  addPaddingLaw_derivable := A.addPaddingLaw_derivable
  addCommLaw_derivable := A.addCommLaw_derivable
  addAssocLaw_derivable := A.addAssocLaw_derivable
  addZeroLaw_derivable := A.addZeroLaw_derivable
  addNegLaw_derivable := A.addNegLaw_derivable
  addNonnegLaw_derivable := A.addNonnegLaw_derivable
  addEqZeroLaw_derivable := A.addEqZeroLaw_derivable
  sum := A.sum
  depth_sum_le := A.depth_sum_le
  size_sum_le := A.size_sum_le
  val_sum := A.val_sum
  isCan_sum := A.isCan_sum
  sumCanLaw_derivable := A.sumCanLaw_derivable
  sumPaddingLaw_derivable := A.sumPaddingLaw_derivable
  sumSuccLaw_derivable := A.sumSuccLaw_derivable
  mul := A.mul
  depth_mul_le := A.depth_mul_le
  size_mul_le := A.size_mul_le
  val_mul := A.val_mul
  isCan_mul := A.isCan_mul
  mulCanLaw_derivable := A.mulCanLaw_derivable
  mulPaddingLaw_derivable := A.mulPaddingLaw_derivable
  mulCommLaw_derivable := A.mulCommLaw_derivable
  mulAssocLaw_derivable := A.mulAssocLaw_derivable
  mulOneLaw_derivable := A.mulOneLaw_derivable
  mulAddLaw_derivable := A.mulAddLaw_derivable
  sqNonnegLaw_derivable := A.sqNonnegLaw_derivable
  mulEqZeroLaw_derivable := A.mulEqZeroLaw_derivable

/-- The iterated-multiplication extension contained in an arithmetic package. -/
@[blueprint "def:arith-parts-toprod"
  (statement := /-- Every arithmetic package contains an iterated-multiplication extension of
    its multiplication package: the template $\mathsf{Prod}$, the constants $d_0,c_0$ and the
    $7$ proof fields that mention $\mathsf{Prod}$. -/)]
def ArithPackage.toProdExtension (A : ArithPackage) : ProdExtension A.toMulPackage where
  prod := A.prod
  d₀ := A.d₀
  c₀ := A.c₀
  depth_prod_le := A.depth_prod_le
  size_prod_le := A.size_prod_le
  val_prod := A.val_prod
  isCan_prod := A.isCan_prod
  prodCanLaw_derivable := A.prodCanLaw_derivable
  prodPaddingLaw_derivable := A.prodPaddingLaw_derivable
  prodSuccLaw_derivable := A.prodSuccLaw_derivable

@[blueprint "lem:arith-parts-roundtrip"
  (statement := /-- \emph{Round trip.} Splitting an arithmetic package $A$ into its
    multiplication package and its iterated-multiplication extension and assembling them again
    gives a package with the templates and the constants of $A$. -/)]
theorem ArithPackage.ofParts_toParts (A : ArithPackage) :
    (ArithPackage.ofParts A.toMulPackage A.toProdExtension).toArithTemplates =
        A.toArithTemplates ∧
      (ArithPackage.ofParts A.toMulPackage A.toProdExtension).d₀ = A.d₀ ∧
      (ArithPackage.ofParts A.toMulPackage A.toProdExtension).c₀ = A.c₀ :=
  ⟨rfl, max_self _, max_self _⟩

@[blueprint "lem:arith-parts-nonempty"
  (statement := /-- An arithmetic package exists iff there is a multiplication package with an
    iterated-multiplication extension. -/)]
theorem ArithPackage.nonempty_iff :
    Nonempty ArithPackage ↔ ∃ M : MulPackage, Nonempty (ProdExtension M) :=
  ⟨fun ⟨A⟩ => ⟨A.toMulPackage, ⟨A.toProdExtension⟩⟩,
    fun ⟨M, ⟨E⟩⟩ => ⟨ArithPackage.ofParts M E⟩⟩

end TC0SubExp
