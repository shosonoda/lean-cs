import TC0SubExp.Uniform.Pilot.CertFOModel
import TC0SubExp.ArithImpl.ProdPackage

/-!
# The encoding of first-order expressions by a recursion of bounded depth (stage U4, part P0)

The library's encoding `Cert.enc T` of an expression is a structural recursion on the expression.
A polynomial-time certificate of it would need a recursion on trees, and its value is exponential
in the depth of an expression (`mul` doubles the width). The compile layer therefore uses the
encoding **by a recursion on a bound `k`** (a constant at use, not data):

* `Cert.Tpl`: the templates of the constructed arithmetic package (`tpl_eq`).
* `Cert.encN k e`: the encoding of a first-order expression at depth bound `k`. The leaves
  (`const`, `tab`) are the library's encodings of the leaves; an operation at bound `0` is
  encoded as the constant `0` (a value outside every statement); an operation at bound `k + 1`
  applies the operation of `Cert.enc` to the encodings at bound `k` of its arguments.
* `Cert.encAtomN k`, `Cert.encJN k`: atoms and judgements.
* `Cert.encN_eq`, `encAtomN_eq`, `encJN_eq`: at depth at most `k` they are the library's
  encodings of the translations to `Cert.Expr` (no hypothesis on the tables is needed).

The certificates are in `TC0SubExp/Uniform/Compile/EncCert.lean`.
-/

namespace TC0SubExp

namespace Cert

open CertFO

universe u

/-- The templates of the constructed arithmetic package (computable; `tpl_eq`). -/
abbrev Tpl : ArithTemplates :=
  ⟨ArithImpl.addTemplate, ArithImpl.mulTemplate, ArithImpl.sumTemplate, ArithImpl.prodTemplate⟩

/-- The templates `Tpl` are those of the constructed package `ArithImpl.arithPackage`. -/
theorem tpl_eq : Tpl = ArithImpl.arithPackage.toArithTemplates := rfl

variable {V : Type u}

/-- The encoding of an iterated sum from the encodings of its terms (the case `sum` of
`Cert.enc`). -/
def sumEnc (T : ArithTemplates) (L : List (Σ B : ℕ, Interface V B)) : Σ B : ℕ, Interface V B :=
  ⟨maxWidth L + Nat.clog 2 (L.length + 1),
    T.sumOf fun t : Fin L.length => resize (L.get t).2 (maxWidth L)⟩

/-- The encoding of an iterated product from the encodings of its factors (the case `prod` of
`Cert.enc`). -/
def prodEnc (T : ArithTemplates) (L : List (Σ B : ℕ, Interface V B)) :
    Σ B : ℕ, Interface V B :=
  ⟨L.length * maxWidth L + 1,
    T.prodOf fun t : Fin L.length => resize (L.get t).2 (maxWidth L)⟩

theorem enc_sum_eq (T : ArithTemplates) (es : List (Expr V)) :
    enc T (.sum es) = sumEnc T (es.map (enc T)) := by
  rw [enc, encList_eq_map]
  rfl

theorem enc_prod_eq (T : ArithTemplates) (es : List (Expr V)) :
    enc T (.prod es) = prodEnc T (es.map (enc T)) := by
  rw [enc, encList_eq_map]
  rfl

/-- The encoding of a first-order expression by a recursion of depth `k`. -/
@[blueprint "uni:compile-encn"
  (statement := /-- For a bound $k$ and a first-order expression $e$, the \emph{encoding at
    depth $k$} $[\![e]\!]_k$: a constant or a table term is encoded as by $[\![\cdot]\!]$ (the
    table term with its table function); an operation at bound $0$ is encoded as the constant
    $0$; at bound $k+1$, $[\![-a]\!]_{k+1}=\mathsf{Neg}([\![a]\!]_k)$,
    $[\![a+b]\!]_{k+1}=\mathsf{Add}([\![a]\!]_k,[\![b]\!]_k)$, and the same for $\cdot$,
    $\sum$ and $\prod$, with the templates of the constructed arithmetic package. -/)]
def encN : ℕ → FExpr V → Σ B : ℕ, Interface V B
  | _, .const c => enc Tpl (.const c)
  | _, .tab xs vals => enc Tpl (.tab xs (tabFun xs.length vals))
  | 0, .neg _ => enc Tpl (.const 0)
  | 0, .add _ _ => enc Tpl (.const 0)
  | 0, .mul _ _ => enc Tpl (.const 0)
  | 0, .sum _ => enc Tpl (.const 0)
  | 0, .prod _ => enc Tpl (.const 0)
  | k + 1, .neg a => ⟨(encN k a).1, (encN k a).2.neg⟩
  | k + 1, .add a b => ⟨max (encN k a).1 (encN k b).1 + 1, Tpl.addPad (encN k a).2 (encN k b).2⟩
  | k + 1, .mul a b => ⟨2 * max (encN k a).1 (encN k b).1, Tpl.mulPad (encN k a).2 (encN k b).2⟩
  | k + 1, .sum es => sumEnc Tpl (es.map (encN k))
  | k + 1, .prod es => prodEnc Tpl (es.map (encN k))

/-- **The encoding at depth `k` is the library's encoding** at operation depth at most `k`. -/
@[blueprint "uni:compile-encn-eq"
  (statement := /-- If $\mathrm{od}(e)\le k$ then $[\![e]\!]_k$ is the encoding
    $[\![e]\!]$ of the expression $e$ (read as an expression of the certified calculus) for the
    templates of the constructed arithmetic package. -/)]
theorem encN_eq : ∀ (k : ℕ) (e : FExpr V), e.opDepth ≤ k → encN k e = enc Tpl e.toExpr
  | 0, e, h => by
    cases e with
    | const c => rfl
    | tab xs vals => rfl
    | neg a => simp [FExpr.opDepth] at h
    | add a b => simp [FExpr.opDepth] at h
    | mul a b => simp [FExpr.opDepth] at h
    | sum es => simp [FExpr.opDepth] at h
    | prod es => simp [FExpr.opDepth] at h
  | k + 1, e, h => by
    have hl : ∀ es : List (FExpr V), FExpr.opDepthList es ≤ k →
        es.map (encN k) = (FExpr.toExprList es).map (enc Tpl) := by
      intro es hes
      rw [FExpr.toExprList_eq_map, List.map_map]
      refine List.map_congr_left fun e he => ?_
      exact encN_eq k e ((FExpr.opDepth_le_of_mem he).trans hes)
    cases e with
    | const c => rfl
    | tab xs vals => rfl
    | neg a =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right] at h
      simp only [encN, FExpr.toExpr, enc]
      rw [encN_eq k a h]
    | add a b =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right, max_le_iff] at h
      simp only [encN, FExpr.toExpr, enc]
      rw [encN_eq k a h.1, encN_eq k b h.2]
    | mul a b =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right, max_le_iff] at h
      simp only [encN, FExpr.toExpr, enc]
      rw [encN_eq k a h.1, encN_eq k b h.2]
    | sum es =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right] at h
      simp only [encN, FExpr.toExpr, enc_sum_eq, hl es h]
    | prod es =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right] at h
      simp only [encN, FExpr.toExpr, enc_prod_eq, hl es h]

/-- The formula of a first-order atom, with the encodings at depth `k`. -/
@[blueprint "uni:compile-encatomn"
  (statement := /-- The formula of a first-order atom with the encodings at depth $k$: a
    literal is the PTK literal, $a=b$ is $\mathrm{Eq}([\![a]\!]_k,[\![b]\!]_k)$, $0\le a$ is
    $\neg[\![a]\!]_k^\pm$. -/)]
def encAtomN (k : ℕ) : FAtom V → Formula V
  | .lit v b => Formula.ofLit (v, b)
  | .eq a b => eqFormula (encN k a).2 (encN k b).2
  | .nonneg a => Formula.neg (encN k a).2.sign

/-- The sequent of a first-order judgement, with the encodings at depth `k`. -/
@[blueprint "uni:compile-encjn"
  (statement := /-- The sequent of a first-order judgement $\Gamma\Rightarrow\Delta$ with the
    encodings at depth $k$: the formulas of the atoms of $\Gamma$ and of $\Delta$, in the same
    order. -/)]
def encJN (k : ℕ) (J : FJudgement V) : Sequent V :=
  J.ante.map (encAtomN k) ⟹ J.succ.map (encAtomN k)

/-- The formula of an atom at depth `k` is the library's formula, at depth at most `k`. -/
theorem encAtomN_eq {k : ℕ} {P : FAtom V} (h : P.depth ≤ k) :
    encAtomN k P = encAtom Tpl P.toAtom := by
  cases P with
  | lit v b => rfl
  | eq a b =>
    simp only [FAtom.depth, max_le_iff] at h
    simp only [encAtomN, FAtom.toAtom, encAtom]
    rw [encN_eq k a h.1, encN_eq k b h.2]
  | nonneg a =>
    simp only [FAtom.depth] at h
    simp only [encAtomN, FAtom.toAtom, encAtom]
    rw [encN_eq k a h]

/-- **The sequent of a judgement at depth `k` is the library's sequent**, at depth at most
`k`. -/
@[blueprint "uni:compile-encjn-eq"
  (statement := /-- If the operation depth of a first-order judgement $J$ is at most $k$, its
    sequent with the encodings at depth $k$ is the sequent $[\![J]\!]$ of $J$ (read as a
    judgement of the certified calculus) for the templates of the constructed arithmetic
    package. -/)]
theorem encJN_eq {k : ℕ} {J : FJudgement V} (h : J.depth ≤ k) :
    encJN k J = encJ Tpl J.toJ := by
  simp only [FJudgement.depth, max_le_iff] at h
  have hl : ∀ Ps : List (FAtom V), FAtom.depthList Ps ≤ k →
      Ps.map (encAtomN k) = (Ps.map FAtom.toAtom).map (encAtom Tpl) := by
    intro Ps hPs
    rw [List.map_map]
    exact List.map_congr_left fun P hP =>
      encAtomN_eq ((FAtom.depth_le_of_mem hP).trans hPs)
  simp only [encJN, encJ, FJudgement.toJ, hl _ h.1, hl _ h.2]

end Cert

end TC0SubExp
