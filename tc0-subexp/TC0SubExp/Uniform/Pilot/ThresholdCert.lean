import TC0SubExp.Uniform.Pilot.Threshold
import TC0SubExp.Uniform.Pilot.ComposeCert

/-!
# Certificates of the generators of `Threshold.lean` (pilot U0, part P1)

For every generator of `TC0SubExp/Uniform/Pilot/Threshold.lean`: it is polynomial-time in every
`PolyTimeListModel`, as a function of its data (numbers in unary). The certificates are local
`fun_prop` lemmas, as in `ComposeCert.lean`. Four kinds occur:

* a generator without recursion and without case distinction: `gen_cert [X.gen, X.pack]`;
* a generator defined by `if` on the data (`thrSuccLe`, `thrMono`): the same tactic, with the
  two lemmas that move the first projection inside the `if`;
* a generator defined by cases on a number (`thrMonoStep`): `PolyTime.natCases`, the two
  unfolding equations by `rfl`, the standard tactic for each case;
* a recursive generator: `PolyTime.listRecAppend` for the recursion on a list
  (`derivesAllThrMono`; the unfolding equations hold by `rfl`) and `PolyTime.natRecWrap` for the
  recursion on a number (`thrAddLe`; the unfolding equation needs the shape of the generator of
  the cut, `cutLe.gen_eq`). No size hypothesis occurs: a generator only appends lines.
-/

namespace TC0SubExp

open Formula

namespace PTK

variable [PolyTimeListModel] {α W : Type} [HasCode α] [HasCode W]
  {A : α → Formula W} {As Γ Δ Γ' Δ' Γ₁ Γ₂ Δ₁ Δ₂ : α → List (Formula W)}
  {π π₁ π₂ : α → Derivation W} {S : α → Sequent W} {i j k J : α → ℕ}

/-- The successor of a number in unary (the synthesized generators contain `Nat.succ j` where
a proof of the library used `Nat.lt_succ_of_le`). -/
@[fun_prop] theorem _root_.TC0SubExp.PolyTime.natSucc {n : α → ℕ} (hn : PolyTime n) :
    PolyTime (fun x => (n x).succ) :=
  PolyTime.add hn (PolyTime.const 1)

/-! ### Budget forms and constants -/

@[fun_prop] theorem monoSeq_polyTime (hAs : PolyTime As) (hj : PolyTime j) :
    PolyTime (fun x => monoSeq (As x) (j x)) := by
  simp only [monoSeq]
  fun_prop

@[fun_prop] theorem hypLe.gen_polyTime (hS : PolyTime S) :
    PolyTime (fun x => hypLe.gen (S x)) := by
  gen_cert [hypLe.gen, hypLe.pack]

@[fun_prop] theorem rule₀Le.gen_polyTime (hS : PolyTime S) :
    PolyTime (fun x => rule₀Le.gen (S x)) := by
  gen_cert [rule₀Le.gen, rule₀Le.pack]

@[fun_prop] theorem rule₁Le.gen_polyTime (hS : PolyTime S) (hπ : PolyTime π) :
    PolyTime (fun x => rule₁Le.gen (S x) (π x)) := by
  gen_cert [rule₁Le.gen, rule₁Le.pack]

@[fun_prop] theorem rule₂Le.gen_polyTime (hS : PolyTime S) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) : PolyTime (fun x => rule₂Le.gen (S x) (π₁ x) (π₂ x)) := by
  gen_cert [rule₂Le.gen, rule₂Le.pack]

@[fun_prop] theorem weakenLe.gen_polyTime
    (hΓ' : PolyTime Γ') (hΔ' : PolyTime Δ') (hπ : PolyTime π) :
    PolyTime (fun x => weakenLe.gen (Γ x) (Δ x) (Γ' x) (Δ' x) (π x)) := by
  gen_cert [weakenLe.gen, weakenLe.pack]

@[fun_prop] theorem cutLe.gen_polyTime (hA : PolyTime A)
    (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x =>
      cutLe.gen (A x) (Γ₁ x) (Γ₂ x) (Δ₁ x) (Δ₂ x) (Γ x) (Δ x) (π₁ x) (π₂ x)) := by
  gen_cert [cutLe.gen, cutLe.pack]

@[fun_prop] theorem thrZero.gen_polyTime (hAs : PolyTime As) :
    PolyTime (fun x => thrZero.gen (As x)) := by
  gen_cert [thrZero.gen, thrZero.pack]

@[fun_prop] theorem thrOfLengthLt.gen_polyTime (hAs : PolyTime As) (hj : PolyTime j) :
    PolyTime (fun x => thrOfLengthLt.gen (As x) (j x)) := by
  gen_cert [thrOfLengthLt.gen, thrOfLengthLt.pack]

@[fun_prop] theorem thrSuccNil.gen_polyTime (hj : PolyTime j) :
    PolyTime (fun x => (thrSuccNil.gen (j x) : Derivation W)) := by
  gen_cert [thrSuccNil.gen, thrSuccNil.pack]

@[fun_prop] theorem thrMonoNil.gen_polyTime (hj : PolyTime j) :
    PolyTime (fun x => (thrMonoNil.gen (j x) : Derivation W)) := by
  gen_cert [thrMonoNil.gen, thrMonoNil.pack]

/-! ### Monotonicity: case distinctions and recursions -/

/-- Certificate of a generator defined by cases on a number. -/
@[fun_prop] theorem thrMonoStep.gen_polyTime (hA : PolyTime A) (hAs : PolyTime As)
    (hj : PolyTime j) : PolyTime (fun x => thrMonoStep.gen (A x) (As x) (j x)) := by
  refine PolyTime.natCases (F := fun x k => thrMonoStep.gen (A x) (As x) k) (fun _ => rfl)
    (fun _ _ => rfl) ?_ ?_ hj
  · gen_cert [thrMonoStep.gen, thrMonoStep.pack]
  · gen_cert [thrMonoStep.gen, thrMonoStep.pack]

/-- Certificate of a generator defined by structural recursion on a list (a dag-like
induction: each level appends one chunk). -/
@[fun_prop] theorem derivesAllThrMono.gen_polyTime (hAs : PolyTime As) (hJ : PolyTime J) :
    PolyTime (fun x => derivesAllThrMono.gen (As x) (J x)) := by
  refine PolyTime.listRecAppend (f := fun x l => derivesAllThrMono.gen l (J x))
    (fun x => derivesAllThrMono.gen_nil (J x))
    (fun x A r => derivesAllThrMono.gen_cons A r (J x)) ?_ ?_ hAs
  · fun_prop
  · fun_prop

/-- Certificate of a generator defined by `if` on the data. -/
@[fun_prop] theorem thrSuccLe.gen_polyTime [DecidableEq W] (hAs : PolyTime As)
    (hj : PolyTime j) : PolyTime (fun x => thrSuccLe.gen (As x) (j x)) := by
  gen_cert [thrSuccLe.gen, thrSuccLe.pack, apply_dite Subtype.val, dite_eq_ite]

/-- Certificate of a generator defined by recursion on a number: each step wraps the previous
derivation. -/
@[fun_prop] theorem thrAddLe.gen_polyTime [DecidableEq W] (hAs : PolyTime As) (hi : PolyTime i)
    (hk : PolyTime k) : PolyTime (fun x => thrAddLe.gen (As x) (i x) (k x)) := by
  refine PolyTime.natRecWrap (f := fun x n => thrAddLe.gen (As x) (i x) n) (fun _ => rfl)
    (fun x n => cutLe.gen_eq _ _ _ _ _ _ _ (thrSuccLe.gen (As x) (i x + n))
      (thrAddLe.gen (As x) (i x) n)) ?_ ?_ ?_ hk
  · gen_cert [thrAddLe.gen, thrAddLe.pack]
  · fun_prop
  · fun_prop

@[fun_prop] theorem thrMono.gen_polyTime [DecidableEq W] (hAs : PolyTime As) (hi : PolyTime i)
    (hj : PolyTime j) : PolyTime (fun x => thrMono.gen (As x) (i x) (j x)) := by
  gen_cert [thrMono.gen, thrMono.pack, apply_dite Subtype.val, dite_eq_ite]

/-! ### The final statements as functions of one tuple of data -/

/-- The derivation of `thr j As ⟹ thr i As` is written in polynomial time from the list `As`
and the two indices in unary, in every model with lists. -/
@[blueprint "uni:thr-mono-poly-time"
  (statement := /-- In every model of polynomial-time computation with lists, the generator of
    the derivation of $T_{m,j}(\mathbf A)\Rightarrow T_{m,i}(\mathbf A)$ (monotonicity in the
    index, $i\le j$) is a polynomial-time function of $(\mathbf A,i,j)$, with $i$ and $j$ in
    unary. -/)]
theorem thrMono_gen_polyTime [DecidableEq W] :
    PolyTime (fun p : List (Formula W) × ℕ × ℕ => thrMono.gen p.1 p.2.1 p.2.2) := by
  fun_prop

end PTK

end TC0SubExp
