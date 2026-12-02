import TC0SubExp.Uniform.Pilot.AddLaw
import TC0SubExp.Uniform.Pilot.LawToolsCert

/-!
# Certificate of the generator of congruence of addition (pilot U0, part P2)

The generator `uaddCongrLaw.gen τ κ W X X' Y Y' n` is a polynomial-time function of the input
`x`, in every `PolyTimeLawModel`, when

* the bit sequences are given as functions `X : α → BitSeq W` with `(x, i) ↦ X x i`
  polynomial-time, **the index `i` in unary** (the convention of the design note for bit
  sequences as functions);
* the width `n x` is polynomial-time (in unary);
* the generator `κ` of the carry recurrence is polynomial-time on these operands,
  `(x, i) ↦ κ W (X x) (Y x) i`.

Nothing is assumed about the generator `τ` of the small-tautology lemma: it is applied to the
two abstract laws only, which are constants (`stepOfAbstract.gen_polyTime`).

The proof rewrites the generator by `uaddCongrLaw.gen_eq` (the form found by unification, by
`rfl`) and applies `invariantGen_polyTime`; the leaves are closed by `fun_prop`. The standard
tactic alone does not prove it: the family of the steps is a function of `(x, i)`, and
`fun_prop` does not find the uncurried compositions `(x, i) ↦ X x (i + 1)` by itself
(`PolyTime.comp₂`, stated by hand), and it does not use a hypothesis about the parameter `κ`
applied to functions of the input (the concatenations are assembled by hand).

`carry_polyTime`, `carryTerm_polyTime`: the carry-lookahead formulas are polynomial-time
functions of `(x, i)` (the first two of the "about 150 operations on bit sequences" of the
design note, Section 3.2).
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

variable [PolyTimeLawModel] {α W : Type} [HasCode α] [HasCode W]

/-! ### The carry formulas as functions of a unary index -/

/-- The carry terms are polynomial-time in `(x, i, j)`. -/
theorem carryTerm_polyTime {X Y : α → BitSeq W} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime (fun q : (α × ℕ) × ℕ => carryTerm (X q.1.1) (Y q.1.1) q.1.2 q.2) := by
  have a1 : PolyTime (fun q : (α × ℕ) × ℕ => X q.1.1 q.2) :=
    PolyTime.comp₂ (f := fun x k => X x k) hX (by fun_prop) (by fun_prop)
  have a2 : PolyTime (fun q : (α × ℕ) × ℕ => Y q.1.1 q.2) :=
    PolyTime.comp₂ (f := fun x k => Y x k) hY (by fun_prop) (by fun_prop)
  have b1 : PolyTime (fun r : ((α × ℕ) × ℕ) × ℕ => X r.1.1.1 (r.1.2 + 1 + r.2)) :=
    PolyTime.comp₂ (f := fun x k => X x k) hX (by fun_prop) (by fun_prop)
  have b2 : PolyTime (fun r : ((α × ℕ) × ℕ) × ℕ => Y r.1.1.1 (r.1.2 + 1 + r.2)) :=
    PolyTime.comp₂ (f := fun x k => Y x k) hY (by fun_prop) (by fun_prop)
  have h : PolyTime (fun q : (α × ℕ) × ℕ =>
      (X q.1.1 q.2 :: Y q.1.1 q.2 :: (List.range (q.1.2 - (q.2 + 1))).map fun m =>
        thr 1 [X q.1.1 (q.2 + 1 + m), Y q.1.1 (q.2 + 1 + m)])) := by
    have hm : PolyTime (fun q : (α × ℕ) × ℕ => (List.range (q.1.2 - (q.2 + 1))).map fun m =>
        thr 1 [X q.1.1 (q.2 + 1 + m), Y q.1.1 (q.2 + 1 + m)]) :=
      PolyTime.map (f := fun (q : (α × ℕ) × ℕ) (m : ℕ) =>
        thr 1 [X q.1.1 (q.2 + 1 + m), Y q.1.1 (q.2 + 1 + m)]) (by fun_prop) (by fun_prop)
    fun_prop
  have h' := PolyTime.thr h.length h
  refine h'.congr fun q => ?_
  simp [carryTerm, Formula.and, Formula.or, List.range'_eq_map_range]

/-- The carries are polynomial-time in `(x, i)`, the position `i` in unary. -/
@[blueprint "uni:carry-poly-time"
  (statement := /-- If the bits $(x,i)\mapsto X_x(i)$ and $(x,i)\mapsto Y_x(i)$ of two bit
    sequences that depend on the input $x$ are polynomial-time ($i$ in unary), then so is the
    carry $(x,i)\mapsto C_i(X_x,Y_x)$. -/)]
theorem carry_polyTime {X Y : α → BitSeq W} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime (fun p : α × ℕ => carry (X p.1) (Y p.1) p.2) := by
  have h : PolyTime (fun p : α × ℕ =>
      thr 1 ((List.range p.2).map fun j => carryTerm (X p.1) (Y p.1) p.2 j)) :=
    PolyTime.thr (PolyTime.const 1)
      (PolyTime.map (f := fun (p : α × ℕ) (j : ℕ) => carryTerm (X p.1) (Y p.1) p.2 j)
        (carryTerm_polyTime hX hY) (by fun_prop))
  exact h.congr fun p => rfl

/-! ### The law -/

/-- Certificate of the generator of congruence of addition, relative to a certificate of the
generator of the carry recurrence on the operands. -/
@[blueprint "uni:uadd-congr-law-gen-poly-time"
  (statement := /-- \emph{The generator of congruence of addition is polynomial-time.} In
    every model of polynomial-time computation for the law tools: let the bit sequences
    $X,X',Y,Y'$ and the width $n$ depend on the input $x$ so that the maps
    $(x,i)\mapsto X_x(i)$, \dots{} and $x\mapsto n_x$ are polynomial-time (indices and width in
    unary), and let the generator $\kappa$ of the carry recurrence be polynomial-time on
    $(X,Y)$ and on $(X',Y')$ as a function of $(x,i)$. Then
    $x\mapsto\mathrm{gen}_{\tau,\kappa}(X_x,X'_x,Y_x,Y'_x,n_x)$ is polynomial-time, for every
    $\tau$. -/)]
theorem uaddCongrLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0})
    {X X' Y Y' : α → BitSeq W} {n : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2) (hn : PolyTime n)
    (hκ : PolyTime fun p : α × ℕ => κ W (X p.1) (Y p.1) p.2)
    (hκ' : PolyTime fun p : α × ℕ => κ W (X' p.1) (Y' p.1) p.2) :
    PolyTime (fun x => uaddCongrLaw.gen τ κ W (X x) (X' x) (Y x) (Y' x) (n x)) := by
  simp only [uaddCongrLaw.gen_eq]
  have hC := carry_polyTime hX hY
  have hC' := carry_polyTime hX' hY'
  -- the hypotheses of the law at a position, as lines taken by position
  have hlines : ∀ {Z Z' : α → BitSeq W}, PolyTime (fun p : α × ℕ => Z p.1 p.2) →
      PolyTime (fun p : α × ℕ => Z' p.1 p.2) →
      PolyTime (fun p : α × ℕ => (((List.range (n p.1)).flatMap fun k =>
        (Formula.iffSeqs (Z p.1 k) (Z' p.1 k)).map hypLe.gen).drop (2 * p.2)).take 2) := by
    intro Z Z' hZ hZ'
    have a1 : PolyTime (fun q : (α × ℕ) × ℕ => Z q.1.1 q.2) :=
      PolyTime.comp₂ (f := fun x k => Z x k) hZ (by fun_prop) (by fun_prop)
    have a2 : PolyTime (fun q : (α × ℕ) × ℕ => Z' q.1.1 q.2) :=
      PolyTime.comp₂ (f := fun x k => Z' x k) hZ' (by fun_prop) (by fun_prop)
    have h1 : PolyTime (fun q : (α × ℕ) × ℕ =>
        (Formula.iffSeqs (Z q.1.1 q.2) (Z' q.1.1 q.2)).map hypLe.gen) := by
      simp only [Formula.iffSeqs, List.map_cons, List.map_nil]
      fun_prop
    have h2 : PolyTime (fun p : α × ℕ => (List.range (n p.1)).flatMap fun k =>
        (Formula.iffSeqs (Z p.1 k) (Z' p.1 k)).map hypLe.gen) :=
      PolyTime.flatMap (f := fun (p : α × ℕ) (k : ℕ) =>
        (Formula.iffSeqs (Z p.1 k) (Z' p.1 k)).map hypLe.gen) h1 (by fun_prop)
    fun_prop
  have hlX := hlines hX hX'
  have hlY := hlines hY hY'
  -- the invariant at a position, as two lines
  have hinv : PolyTime (fun p : α × ℕ => (Formula.iffSeqs (carry (X p.1) (Y p.1) p.2)
      (carry (X' p.1) (Y' p.1) p.2)).map hypLe.gen) := by
    simp only [Formula.iffSeqs, List.map_cons, List.map_nil]
    fun_prop
  have hCs : PolyTime (fun p : α × ℕ => carry (X p.1) (Y p.1) (p.2 + 1)) :=
    PolyTime.comp₂ (f := fun x k => carry (X x) (Y x) k) hC (by fun_prop) (by fun_prop)
  have hCs' : PolyTime (fun p : α × ℕ => carry (X' p.1) (Y' p.1) (p.2 + 1)) :=
    PolyTime.comp₂ (f := fun x k => carry (X' x) (Y' x) k) hC' (by fun_prop) (by fun_prop)
  refine invariantGen_polyTime ?_ ?_ hn ?_
  · -- the base
    have h0 : PolyTime (fun x => carry (X x) (Y x) 0) :=
      PolyTime.comp₂ (f := fun x k => carry (X x) (Y x) k) hC (by fun_prop) (by fun_prop)
    fun_prop
  · -- the steps
    refine stepOfAbstract.gen_polyTime τ _ (fun v => ?_) ?_
    · fin_cases v <;> assumption
    · exact (((hκ.append hκ').append hlX).append hlY).append hinv
  · -- the conclusions
    have hlast : PolyTime (fun x => (Formula.iffSeqs (carry (X x) (Y x) (n x))
        (carry (X' x) (Y' x) (n x))).map hypLe.gen) := by
      have c1 : PolyTime (fun x => carry (X x) (Y x) (n x)) :=
        PolyTime.comp₂ (f := fun x k => carry (X x) (Y x) k) hC (by fun_prop) hn
      have c2 : PolyTime (fun x => carry (X' x) (Y' x) (n x)) :=
        PolyTime.comp₂ (f := fun x k => carry (X' x) (Y' x) k) hC' (by fun_prop) hn
      simp only [Formula.iffSeqs, List.map_cons, List.map_nil]
      fun_prop
    refine PolyTime.append (PolyTime.flatMap ?_ (by fun_prop)) hlast
    refine stepOfAbstract.gen_polyTime τ _ (fun v => ?_) ?_
    · fin_cases v <;> assumption
    · exact (hlX.append hlY).append hinv

end ArithImpl

end TC0SubExp
