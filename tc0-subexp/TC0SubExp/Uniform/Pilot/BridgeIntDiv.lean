import TC0SubExp.Uniform.Side.LinAlgCert
import TC0SubExp.Uniform.Pilot.BridgeCertFO
import TC0SubExp.Uniform.Pilot.BridgeModPrims

/-!
# The bounded fold, the size laws and integer division on the machine

The machine instances of the two classes of primitives of `Side/LinAlgCert.lean`:

* `Bridge.boundedFold : PolyTimeBoundedFold` for the machine model: the fold is
  `FoldWithBound.of_enc` (the ported `PolyT.foldl`), the size laws are the length formulas of
  the tree encodings (`len_pair`, `len_list`, `len_unary`: `len (x, y) = len x + len y + 2`,
  `len l = Σ (len e + 2) + 2`, a number `n` in unary has length `4 n + 2`).
* `Bridge.intDiv : PolyTimeIntDiv` for the machine model: `Int.ediv` from the sign and the
  absolute value (`ediv_eq`) with the binary division of the port (`PolyT.div`), and the
  length `3 |z| + 5` of the word of an integer with `|z|` binary digits (`len_int`).
* `Bridge.elimL_polyT`, `Bridge.kerVecL_polyT`: the certificates of `LinAlgCert.lean` at the
  machine model.
-/

namespace TC0SubExp

open Groundwork

namespace Bridge

/-! ### Integer division from sign and magnitude -/

open Groundwork.PolyT in
@[blueprint "uni:bridge-ediv-nat-cast"
  (statement := /-- Division of an integer $a$ by a positive natural number $n$:
    $\lfloor|a|/n\rfloor$ if $a\ge0$, $-(\lfloor(|a|-1)/n\rfloor+1)$ if $a<0$. -/)]
theorem ediv_natCast (a : ℤ) (n : ℕ) (hn : 0 < n) : a / (n : ℤ) =
    if sgn a then -(((a.natAbs - 1) / n + 1 : ℕ) : ℤ) else ((a.natAbs / n : ℕ) : ℤ) := by
  rcases a with m | m
  · have h : sgn (Int.ofNat m) = false := by simp [sgn]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact (Int.natCast_ediv m n).symm
  · have h : sgn (Int.negSucc m) = true := by simp [sgn, Int.negSucc_lt_zero]
    simp only [h, ↓reduceIte]
    rw [Int.negSucc_ediv m (by exact_mod_cast hn), Int.natAbs_negSucc]
    push_cast
    rfl

open Groundwork.PolyT in
/-- Euclidean division of integers by the sign and the absolute value. -/
@[blueprint "uni:bridge-ediv-eq"
  (statement := /-- For integers $a,b$ with $b\ne0$: $\lfloor a/b\rfloor$ has the sign of $b$
    and absolute value $\lfloor|a|/|b|\rfloor$ if $a\ge0$, and the opposite sign of $b$ and
    absolute value $\lfloor(|a|-1)/|b|\rfloor+1$ if $a<0$; for $b=0$ it is $0$. -/)]
theorem ediv_eq (a b : ℤ) : a / b = bif decide (b.natAbs = 0) then 0 else
    bif sgn a then mkZ (!sgn b) ((a.natAbs - 1) / b.natAbs + 1)
    else mkZ (sgn b) (a.natAbs / b.natAbs) := by
  by_cases hb : b.natAbs = 0
  · simp [Int.natAbs_eq_zero.1 hb]
  simp only [hb, decide_false, Bool.cond_false]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · have hn : 0 < n := by simp at hb; omega
    have hs : sgn (n : ℤ) = false := by simp [sgn]
    rw [ediv_natCast a n hn, hs, Int.natAbs_natCast]
    cases sgn a <;> simp [mkZ]
  · have hn : 0 < n := by simp at hb; omega
    have hs : sgn (-(n : ℤ)) = true := by simp [sgn]; omega
    rw [Int.ediv_neg, ediv_natCast a n hn, hs, Int.natAbs_neg, Int.natAbs_natCast]
    cases sgn a <;> simp [mkZ]

/-- Integer division on the machine. -/
@[blueprint "uni:bridge-poly-t-int-div"
  (statement := /-- Euclidean division of integers (written in binary) is computed by a machine in
    polynomial time. -/)]
theorem polyT_intDiv : PolyT (fun p : ℤ × ℤ => p.1 / p.2) := by
  have h : PolyT (fun p : ℤ × ℤ => bif decide (p.2.natAbs = 0) then 0 else
      bif PolyT.sgn p.1 then PolyT.mkZ (!PolyT.sgn p.2) ((p.1.natAbs - 1) / p.2.natAbs + 1)
      else PolyT.mkZ (PolyT.sgn p.2) (p.1.natAbs / p.2.natAbs)) := by
    have ha : PolyT (fun p : ℤ × ℤ => p.1.natAbs) := PolyT.natAbs (PolyT.fst PolyT.id')
    have hb : PolyT (fun p : ℤ × ℤ => p.2.natAbs) := PolyT.natAbs (PolyT.snd PolyT.id')
    have sa : PolyT (fun p : ℤ × ℤ => PolyT.sgn p.1) := PolyT.sgn' (PolyT.fst PolyT.id')
    have sb : PolyT (fun p : ℤ × ℤ => PolyT.sgn p.2) := PolyT.sgn' (PolyT.snd PolyT.id')
    have h0 : PolyT (fun p : ℤ × ℤ => decide (p.2.natAbs = 0)) :=
      PolyT.decide_eq hb (PolyT.const 0)
    have hneg : PolyT (fun p : ℤ × ℤ =>
        PolyT.mkZ (!PolyT.sgn p.2) ((p.1.natAbs - 1) / p.2.natAbs + 1)) :=
      PolyT.mkZ' (PolyT.not' sb)
        (PolyT.add (PolyT.div (PolyT.sub ha (PolyT.const 1)) hb) (PolyT.const 1))
    have hpos : PolyT (fun p : ℤ × ℤ => PolyT.mkZ (PolyT.sgn p.2) (p.1.natAbs / p.2.natAbs)) :=
      PolyT.mkZ' sb (PolyT.div ha hb)
    exact PolyT.cond' h0 (PolyT.const 0) (PolyT.cond' sa hneg hpos)
  exact h.congr fun p => (ediv_eq p.1 p.2).symm

/-! ### The instances -/

/-- **The machine model has bounded folds**: `FoldWithBound.of_enc` and the length formulas of
the tree encodings. Not a global instance (a `theorem`: the class is a `Prop`). -/
@[blueprint "uni:bridge-bounded-fold"
  (statement := /-- The bridge model has bounded folds: the fold with a size bound is the
    fold of the port, and the size laws hold with the constant $4$. -/)]
theorem boundedFold : @PolyTimeBoundedFold certFOModel.toPolyTimeModel where
  fold := FoldWithBound.of_enc (Code := ECode) (fun c => c.enc) _ _ (fun _ _ => rfl) (fun _ => rfl)
  len_nat := ⟨4, fun n => by
    change @len ℕ unaryEnc n ≤ _
    rw [len_unary]; omega⟩
  le_len_nat := fun n => by
    change n ≤ @len ℕ unaryEnc n
    rw [len_unary]; omega
  len_prod := ⟨2, fun a b x y => by
    let := a.enc; let := b.enc
    change len (x, y) ≤ len x + len y + 2
    rw [len_pair]⟩
  le_len_prod := fun a b x y => by
    let := a.enc; let := b.enc
    change len x ≤ len (x, y) ∧ len y ≤ len (x, y)
    rw [len_pair]; omega
  len_list := ⟨2, fun a l L h => by
    let := a.enc
    change len l ≤ (l.length + 1) * (L + 2)
    have hs : (l.map fun e => len e + 2).sum ≤ l.length * (L + 2) := by
      have := List.sum_le_length_nsmul (l.map fun e => len e + 2) (L + 2) (by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact Nat.add_le_add_right (h e he) 2)
      simpa using this
    rw [len_list, Nat.add_mul, Nat.one_mul]
    have : 2 ≤ L + 2 := by omega
    omega⟩
  le_len_list := fun a l => by
    let := a.enc
    exact ⟨length_le_len l, fun e he => len_le_of_mem he⟩

/-- **The machine model has integer division** (`polyT_intDiv`), and the word of an integer
`z` has length `3 |z| + 5` where `|z|` is the number of binary digits of its absolute value. -/
@[blueprint "uni:bridge-int-div"
  (statement := /-- The bridge model has integer division: Euclidean division of integers is
    polynomial-time on the machine, and the word of an integer whose absolute value has $s$
    binary digits has length $3s+5$. -/)]
theorem intDiv : @PolyTimeIntDiv certFOModel :=
  @PolyTimeIntDiv.mk certFOModel polyT_intDiv
    ⟨5, fun z => by
      change len z ≤ _
      rw [len_int]; omega⟩
    fun z => by
      change _ ≤ len z
      rw [len_int]; omega

/-! ### The certificates at the machine model -/

@[blueprint "uni:bridge-elim-l"
  (statement := /-- \textbf{The integer elimination on the machine.} The elimination on tuples
    $(m,n,\mathit{rows})\mapsto\mathrm{elimL}(m,n,\mathit{rows})$ is polynomial-time in the
    bridge model ($m$, $n$ in unary, the entries in binary). -/)]
theorem elimL_polyT :
    @PolyTime certFOModel.toPolyTimeModel (ℕ × ℕ × List (List ℤ)) Uniform.Side.ElimSt _ _
      fun x => Uniform.Side.elimL x.1 x.2.1 x.2.2 :=
  @elimL_polyTime certFOModel intDiv boundedFold

@[blueprint "uni:bridge-ker-vec-l"
  (statement := /-- \textbf{The integer kernel vector on the machine.} The kernel vector on
    lists $(m,n,\mathit{rows})\mapsto\mathrm{kerVecL}(m,n,\mathit{rows})$ is polynomial-time
    in the bridge model; on the rows of $A\in\mathbb Z^{r\times c}$ it is the list of the
    entries of $\mathrm{kerVecZ}(A)$. -/)]
theorem kerVecL_polyT :
    @PolyTime certFOModel.toPolyTimeModel (ℕ × ℕ × List (List ℤ)) (List ℤ) _ _
      fun x => Uniform.Side.kerVecL x.1 x.2.1 x.2.2 :=
  @kerVecL_polyTime certFOModel intDiv boundedFold

end Bridge

end TC0SubExp
