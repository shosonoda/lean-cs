import TC0SubExp.Uniform.Arith.OpsModCert
import TC0SubExp.Uniform.Pilot.BridgeFormulaInstance

/-!
# Two primitives of the arithmetic package on the machine (stage U3, part M, agent Mc)

**The modular power of two.** The first form of the class `PolyTimeModPrims`
(`Arith/OpsModCert.lean`) asked for `PolyTime fun p : ℕ × ℕ => 2 ^ p.2 % p.1`, the numbers in
unary. In Lean `2 ^ k % 0 = 2 ^ k`, so at the modulus `0` the value is exponential in the input:
no machine writes it in polynomial time (`Bridge.not_polyT_pow2Mod`). The class now asks for the
power modulo `q + 1`, which the machine computes (`Bridge.polyT_pow2ModSucc`): `k` doublings of a
number below `q + 1`, each followed by at most one subtraction of `q + 1`, all in unary; the
state never exceeds `q`. `Bridge.modPrims` is the instance for the machine model. From it also
the guarded form `if q = 0 then 0 else 2 ^ k % q` (`Bridge.polyT_pow2ModPos`).

**The depth of a formula.** `Bridge.polyT_depth`: one pass over the reversed token word with a
stack of frames of depths (binary numbers), as the evaluation of `Pilot/BridgeFormulaEval.lean`;
the result is converted to unary (it is at most the length of the token word). The class
`PolyTimeDepthPrims` has this one field; `Bridge.depthPrims` is its instance for the machine
model (not global).
-/

namespace TC0SubExp

open Groundwork Formula

namespace Bridge

/-! ### The modular power of two -/

/-- The length of the word of a number in unary. -/
theorem len_unary (n : ℕ) : @len ℕ unaryEnc n = 4 * n + 2 := by
  change len (List.replicate n ()) = _
  rw [len_units, List.length_replicate]

/-- An exponential beats every polynomial bound of the machine. -/
theorem exists_poly_lt_two_pow (c : ℕ) : ∃ k, c * (4 * k + 6 + 1) ^ c < 2 ^ k := by
  set m := 2 * c + 5 with hmdef
  refine ⟨2 ^ (2 * m), ?_⟩
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have h1 : c * (2 * m + 5) ≤ m * m := by nlinarith
  have h2 : m * m < 2 ^ (2 * m) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hm hm
  have hk : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have h3 : 4 * 2 ^ (2 * m) + 6 + 1 ≤ 2 ^ 4 * 2 ^ (2 * m) := by omega
  have hc : c < 2 ^ c := Nat.lt_two_pow_self
  calc c * (4 * 2 ^ (2 * m) + 6 + 1) ^ c ≤ c * (2 ^ 4 * 2 ^ (2 * m)) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
    _ = c * 2 ^ (4 * c + 2 * m * c) := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
    _ < 2 ^ c * 2 ^ (4 * c + 2 * m * c) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = 2 ^ (c * (2 * m + 5)) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (m * m) := Nat.pow_le_pow_right two_pos h1
    _ < 2 ^ 2 ^ (2 * m) := Nat.pow_lt_pow_right (by norm_num) h2

/-- **The first form `2 ^ k % q` of the field `pow2Mod` is false on the machine**: at the
modulus `0` the value `2 ^ k` (in unary) is exponentially longer than the input. -/
theorem not_polyT_pow2Mod :
    ¬ @PolyT (ℕ × ℕ) ℕ (@instEncProd ℕ ℕ unaryEnc unaryEnc) unaryEnc
      (fun p => 2 ^ p.2 % p.1) := by
  rintro ⟨-, c, -, hl⟩
  obtain ⟨k, hk⟩ := exists_poly_lt_two_pow c
  have h := hl (0, k)
  simp only [Nat.mod_zero] at h
  rw [len_unary, @len_pair ℕ ℕ unaryEnc unaryEnc, len_unary, len_unary] at h
  have e : 4 * 0 + 2 + (4 * k + 2) + 2 = 4 * k + 6 := by omega
  rw [e] at h
  omega

/-- One doubling modulo `q + 1` of a number below `q + 1`; a number above `q` is kept (so that
the state never grows beyond the input). -/
def dblModStep (q s : ℕ) : ℕ :=
  bif decide (q < s) then s else bif decide (q < s + s) then s + s - (q + 1) else s + s

theorem dblModStep_mod (q a : ℕ) : dblModStep q (a % (q + 1)) = 2 * a % (q + 1) := by
  have hs : a % (q + 1) < q + 1 := Nat.mod_lt _ (Nat.succ_pos q)
  have e : 2 * a % (q + 1) = 2 * (a % (q + 1)) % (q + 1) := by
    conv_lhs => rw [← Nat.mod_add_div a (q + 1)]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (q + 1), Nat.mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [e]
  generalize a % (q + 1) = s at hs ⊢
  unfold dblModStep
  have h1 : decide (q < s) = false := by simp; omega
  rw [h1, Bool.cond_false]
  by_cases h2 : q < s + s
  · rw [decide_eq_true h2, Bool.cond_true, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false h2, Bool.cond_false, Nat.mod_eq_of_lt (by omega)]
    omega

theorem foldl_dblModStep (q k a : ℕ) :
    (List.replicate k ()).foldl (fun s _ => dblModStep q s) (a % (q + 1)) =
      2 ^ k * a % (q + 1) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, dblModStep_mod, ih, pow_succ, Nat.mul_assoc]

theorem dblModStep_le (q s : ℕ) : dblModStep q s ≤ s ∨ dblModStep q s ≤ q := by
  unfold dblModStep
  by_cases h1 : q < s
  · left; simp [h1]
  · right
    by_cases h2 : q < s + s
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

/-- **The modular power of two modulo `q + 1`, on the machine** (numbers in unary): `k`
doublings, each followed by at most one subtraction of `q + 1`, the state staying below
`q + 1`. -/
@[blueprint "uni:bridge-pow2-mod"
  (statement := /-- In the bridge model, with the numbers in unary, $(q,k)\mapsto 2^k \bmod
    (q+1)$ is polynomial-time: the machine starts from $1 \bmod (q+1)$ and doubles $k$ times,
    subtracting $q+1$ after a doubling that reaches it, so that the state stays at most $q$.
    (The form $2^k \bmod q$ is false at $q=0$, where Lean's value is $2^k$.) -/)]
theorem polyT_pow2ModSucc :
    @PolyT (ℕ × ℕ) ℕ (@instEncProd ℕ ℕ unaryEnc unaryEnc) unaryEnc
      (fun p => 2 ^ p.2 % (p.1 + 1)) := by
  let : Enc ℕ := unaryEnc
  have hq : PolyT (fun p : ℕ × ℕ => p.1) := PolyT.fst PolyT.id'
  have hk : PolyT (fun p : ℕ × ℕ => List.replicate p.2 ()) :=
    unary_iff.1 (PolyT.snd PolyT.id')
  have h1 : PolyT (fun _ : ℕ × ℕ => (1 : ℕ)) := PolyT.const _
  have ha : PolyT (fun p : ℕ × ℕ => 1 - (1 - p.1)) := nat_sub h1 (nat_sub h1 hq)
  have hg : PolyT (fun p : (ℕ × ℕ) × ℕ × Unit => dblModStep p.1.1 p.2.1) := by
    have hq' : PolyT (fun p : (ℕ × ℕ) × ℕ × Unit => p.1.1) := PolyT.fst (PolyT.fst PolyT.id')
    have hs : PolyT (fun p : (ℕ × ℕ) × ℕ × Unit => p.2.1) := PolyT.fst (PolyT.snd PolyT.id')
    have hss := nat_add hs hs
    have h1' : PolyT (fun _ : (ℕ × ℕ) × ℕ × Unit => (1 : ℕ)) := PolyT.const _
    exact list_cond (nat_lt hq' hs) hs
      (list_cond (nat_lt hq' hss) (nat_sub hss (nat_add hq' h1')) hss)
  have h := PolyT.foldl_add (g := fun p s (_ : Unit) => dblModStep p.1 s) hk ha hg
    ⟨fun n => n, PB.id', fun x c e _ => by
      change @len ℕ unaryEnc _ ≤ @len ℕ unaryEnc c + len x
      rw [len_unary, len_unary, @len_pair ℕ ℕ unaryEnc unaryEnc, len_unary, len_unary]
      rcases dblModStep_le x.1 c with h | h <;> omega⟩
  refine h.congr fun p => ?_
  have e : 1 - (1 - p.1) = 1 % (p.1 + 1) := by
    rcases p.1 with _ | n
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [e, foldl_dblModStep, Nat.mul_one]

/-- The guarded form: `2 ^ k % q` for a positive modulus, `0` at the modulus `0`. -/
theorem polyT_pow2ModPos :
    @PolyT (ℕ × ℕ) ℕ (@instEncProd ℕ ℕ unaryEnc unaryEnc) unaryEnc
      (fun p => if p.1 = 0 then 0 else 2 ^ p.2 % p.1) := by
  let : Enc ℕ := unaryEnc
  have hq : PolyT (fun p : ℕ × ℕ => p.1) := PolyT.fst PolyT.id'
  have hk : PolyT (fun p : ℕ × ℕ => p.2) := PolyT.snd PolyT.id'
  have h0 : PolyT (fun _ : ℕ × ℕ => (0 : ℕ)) := PolyT.const _
  have h1 : PolyT (fun _ : ℕ × ℕ => (1 : ℕ)) := PolyT.const _
  have hm : PolyT (fun p : ℕ × ℕ => 2 ^ p.2 % (p.1 - 1 + 1)) :=
    PolyT.comp polyT_pow2ModSucc (PolyT.prodMk (nat_sub hq h1) hk)
  refine (list_cond (nat_lt h0 hq) hm h0).congr fun p => ?_
  rcases p with ⟨_ | q, k⟩
  · simp
  · simp

/-- The power modulo `q + 1` in the form of a field of a model, at the machine model (the field
`pow2Mod` of `PolyTimeModPrims`). -/
theorem pow2ModSucc_model :
    letI := formulaModel.toPolyTimeModel
    PolyTime fun p : ℕ × ℕ => 2 ^ p.2 % (p.1 + 1) :=
  polyT_pow2ModSucc

/-- The guarded power in the form of a field of a model, at the machine model. -/
theorem pow2ModPos_model :
    letI := formulaModel.toPolyTimeModel
    PolyTime fun p : ℕ × ℕ => if p.1 = 0 then 0 else 2 ^ p.2 % p.1 :=
  polyT_pow2ModPos

/-- **The machine model has the modular power of two** (`polyT_pow2ModSucc`). Not a global
instance, as `Bridge.formulaModel` (a `theorem`: the class is a `Prop`). -/
@[blueprint "uni:bridge-mod-prims"
  (statement := /-- The bridge model has the modular power of two: $(q,k)\mapsto2^k\bmod(q+1)$,
    both numbers in unary, is polynomial-time in it. -/)]
theorem modPrims : @PolyTimeModPrims formulaModel.toPolyTimeModel where
  pow2Mod := polyT_pow2ModSucc

/-! ### The depth of a formula: one pass over the reversed token word -/

section Depth

variable {W α : Type}

/-- The largest entry of a list of numbers (`0` for the empty list). -/
def maxL (F : List ℕ) : ℕ := F.foldl max 0

theorem foldl_max_eq (b : ℕ) (F : List ℕ) : F.foldl max b = max b (F.foldl max 0) := by
  induction F generalizing b with
  | nil => simp
  | cons a F ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (max 0 a)]; simp [max_assoc]

theorem maxL_cons (a : ℕ) (F : List ℕ) : maxL (a :: F) = max a (maxL F) := by
  rw [maxL, List.foldl_cons, foldl_max_eq, Nat.zero_max, maxL]

theorem maxL_map_depth (As : List (Formula W)) : maxL (As.map Formula.depth) = depthList As := by
  induction As with
  | nil => rfl
  | cons A As ih => rw [List.map_cons, maxL_cons, ih, Formula.depthList]

theorem len_maxL_le (F : List ℕ) : len (maxL F) ≤ len F := by
  induction F with
  | nil => simp [maxL, len_nat, len_nil]
  | cons a F ih =>
    rw [maxL_cons, len_cons]
    rcases le_total a (maxL F) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega

/-- The largest entry of a list is polynomial-time (a fold with `max`). -/
@[fun_prop] theorem polyT_maxL [Enc α] {F : α → List ℕ} (hF : PolyT F) :
    PolyT (fun x => maxL (F x)) := by
  obtain ⟨-, t, ht, -, -, hlt⟩ := hF.elim
  exact PolyT.foldl_add (g := fun _ c e => max c e) hF (PolyT.const 0) (by fun_prop)
    ⟨t, ht, fun x c e he => by
      have h1 := (len_le_of_mem he).trans (hlt x)
      rcases le_total c e with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega⟩

/-- One step of the computation of the depth on a stack of frames of depths, reading the token
word from right to left: a variable puts `0` on the top frame; a negation adds one to the top
entry of the top frame; a threshold replaces the top frame by its largest entry plus one, put
on the frame below; a closing bracket opens a new frame. -/
def fdepthStep (st : List (List ℕ)) (t : Tok W) : List (List ℕ) :=
  Sum.elim (fun _ => (0 :: st.headD []) :: st.tail)
    (Sum.elim (fun _ => (((st.headD []).headD 0 + 1) :: (st.headD []).tail) :: st.tail)
      (Sum.elim (fun _ => ((maxL (st.headD []) + 1) :: st.tail.headD []) :: st.tail.tail)
        (fun _ => [] :: st))) t

theorem foldl_fdepthStep_append (l l' : List (Tok W)) (st : List (List ℕ)) :
    (l ++ l').foldl fdepthStep st = l'.foldl fdepthStep (l.foldl fdepthStep st) :=
  List.foldl_append

mutual
/-- **The invariant of the depth computation.** Reading the reversed token word of a formula
puts its depth on the top frame. -/
theorem foldl_fdepthStep_toks : ∀ (A : Formula W) (F : List ℕ) (r : List (List ℕ)),
    (toks A).reverse.foldl fdepthStep (F :: r) = (A.depth :: F) :: r
  | .var v, F, r => by simp [toks, fdepthStep, Formula.depth]
  | .neg A, F, r => by
    rw [toks, List.reverse_cons, foldl_fdepthStep_append, foldl_fdepthStep_toks A F r]
    simp [fdepthStep, Formula.depth]
  | .thr j As, F, r => by
    rw [toks, List.reverse_cons, List.reverse_append, foldl_fdepthStep_append,
      foldl_fdepthStep_append]
    have h1 : ([Tok.close] : List (Tok W)).reverse.foldl fdepthStep (F :: r) = [] :: F :: r := by
      simp [fdepthStep]
    rw [h1, foldl_fdepthStep_toksL As [] (F :: r)]
    simp [fdepthStep, Formula.depth, maxL_map_depth]
/-- Reading the reversed token word of a list of formulas puts their depths, in the order of
the list, on the top frame. -/
theorem foldl_fdepthStep_toksL : ∀ (As : List (Formula W)) (G : List ℕ) (r : List (List ℕ)),
    (toksL As).reverse.foldl fdepthStep (G :: r) = (As.map Formula.depth ++ G) :: r
  | [], G, r => by simp [toksL]
  | A :: As, G, r => by
    rw [toksL, List.reverse_append, foldl_fdepthStep_append, foldl_fdepthStep_toksL As G r,
      foldl_fdepthStep_toks A]
    simp
end

/-- The depth is read off the stack after the pass. -/
theorem depth_eq_foldl (A : Formula W) :
    A.depth = (((toks A).reverse.foldl fdepthStep [[]]).headD []).headD 0 := by
  rw [foldl_fdepthStep_toks]
  rfl

mutual
/-- The depth of a formula is smaller than the length of its token word. -/
theorem depth_lt_length_toks : ∀ A : Formula W, A.depth < (toks A).length
  | .var _ => by simp [toks, Formula.depth]
  | .neg A => by
    have := depth_lt_length_toks A
    simp [toks, Formula.depth]; omega
  | .thr _ As => by
    have := depthList_le_length_toksL As
    simp [toks, Formula.depth]; omega
theorem depthList_le_length_toksL : ∀ As : List (Formula W),
    depthList As ≤ (toksL As).length
  | [] => by simp [toksL, Formula.depthList]
  | A :: As => by
    have h1 := depth_lt_length_toks A
    have h2 := depthList_le_length_toksL As
    simp [toksL, Formula.depthList]; omega
end

/-- Every step adds at most twenty symbols to the word of the stack. -/
theorem len_fdepthStep_le (st : List (List ℕ)) (t : Tok W) :
    len (fdepthStep st t) ≤ len st + 20 := by
  have hs : ∀ n : ℕ, len (n + 1) ≤ len n + 3 := fun n => PolyT.len_le_of_le_dbl (by omega)
  have h0 : len (0 : ℕ) = 2 := by simp [len_nat]
  rcases t with v | _ | u | _
  · rcases st with _ | ⟨F, r⟩
    · simp [fdepthStep, len_cons, len_nil, h0]
    · simp [fdepthStep, len_cons, h0]; omega
  · rcases st with _ | ⟨_ | ⟨b, F⟩, r⟩
    · have := hs 0
      simp [fdepthStep, len_cons, len_nil] at this ⊢; omega
    · have := hs 0
      simp [fdepthStep, len_cons, len_nil] at this ⊢; omega
    · have := hs b
      simp [fdepthStep, len_cons]; omega
  · rcases st with _ | ⟨F, _ | ⟨G, r⟩⟩
    · have := hs 0
      simp [fdepthStep, len_cons, len_nil, maxL] at this ⊢; omega
    · have := hs (maxL F)
      have := len_maxL_le F
      simp [fdepthStep, len_cons, len_nil]; omega
    · have := hs (maxL F)
      have := len_maxL_le F
      simp [fdepthStep, len_cons]; omega
  · simp [fdepthStep, len_cons, len_nil]; omega

variable [Enc W] [Enc α]

/-- The step is polynomial-time. -/
theorem polyT_fdepthStep {st : α → List (List ℕ)} {t : α → Tok W} (hst : PolyT st)
    (ht : PolyT t) : PolyT (fun x => fdepthStep (st x) (t x)) := by
  unfold fdepthStep
  fun_prop

/-- **The depth of a formula on the machine**, as a number in unary: one pass over the
reversed token word with a stack of frames of depths (in binary), then the conversion to unary
(the depth is smaller than the length of the token word). -/
@[blueprint "uni:bridge-formula-depth"
  (statement := /-- In the bridge model, $C\mapsto\operatorname{depth}(C)$ (a number in
    unary) is polynomial-time. The machine makes one pass over the token word of $C$ from right
    to left with a stack of frames of depths: a closing bracket opens a frame, a variable puts
    $0$ on the top frame, a negation adds one to the top entry, and a threshold replaces the
    top frame by its largest entry plus one on the frame below. Every step adds a bounded
    number of symbols to the stack; the depth, smaller than the length of the token word, is
    then written in unary. -/)]
theorem polyT_depth : @PolyT (Formula W) ℕ _ unaryEnc (fun C => C.depth) := by
  have h : PolyT (fun C : Formula W => (toks C).reverse.foldl fdepthStep [[]]) :=
    PolyT.foldl_add (g := fun _ st t => fdepthStep st t)
      (PolyT.reverse (polyT_toks PolyT.id')) (PolyT.const _)
      (polyT_fdepthStep (PolyT.fst (PolyT.snd PolyT.id')) (PolyT.snd (PolyT.snd PolyT.id')))
      ⟨fun _ => 20, PB.const 20, fun _ c e _ => len_fdepthStep_le c e⟩
  have hd : PolyT (fun C : Formula W => C.depth) :=
    (PolyT.headD (PolyT.headD h (PolyT.const [])) (PolyT.const 0)).congr fun C =>
      (depth_eq_foldl C).symm
  exact unary_iff.2 ((PolyT.unary_min_length hd (polyT_toks PolyT.id')).congr fun C =>
    congrArg (List.replicate · ()) (min_eq_left (depth_lt_length_toks C).le))

end Depth

end Bridge

/-- The depth of a formula as a primitive of a model: polynomial-time, the depth as a number
(in the code of numbers of the model). -/
@[blueprint "uni:poly-time-depth-prims"
  (statement := /-- A model of polynomial-time computation \emph{has the depth of formulas} if
    $C\mapsto\operatorname{depth}(C)$, from formulas to numbers, is polynomial-time in it. -/)]
class PolyTimeDepthPrims [PolyTimeModel] : Prop where
  /-- The depth of a formula. -/
  depth : ∀ {W : Type} [HasCode W], PolyTime fun C : Formula W => C.depth

namespace Bridge

/-- The machine model has the depth of formulas (`Bridge.polyT_depth`). Not a global instance,
as `Bridge.formulaModel`. -/
theorem depthPrims : @PolyTimeDepthPrims formulaModel.toPolyTimeModel where
  depth := by
    intro W w
    let : Enc W := (w.code : ECode W).enc
    exact polyT_depth

end Bridge

end TC0SubExp
