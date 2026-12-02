import TC0SubExp.ArithImpl.AddLaws
import TC0SubExp.ArithImpl.ModSem
import TC0SubExp.ArithImpl.ModLawDefs
import TC0SubExp.ArithImpl.LawCalcInd

/-!
# Reduction modulo constants: comparison with constants and the large modulus

Theorem module (independent of `TC0SubExp.ArithImpl.ModLaws`): the derivability statements of
the ten laws of `TC0SubExp.ArithImpl.ModLawDefs` about the comparison of a bit sequence with
constants and about the reduction `umodC Q n` modulo a large constant. The ten main statements
are proved; the proofs rest on small lemmas that were left as holes (marked `-- HINT:`, classes
`[A]`, `[B]`, `[C]`): sizes and depths of the substituted formulas, numbers of hypotheses, and
facts about the binary digits of the constants; twenty-one were proved by the fill pipeline, one
(`ultAddConstCarry_eq`) by hand. Every law is tested for validity on all
assignments for small parameters in `TC0SubExp.ArithImpl.ProdTest`. The method is the recipe of
`TC0SubExp.ArithImpl.LawCalc`, with the indicator families of
`TC0SubExp.ArithImpl.LawCalcInd`.

The laws 6–10 are a calculus of congruences modulo `Q` on `n`-bit numbers. Its operands are
kept one or two bits below the horizon `n` (hypotheses `X_i ⟹` for `i ≥ n - 1`, resp.
`i ≥ n - 2`), so that every sum that occurs in the derivations is below `2^n` for reasons of
bit length (`uaddHighLaw_derivable`): the rank indicators are comparisons, and comparisons of
sums need "no carry out". No law about the order of two variable numbers is needed.

## Form of the statements

Operands whose first `n` bits have size `≤ M` and depth `≤ e`; depth `e + K`; size
`c · ((N + 1)(M + 1))^c` with `N = n` for the order laws and `N = n + ⌊2^n / Q⌋` (the horizon
and the number of multiples of `Q`) for the reduction.

| Law | Method | `K` | Depth |
| --- | --- | --- | --- |
| 1. `ultConstMonoLaw_derivable` | induction; one sequent between the borrows | 12 | `e + 8` |
| 2. `ultAddConstLaw_derivable` | induction (`ultAddConstInv_derivesEach`) | 18 | `e + 16` |
| 3. `ultConstLowLaw_derivable` | induction over the positions `W, …, n` | 12 | `e + 8` |
| 4. `ultConstHighLaw_derivable` | induction downwards, positions `n, …, W + 1` | 12 | `e + 9` |
| 5. `rankOneHotLaw_derivable` | cover: chain with growing succedents; 1 | 12 | `e + 12` |
| 6. `umodCaseLaw_derivable` | the other ranks are refuted by 5 | 14 | `e + 12` |
| 7. `umodLtLaw_derivable` | flat over the rank; `usubAddLaw`, 2, congruence | 28 | `e + 27` |
| 8. `umodIdLaw_derivable` | the rank is `0`; 6; subtracting zero | 16 | `e + 14` |
| 9. `umodAddMulLaw_derivable` | flat over the rank; 2, 6, translation | 24 | `e + 22` |
| 10. `umodAddLaw_derivable` | flat over the two ranks; 6, interchange, 9 | 44 | `e + 43` |

(`K`: the depth offset of the statement; "Depth": the depth of the derivation given here, with
the earlier laws used at their stated depths. The direction of the sequent of law 1 at the
position `i` is that of the constants modulo `2^i`.)

## Devices of this file

* **The carry recurrence with its actual depth.** `carryRecLaw_derivable` is stated with depth
  `e + 12`, its derivation has depth `e + 6`. The offsets `12` and `18` of the laws 1–4 leave
  no room for the difference (the borrow recurrence of `X` and a constant would have depth
  `e + 13`): `ultConst_carryRecLaw_derivable`, `ultConst_carryRec_derivesEach`,
  `ultConst_borrowRec_derivesEach` (`e + 7`, second operand bounded like `¬X`).
* **Constants are closed formulas.** The bit `i` of `BitSeq.ofNat c` is
  `ultConstBit (c.testBit i)` by definition; the step laws have Boolean parameters for the
  known bits (validity for all values by `cases` and `decide`), no atoms and no unit hypotheses
  for them. What the derivation knows about the constants at a position (the direction
  `ultConstMonoDir`, the carry `ultAddConstCarry`, the flag `ultConstLowFlag`) is defined by
  recursion on the position, so that the step of an induction is an instance of the step law
  *by definition*; its meaning is needed at the horizon only (`ultConstMonoDir_eq_true`,
  `ultAddConstCarry_eq_false`, `ultConstLowFlag_eq_true`). The size constants of step laws with
  Boolean parameters are made uniform by `ultConstBoolSum`.
* **The translation by a constant** (law 2) has the invariant
  `β' ⟺ β ∨ κ`, `β, κ ⟹` (no carry of the constants), resp. `β' ⟺ β ∧ κ`, `⟹ β, κ` (carry);
  the exclusion is needed for the invariant to be inductive. The same invariant gives, without
  any hypothesis, `(X + k) - (a + k) ≡ₙ X - a` (`usubAddConst_derivesEach`), which replaces the
  chain through `usubAddLaw`, associativity and cancellation in law 9 (that chain has depth
  `e + 31` at the operand `X + iQ`).
* **Ranks.** `Derives.rank_left`, `rank_right`, `rank_intro` (from a rank to the two
  comparisons and back), `rank_geC_of_not_ult`, `rank_not_geC_of_ult`, `rank_not_ult_of_geC`,
  `rank_ult_of_not_geC`, `rank_not_geC_of_le` (the formula `geC` by cases), `rank_geC_anti`,
  `rank_high_contra`, `DerivesEach.rank_ult_congr`; bounds at the horizon `m = n + ⌊2^n/Q⌋`:
  `rank_ult_bdd`, `rank_geC_bdd`, `rank_rankIs_bdd`, `rank_usub_bounded`, `rank_uadd_bounded`.
* **General tools** (marked `-- GENERAL:`): conditional lists (`DerivesEach.ultConst_ite_of_imp`,
  `ultConst_of_ite_true`, `ultConst_of_ite_false`), negation with a budget
  (`Derives.ultConst_negR`, `ultConst_negL`, `ultConst_of_negR`, `ultConst_of_negL`,
  `ultConst_contrapose`), cuts (`Derives.ultConst_mp`, `ultConst_mt`, `ultConst_contra`,
  `ultConst_exfalso`), `rankCover_cut`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### General tools -/

section General

variable {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {Ps Qs : List (Sequent V)}
  {A : Formula V}

-- GENERAL: (suggested name `DerivesEach.ite_of_imp`) a list of sequents that is present under a
-- Boolean condition is derivable if it is derivable when the condition holds.
@[blueprint "aux:arithimpl-modo-each-ite-of-imp"
  (statement := /-- For a Boolean $f$ and a list $L$ of sequents: if each sequent of $L$ is
    derivable when $f$ is true, then each sequent of the list ``$L$ if $f$, empty otherwise''
    is derivable (within the same bounds). -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.ultConst_ite_of_imp {f : Bool}
    (h : f = true → DerivesEach hyps d s Ps) :
    DerivesEach hyps d s (if f then Ps else []) := by
  cases f
  · exact fun _ hP => absurd hP List.not_mem_nil
  · exact h rfl

-- GENERAL: (suggested name `DerivesEach.of_ite_true`)
@[blueprint "aux:arithimpl-modo-each-of-ite-true"
  (statement := /-- If each sequent of the list ``$L$ if $f$, $L'$ otherwise'' is derivable
    and the Boolean $f$ is true, each sequent of $L$ is derivable. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.ultConst_of_ite_true {f : Bool} (hf : f = true)
    (h : DerivesEach hyps d s (if f then Ps else Qs)) : DerivesEach hyps d s Ps := by
  subst hf
  exact h

-- GENERAL: (suggested name `DerivesEach.of_ite_false`)
@[blueprint "aux:arithimpl-modo-each-of-ite-false"
  (statement := /-- If each sequent of the list ``$L$ if $f$, $L'$ otherwise'' is derivable
    and the Boolean $f$ is false, each sequent of $L'$ is derivable. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.ultConst_of_ite_false {f : Bool} (hf : f = false)
    (h : DerivesEach hyps d s (if f then Ps else Qs)) : DerivesEach hyps d s Qs := by
  subst hf
  exact h

-- GENERAL: (suggested name `Derives.negR_le`) negation right with a budget.
@[blueprint "aux:arithimpl-modo-negr-le"
  (statement := /-- \emph{Negation right with a budget.} From
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A\Rightarrow$ with $|A|\le N$ and
    $\mathrm{dp}(A)<d$: $\mathsf{PTK}[d,t+N+2]\vdash_{\mathcal H}\ \Rightarrow\neg A$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_negR {N : ℕ} (h : Derives hyps d t ([A] ⟹ []))
    (hA : A.size ≤ N) (hd : A.depth + 1 ≤ d) : Derives hyps d (t + (N + 2)) ([] ⟹ [neg A]) :=
  h.negR.mono_bounds (max_le le_rfl hd) (by seq_arith)

-- GENERAL: (suggested name `Derives.negL_le`) negation left with a budget.
@[blueprint "aux:arithimpl-modo-negl-le"
  (statement := /-- \emph{Negation left with a budget.} From
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\ \Rightarrow A$ with $|A|\le N$ and
    $\mathrm{dp}(A)<d$: $\mathsf{PTK}[d,t+N+2]\vdash_{\mathcal H}\neg A\Rightarrow$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_negL {N : ℕ} (h : Derives hyps d t ([] ⟹ [A]))
    (hA : A.size ≤ N) (hd : A.depth + 1 ≤ d) : Derives hyps d (t + (N + 2)) ([neg A] ⟹ []) :=
  h.negL.mono_bounds (max_le le_rfl hd) (by seq_arith)

-- GENERAL: (suggested name `Derives.of_negR`) elimination of a negation in the succedent.
@[blueprint "aux:arithimpl-modo-of-negr"
  (statement := /-- From $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\ \Rightarrow\neg A$ with
    $|A|\le N$: $\mathsf{PTK}[d,4(t+4N+4)]\vdash_{\mathcal H}A\Rightarrow$ (a cut with
    $\neg A,A\Rightarrow$). -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_of_negR {N : ℕ}
    (h : Derives hyps d t ([] ⟹ [neg A])) (hA : A.size ≤ N) :
    Derives hyps d (4 * (t + (4 * N + 4))) ([A] ⟹ []) := by
  have hd := h.depth_le
  have h1 : Derives hyps d (4 * N + 4) ([neg A, A] ⟹ []) :=
    (Derives.ax A).negL.mono_bounds (by seq_arith) (by seq_arith)
  exact h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [A]) (Δ₂ := []) h1

-- GENERAL: (suggested name `Derives.of_negL`) elimination of a negation in the antecedent.
@[blueprint "aux:arithimpl-modo-of-negl"
  (statement := /-- From $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\neg A\Rightarrow$ with
    $|A|\le N$: $\mathsf{PTK}[d,4(4N+4+t)]\vdash_{\mathcal H}\ \Rightarrow A$ (a cut with
    $\Rightarrow\neg A,A$). -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_of_negL {N : ℕ}
    (h : Derives hyps d t ([neg A] ⟹ [])) (hA : A.size ≤ N) :
    Derives hyps d (4 * (4 * N + 4 + t)) ([] ⟹ [A]) := by
  have hd := h.depth_le
  have h1 : Derives hyps d (4 * N + 4) ([] ⟹ [neg A, A]) :=
    (Derives.ax A).negR.mono_bounds (by seq_arith) (by seq_arith)
  exact h1.cut_append_le (Γ₁ := []) (Δ₁ := [A]) (Γ₂ := []) (Δ₂ := []) h

-- GENERAL: (suggested name `Derives.mp`) modus ponens for sequents.
@[blueprint "aux:arithimpl-modo-mp"
  (statement := /-- From $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\ \Rightarrow A$ and
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A\Rightarrow B$:
    $\mathsf{PTK}[d,4(s+t)]\vdash_{\mathcal H}\ \Rightarrow B$ (a cut). -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_mp {B : Formula V}
    (h : Derives hyps d s ([] ⟹ [A])) (h' : Derives hyps d t ([A] ⟹ [B])) :
    Derives hyps d (4 * (s + t)) ([] ⟹ [B]) :=
  h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [B]) h'

-- GENERAL: (suggested name `Derives.mt`) modus tollens for sequents.
@[blueprint "aux:arithimpl-modo-mt"
  (statement := /-- From $\mathsf{PTK}[d,s]\vdash_{\mathcal H}A\Rightarrow B$ and
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}B\Rightarrow$:
    $\mathsf{PTK}[d,4(s+t)]\vdash_{\mathcal H}A\Rightarrow$ (a cut). -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_mt {B : Formula V}
    (h : Derives hyps d s ([A] ⟹ [B])) (h' : Derives hyps d t ([B] ⟹ [])) :
    Derives hyps d (4 * (s + t)) ([A] ⟹ []) :=
  h.cut_append_le (Γ₁ := [A]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) h'

-- GENERAL: (suggested name `Derives.contradiction`) the empty sequent from a formula that is
-- proved and refuted.
@[blueprint "aux:arithimpl-modo-contra"
  (statement := /-- From $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\ \Rightarrow A$ and
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A\Rightarrow$: the empty sequent with size
    $4(s+t)$ (a cut). -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_contra
    (h : Derives hyps d s ([] ⟹ [A])) (h' : Derives hyps d t ([A] ⟹ [])) :
    Derives hyps d (4 * (s + t)) ([] ⟹ []) :=
  h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) h'

-- GENERAL: (suggested name `Derives.exfalso_le`) anything from the empty sequent.
@[blueprint "aux:arithimpl-modo-exfalso"
  (statement := /-- From the empty sequent (size $s$): $\Rightarrow F$ with size $s+N+1$, for
    $|F|\le N$ and $\mathrm{dp}(F)\le d$ (weakening). -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_exfalso {F : Formula V} {N : ℕ}
    (h : Derives hyps d s ([] ⟹ [])) (hF : F.size ≤ N) (hd : F.depth ≤ d) :
    Derives hyps d (s + (N + 1)) ([] ⟹ [F]) :=
  h.weaken_le (List.nil_subset _) (List.nil_subset _) (by seq_arith) (by seq_arith)

-- GENERAL: (suggested name `Derives.contrapose_le`) contraposition with a budget.
@[blueprint "aux:arithimpl-modo-contrapose"
  (statement := /-- \emph{Contraposition with a budget.} From
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A\Rightarrow B$ with $|A|,|B|\le N$ and
    $\mathrm{dp}(A),\mathrm{dp}(B)<d$:
    $\mathsf{PTK}[d,t+3(2N+3)]\vdash_{\mathcal H}\neg B\Rightarrow\neg A$ (negation right, an
    exchange, negation left). -/)]
theorem _root_.TC0SubExp.PTK.Derives.ultConst_contrapose {B : Formula V} {N : ℕ}
    (h : Derives hyps d t ([A] ⟹ [B])) (hA : A.size ≤ N) (hB : B.size ≤ N)
    (hdA : A.depth + 1 ≤ d) (hdB : B.depth + 1 ≤ d) :
    Derives hyps d (t + (2 * N + 3) + (2 * N + 3) + (2 * N + 3)) ([neg B] ⟹ [neg A]) := by
  have h1 : Derives hyps d (t + (2 * N + 3)) ([] ⟹ [neg A, B]) :=
    h.negR.mono_bounds (max_le le_rfl hdA) (by seq_arith)
  have h2 : Derives hyps d (t + (2 * N + 3) + (2 * N + 3)) ([] ⟹ [B, neg A]) :=
    h1.weaken_le (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
  exact h2.negL.mono_bounds (max_le le_rfl hdB) (by seq_arith)

/-- The sum of the two values of a function of a Boolean: a bound for both values that does
not mention the Boolean (for the size constants of step laws with Boolean parameters). -/
@[blueprint "aux:arithimpl-modo-boolsum"
  (statement := /-- For $F\colon\{0,1\}\to\mathbb N$: $\Sigma F:=F(0)+F(1)$. -/)]
def ultConstBoolSum (F : Bool → ℕ) : ℕ := F false + F true

@[blueprint "aux:arithimpl-modo-boolsum-ge"
  (statement := /-- $F(b)\le\Sigma F$ for both Booleans $b$. -/)]
theorem ultConstBoolSum_ge (F : Bool → ℕ) (b : Bool) : F b ≤ ultConstBoolSum F := by
  cases b <;> simp [ultConstBoolSum]

end General

/-! ### The carry recurrence with the depth of its derivation

`carryRecLaw_derivable` (`AddLawsUnsigned`) is stated with depth `e + 12`; its derivation has
depth `e + 6`. The depth offsets `12` and `18` of the order laws against constants leave no
room for the six unused levels (the borrow recurrence of `X` and a constant would have depth
`e + 13`), so the recurrence is derived again here, with the same proof and the depth `e + 6`. -/

-- GENERAL: `carryRecLaw_derivable` with the depth `e + 6` of its derivation (the proof is the
-- proof of `carryRecLaw_derivable` in `AddLawsUnsigned`, with `e + 6` in place of `e + 12`).
@[blueprint "aux:arithimpl-modo-carryrec-sharp"
  (statement := /-- \emph{The carry recurrence in PTK, with its actual depth.} For bit
    sequences $X,Y$ whose first $i+1$ bits have size $\le M$ and depth $\le e$, the two
    sequents of $C_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(X_i,Y_i,C_i(X,Y))$ have PTK
    derivations of depth $\le e+6$ and size $\le c\,((i+1)(M+1))^c$. -/)]
theorem ultConst_carryRecLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V)
    (i M e : ℕ), BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
      (carryRecLaw X Y i).Derivable (e + 6) (c * ((i + 1) * (M + 1)) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y i M e hX hY =>
    Law.Derivable.of_le ?core le_rfl (hc i M)⟩
  case core =>
    /-- The derivation of `carryRecLaw\_derivable`: the three step laws at formulas of depth
    $\le e+3$; depth $e+6$. -/
    let H : Set (Sequent V) := {H | H ∈ (carryRecLaw X Y i).hyps}
    have hXi := hX i (Nat.lt_succ_self i)
    have hYi := hY i (Nat.lt_succ_self i)
    have hC := size_depth_carry_le hX hY (Nat.le_succ i)
    have hC' := size_depth_carry_le hX hY (le_refl (i + 1))
    have hT := fun j (hj : j < i) => size_depth_carryTerm_le hX hY (Nat.le_succ i) hj
    have hT' := fun j (hj : j < i) =>
      size_depth_carryTerm_le hX hY (le_refl (i + 1)) (Nat.lt_succ_of_lt hj)
    have hstr := fun j (hj : j < i) =>
      carryTerm_derives (hyps := H) (D := e + 6) hX hY hj (by omega)
    have hTC : ∀ j < i, Derives H (e + 6) _ ([carryTerm X Y i j] ⟹ [carry X Y i]) :=
      fun j hj => Derives.or_intro_le (N := carrySize (i + 1) M)
        (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) (hC.2.trans (by omega)) hC.1
    have hTC' : ∀ j < i,
        Derives H (e + 6) _ ([carryTerm X Y (i + 1) j] ⟹ [carry X Y (i + 1)]) :=
      fun j hj => Derives.or_intro_le (N := carrySize (i + 1) M)
        (List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_lt hj), rfl⟩)
        (hC'.2.trans (by omega)) hC'.1
    have hfwd : ∀ j < i, Derives H (e + 6) _
        ([carryTerm X Y (i + 1) j] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) := fun j hj =>
      (Law.step_of_abstract _ carryTermLaw_valid (k := 3) (by decide) _
        (carryTermLaw_subst (X i) (Y i) (carry X Y i) (carryTerm X Y i j)
          (carryTerm X Y (i + 1) j))
        (M := carrySize (i + 1) M + M) (e := e + 3)
        (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
          bdd_vecCons (bdd_mono hC) <| bdd_vecCons (bdd_mono (hT j hj)) <|
          bdd_vecCons (bdd_mono (hT' j hj)) bdd_vecEmpty)
        (by omega)
        (DerivesEach.cons (hstr j hj).1 <| DerivesEach.cons (hTC j hj) <|
          DerivesEach.single (hstr j hj).2.1)).head
    have hgen : Derives H (e + 6) _
        ([Formula.and [X i, Y i]] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) :=
      (Law.step_of_abstract _ carryGenLaw_valid (k := 3) (by decide) _
        (carryGenLaw_subst (X i) (Y i) (carry X Y i))
        (M := carrySize (i + 1) M + M) (e := e + 3)
        (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
          bdd_vecCons (bdd_mono hC) bdd_vecEmpty)
        (by omega) DerivesEach.nil).head
    have fwd : Derives H (e + 6) _
        ([carry X Y (i + 1)] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) := (by
      rw [carry_succ]
      exact Derives.orL_append (m := i) (m' := 1) (N := 2 * carrySize (i + 1) M + 2 * M + 4)
        (fun A hA => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
          exact hfwd j (List.mem_range.1 hj))
        (fun B hB => by
          rw [List.mem_singleton.1 hB]
          exact hgen)
        (by simp) (by simp) (by rw [← carry_succ]; bit_arith) (by rw [← carry_succ]; bit_arith))
    have hand : Derives H (e + 6) _ ([Formula.and [X i, Y i]] ⟹ [carry X Y (i + 1)]) := (by
      rw [carry_succ]
      exact Derives.or_intro_le (N := carrySize (i + 1) M) (by simp)
        (by rw [← carry_succ]; exact hC'.2.trans (by omega)) (by rw [← carry_succ]; exact hC'.1))
    have hback : ∀ j < i, Derives H (e + 6) _
        ([carryTerm X Y i j, Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]) := fun j hj =>
      (hstr j hj).2.2.cut_append_le (Γ₁ := [carryTerm X Y i j, Formula.or [X i, Y i]])
        (Δ₁ := []) (Γ₂ := []) (Δ₂ := [carry X Y (i + 1)]) (hTC' j hj)
    have hpc : Derives H (e + 6) _
        ([Formula.or [X i, Y i], carry X Y i] ⟹ [carry X Y (i + 1)]) :=
      (Derives.orL_uniform (As := (List.range i).map (carryTerm X Y i))
        (Γ := [Formula.or [X i, Y i]]) (Δ := [carry X Y (i + 1)]) (m := i)
        (N := 2 * carrySize (i + 1) M + 2 * M + 4)
        (fun A hA => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
          exact hback j (List.mem_range.1 hj)) (by simp)
        (by
          change (carry X Y i :: [Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]).depth ≤ e + 6
          bit_arith)
        (by
          change (carry X Y i :: [Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]).size ≤ _
          bit_arith)).weaken_le (Γ' := [Formula.or [X i, Y i], carry X Y i])
        (L := 2 * carrySize (i + 1) M + 2 * M + 4)
        (List.cons_subset.2 ⟨by simp [carry], by simp⟩) (List.Subset.refl _) (by bit_arith)
        (by bit_arith)
    have back : Derives H (e + 6) _
        ([maj3 (X i) (Y i) (carry X Y i)] ⟹ [carry X Y (i + 1)]) :=
      (Law.step_of_abstract _ carryBackLaw_valid (k := 3) (by decide) _
        (carryBackLaw_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)))
        (M := carrySize (i + 1) M + M) (e := e + 3)
        (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
          bdd_vecCons (bdd_mono hC) <| bdd_vecCons (bdd_mono hC') bdd_vecEmpty)
        (by omega) (DerivesEach.cons hand (DerivesEach.single hpc))).head
    exact DerivesEach.iffSeqs fwd back
  case hf => poly_bdd

-- GENERAL: `carryRec_derivesEach` with the depth `e + 6`.
@[blueprint "aux:arithimpl-modo-carryrec-sharp-each"
  (statement := /-- \emph{The carry recurrence, as it is used, with its actual depth.} There is
    a constant $c$ such that for $(n,M,e)$-bounded $X,Y$, every $i<n$ and every set
    $\mathcal H$ of hypotheses, the two sequents of
    $C_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(X_i,Y_i,C_i(X,Y))$ are derivable from
    $\mathcal H$ with depth $e+6$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem ultConst_carryRec_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X Y : BitSeq V) (n M e i : ℕ), BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → i < n →
      DerivesEach hyps (e + 6) (c * ((n + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i))) := by
  obtain ⟨c, hc⟩ := ultConst_carryRecLaw_derivable.{u}
  exact ⟨c, fun hyps X Y n M e i hX hY hi =>
    ((hc X Y i M e (hX.mono hi le_rfl le_rfl) (hY.mono hi le_rfl le_rfl)).apply_nil
      rfl).mono_bounds le_rfl (polyBound_mono hi.le le_rfl)⟩

-- GENERAL: `borrowRec_derivesEach` with the depth `e + 7`, for a second operand that is
-- bounded like the negated first operand (a constant, whose bits have depth `1`).
@[blueprint "aux:arithimpl-modo-borrowrec-sharp-each"
  (statement := /-- \emph{The borrow recurrence, with its actual depth.} There is a constant
    $c$ such that for an $(n,M,e)$-bounded $X$, an $(n,M+1,e+1)$-bounded $Y$ (for instance a
    constant), every $i<n$ and every set $\mathcal H$ of hypotheses, the two sequents of
    $B_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(\neg X_i,Y_i,B_i(X,Y))$ are derivable from
    $\mathcal H$ with depth $e+7$ and size $c\,((n+1)(M+2))^c$. -/)]
theorem ultConst_borrowRec_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X Y : BitSeq V) (n M e i : ℕ), BitSeq.Bounded X n M e →
      BitSeq.Bounded Y n (M + 1) (e + 1) → i < n →
      DerivesEach hyps (e + 7) (c * ((n + 1) * (M + 2)) ^ c)
        (Formula.iffSeqs (borrow X Y (i + 1)) (maj3 (neg (X i)) (Y i) (borrow X Y i))) := by
  obtain ⟨c, hc⟩ := ultConst_carryRec_derivesEach.{u}
  exact ⟨c, fun hyps X Y n M e i hX hY hi =>
    hc hyps (bnot X) Y n (M + 1) (e + 1) i (bounded_bnot hX) hY hi⟩

/-! ### Constants: bits, bounds, arithmetic -/

section Constants

variable {V : Type u}

/-- A constant bit as a formula: `⊤` or `⊥`. The bit `i` of the constant sequence
`BitSeq.ofNat c` is `ultConstBit (c.testBit i)` by definition. -/
@[blueprint "aux:arithimpl-modo-constbit"
  (statement := /-- For a Boolean $b$, the formula $\underline b$ is $\top$ if $b$ is true and
    $\bot$ otherwise; the bit $i$ of a constant bit sequence $\underline c$ is
    $\underline{\mathrm{bit}_i(c)}$ by definition. -/)]
def ultConstBit (b : Bool) : Formula V := if b then Formula.top else Formula.bot

@[blueprint "aux:arithimpl-modo-ofnat-constbit"
  (statement := /-- $\underline c_i=\underline{\mathrm{bit}_i(c)}$ (by definition). -/)]
theorem ultConst_ofNat_eq (c i : ℕ) :
    (BitSeq.ofNat c : BitSeq V) i = ultConstBit (c.testBit i) := rfl

@[blueprint "aux:arithimpl-modo-bounded-ofnat"
  (statement := /-- A constant bit sequence is $(n,M+1,e+1)$-bounded, for all $n,M,e$. -/)]
theorem ultConst_bounded_ofNat (c n M e : ℕ) :
    BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M + 1) (e + 1) := fun i _ =>
  bdd_mono (tallyVal_ofNat_bdd c i)

@[blueprint "aux:arithimpl-modo-size-depth-borrow-ofnat"
  (statement := /-- For an $(n,M,e)$-bounded $X$, a constant $c$ and $i\le n$:
    $|B_i(X,\underline c)|\le\mathrm{carrySize}(n,M+1)$ and
    $\mathrm{dp}(B_i(X,\underline c))\le e+4$. -/)]
theorem ultConst_size_depth_borrow_le {X : BitSeq V} {n M e i : ℕ}
    (hX : BitSeq.Bounded X n M e) (c : ℕ) (hi : i ≤ n) :
    (borrow X (BitSeq.ofNat c) i).size ≤ carrySize n (M + 1) ∧
      (borrow X (BitSeq.ofNat c) i).depth ≤ e + 4 :=
  size_depth_carry_le (bounded_bnot hX) (ultConst_bounded_ofNat c n M e) hi

@[blueprint "aux:arithimpl-modo-mod-two-pow-succ"
  (statement := /-- $a\bmod2^{i+1}=a\bmod2^i+2^i\,\mathrm{bit}_i(a)$. -/)]
theorem ultConst_mod_two_pow_succ (a i : ℕ) :
    a % 2 ^ (i + 1) = a % 2 ^ i + 2 ^ i * (a.testBit i).toNat := by
  have h := BitSeq.val_succ (fun _ : Unit => false) (BitSeq.ofNat a : BitSeq Unit) i
  rwa [BitSeq.val_ofNat, BitSeq.val_ofNat, BitSeq.eval_ofNat] at h

-- HINT: [C] a fact about natural numbers and `Nat.testBit` (no formulas). From
-- HINT: `Nat.testBit_mod_two_pow (x j i : ℕ) :
-- HINT:   (x % 2 ^ j).testBit i = (decide (i < j) && x.testBit i)`
-- HINT: at `x := c`, `j := W`: the left-hand side is `Nat.testBit 0 i` after rewriting with the
-- HINT: hypothesis `c % 2 ^ W = 0` (`Nat.zero_testBit (i : ℕ) : Nat.testBit 0 i = false`), and
-- HINT: `decide (i < W) = true` because `i < W`; `simp` with these facts closes the goal.
@[blueprint "aux:arithimpl-modo-testbit-of-mod-eq-zero"
  (statement := /-- If $c\bmod2^W=0$ and $i<W$, the binary digit $i$ of $c$ is $0$. -/)]
theorem ultConst_testBit_of_mod_eq_zero {c W i : ℕ} (hc : c % 2 ^ W = 0) (hi : i < W) :
    c.testBit i = false := by
  have h := Nat.testBit_mod_two_pow c W i
  rw [hc, Nat.zero_testBit] at h
  rw [h]
  simp [hi]

-- HINT: [C] a fact about natural numbers (no formulas). `2 ^ W'` divides `2 ^ W`
-- HINT: (`pow_dvd_pow (a : α) (h : m ≤ n) : a ^ m ∣ a ^ n`), so
-- HINT: `Nat.mod_mod_of_dvd (a : ℕ) (h : c ∣ b) : a % b % c = a % c` at `a := c`, `b := 2 ^ W`
-- HINT: gives `c % 2 ^ W % 2 ^ W' = c % 2 ^ W'`; rewrite the hypothesis `c % 2 ^ W = 0` in the
-- HINT: left-hand side and use `Nat.zero_mod (b : ℕ) : 0 % b = 0`.
@[blueprint "aux:arithimpl-modo-mod-eq-zero-of-le"
  (statement := /-- If $c\bmod2^W=0$ and $W'\le W$, then $c\bmod2^{W'}=0$. -/)]
theorem ultConst_mod_eq_zero_of_le {c W W' : ℕ} (hc : c % 2 ^ W = 0) (hW : W' ≤ W) :
    c % 2 ^ W' = 0 := by
  have hdvd : 2 ^ W' ∣ 2 ^ W := pow_dvd_pow 2 hW
  have h := Nat.mod_mod_of_dvd c hdvd
  rw [hc, Nat.zero_mod] at h
  exact h.symm

end Constants

/-! ### Comparison with constants -/

section UltConstMono

variable {V : Type u}

/-- The sequent between two formulas in the direction given by a Boolean: `b ⟹ b'` if `d`,
and `b' ⟹ b` otherwise. -/
@[blueprint "aux:arithimpl-modo-dirseq"
  (statement := /-- For a Boolean $d$ and formulas $b,b'$: the sequent $b\Rightarrow b'$ if
    $d$ is true, and $b'\Rightarrow b$ otherwise. -/)]
def ultConstDirSeq (d : Bool) (b b' : Formula V) : Sequent V :=
  if d then [b] ⟹ [b'] else [b'] ⟹ [b]

/-- The direction of the comparison of two constants after one more binary digit: the new
digits decide if they differ, and the old direction is kept otherwise. -/
@[blueprint "aux:arithimpl-modo-nextdir"
  (statement := /-- For Booleans $y,y',d$ (the digits $i$ of two constants $a,a'$ and the truth
    value of $a\bmod2^i\le a'\bmod2^i$): $\mathrm{next}(y,y',d):=(\neg y\wedge y')\vee
    (y=y'\wedge d)$, the truth value of $a\bmod2^{i+1}\le a'\bmod2^{i+1}$. -/)]
def ultConstNextDir (ya ya' d : Bool) : Bool := (!ya && ya') || ((ya == ya') && d)

/-- The direction of the comparison of the constants `a`, `a'` modulo `2^i` (true iff
`a % 2^i ≤ a' % 2^i`), by recursion on the position. -/
@[blueprint "aux:arithimpl-modo-monodir"
  (statement := /-- For constants $a,a'$: $d_0:=1$ and
    $d_{i+1}:=\mathrm{next}(\mathrm{bit}_i(a),\mathrm{bit}_i(a'),d_i)$; $d_i$ is the truth
    value of $a\bmod2^i\le a'\bmod2^i$. -/)]
def ultConstMonoDir (a a' : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => ultConstNextDir (a.testBit i) (a'.testBit i) (ultConstMonoDir a a' i)

/-- The step of monotonicity in the constant: from the two borrow recurrences with the known
bits `ya`, `ya'` of the constants and the line of the invariant in the direction `d`, the line
in the next direction. -/
@[blueprint "aux:arithimpl-modo-ultconstmonosteplaw"
  (statement := /-- For Booleans $y,y',d$ the law
    $c\Leftrightarrow\mathrm{maj}(\neg x,\underline y,b),\
    c'\Leftrightarrow\mathrm{maj}(\neg x,\underline{y'},b'),\ (b\to_db')\vdash
    (c\to_{\mathrm{next}(y,y',d)}c')$ over five formulas ($x$: the bit of $X$ at position
    $i$; $b,b'$: the borrows against $a,a'$ into $i$; $c,c'$: the borrows into $i+1$;
    $b\to_db'$ is $b\Rightarrow b'$ if $d$ and $b'\Rightarrow b$ otherwise). -/)]
def ultConstMonoStepLaw (ya ya' d : Bool) (x b b' c c' : Formula V) : Law V where
  hyps := Formula.iffSeqs c (maj3 (neg x) (ultConstBit ya) b) ++
    Formula.iffSeqs c' (maj3 (neg x) (ultConstBit ya') b') ++ [ultConstDirSeq d b b']
  concl := [ultConstDirSeq (ultConstNextDir ya ya' d) c c']

/-! #### (i) Validity -/

@[blueprint "aux:arithimpl-modo-ultconstmonosteplaw-valid"
  (statement := /-- The step law of monotonicity in the constant is valid over five atoms, for
    all values of the three Booleans. -/)]
theorem ultConstMonoStepLaw_valid (ya ya' d : Bool) :
    (ultConstMonoStepLaw ya ya' d (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).Valid := by
  cases ya <;> cases ya' <;> cases d <;> exact Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-ultconstmonosteplaw-depth"
  (statement := /-- The abstract step law of monotonicity in the constant has depth
    $\le2$. -/)]
theorem ultConstMonoStepLaw_depth (ya ya' d : Bool) :
    (ultConstMonoStepLaw ya ya' d (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).depth + 2 ≤ 4 := by
  cases ya <;> cases ya' <;> cases d <;> decide

/-! #### (iii) Instances -/

@[blueprint "aux:arithimpl-modo-ultconstmonosteplaw-subst"
  (statement := /-- The step law of monotonicity in the constant at the formulas
    $x,b,b',c,c'$ is the instance of the abstract law under the substitution of these
    formulas for the atoms $0,\dots,4$. -/)]
theorem ultConstMonoStepLaw_subst (ya ya' d : Bool) (x b b' c c' : Formula V) :
    (ultConstMonoStepLaw ya ya' d (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).subst ![x, b, b', c, c'] = ultConstMonoStepLaw ya ya' d x b b' c c' := by
  cases ya <;> cases ya' <;> cases d <;> rfl

/-- A size constant for the step of monotonicity in the constant that does not depend on the
three Booleans. -/
@[blueprint "aux:arithimpl-modo-ultconstmonostepconst"
  (statement := /-- The sum of the constants $\mathrm{stepConst}$ of the eight abstract step
    laws of monotonicity in the constant (one for each value of the three Booleans). -/)]
def ultConstMonoStepConst : ℕ :=
  ultConstBoolSum fun ya => ultConstBoolSum fun ya' => ultConstBoolSum fun d =>
    (ultConstMonoStepLaw ya ya' d (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).stepConst

@[blueprint "aux:arithimpl-modo-ultconstmonostepconst-ge"
  (statement := /-- The constant $\mathrm{stepConst}$ of each of the eight abstract step laws
    of monotonicity in the constant is at most their sum. -/)]
theorem ultConstMonoStepConst_ge (ya ya' d : Bool) :
    (ultConstMonoStepLaw ya ya' d (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).stepConst ≤ ultConstMonoStepConst :=
  (ultConstBoolSum_ge (fun d => (ultConstMonoStepLaw ya ya' d (var 0) (var 1) (var 2) (var 3)
    (var 4) : Law (Fin 5)).stepConst) d).trans
    ((ultConstBoolSum_ge (fun ya' => ultConstBoolSum fun d => (ultConstMonoStepLaw ya ya' d
      (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).stepConst) ya').trans
      (ultConstBoolSum_ge (fun ya => ultConstBoolSum fun ya' => ultConstBoolSum fun d =>
        (ultConstMonoStepLaw ya ya' d (var 0) (var 1) (var 2) (var 3) (var 4) :
          Law (Fin 5)).stepConst) ya))

/-! #### The direction at the horizon (arithmetic) -/

-- HINT: [C] a fact about natural numbers, `Nat.testBit` and the recursive function
-- HINT: `ultConstMonoDir` (no formulas). First prove by induction on `i` the statement
-- HINT: `∀ i, ultConstMonoDir a a' i = decide (a % 2 ^ i ≤ a' % 2 ^ i)`: the case `0` is
-- HINT: `Nat.pow_zero`, `Nat.mod_one`; in the case `i + 1` the left-hand side is by definition
-- HINT: `ultConstNextDir (a.testBit i) (a'.testBit i) (ultConstMonoDir a a' i)` (unfold
-- HINT: `ultConstNextDir`), and both remainders are rewritten with the lemma above
-- HINT: `ultConst_mod_two_pow_succ (a i : ℕ) :
-- HINT:   a % 2 ^ (i + 1) = a % 2 ^ i + 2 ^ i * (a.testBit i).toNat`;
-- HINT: with `Nat.mod_lt (x : ℕ) {y : ℕ} : 0 < y → x % y < y` for both remainders modulo
-- HINT: `2 ^ i` (and `Nat.two_pow_pos (w : ℕ) : 0 < 2 ^ w`), a case distinction on the two
-- HINT: Booleans `a.testBit i`, `a'.testBit i` leaves four linear statements (`simp` with the
-- HINT: induction hypothesis, then `omega`). At `i = n`: `Nat.mod_eq_of_lt` for `a` and `a'`
-- HINT: (both are below `2 ^ n`), and `decide_eq_true`.
@[blueprint "aux:arithimpl-modo-monodir-true"
  (statement := /-- For $a\le a'<2^n$ the direction at the horizon is $d_n=1$ (it is the
    truth value of $a\bmod2^n\le a'\bmod2^n$). -/)]
theorem ultConstMonoDir_eq_true {a a' n : ℕ} (h : a ≤ a') (h' : a' < 2 ^ n) :
    ultConstMonoDir a a' n = true := by
  have key : ∀ i, ultConstMonoDir a a' i = decide (a % 2 ^ i ≤ a' % 2 ^ i) := by
    intro i
    induction i with
    | zero => simp [ultConstMonoDir, Nat.mod_one]
    | succ i ih =>
      rw [ultConstMonoDir, ultConstNextDir, ih]
      have hA : a % 2 ^ i < 2 ^ i := Nat.mod_lt a (Nat.two_pow_pos i)
      have hA' : a' % 2 ^ i < 2 ^ i := Nat.mod_lt a' (Nat.two_pow_pos i)
      simp [ultConst_mod_two_pow_succ a i, ultConst_mod_two_pow_succ a' i]
      cases h1 : a.testBit i <;> cases h2 : a'.testBit i <;>
        simp <;> omega
  rw [key n]
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt h h'), Nat.mod_eq_of_lt h']
  simp [h]

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-modo-ultconstmonostep-atoms"
  (statement := /-- For an $(n,M,e)$-bounded $X$, constants $a,a'$ and $i<n$: the five
    formulas $X_i$, $B_i(X,\underline a)$, $B_i(X,\underline{a'})$, $B_{i+1}(X,\underline a)$,
    $B_{i+1}(X,\underline{a'})$ have size $\le M+\mathrm{carrySize}(n,M+1)$ and depth
    $\le e+4$. -/)]
theorem ultConstMonoStep_atoms {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (a a' : ℕ) (hi : i < n) :
    ∀ v, (![X i, borrow X (BitSeq.ofNat a) i, borrow X (BitSeq.ofNat a') i,
          borrow X (BitSeq.ofNat a) (i + 1), borrow X (BitSeq.ofNat a') (i + 1)] v).size ≤
        M + carrySize n (M + 1) ∧
      (![X i, borrow X (BitSeq.ofNat a) i, borrow X (BitSeq.ofNat a') i,
          borrow X (BitSeq.ofNat a) (i + 1), borrow X (BitSeq.ofNat a') (i + 1)] v).depth ≤
        e + 4 :=
  bdd_vecCons (bdd_mono (hX i hi)) <|
    bdd_vecCons (bdd_mono (ultConst_size_depth_borrow_le hX a hi.le)) <|
    bdd_vecCons (bdd_mono (ultConst_size_depth_borrow_le hX a' hi.le)) <|
    bdd_vecCons (bdd_mono (ultConst_size_depth_borrow_le hX a hi)) <|
    bdd_vecCons (bdd_mono (ultConst_size_depth_borrow_le hX a' hi)) bdd_vecEmpty

@[blueprint "aux:arithimpl-modo-ultconstmonoinv-bdd"
  (statement := /-- For an $(n,M,e)$-bounded $X$, constants $a,a'$, a direction $d$ and
    $i\le n$: the sequent between $B_i(X,\underline a)$ and $B_i(X,\underline{a'})$ in the
    direction $d$ has depth $\le e+4$ and size $\le2\,\mathrm{carrySize}(n,M+1)+1$. -/)]
theorem ultConstMonoInv_bdd {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (a a' : ℕ) (d : Bool) (hi : i ≤ n) :
    ∀ P ∈ [ultConstDirSeq d (borrow X (BitSeq.ofNat a) i) (borrow X (BitSeq.ofNat a') i)],
      P.depth ≤ e + 4 ∧ P.size ≤ 2 * carrySize n (M + 1) + 1 := by
  intro P hP
  have h₁ := ultConst_size_depth_borrow_le hX a hi
  have h₂ := ultConst_size_depth_borrow_le hX a' hi
  rw [List.mem_singleton.1 hP]
  cases d
  · exact ⟨show ([_] ⟹ [_] : Sequent V).depth ≤ _ by bit_arith,
      show ([_] ⟹ [_] : Sequent V).size ≤ _ by bit_arith⟩
  · exact ⟨show ([_] ⟹ [_] : Sequent V).depth ≤ _ by bit_arith,
      show ([_] ⟹ [_] : Sequent V).size ≤ _ by bit_arith⟩

end UltConstMono

-- PLAN (carried out; changes: the bits of the constants are the closed formulas
-- `ultConstBit`, parameters of one step law, not atoms with unit hypotheses; the direction is
-- the recursive function `ultConstMonoDir`, so that only its value at `n` is a fact about
-- numbers; the borrow recurrence is used with its actual depth `e + 7`).
-- `β i := borrow X (ofNat a) i`, `β' i := borrow X (ofNat a') i`. Unrolled induction
-- over `i ≤ n` with one sequent per position, whose direction is given by the comparison of
-- the constants modulo `2^i` (a Lean case distinction, `Derives.count_dichotomy`):
--   `Inv i := [β i ⟹ β' i]` if `a % 2^i ≤ a' % 2^i`, and `[β' i ⟹ β i]` otherwise.
-- (Semantically `β i ⟺ x_{<i} < a_{<i}`.) Step: the borrow recurrences
-- (`borrowRec_derivesEach`), the bits `i` of the two constants as atoms with unit hypotheses
-- (`tallyVal_ofNat_true` / `tallyVal_ofNat_false`), the line of `Inv i`: a 7-atom schema for
-- each of the possible transitions of the direction (the next direction is determined by the
-- current one and the two bits: `a % 2^(i+1) ≤ a' % 2^(i+1)` iff the bit of `a'` is larger, or
-- the bits are equal and `a % 2^i ≤ a' % 2^i`). At `i = n`: `a ≤ a' < 2^n` gives the
-- direction `β n ⟹ β' n`.
@[blueprint "lem:arith-mod-ultconstmono-derivable"
  (statement := /-- \emph{Monotonicity in the constant, in PTK:} for $a\le a'<2^n$ and a bit
    sequence $X$ whose first $n$ bits have size $\le M$ and depth $\le e$, the sequent
    $(X<_n\underline a)\Rightarrow(X<_n\underline{a'})$ is derivable with depth $e+12$ and
    size $c\,((n+1)(M+1))^c$. -/)]
theorem ultConstMonoLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X : BitSeq V) (a a' n M e : ℕ),
    a ≤ a' → a' < 2 ^ n → BitSeq.Bounded X n M e →
      (ultConstMonoLaw X a a' n).Derivable (e + 12) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := ultConst_borrowRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X a a' n M e haa ha' hX =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $B_i=B_i(X,\underline a)$, $B'_i=B_i(X,\underline{a'})$, and $d_i$ the
    direction of the constants modulo $2^i$. The invariant at position $i$ is the one sequent
    $B_i\Rightarrow B'_i$ if $d_i$, and $B'_i\Rightarrow B_i$ otherwise. The derivation has
    depth $e+8$ (the step law, of depth $2$, at atoms of depth $e+4$). -/
    let H : Set (Sequent V) := {H | H ∈ (ultConstMonoLaw X a a' n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i =>
      [ultConstDirSeq (ultConstMonoDir a a' i) (borrow X (BitSeq.ofNat a) i)
        (borrow X (BitSeq.ofNat a') i)]
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 12) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) hik
        (fun P hP => (ultConstMonoInv_bdd hX a a' _ (hik.trans hk) P hP).1)
        (fun P hP => (ultConstMonoInv_bdd hX a a' _ (hik.trans hk) P hP).2)).mono_depth
    /-- Base: $B_0$ is the empty disjunction and $d_0=1$; weakening. -/
    have h0 : DerivesEach H (e + 12) _ (Inv 0) :=
      DerivesEach.single ((borrow_zero_derives X (BitSeq.ofNat a) (by omega)).weaken_le
        (Γ' := [borrow X (BitSeq.ofNat a) 0]) (Δ' := [borrow X (BitSeq.ofNat a') 0])
        (L := 2 * carrySize n (M + 1) + 1) (List.Subset.refl _) (List.nil_subset _)
        ((ultConstMonoInv_bdd hX a a' true (Nat.zero_le n) _ (List.mem_singleton_self _)).1.trans
          (by omega))
        (ultConstMonoInv_bdd hX a a' true (Nat.zero_le n) _ (List.mem_singleton_self _)).2)
    /-- Step ($i<n$): the step law at the bits $i$ of the constants, the direction $d_i$ and
    $x=X_i$, $b=B_i$, $b'=B'_i$, $c=B_{i+1}$, $c'=B'_{i+1}$; its hypotheses are the two borrow
    recurrences at $i$ and the line of $\mathrm{Inv}_i$; its conclusion is the line of
    $\mathrm{Inv}_{i+1}$ ($d_{i+1}$ is the next direction by definition). -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 12) _ (Inv (i + 1)) := fun i hi =>
      (Law.step_of_abstract _
        (ultConstMonoStepLaw_valid (a.testBit i) (a'.testBit i) (ultConstMonoDir a a' i))
        (k := 4) (ultConstMonoStepLaw_depth _ _ _) _
        (ultConstMonoStepLaw_subst (a.testBit i) (a'.testBit i) (ultConstMonoDir a a' i) (X i)
          (borrow X (BitSeq.ofNat a) i) (borrow X (BitSeq.ofNat a') i)
          (borrow X (BitSeq.ofNat a) (i + 1)) (borrow X (BitSeq.ofNat a') (i + 1)))
        (ultConstMonoStep_atoms hX a a' hi) (by omega)
        (((hR _ X (BitSeq.ofNat a) n M e i hX (ultConst_bounded_ofNat a n M e)
            hi).mono_depth.append
          (hR _ X (BitSeq.ofNat a') n M e i hX (ultConst_bounded_ofNat a' n M e)
            hi).mono_depth).append (hline i i le_rfl hi.le))).mono_bounds le_rfl
        (Nat.mul_le_mul_right _ (ultConstMonoStepConst_ge _ _ _))
    /-- End: $d_n=1$ because $a\le a'<2^n$, so the line of $\mathrm{Inv}_n$ is the
    conclusion. -/
    have hend : DerivesEach (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 12) _
        [[borrow X (BitSeq.ofNat a) n] ⟹ [borrow X (BitSeq.ofNat a') n]] := (by
      have h := hline n n le_rfl le_rfl
      have e1 : Inv n = [[borrow X (BitSeq.ofNat a) n] ⟹ [borrow X (BitSeq.ofNat a') n]] := by
        change [ultConstDirSeq (ultConstMonoDir a a' n) _ _] = _
        rw [ultConstMonoDir_eq_true haa ha']
        rfl
      rw [e1] at h
      exact h)
    exact DerivesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep hend
  case hf => poly_bdd

section UltAddConst

variable {V : Type u}

/-- The carry of the sum of two constants into the position `i` (true iff
`2^i ≤ a % 2^i + k % 2^i`), by the carry recurrence. -/
@[blueprint "aux:arithimpl-modo-ultaddconstcarry"
  (statement := /-- For constants $a,k$: $\sigma_0:=0$ and
    $\sigma_{i+1}:=\mathrm{maj}(\mathrm{bit}_i(a),\mathrm{bit}_i(k),\sigma_i)$; $\sigma_i$ is
    the truth value of $a\bmod2^i+k\bmod2^i\ge2^i$, the carry of $a+k$ into position $i$. -/)]
def ultAddConstCarry (a k : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => (a.testBit i && k.testBit i) || (a.testBit i && ultAddConstCarry a k i) ||
      (k.testBit i && ultAddConstCarry a k i)

/-- The four clauses that say that `s` is the sum bit of `x`, the known bit `bk` and the carry
`κ`: `s ⟺ x ⊕ κ` if `bk` is false, and `s ⟺ ¬(x ⊕ κ)` if `bk` is true. -/
@[blueprint "aux:arithimpl-modo-ultaddconstsumseqs"
  (statement := /-- For a Boolean $y$ and formulas $x,\kappa,s$: the four sequents that say
    $s\leftrightarrow x\oplus y\oplus\kappa$ (for $y=0$:
    $s\Rightarrow x,\kappa$; $s,x,\kappa\Rightarrow$; $x\Rightarrow s,\kappa$;
    $\kappa\Rightarrow s,x$; for $y=1$: $\Rightarrow s,x,\kappa$; $x,\kappa\Rightarrow s$;
    $s,x\Rightarrow\kappa$; $s,\kappa\Rightarrow x$). -/)]
def ultAddConstSumSeqs (bk : Bool) (x κ s : Formula V) : List (Sequent V) :=
  if bk then [[] ⟹ [s, x, κ], [x, κ] ⟹ [s], [s, x] ⟹ [κ], [s, κ] ⟹ [x]]
  else [[s] ⟹ [x, κ], [s, x, κ] ⟹ [], [x] ⟹ [s, κ], [κ] ⟹ [s, x]]

/-- The sum bit `x ⊕ bk ⊕ κ` satisfies its four clauses. -/
@[blueprint "aux:arithimpl-modo-ultaddconstsumlaw"
  (statement := /-- For a Boolean $y$ the law (without hypotheses): the formula
    $x\oplus\underline y\oplus\kappa$ satisfies the four clauses of the sum bit of
    $x,y,\kappa$; over two formulas. -/)]
def ultAddConstSumLaw (bk : Bool) (x κ : Formula V) : Law V where
  hyps := []
  concl := ultAddConstSumSeqs bk x κ (xor3 x (ultConstBit bk) κ)

/-- The invariant of the translation by a constant at one position, for the known carry `σ`
of the constants: `β' ⟺ β ∨ κ` and `β, κ ⟹` if `σ` is false; `β' ⟺ β ∧ κ` and `⟹ β, κ` if
`σ` is true. -/
@[blueprint "aux:arithimpl-modo-ultaddconstinv"
  (statement := /-- For a Boolean $\sigma$ and formulas $\beta,\beta',\kappa$ (the borrows of
    $X-\underline a$ and of $(X+\underline k)-\underline{a+k}$ and the carry of
    $X+\underline k$ into a position; $\sigma$ the carry of $a+k$): the three sequents
    $\beta'\Leftrightarrow\beta\vee\kappa$, $(\beta,\kappa\Rightarrow)$ if $\sigma=0$, and
    $\beta'\Leftrightarrow\beta\wedge\kappa$, $(\Rightarrow\beta,\kappa)$ if $\sigma=1$. -/)]
def ultAddConstInv (σ : Bool) (β β' κ : Formula V) : List (Sequent V) :=
  if σ then Formula.iffSeqs β' (Formula.and [β, κ]) ++ [[] ⟹ [β, κ]]
  else Formula.iffSeqs β' (Formula.or [β, κ]) ++ [[β, κ] ⟹ []]

/-- The base of the translation by a constant: three refuted formulas satisfy the invariant
for `σ = false`. -/
@[blueprint "aux:arithimpl-modo-ultaddconstbaselaw"
  (statement := /-- The law $(\beta\Rightarrow),(\beta'\Rightarrow),(\kappa\Rightarrow)\vdash
    \mathrm{Inv}_0(\beta,\beta',\kappa)$ over three formulas. -/)]
def ultAddConstBaseLaw (β β' κ : Formula V) : Law V where
  hyps := [[β] ⟹ [], [β'] ⟹ [], [κ] ⟹ []]
  concl := ultAddConstInv false β β' κ

/-- The step of the translation by a constant, for the known bits `ba`, `bk` of the constants
`a`, `k` and their known carry `σ`: from the carry recurrence of `X + k`, the borrow
recurrences of `X - a` and of `(X + k) - (a + k)`, the clauses of the sum bit `s` and the
invariant, the invariant at the next position (for the next carry of the constants). -/
@[blueprint "aux:arithimpl-modo-ultaddconststeplaw"
  (statement := /-- For Booleans $y_a,y_k,\sigma$ the law
    $\kappa'\Leftrightarrow\mathrm{maj}(x,\underline{y_k},\kappa),\
    \beta_1\Leftrightarrow\mathrm{maj}(\neg x,\underline{y_a},\beta),\
    \beta_1'\Leftrightarrow\mathrm{maj}(\neg s,\underline{y_a\oplus y_k\oplus\sigma},\beta'),\
    (s\leftrightarrow x\oplus y_k\oplus\kappa),\ \mathrm{Inv}_\sigma(\beta,\beta',\kappa)
    \vdash\mathrm{Inv}_{\mathrm{maj}(y_a,y_k,\sigma)}(\beta_1,\beta_1',\kappa')$ over eight
    formulas. -/)]
def ultAddConstStepLaw (ba bk σ : Bool) (x s κ κ' β β₁ β' β₁' : Formula V) : Law V where
  hyps := Formula.iffSeqs κ' (maj3 x (ultConstBit bk) κ) ++
    Formula.iffSeqs β₁ (maj3 (neg x) (ultConstBit ba) β) ++
    Formula.iffSeqs β₁' (maj3 (neg s) (ultConstBit (xor (xor ba bk) σ)) β') ++
    ultAddConstSumSeqs bk x κ s ++ ultAddConstInv σ β β' κ
  concl := ultAddConstInv ((ba && bk) || (ba && σ) || (bk && σ)) β₁ β₁' κ'

/-- The end of the translation by a constant: without a carry of the constants and without a
carry out of `X + k`, the two comparisons are equivalent. -/
@[blueprint "aux:arithimpl-modo-ultaddconstendlaw"
  (statement := /-- The law $\mathrm{Inv}_0(\beta,\beta',\kappa),\ (\kappa\Rightarrow)\vdash
    \beta'\Leftrightarrow\beta$ over three formulas. -/)]
def ultAddConstEndLaw (β β' κ : Formula V) : Law V where
  hyps := ultAddConstInv false β β' κ ++ [[κ] ⟹ []]
  concl := Formula.iffSeqs β' β

/-- The bits of the two differences `(X + k) - (a + k)` and `X - a` at one position: from the
clauses of the sum bit and the invariant, they are equivalent. -/
@[blueprint "aux:arithimpl-modo-ultaddconstdifflaw"
  (statement := /-- For Booleans $y_a,y_k,\sigma$ the law
    $(s\leftrightarrow x\oplus y_k\oplus\kappa),\ \mathrm{Inv}_\sigma(\beta,\beta',\kappa)
    \vdash s\oplus\underline{y_a\oplus y_k\oplus\sigma}\oplus\beta'\Leftrightarrow
    x\oplus\underline{y_a}\oplus\beta$ over five formulas. -/)]
def ultAddConstDiffLaw (ba bk σ : Bool) (x s κ β β' : Formula V) : Law V where
  hyps := ultAddConstSumSeqs bk x κ s ++ ultAddConstInv σ β β' κ
  concl := Formula.iffSeqs (xor3 s (ultConstBit (xor (xor ba bk) σ)) β')
    (xor3 x (ultConstBit ba) β)

/-! #### (i) Validity -/

@[blueprint "aux:arithimpl-modo-ultaddconstsumlaw-valid"
  (statement := /-- The law of the sum bit is valid over two atoms, for both values of the
    Boolean. -/)]
theorem ultAddConstSumLaw_valid (bk : Bool) :
    (ultAddConstSumLaw bk (var 0) (var 1) : Law (Fin 2)).Valid := by
  cases bk <;> exact Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-ultaddconstsumlaw-depth"
  (statement := /-- The abstract law of the sum bit has depth $\le5$. -/)]
theorem ultAddConstSumLaw_depth (bk : Bool) :
    (ultAddConstSumLaw bk (var 0) (var 1) : Law (Fin 2)).depth + 2 ≤ 7 := by
  cases bk <;> decide

@[blueprint "aux:arithimpl-modo-ultaddconstbaselaw-valid"
  (statement := /-- The base law of the translation by a constant is valid over three
    atoms. -/)]
theorem ultAddConstBaseLaw_valid :
    (ultAddConstBaseLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-ultaddconststeplaw-valid"
  (statement := /-- The step law of the translation by a constant is valid over eight atoms,
    for all values of the three Booleans. -/)]
theorem ultAddConstStepLaw_valid (ba bk σ : Bool) :
    (ultAddConstStepLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) : Law (Fin 8)).Valid := by
  cases ba <;> cases bk <;> cases σ <;> exact Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-modo-ultaddconststeplaw-depth"
  (statement := /-- The abstract step law of the translation by a constant has depth
    $\le2$. -/)]
theorem ultAddConstStepLaw_depth (ba bk σ : Bool) :
    (ultAddConstStepLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) : Law (Fin 8)).depth + 2 ≤ 4 := by
  cases ba <;> cases bk <;> cases σ <;> decide

@[blueprint "aux:arithimpl-modo-ultaddconstendlaw-valid"
  (statement := /-- The end law of the translation by a constant is valid over three
    atoms. -/)]
theorem ultAddConstEndLaw_valid :
    (ultAddConstEndLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-ultaddconstdifflaw-valid"
  (statement := /-- The law of the bits of the two differences is valid over five atoms, for
    all values of the three Booleans. -/)]
theorem ultAddConstDiffLaw_valid (ba bk σ : Bool) :
    (ultAddConstDiffLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).Valid := by
  cases ba <;> cases bk <;> cases σ <;> exact Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-ultaddconstdifflaw-depth"
  (statement := /-- The abstract law of the bits of the two differences has depth $\le5$. -/)]
theorem ultAddConstDiffLaw_depth (ba bk σ : Bool) :
    (ultAddConstDiffLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).depth + 2 ≤ 7 := by
  cases ba <;> cases bk <;> cases σ <;> decide

/-! #### (iii) Instances -/

@[blueprint "aux:arithimpl-modo-ultaddconstsumlaw-subst"
  (statement := /-- The law of the sum bit at the formulas $x,\kappa$ is the instance of the
    abstract law. -/)]
theorem ultAddConstSumLaw_subst (bk : Bool) (x κ : Formula V) :
    (ultAddConstSumLaw bk (var 0) (var 1) : Law (Fin 2)).subst ![x, κ] =
      ultAddConstSumLaw bk x κ := by
  cases bk <;> rfl

@[blueprint "aux:arithimpl-modo-ultaddconstbaselaw-subst"
  (statement := /-- The base law of the translation by a constant at $\beta,\beta',\kappa$ is
    the instance of the abstract law. -/)]
theorem ultAddConstBaseLaw_subst (β β' κ : Formula V) :
    (ultAddConstBaseLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![β, β', κ] =
      ultAddConstBaseLaw β β' κ := rfl

@[blueprint "aux:arithimpl-modo-ultaddconststeplaw-subst"
  (statement := /-- The step law of the translation by a constant at eight formulas is the
    instance of the abstract law under the substitution of these formulas for the atoms
    $0,\dots,7$. -/)]
theorem ultAddConstStepLaw_subst (ba bk σ : Bool) (x s κ κ' β β₁ β' β₁' : Formula V) :
    (ultAddConstStepLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) : Law (Fin 8)).subst ![x, s, κ, κ', β, β₁, β', β₁'] =
      ultAddConstStepLaw ba bk σ x s κ κ' β β₁ β' β₁' := by
  cases ba <;> cases bk <;> cases σ <;> rfl

@[blueprint "aux:arithimpl-modo-ultaddconstendlaw-subst"
  (statement := /-- The end law of the translation by a constant at $\beta,\beta',\kappa$ is
    the instance of the abstract law. -/)]
theorem ultAddConstEndLaw_subst (β β' κ : Formula V) :
    (ultAddConstEndLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![β, β', κ] =
      ultAddConstEndLaw β β' κ := rfl

@[blueprint "aux:arithimpl-modo-ultaddconstdifflaw-subst"
  (statement := /-- The law of the bits of the two differences at five formulas is the
    instance of the abstract law. -/)]
theorem ultAddConstDiffLaw_subst (ba bk σ : Bool) (x s κ β β' : Formula V) :
    (ultAddConstDiffLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).subst ![x, s, κ, β, β'] = ultAddConstDiffLaw ba bk σ x s κ β β' := by
  cases ba <;> cases bk <;> cases σ <;> rfl

/-! #### Size constants that do not depend on the Booleans -/

/-- A size constant for the law of the sum bit that does not depend on the Boolean. -/
@[blueprint "aux:arithimpl-modo-ultaddconstsumconst"
  (statement := /-- The sum of the constants $\mathrm{stepConst}$ of the two abstract laws of
    the sum bit. -/)]
def ultAddConstSumConst : ℕ :=
  ultConstBoolSum fun bk => (ultAddConstSumLaw bk (var 0) (var 1) : Law (Fin 2)).stepConst

@[blueprint "aux:arithimpl-modo-ultaddconstsumconst-ge"
  (statement := /-- The constant $\mathrm{stepConst}$ of each abstract law of the sum bit is
    at most their sum. -/)]
theorem ultAddConstSumConst_ge (bk : Bool) :
    (ultAddConstSumLaw bk (var 0) (var 1) : Law (Fin 2)).stepConst ≤ ultAddConstSumConst :=
  ultConstBoolSum_ge (fun bk => (ultAddConstSumLaw bk (var 0) (var 1) :
    Law (Fin 2)).stepConst) bk

/-- A size constant for the step of the translation by a constant that does not depend on the
three Booleans. -/
@[blueprint "aux:arithimpl-modo-ultaddconststepconst"
  (statement := /-- The sum of the constants $\mathrm{stepConst}$ of the eight abstract step
    laws of the translation by a constant. -/)]
def ultAddConstStepConst : ℕ :=
  ultConstBoolSum fun ba => ultConstBoolSum fun bk => ultConstBoolSum fun σ =>
    (ultAddConstStepLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) : Law (Fin 8)).stepConst

@[blueprint "aux:arithimpl-modo-ultaddconststepconst-ge"
  (statement := /-- The constant $\mathrm{stepConst}$ of each of the eight abstract step laws
    of the translation by a constant is at most their sum. -/)]
theorem ultAddConstStepConst_ge (ba bk σ : Bool) :
    (ultAddConstStepLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) : Law (Fin 8)).stepConst ≤ ultAddConstStepConst :=
  (ultConstBoolSum_ge (fun σ => (ultAddConstStepLaw ba bk σ (var 0) (var 1) (var 2) (var 3)
    (var 4) (var 5) (var 6) (var 7) : Law (Fin 8)).stepConst) σ).trans
    ((ultConstBoolSum_ge (fun bk => ultConstBoolSum fun σ => (ultAddConstStepLaw ba bk σ
      (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
        Law (Fin 8)).stepConst) bk).trans
      (ultConstBoolSum_ge (fun ba => ultConstBoolSum fun bk => ultConstBoolSum fun σ =>
        (ultAddConstStepLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
          (var 7) : Law (Fin 8)).stepConst) ba))

/-- A size constant for the law of the bits of the two differences that does not depend on
the three Booleans. -/
@[blueprint "aux:arithimpl-modo-ultaddconstdiffconst"
  (statement := /-- The sum of the constants $\mathrm{stepConst}$ of the eight abstract laws
    of the bits of the two differences. -/)]
def ultAddConstDiffConst : ℕ :=
  ultConstBoolSum fun ba => ultConstBoolSum fun bk => ultConstBoolSum fun σ =>
    (ultAddConstDiffLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).stepConst

@[blueprint "aux:arithimpl-modo-ultaddconstdiffconst-ge"
  (statement := /-- The constant $\mathrm{stepConst}$ of each of the eight abstract laws of
    the bits of the two differences is at most their sum. -/)]
theorem ultAddConstDiffConst_ge (ba bk σ : Bool) :
    (ultAddConstDiffLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) :
      Law (Fin 5)).stepConst ≤ ultAddConstDiffConst :=
  (ultConstBoolSum_ge (fun σ => (ultAddConstDiffLaw ba bk σ (var 0) (var 1) (var 2) (var 3)
    (var 4) : Law (Fin 5)).stepConst) σ).trans
    ((ultConstBoolSum_ge (fun bk => ultConstBoolSum fun σ => (ultAddConstDiffLaw ba bk σ
      (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).stepConst) bk).trans
      (ultConstBoolSum_ge (fun ba => ultConstBoolSum fun bk => ultConstBoolSum fun σ =>
        (ultAddConstDiffLaw ba bk σ (var 0) (var 1) (var 2) (var 3) (var 4) :
          Law (Fin 5)).stepConst) ba))

/-! #### The carry of the constants (arithmetic) -/

-- HINT: [C] a fact about natural numbers, `Nat.testBit` and the recursive function
-- HINT: `ultAddConstCarry` (no formulas). Induction on `i`. Case `0`: the left-hand side is
-- HINT: `false` by definition, and `a % 2 ^ 0 + k % 2 ^ 0 = 0` (`Nat.pow_zero`,
-- HINT: `Nat.mod_one (x : ℕ) : x % 1 = 0`), so the right-hand side is `decide (1 ≤ 0)`.
-- HINT: Case `i + 1`: the left-hand side is by definition
-- HINT: `(a.testBit i && k.testBit i) || (a.testBit i && ultAddConstCarry a k i) ||
-- HINT:   (k.testBit i && ultAddConstCarry a k i)`; rewrite the induction hypothesis, and both
-- HINT: remainders modulo `2 ^ (i + 1)` with the lemma above
-- HINT: `ultConst_mod_two_pow_succ (a i : ℕ) :
-- HINT:   a % 2 ^ (i + 1) = a % 2 ^ i + 2 ^ i * (a.testBit i).toNat`, and `pow_succ`;
-- HINT: with `Nat.mod_lt (x : ℕ) {y : ℕ} : 0 < y → x % y < y` for `a % 2 ^ i` and `k % 2 ^ i`
-- HINT: (`Nat.two_pow_pos (w : ℕ) : 0 < 2 ^ w`), generalize `2 ^ i`, and distinguish the cases
-- HINT: of the two Booleans `a.testBit i`, `k.testBit i`: each case is linear (`simp`, then
-- HINT: `omega`), as in the proof of `eval_carry` in `AddSem.lean`.
@[blueprint "aux:arithimpl-modo-ultaddconstcarry-eq"
  (statement := /-- $\sigma_i$ is the truth value of $2^i\le a\bmod2^i+k\bmod2^i$. -/)]
theorem ultAddConstCarry_eq (a k i : ℕ) :
    ultAddConstCarry a k i = decide (2 ^ i ≤ a % 2 ^ i + k % 2 ^ i) := by
  induction i with
  | zero => simp [ultAddConstCarry, Nat.mod_one]
  | succ i ih =>
    have ha := Nat.mod_lt a (Nat.two_pow_pos i)
    have hk := Nat.mod_lt k (Nat.two_pow_pos i)
    have hP := Nat.two_pow_pos i
    simp only [ultAddConstCarry]
    rw [ih, ultConst_mod_two_pow_succ a i, ultConst_mod_two_pow_succ k i, pow_succ]
    generalize a % 2 ^ i = x at ha ⊢
    generalize k % 2 ^ i = y at hk ⊢
    generalize 2 ^ i = P at ha hk hP ⊢
    cases a.testBit i <;> cases k.testBit i <;> simp <;> omega

-- HINT: [C] a fact about `Nat.testBit` of a sum (no derivations). Use the semantics of the
-- HINT: sum of two constant bit sequences at the type `Unit` with any assignment `σ`:
-- HINT: `ofNatAdd_eval_uadd (σ : V → Bool) (a c i : ℕ) :
-- HINT:   (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) i).eval σ = (a + c).testBit i`
-- HINT: (`SumLawsCount.lean`). The bit `uadd X Y i` is by definition
-- HINT: `xor3 (X i) (Y i) (carry X Y i)`, and
-- HINT: `eval_xor3 (σ) (a b c : Formula V) :
-- HINT:   (xor3 a b c).eval σ = xor (xor (a.eval σ) (b.eval σ)) (c.eval σ)`,
-- HINT: `BitSeq.eval_ofNat (σ) (c i : ℕ) : ((BitSeq.ofNat c : BitSeq V) i).eval σ = c.testBit i`,
-- HINT: `eval_carry (σ) (X Y : BitSeq V) (i : ℕ) :
-- HINT:   (carry X Y i).eval σ = decide (2 ^ i ≤ BitSeq.val σ X i + BitSeq.val σ Y i)`,
-- HINT: `BitSeq.val_ofNat (σ) (c n : ℕ) : BitSeq.val σ (BitSeq.ofNat c : BitSeq V) n = c % 2 ^ n`;
-- HINT: the carry is `ultAddConstCarry a k i` by `ultAddConstCarry_eq` above.
@[blueprint "aux:arithimpl-modo-testbit-add"
  (statement := /-- $\mathrm{bit}_i(a+k)=\mathrm{bit}_i(a)\oplus\mathrm{bit}_i(k)\oplus
    \sigma_i$. -/)]
theorem ultAddConst_testBit_add (a k i : ℕ) :
    (a + k).testBit i = xor (xor (a.testBit i) (k.testBit i)) (ultAddConstCarry a k i) := by
  have h := ofNatAdd_eval_uadd (V := Unit) (fun _ => false) a k i
  rw [← h]
  simp only [uadd, eval_xor3, BitSeq.eval_ofNat, eval_carry, BitSeq.val_ofNat,
    ultAddConstCarry_eq]

@[blueprint "aux:arithimpl-modo-ultaddconstcarry-false"
  (statement := /-- If $a+k<2^n$ then $\sigma_n=0$: the sum of the constants has no carry
    out. -/)]
theorem ultAddConstCarry_eq_false {a k n : ℕ} (h : a + k < 2 ^ n) :
    ultAddConstCarry a k n = false := by
  rw [ultAddConstCarry_eq]
  have h1 := Nat.mod_le a (2 ^ n)
  have h2 := Nat.mod_le k (2 ^ n)
  exact decide_eq_false (by omega)

/-! #### (ii) Sizes and depths -/

-- HINT: [B] the shape of `usubAdd_bounded` in `AddLawsOrder.lean`,
-- HINT: `theorem usubAdd_bounded (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e) :
-- HINT:   BitSeq.Bounded (usub X Y) n (M + 12 * (M + 1) * n ^ 2) (e + 8) ∧ … :=
-- HINT:   ⟨(bounded_usub hX hY).mono_bdd, hY.mono_bdd⟩`: one application of the bound of the
-- HINT: operation to operands with a common bound. Here the operation is the sum,
-- HINT: `bounded_uadd (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e) :
-- HINT:   BitSeq.Bounded (uadd X Y) n (12 * (M + 1) * n ^ 2) (e + 7)`,
-- HINT: at the common bound `(M + 1, e + 1)`: for `X` by
-- HINT: `BitSeq.Bounded.mono_bdd (h : BitSeq.Bounded X n M e) (hM : M ≤ M' := by omega)
-- HINT:   (he : e ≤ e' := by omega) : BitSeq.Bounded X n M' e'`, for the constant by
-- HINT: `ultConst_bounded_ofNat (c n M e : ℕ) :
-- HINT:   BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M + 1) (e + 1)` (above). The result is
-- HINT: exactly the statement (no relaxation afterwards).
@[blueprint "aux:arithimpl-modo-ultaddconst-bounded-sum"
  (statement := /-- For an $(n,M,e)$-bounded $X$ and a constant $k$: the sum
    $X+\underline k$ is $(n,\ 12(M+2)n^2,\ e+8)$-bounded. -/)]
theorem ultAddConst_bounded_sum {X : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (k : ℕ) :
    BitSeq.Bounded (uadd X (BitSeq.ofNat k)) n (12 * (M + 1 + 1) * n ^ 2) (e + 1 + 7) := by
  exact (bounded_uadd (hX.mono_bdd (by omega) (by omega))
    (ultConst_bounded_ofNat k n M e)).mono_bdd (by omega) (by omega)

-- HINT: [A] same shape as `ultConstMonoStep_atoms` above (one
-- HINT: `bdd_vecCons (bdd_mono h) <| …` per entry of the vector, closed by `bdd_vecEmpty`); here
-- HINT: the vector has two entries. For `X i` use `hX i hi`. For the carry use
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3`
-- HINT: at the common bound `(M + 1, e + 1)`: `hX.mono_bdd` for `X` and
-- HINT: `ultConst_bounded_ofNat k n M e` for the constant; it gives `carrySize n (M + 1)` and
-- HINT: `e + 1 + 3`.
@[blueprint "aux:arithimpl-modo-ultaddconstsum-atoms"
  (statement := /-- For an $(n,M,e)$-bounded $X$, a constant $k$ and $i<n$: the two formulas
    $X_i$, $C_i(X,\underline k)$ have size $\le M+\mathrm{carrySize}(n,M+1)$ and depth
    $\le e+4$. -/)]
theorem ultAddConstSum_atoms {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (k : ℕ) (hi : i < n) :
    ∀ v, (![X i, carry X (BitSeq.ofNat k) i] v).size ≤ M + carrySize n (M + 1) ∧
      (![X i, carry X (BitSeq.ofNat k) i] v).depth ≤ e + 4 := by
  exact bdd_vecCons (bdd_mono (hX i hi)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le
      (BitSeq.Bounded.mono_bdd hX (by omega) (by omega))
      (ultConst_bounded_ofNat k n M e) hi.le)) bdd_vecEmpty

-- HINT: [A] same shape as `ultConstMonoStep_atoms` above (one
-- HINT: `bdd_vecCons (bdd_mono h) <| …` per entry, closed by `bdd_vecEmpty`); here the vector has
-- HINT: three entries, with `S := uadd X (BitSeq.ofNat k)`. The borrow of `X` and `a`:
-- HINT: `ultConst_size_depth_borrow_le (hX : BitSeq.Bounded X n M e) (c : ℕ) (hi : i ≤ n) :
-- HINT:   (borrow X (BitSeq.ofNat c) i).size ≤ carrySize n (M + 1) ∧
-- HINT:   (borrow X (BitSeq.ofNat c) i).depth ≤ e + 4`. The borrow of `S` and `a + k`: the same
-- HINT: lemma at `ultAddConst_bounded_sum hX k :
-- HINT:   BitSeq.Bounded S n (12 * (M + 1 + 1) * n ^ 2) (e + 1 + 7)`, which gives
-- HINT: `carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1)` and depth `e + 1 + 7 + 4`. The carry:
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3` at
-- HINT: `hX.mono_bdd` and `ultConst_bounded_ofNat k n M e` (common bound `(M + 1, e + 1)`).
@[blueprint "aux:arithimpl-modo-ultaddconstinv-atoms"
  (statement := /-- For an $(n,M,e)$-bounded $X$, constants $a,k$ and $i\le n$: the three
    formulas $B_i(X,\underline a)$, $B_i(X+\underline k,\underline{a+k})$,
    $C_i(X,\underline k)$ have size
    $\le\mathrm{carrySize}(n,M+1)+\mathrm{carrySize}(n,12(M+2)n^2+1)$ and depth
    $\le e+12$. -/)]
theorem ultAddConstInv_atoms {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (a k : ℕ) (hi : i ≤ n) :
    ∀ v, (![borrow X (BitSeq.ofNat a) i,
          borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i,
          carry X (BitSeq.ofNat k) i] v).size ≤
        carrySize n (M + 1) + carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1) ∧
      (![borrow X (BitSeq.ofNat a) i,
          borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i,
          carry X (BitSeq.ofNat k) i] v).depth ≤ e + 12 := by
  intro v
  have hS : BitSeq.Bounded (uadd X (BitSeq.ofNat k)) n (12 * (M + 1 + 1) * n ^ 2) (e + 1 + 7) :=
    ultAddConst_bounded_sum hX k
  have h1 := ultConst_size_depth_borrow_le hX a hi
  have h2 := ultConst_size_depth_borrow_le hS (a + k) hi
  have h3 := size_depth_carry_le (X := X) (Y := BitSeq.ofNat k) (n := n) (M := M + 1)
    (e := e + 1) (hX.mono_bdd (by omega) (by omega)) (ultConst_bounded_ofNat k n M e) hi
  fin_cases v <;> simp <;> omega

-- HINT: [A] same shape as `ultConstMonoStep_atoms` above (one
-- HINT: `bdd_vecCons (bdd_mono h) <| …` per entry, closed by `bdd_vecEmpty`); here the vector has
-- HINT: eight entries, with `S := uadd X (BitSeq.ofNat k)` and
-- HINT: `hS := ultAddConst_bounded_sum hX k :
-- HINT:   BitSeq.Bounded S n (12 * (M + 1 + 1) * n ^ 2) (e + 1 + 7)`. In this order: `hX i hi`;
-- HINT: `hS i hi`; the carries at `i` and `i + 1` by
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3` at
-- HINT: `hX.mono_bdd`, `ultConst_bounded_ofNat k n M e` (with `hi.le`, resp. `hi`); the
-- HINT: borrows of `X` and `a` at `i` and `i + 1` by
-- HINT: `ultConst_size_depth_borrow_le (hX : BitSeq.Bounded X n M e) (c : ℕ) (hi : i ≤ n) :
-- HINT:   (borrow X (BitSeq.ofNat c) i).size ≤ carrySize n (M + 1) ∧
-- HINT:   (borrow X (BitSeq.ofNat c) i).depth ≤ e + 4`; the borrows of `S` and `a + k` by the
-- HINT: same lemma at `hS` (size `carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1)`, depth
-- HINT: `e + 1 + 7 + 4`).
@[blueprint "aux:arithimpl-modo-ultaddconststep-atoms"
  (statement := /-- For an $(n,M,e)$-bounded $X$, constants $a,k$ and $i<n$: the eight
    formulas $X_i$, $(X+\underline k)_i$, $C_i,C_{i+1}$ (of $X,\underline k$), $B_i,B_{i+1}$
    (of $X,\underline a$), $B'_i,B'_{i+1}$ (of $X+\underline k,\underline{a+k}$) have size
    $\le M+12(M+2)n^2+\mathrm{carrySize}(n,M+1)+\mathrm{carrySize}(n,12(M+2)n^2+1)$ and depth
    $\le e+12$. -/)]
theorem ultAddConstStep_atoms {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (a k : ℕ) (hi : i < n) :
    ∀ v, (![X i, uadd X (BitSeq.ofNat k) i, carry X (BitSeq.ofNat k) i,
          carry X (BitSeq.ofNat k) (i + 1), borrow X (BitSeq.ofNat a) i,
          borrow X (BitSeq.ofNat a) (i + 1),
          borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i,
          borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) (i + 1)] v).size ≤
        M + 12 * (M + 1 + 1) * n ^ 2 + carrySize n (M + 1) +
          carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1) ∧
      (![X i, uadd X (BitSeq.ofNat k) i, carry X (BitSeq.ofNat k) i,
          carry X (BitSeq.ofNat k) (i + 1), borrow X (BitSeq.ofNat a) i,
          borrow X (BitSeq.ofNat a) (i + 1),
          borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i,
          borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) (i + 1)] v).depth ≤
        e + 12 := by
  have hS := ultAddConst_bounded_sum hX k
  have h1 := size_depth_carry_le (hX.mono_bdd (by omega) (by omega))
    (ultConst_bounded_ofNat k n M e) hi.le
  have h2 := size_depth_carry_le (hX.mono_bdd (by omega) (by omega))
    (ultConst_bounded_ofNat k n M e) hi
  have h3 := ultConst_size_depth_borrow_le hX a hi.le
  have h4 := ultConst_size_depth_borrow_le hX a hi
  have h5 := ultConst_size_depth_borrow_le hS (a + k) hi.le
  have h6 := ultConst_size_depth_borrow_le hS (a + k) hi
  refine bdd_vecCons (bdd_mono (hX i hi)) <|
    bdd_vecCons (bdd_mono (hS i hi)) <|
    bdd_vecCons (bdd_mono h1) <|
    bdd_vecCons (bdd_mono h2) <|
    bdd_vecCons (bdd_mono h3) <|
    bdd_vecCons (bdd_mono h4) <|
    bdd_vecCons (bdd_mono h5) <|
    bdd_vecCons (bdd_mono h6) bdd_vecEmpty

-- HINT: [A] same shape as `ultConstMonoStep_atoms` above (one
-- HINT: `bdd_vecCons (bdd_mono h) <| …` per entry, closed by `bdd_vecEmpty`); here the vector has
-- HINT: five entries, with `S := uadd X (BitSeq.ofNat k)` and
-- HINT: `hS := ultAddConst_bounded_sum hX k :
-- HINT:   BitSeq.Bounded S n (12 * (M + 1 + 1) * n ^ 2) (e + 1 + 7)`. In this order: `hX i hi`;
-- HINT: `hS i hi`; the carry by
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3` at
-- HINT: `hX.mono_bdd`, `ultConst_bounded_ofNat k n M e`, `hi.le`; the two borrows by
-- HINT: `ultConst_size_depth_borrow_le (hX : BitSeq.Bounded X n M e) (c : ℕ) (hi : i ≤ n) :
-- HINT:   (borrow X (BitSeq.ofNat c) i).size ≤ carrySize n (M + 1) ∧
-- HINT:   (borrow X (BitSeq.ofNat c) i).depth ≤ e + 4` at `hX` (constant `a`) and at `hS`
-- HINT: (constant `a + k`; size `carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1)`, depth
-- HINT: `e + 1 + 7 + 4`), both with `hi.le`.
@[blueprint "aux:arithimpl-modo-ultaddconstdiff-atoms"
  (statement := /-- For an $(n,M,e)$-bounded $X$, constants $a,k$ and $i<n$: the five
    formulas $X_i$, $(X+\underline k)_i$, $C_i(X,\underline k)$, $B_i(X,\underline a)$,
    $B_i(X+\underline k,\underline{a+k})$ have size
    $\le M+12(M+2)n^2+\mathrm{carrySize}(n,M+1)+\mathrm{carrySize}(n,12(M+2)n^2+1)$ and depth
    $\le e+12$. -/)]
theorem ultAddConstDiff_atoms {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (a k : ℕ) (hi : i < n) :
    ∀ v, (![X i, uadd X (BitSeq.ofNat k) i, carry X (BitSeq.ofNat k) i,
          borrow X (BitSeq.ofNat a) i,
          borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i] v).size ≤
        M + 12 * (M + 1 + 1) * n ^ 2 + carrySize n (M + 1) +
          carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1) ∧
      (![X i, uadd X (BitSeq.ofNat k) i, carry X (BitSeq.ofNat k) i,
          borrow X (BitSeq.ofNat a) i,
          borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i] v).depth ≤ e + 12 := by
  have hS : BitSeq.Bounded (uadd X (BitSeq.ofNat k)) n (12 * (M + 1 + 1) * n ^ 2) (e + 1 + 7) :=
    ultAddConst_bounded_sum hX k
  have h1 : (X i).size ≤ M + 12 * (M + 1 + 1) * n ^ 2 + carrySize n (M + 1) +
      carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1) ∧ (X i).depth ≤ e + 12 :=
    ⟨by have := (hX i hi).1; omega, by have := (hX i hi).2; omega⟩
  have h2 : (uadd X (BitSeq.ofNat k) i).size ≤ M + 12 * (M + 1 + 1) * n ^ 2 +
      carrySize n (M + 1) + carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1) ∧
      (uadd X (BitSeq.ofNat k) i).depth ≤ e + 12 :=
    ⟨by have := (hS i hi).1; omega, by have := (hS i hi).2; omega⟩
  have h3 : (carry X (BitSeq.ofNat k) i).size ≤ M + 12 * (M + 1 + 1) * n ^ 2 +
      carrySize n (M + 1) + carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1) ∧
      (carry X (BitSeq.ofNat k) i).depth ≤ e + 12 := by
    have h := size_depth_carry_le (hX.mono_bdd (M' := M + 1) (e' := e + 1) (by omega) (by omega))
      (ultConst_bounded_ofNat k n M e) hi.le
    exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  have h4 : (borrow X (BitSeq.ofNat a) i).size ≤ M + 12 * (M + 1 + 1) * n ^ 2 +
      carrySize n (M + 1) + carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1) ∧
      (borrow X (BitSeq.ofNat a) i).depth ≤ e + 12 := by
    have h := ultConst_size_depth_borrow_le hX a hi.le
    exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  have h5 : (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i).size ≤
      M + 12 * (M + 1 + 1) * n ^ 2 + carrySize n (M + 1) +
        carrySize n (12 * (M + 1 + 1) * n ^ 2 + 1) ∧
      (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i).depth ≤ e + 12 := by
    have h := ultConst_size_depth_borrow_le hS (a + k) hi.le
    exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  exact bdd_vecCons h1 <| bdd_vecCons h2 <| bdd_vecCons h3 <| bdd_vecCons h4 <|
    bdd_vecCons h5 bdd_vecEmpty

-- HINT: [A] same shape as `ultConstMonoInv_bdd` above (a case distinction on the Boolean, then
-- HINT: the size and the depth of explicit sequents by `bit_arith`). Here the list
-- HINT: `ultAddConstInv σ β β' κ` (unfold it; after `cases σ` the `if` reduces) has the three
-- HINT: sequents `[β'] ⟹ [Formula.and [β, κ]]`, `[Formula.and [β, κ]] ⟹ [β']`, `[] ⟹ [β, κ]`
-- HINT: for `σ = true`, and `[β'] ⟹ [Formula.or [β, κ]]`, `[Formula.or [β, κ]] ⟹ [β']`,
-- HINT: `[β, κ] ⟹ []` for `σ = false` (`Formula.iffSeqs F G` is the list
-- HINT: `[[F] ⟹ [G], [G] ⟹ [F]]`): go through the members with `List.mem_cons`. With
-- HINT: `|β|, |β'|, |κ| ≤ N`: the largest size is `N + (2 N + 1) + 1`; the depths are at most
-- HINT: `max d (d + 1)` where `d` bounds `β`, `κ` — here the hypotheses give depth `≤ e'` for
-- HINT: all three formulas and the statement allows `e' + 1`.
@[blueprint "aux:arithimpl-modo-ultaddconstinv-bdd"
  (statement := /-- If $\beta,\beta',\kappa$ have size $\le N$ and depth $\le e'$, every
    sequent of $\mathrm{Inv}_\sigma(\beta,\beta',\kappa)$ has depth $\le e'+1$ and size
    $\le3N+2$. -/)]
theorem ultAddConstInv_bdd {β β' κ : Formula V} {N e' : ℕ} (σ : Bool)
    (hβ : β.size ≤ N ∧ β.depth ≤ e') (hβ' : β'.size ≤ N ∧ β'.depth ≤ e')
    (hκ : κ.size ≤ N ∧ κ.depth ≤ e') :
    ∀ P ∈ ultAddConstInv σ β β' κ, P.depth ≤ e' + 1 ∧ P.size ≤ 3 * N + 2 := by
  intro P hP
  cases σ
  · unfold ultAddConstInv at hP
    simp only [Bool.false_eq_true, ite_false] at hP
    simp only [List.mem_append] at hP
    rcases hP with hP | hP
    · rw [Formula.iffSeqs] at hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · exact ⟨by bit_arith, by bit_arith⟩
      · exact ⟨by bit_arith, by bit_arith⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rw [hP]
      exact ⟨by bit_arith, by bit_arith⟩
  · unfold ultAddConstInv at hP
    simp only [ite_true] at hP
    simp only [List.mem_append] at hP
    rcases hP with hP | hP
    · rw [Formula.iffSeqs] at hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · exact ⟨by bit_arith, by bit_arith⟩
      · exact ⟨by bit_arith, by bit_arith⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rw [hP]
      exact ⟨by bit_arith, by bit_arith⟩

@[blueprint "aux:arithimpl-modo-ultaddconstinv-length"
  (statement := /-- The invariant of the translation by a constant has three sequents. -/)]
theorem length_ultAddConstInv (σ : Bool) (β β' κ : Formula V) :
    (ultAddConstInv σ β β' κ).length = 3 := by
  cases σ <;> rfl

end UltAddConst

/-- The invariant of the translation by a constant holds at every position: with
`β i := borrow X (ofNat a) i`, `β' i := borrow (uadd X (ofNat k)) (ofNat (a + k)) i`,
`κ i := carry X (ofNat k) i` and `σ i` the carry of the constants. -/
@[blueprint "aux:arithimpl-modo-ultaddconstinv-derives"
  (statement := /-- \emph{The invariant of the translation by a constant, in PTK.} For an
    $(n,M,e)$-bounded $X$, constants $a,k$ and $i\le n$, with $\sigma_i$ the carry of $a+k$
    into position $i$: the three sequents of
    $\mathrm{Inv}_{\sigma_i}\bigl(B_i(X,\underline a),\ B_i(X+\underline k,\underline{a+k}),\
    C_i(X,\underline k)\bigr)$ are derivable (from any hypotheses) with depth $e+16$ and size
    $c\,((n+1)(M+1))^c$. -/)]
theorem ultAddConstInv_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X : BitSeq V) (a k n M e i : ℕ), BitSeq.Bounded X n M e → i ≤ n →
      DerivesEach hyps (e + 16) (c * ((n + 1) * (M + 1)) ^ c)
        (ultAddConstInv (ultAddConstCarry a k i) (borrow X (BitSeq.ofNat a) i)
          (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i)
          (carry X (BitSeq.ofNat k) i)) := by
  obtain ⟨cC, hC⟩ := ultConst_carryRec_derivesEach.{u}
  obtain ⟨cB, hB⟩ := ultConst_borrowRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps X a k n M e i hX hi =>
    DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $S=X+\underline k$, $\kappa_j=C_j(X,\underline k)$,
    $\beta_j=B_j(X,\underline a)$, $\beta'_j=B_j(S,\underline{a+k})$, $\sigma_j$ the carry of
    the constants. Unrolled induction with the three sequents of
    $\mathrm{Inv}_{\sigma_j}(\beta_j,\beta'_j,\kappa_j)$ as the invariant at $j$. The bits of
    $S$ have depth $e+8$, the borrows $\beta'_j$ depth $e+12$; the derivation has depth $e+16$
    (the step law, of depth $2$, at atoms of depth $e+12$; the borrow recurrence of $S$ has
    depth $e+15$). -/
    let Inv : ℕ → List (Sequent V) := fun j =>
      ultAddConstInv (ultAddConstCarry a k j) (borrow X (BitSeq.ofNat a) j)
        (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j)
        (carry X (BitSeq.ofNat k) j)
    have hS := ultAddConst_bounded_sum hX k
    have hline : ∀ j l, j ≤ l → l ≤ n →
        DerivesEach (hyps ∪ {P | ∃ j' ≤ l, P ∈ Inv j'}) (e + 16) _ (Inv j) := fun j l hjl hl =>
      (DerivesEach.inv_line (hyps := hyps) (Inv := Inv) (i := l) (j := j) hjl
        (fun P hP => (ultAddConstInv_bdd _ (ultAddConstInv_atoms hX a k (hjl.trans hl) 0)
          (ultAddConstInv_atoms hX a k (hjl.trans hl) 1)
          (ultAddConstInv_atoms hX a k (hjl.trans hl) 2) P hP).1)
        (fun P hP => (ultAddConstInv_bdd _ (ultAddConstInv_atoms hX a k (hjl.trans hl) 0)
          (ultAddConstInv_atoms hX a k (hjl.trans hl) 1)
          (ultAddConstInv_atoms hX a k (hjl.trans hl) 2) P hP).2)).mono_depth
    /-- Base: the three formulas at position $0$ are empty disjunctions, and
    $\sigma_0=0$. -/
    have h0 : DerivesEach hyps (e + 16) _ (Inv 0) :=
      Law.step_of_abstract _ ultAddConstBaseLaw_valid (k := 3) (by decide) _
        (ultAddConstBaseLaw_subst (borrow X (BitSeq.ofNat a) 0)
          (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) 0)
          (carry X (BitSeq.ofNat k) 0))
        (ultAddConstInv_atoms hX a k (Nat.zero_le n)) (by omega)
        (DerivesEach.cons (borrow_zero_derives X (BitSeq.ofNat a) (by omega)) <|
          DerivesEach.cons (borrow_zero_derives (uadd X (BitSeq.ofNat k))
            (BitSeq.ofNat (a + k)) (by omega)) <|
          DerivesEach.single (carry_zero_derives X (BitSeq.ofNat k)).mono_depth)
    /-- Step ($j<n$): the clauses of the sum bit $S_j=X_j\oplus\underline{k}_j\oplus\kappa_j$;
    then the step law at the bits $j$ of $a$, $k$ and the carry $\sigma_j$. Its hypotheses are
    the carry recurrence of $X,\underline k$, the borrow recurrences of $X,\underline a$ and
    of $S,\underline{a+k}$ (the bit $j$ of $a+k$ is
    $\mathrm{bit}_j(a)\oplus\mathrm{bit}_j(k)\oplus\sigma_j$), the clauses and the lines of
    $\mathrm{Inv}_j$. -/
    have hstep : ∀ j < n,
        DerivesEach (hyps ∪ {P | ∃ j' ≤ j, P ∈ Inv j'}) (e + 16) _ (Inv (j + 1)) :=
      fun j hj => by
        have hβ' := hB (hyps ∪ {P | ∃ j' ≤ j, P ∈ Inv j'}) (uadd X (BitSeq.ofNat k))
          (BitSeq.ofNat (a + k)) n _ _ j hS (ultConst_bounded_ofNat (a + k) n _ _) hj
        rw [ultConst_ofNat_eq (a + k) j, ultAddConst_testBit_add a k j] at hβ'
        have hsum := (Law.step_of_abstract (hyps := hyps ∪ {P | ∃ j' ≤ j, P ∈ Inv j'})
          (D := e + 16) _ (ultAddConstSumLaw_valid (k.testBit j)) (k := 7)
          (ultAddConstSumLaw_depth _) _
          (ultAddConstSumLaw_subst (k.testBit j) (X j) (carry X (BitSeq.ofNat k) j))
          (ultAddConstSum_atoms hX k hj) (by omega) DerivesEach.nil).mono_bounds le_rfl
          (Nat.mul_le_mul_right _ (ultAddConstSumConst_ge _))
        exact (Law.step_of_abstract _
          (ultAddConstStepLaw_valid (a.testBit j) (k.testBit j) (ultAddConstCarry a k j))
          (k := 4) (ultAddConstStepLaw_depth _ _ _) _
          (ultAddConstStepLaw_subst (a.testBit j) (k.testBit j) (ultAddConstCarry a k j)
            (X j) (uadd X (BitSeq.ofNat k) j) (carry X (BitSeq.ofNat k) j)
            (carry X (BitSeq.ofNat k) (j + 1)) (borrow X (BitSeq.ofNat a) j)
            (borrow X (BitSeq.ofNat a) (j + 1))
            (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j)
            (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) (j + 1)))
          (ultAddConstStep_atoms hX a k hj) (by omega)
          (((((hC _ X (BitSeq.ofNat k) n (M + 1) (e + 1) j hX.mono_bdd
              (ultConst_bounded_ofNat k n M e) hj).mono_depth.append
            (hB _ X (BitSeq.ofNat a) n M e j hX (ultConst_bounded_ofNat a n M e)
              hj).mono_depth).append hβ'.mono_depth).append hsum).append
            (hline j j le_rfl hj.le))).mono_bounds le_rfl
          (Nat.mul_le_mul_right _ (ultAddConstStepConst_ge _ _ _))
    /-- Assembly: the unrolled induction over $j=0,\dots,n$ with three sequents per
    invariant; the conclusion is the list of the lines of $\mathrm{Inv}_i$. -/
    have fin := DerivesEach.of_invariant Inv n (ℓ := 3)
      (fun j _ => (length_ultAddConstInv _ _ _ _).le) h0 hstep (hline i n hi le_rfl)
    exact fin
  case hf => poly_bdd

-- PLAN (carried out; changes: the invariant has a third sequent, the exclusion `β, κ ⟹` for
-- `σ = false` and `⟹ β, κ` for `σ = true`, without which it is not inductive; the sum bit
-- `S i` is an atom of the step law, related to `X i`, `κ i` by four clauses that are derived
-- first (`ultAddConstSumLaw`), which keeps the step law at depth `2` and eight atoms; the
-- invariant at every position is the statement `ultAddConstInv_derivesEach`, from which also
-- `usubAddConst_derivesEach` follows).
-- `S := uadd X (ofNat k)`, `κ i := carry X (ofNat k) i`,
-- `β i := borrow X (ofNat a) i`, `β' i := borrow S (ofNat (a + k)) i`, and
-- `σ i := decide (2^i ≤ a % 2^i + k % 2^i)` (the carry of the two constants, a Boolean known
-- in Lean). Semantically, with `x = x_{<i}`: `s = x + k_{<i} - κ 2^i` and
-- `(a + k)_{<i} = a_{<i} + k_{<i} - σ 2^i`, so
--   `β' i ⟺ β i` if `κ i = σ i`; `β' i` is true if `κ i ∧ ¬σ i`; false if `¬κ i ∧ σ i`.
-- Invariant (two sequents, depending on `σ i`):
--   `σ i = false`: `β' i ⟺ (β i ∨ κ i)`;   `σ i = true`: `β' i ⟺ (β i ∧ κ i)`
-- (for `σ i = false` and `κ i` true: `x + k_{<i} ≥ 2^i > a_{<i} + k_{<i}`, so `β i` is false
-- and `β' i` true; check the four combinations with the abstract law before the proof).
-- Step: the borrow recurrences of `β`, `β'`, the carry recurrence of `κ`, `S i = xor3 …`, the
-- bits of the three constants as atoms with unit hypotheses; an abstract law over about 12
-- atoms for each `(σ i, σ (i + 1))` (the constant bits determine `σ (i + 1)`), validity by
-- `decide +kernel`. At `i = n`: `σ n = false` (`a + k < 2^n`) and the hypothesis `κ n ⟹`
-- give `β' n ⟺ β n`. Operands: `bounded_uadd` for `S`.
@[blueprint "lem:arith-mod-ultaddconst-derivable"
  (statement := /-- \emph{Translation by a constant, in PTK:} for $a+k<2^n$, the law
    $(C_n(X,\underline k)\Rightarrow)\vdash(X+\underline k<_n\underline{a+k})\Leftrightarrow
    (X<_n\underline a)$ is derivable with depth $e+18$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem ultAddConstLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X : BitSeq V) (a k n M e : ℕ),
    a + k < 2 ^ n → BitSeq.Bounded X n M e →
      (ultAddConstLaw X a k n).Derivable (e + 18) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cI, hI⟩ := ultAddConstInv_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X a k n M e hak hX =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- The invariant at the horizon $n$, where the constants have no carry
    ($a+k<2^n$), and the hypothesis $C_n(X,\underline k)\Rightarrow$ of the law: the end law
    gives $B_n(X+\underline k,\underline{a+k})\Leftrightarrow B_n(X,\underline a)$. Depth
    $e+16$. -/
    let H : Set (Sequent V) := {H | H ∈ (ultAddConstLaw X a k n).hyps}
    have hinv := hI H X a k n M e n hX le_rfl
    rw [ultAddConstCarry_eq_false hak] at hinv
    have hκ : Derives H (e + 18) _ ([carry X (BitSeq.ofNat k) n] ⟹ []) :=
      (derives_zero_of_hyp (List.mem_singleton_self _)
        (size_depth_carry_le hX.mono_bdd (ultConst_bounded_ofNat k n M e) le_rfl)).mono_depth
    have fin := Law.step_of_abstract (D := e + 18) _ ultAddConstEndLaw_valid (k := 3)
      (by decide) _
      (ultAddConstEndLaw_subst (borrow X (BitSeq.ofNat a) n)
        (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) n)
        (carry X (BitSeq.ofNat k) n))
      (ultAddConstInv_atoms hX a k le_rfl) (by omega)
      (hinv.mono_depth.append (DerivesEach.single hκ))
    exact fin
  case hf => poly_bdd

/-- The translation of a difference by a constant: `(X + k) - (a + k) ≡ₙ X - a`, an identity
of the numbers modulo `2^n` (no hypothesis about carries). -/
@[blueprint "aux:arithimpl-modo-usubaddconst"
  (statement := /-- \emph{Translation of a difference by a constant, in PTK.} For an
    $(n,M,e)$-bounded $X$ and constants $a,k$:
    $(X+\underline k)-\underline{a+k}\equiv_nX-\underline a$ is derivable (from any
    hypotheses) with depth $e+19$ and size $c\,((n+1)(M+1))^c$: an identity of the numbers
    modulo $2^n$, bit by bit from the invariant of the translation by a constant. -/)]
theorem usubAddConst_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X : BitSeq V) (a k n M e : ℕ), BitSeq.Bounded X n M e →
      DerivesEach hyps (e + 19) (c * ((n + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (usub (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)))
          (usub X (BitSeq.ofNat a)) n) := by
  obtain ⟨cI, hI⟩ := ultAddConstInv_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps X a k n M e hX =>
    DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    /-- At a position $j<n$: the clauses of the sum bit $(X+\underline k)_j$, the invariant
    at $j$, and the law of the bits of the two differences (depth $5$ at atoms of depth
    $e+12$). -/
    have fin := DerivesEach.eqSeqs
      (X := usub (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)))
      (Y := usub X (BitSeq.ofNat a)) (hyps := hyps) (d := e + 19) (n := n) fun j hj => by
        have hsum := (Law.step_of_abstract (hyps := hyps) (D := e + 19) _
          (ultAddConstSumLaw_valid (k.testBit j)) (k := 7) (ultAddConstSumLaw_depth _) _
          (ultAddConstSumLaw_subst (k.testBit j) (X j) (carry X (BitSeq.ofNat k) j))
          (ultAddConstSum_atoms hX k hj) (by omega) DerivesEach.nil).mono_bounds le_rfl
          (Nat.mul_le_mul_right _ (ultAddConstSumConst_ge _))
        have key := (Law.step_of_abstract (hyps := hyps) (D := e + 19) _
          (ultAddConstDiffLaw_valid (a.testBit j) (k.testBit j) (ultAddConstCarry a k j))
          (k := 7) (ultAddConstDiffLaw_depth _ _ _) _
          (ultAddConstDiffLaw_subst (a.testBit j) (k.testBit j) (ultAddConstCarry a k j)
            (X j) (uadd X (BitSeq.ofNat k) j) (carry X (BitSeq.ofNat k) j)
            (borrow X (BitSeq.ofNat a) j)
            (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j))
          (ultAddConstDiff_atoms hX a k hj) (by omega)
          (hsum.append (hI hyps X a k n M e j hX hj.le).mono_depth)).mono_bounds le_rfl
          (Nat.mul_le_mul_right _ (ultAddConstDiffConst_ge _ _ _))
        have e1 : (ultAddConstDiffLaw (a.testBit j) (k.testBit j) (ultAddConstCarry a k j)
            (X j) (uadd X (BitSeq.ofNat k) j) (carry X (BitSeq.ofNat k) j)
            (borrow X (BitSeq.ofNat a) j)
            (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j)).concl =
            Formula.iffSeqs (usub (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j)
              (usub X (BitSeq.ofNat a) j) := by
          change Formula.iffSeqs (xor3 _ (ultConstBit (xor (xor (a.testBit j) (k.testBit j))
            (ultAddConstCarry a k j))) _) _ = _
          rw [← ultAddConst_testBit_add a k j]
          rfl
        rw [e1] at key
        exact key
    exact fin
  case hf => poly_bdd

section UltConstLow

variable {V : Type u}

/-- "The constant `k` has a binary digit `1` at one of the positions `W, …, W + t - 1`", by
recursion on `t`. -/
@[blueprint "aux:arithimpl-modo-ultconstlowflag"
  (statement := /-- For a constant $k$ and $W\ge0$: $f_0:=0$ and
    $f_{t+1}:=\mathrm{bit}_{W+t}(k)\vee f_t$; $f_t$ says that $k$ has a digit $1$ at one of
    the positions $W,\dots,W+t-1$. -/)]
def ultConstLowFlag (k W : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => k.testBit (W + t) || ultConstLowFlag k W t

/-- The step of "bit length gives a bound": from the borrow recurrence with the known bit `bk`
of the constant and the hypothesis `x ⟹`, the borrow into the next position is true if `bk` is
true or the borrow into this position is known to be true (flag `f`). -/
@[blueprint "aux:arithimpl-modo-ultconstlowsteplaw"
  (statement := /-- For Booleans $y,f$ the law
    $c\Leftrightarrow\mathrm{maj}(\neg x,\underline y,b),\ (x\Rightarrow),\
    [(\Rightarrow b)\text{ if }f]\vdash[(\Rightarrow c)\text{ if }y\vee f]$ over three
    formulas. -/)]
def ultConstLowStepLaw (bk f : Bool) (x b c : Formula V) : Law V where
  hyps := Formula.iffSeqs c (maj3 (neg x) (ultConstBit bk) b) ++ [[x] ⟹ []] ++
    (if f then [[] ⟹ [b]] else [])
  concl := if bk || f then [[] ⟹ [c]] else []

/-- The step of "a bound gives the bit length": from the borrow recurrence with the known bit
`bk` of the constant and a true borrow into the next position (and a false borrow into this
position if `bk` is true), the bit of `X` is false (and the borrow into this position is true
if `bk` is false). -/
@[blueprint "aux:arithimpl-modo-ultconsthighsteplaw"
  (statement := /-- For a Boolean $y$ the law
    $c\Leftrightarrow\mathrm{maj}(\neg x,\underline y,b),\ (\Rightarrow c),\
    [(b\Rightarrow)\text{ if }y]\vdash(x\Rightarrow),\ [(\Rightarrow b)\text{ if }\neg y]$
    over three formulas. -/)]
def ultConstHighStepLaw (bk : Bool) (x b c : Formula V) : Law V where
  hyps := Formula.iffSeqs c (maj3 (neg x) (ultConstBit bk) b) ++ [[] ⟹ [c]] ++
    (if bk then [[b] ⟹ []] else [])
  concl := [[x] ⟹ []] ++ (if bk then [] else [[] ⟹ [b]])

/-! #### (i) Validity -/

@[blueprint "aux:arithimpl-modo-ultconstlowsteplaw-valid"
  (statement := /-- The step law of "bit length gives a bound" is valid over three atoms, for
    all values of the two Booleans. -/)]
theorem ultConstLowStepLaw_valid (bk f : Bool) :
    (ultConstLowStepLaw bk f (var 0) (var 1) (var 2) : Law (Fin 3)).Valid := by
  cases bk <;> cases f <;> exact Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-ultconstlowsteplaw-depth"
  (statement := /-- The abstract step law of "bit length gives a bound" has depth $\le2$. -/)]
theorem ultConstLowStepLaw_depth (bk f : Bool) :
    (ultConstLowStepLaw bk f (var 0) (var 1) (var 2) : Law (Fin 3)).depth + 2 ≤ 4 := by
  cases bk <;> cases f <;> decide

@[blueprint "aux:arithimpl-modo-ultconsthighsteplaw-valid"
  (statement := /-- The step law of "a bound gives the bit length" is valid over three atoms,
    for both values of the Boolean. -/)]
theorem ultConstHighStepLaw_valid (bk : Bool) :
    (ultConstHighStepLaw bk (var 0) (var 1) (var 2) : Law (Fin 3)).Valid := by
  cases bk <;> exact Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-ultconsthighsteplaw-depth"
  (statement := /-- The abstract step law of "a bound gives the bit length" has depth
    $\le2$. -/)]
theorem ultConstHighStepLaw_depth (bk : Bool) :
    (ultConstHighStepLaw bk (var 0) (var 1) (var 2) : Law (Fin 3)).depth + 2 ≤ 4 := by
  cases bk <;> decide

/-! #### (iii) Instances -/

@[blueprint "aux:arithimpl-modo-ultconstlowsteplaw-subst"
  (statement := /-- The step law of "bit length gives a bound" at $x,b,c$ is the instance of
    the abstract law. -/)]
theorem ultConstLowStepLaw_subst (bk f : Bool) (x b c : Formula V) :
    (ultConstLowStepLaw bk f (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![x, b, c] =
      ultConstLowStepLaw bk f x b c := by
  cases bk <;> cases f <;> rfl

@[blueprint "aux:arithimpl-modo-ultconsthighsteplaw-subst"
  (statement := /-- The step law of "a bound gives the bit length" at $x,b,c$ is the instance
    of the abstract law. -/)]
theorem ultConstHighStepLaw_subst (bk : Bool) (x b c : Formula V) :
    (ultConstHighStepLaw bk (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![x, b, c] =
      ultConstHighStepLaw bk x b c := by
  cases bk <;> rfl

/-! #### Size constants that do not depend on the Booleans -/

/-- A size constant for the step of "bit length gives a bound" that does not depend on the two
Booleans. -/
@[blueprint "aux:arithimpl-modo-ultconstlowstepconst"
  (statement := /-- The sum of the constants $\mathrm{stepConst}$ of the four abstract step
    laws of "bit length gives a bound". -/)]
def ultConstLowStepConst : ℕ :=
  ultConstBoolSum fun bk => ultConstBoolSum fun f =>
    (ultConstLowStepLaw bk f (var 0) (var 1) (var 2) : Law (Fin 3)).stepConst

@[blueprint "aux:arithimpl-modo-ultconstlowstepconst-ge"
  (statement := /-- The constant $\mathrm{stepConst}$ of each of the four abstract step laws
    of "bit length gives a bound" is at most their sum. -/)]
theorem ultConstLowStepConst_ge (bk f : Bool) :
    (ultConstLowStepLaw bk f (var 0) (var 1) (var 2) : Law (Fin 3)).stepConst ≤
      ultConstLowStepConst :=
  (ultConstBoolSum_ge (fun f => (ultConstLowStepLaw bk f (var 0) (var 1) (var 2) :
    Law (Fin 3)).stepConst) f).trans
    (ultConstBoolSum_ge (fun bk => ultConstBoolSum fun f =>
      (ultConstLowStepLaw bk f (var 0) (var 1) (var 2) : Law (Fin 3)).stepConst) bk)

/-- A size constant for the step of "a bound gives the bit length" that does not depend on the
Boolean. -/
@[blueprint "aux:arithimpl-modo-ultconsthighstepconst"
  (statement := /-- The sum of the constants $\mathrm{stepConst}$ of the two abstract step
    laws of "a bound gives the bit length". -/)]
def ultConstHighStepConst : ℕ :=
  ultConstBoolSum fun bk =>
    (ultConstHighStepLaw bk (var 0) (var 1) (var 2) : Law (Fin 3)).stepConst

@[blueprint "aux:arithimpl-modo-ultconsthighstepconst-ge"
  (statement := /-- The constant $\mathrm{stepConst}$ of each of the two abstract step laws
    of "a bound gives the bit length" is at most their sum. -/)]
theorem ultConstHighStepConst_ge (bk : Bool) :
    (ultConstHighStepLaw bk (var 0) (var 1) (var 2) : Law (Fin 3)).stepConst ≤
      ultConstHighStepConst :=
  ultConstBoolSum_ge (fun bk => (ultConstHighStepLaw bk (var 0) (var 1) (var 2) :
    Law (Fin 3)).stepConst) bk

/-! #### The digits of the constant (arithmetic) -/

-- HINT: [C] a fact about natural numbers, `Nat.testBit` and the recursive function
-- HINT: `ultConstLowFlag` (no formulas). Two steps. (1) By induction on `t`:
-- HINT: `∀ t, ultConstLowFlag k W t = false → ∀ j < t, k.testBit (W + j) = false` (the case
-- HINT: `t + 1`: by definition `ultConstLowFlag k W (t + 1) = (k.testBit (W + t) ||
-- HINT: ultConstLowFlag k W t)`, and `Bool.or_eq_false_iff`; `j < t + 1` is `j < t` or `j = t`).
-- HINT: (2) By contradiction: if `ultConstLowFlag k W (n - W) = false`, every digit of `k` at a
-- HINT: position `i ≥ W` is `0`: for `i < n` by (1) with `j := i - W` (`W + (i - W) = i`), for
-- HINT: `i ≥ n` by `Nat.testBit_eq_false_of_lt {n i : ℕ} (h : n < 2 ^ i) : n.testBit i = false`
-- HINT: (`k < 2 ^ n ≤ 2 ^ i`, `Nat.pow_le_pow_right {n : ℕ} (h : n > 0) {i j : ℕ} :
-- HINT:   i ≤ j → n ^ i ≤ n ^ j`). Then
-- HINT: `Nat.lt_pow_two_of_testBit {n : ℕ} (x : ℕ) :
-- HINT:   (∀ i ≥ n, x.testBit i = false) → x < 2 ^ n` gives `k < 2 ^ W`, against `2 ^ W ≤ k`.
-- HINT: (`W ≤ n` follows from `2 ^ W ≤ k < 2 ^ n`; a Boolean that is not `false` is `true`:
-- HINT: `Bool.eq_true_of_not_eq_false` or a case distinction.)
@[blueprint "aux:arithimpl-modo-ultconstlowflag-true"
  (statement := /-- For $2^W\le k<2^n$: $f_{n-W}=1$, i.e. $k$ has a digit $1$ at one of the
    positions $W,\dots,n-1$. -/)]
theorem ultConstLowFlag_eq_true {k W n : ℕ} (h : 2 ^ W ≤ k) (h' : k < 2 ^ n) :
    ultConstLowFlag k W (n - W) = true := by
  have key : ∀ t, ultConstLowFlag k W t = false → ∀ j < t, k.testBit (W + j) = false := by
    intro t
    induction t with
    | zero => intro _ j hj; omega
    | succ t ih =>
      intro h j hj
      rw [ultConstLowFlag, Bool.or_eq_false_iff] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ih h.2 j hj
      · exact h.1
  by_contra hc
  have hfalse : ultConstLowFlag k W (n - W) = false := by
    cases hh : ultConstLowFlag k W (n - W) <;> simp_all
  have hWn : W ≤ n := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ n ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbits : ∀ i ≥ W, k.testBit i = false := by
    intro i hi
    by_cases hin : i < n
    · have hji : i - W < n - W := by omega
      have := key (n - W) hfalse (i - W) hji
      rwa [Nat.add_sub_cancel' hi] at this
    · have hkn : k < 2 ^ i := lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Nat.testBit_eq_false_of_lt hkn
  have hlt : k < 2 ^ W := Nat.lt_pow_two_of_testBit k hbits
  omega

-- HINT: [C] a fact about natural numbers and `Nat.testBit` (no formulas). From
-- HINT: `Nat.ge_two_pow_of_testBit {i x : ℕ} : x.testBit i = true → x ≥ 2 ^ i` and
-- HINT: `Nat.pow_le_pow_right {n : ℕ} (h : n > 0) {i j : ℕ} : i ≤ j → n ^ i ≤ n ^ j` (base `2`,
-- HINT: `W ≤ i`): `2 ^ W ≤ 2 ^ i ≤ k ≤ 2 ^ W`, hence `k = 2 ^ i` (`le_antisymm` or `omega`
-- HINT: after naming the two powers), and `Nat.mod_self (n : ℕ) : n % n = 0`.
@[blueprint "aux:arithimpl-modo-ultconsthigh-mod"
  (statement := /-- If $k\le2^W$, $W\le i$ and the binary digit $i$ of $k$ is $1$, then
    $k=2^i$ and $k\bmod2^i=0$. -/)]
theorem ultConstHigh_mod_eq_zero {k W i : ℕ} (hk : k ≤ 2 ^ W) (hWi : W ≤ i)
    (hb : k.testBit i = true) : k % 2 ^ i = 0 := by
  have h1 : 2 ^ i ≤ k := Nat.ge_two_pow_of_testBit hb
  have h2 : 2 ^ W ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hWi
  have h3 : 2 ^ i ≤ 2 ^ W := le_trans h1 hk
  have h4 : 2 ^ i = 2 ^ W := le_antisymm h3 h2
  have h5 : k = 2 ^ i := le_antisymm (le_trans hk (le_of_eq h4.symm)) h1
  rw [h5, Nat.mod_self]

/-! #### (ii) Sizes and depths -/

-- HINT: [A] same shape as `ultConstMonoStep_atoms` above (one
-- HINT: `bdd_vecCons (bdd_mono h) <| …` per entry of the vector, closed by `bdd_vecEmpty`); here
-- HINT: the vector has three entries: `X i` (use `hX i hi`) and the borrows at `i` and `i + 1`,
-- HINT: by `ultConst_size_depth_borrow_le (hX : BitSeq.Bounded X n M e) (c : ℕ) (hi : i ≤ n) :
-- HINT:   (borrow X (BitSeq.ofNat c) i).size ≤ carrySize n (M + 1) ∧
-- HINT:   (borrow X (BitSeq.ofNat c) i).depth ≤ e + 4` with `hi.le`, resp. `hi`.
@[blueprint "aux:arithimpl-modo-ultconstlowstep-atoms"
  (statement := /-- For an $(n,M,e)$-bounded $X$, a constant $k$ and $i<n$: the three formulas
    $X_i$, $B_i(X,\underline k)$, $B_{i+1}(X,\underline k)$ have size
    $\le M+\mathrm{carrySize}(n,M+1)$ and depth $\le e+4$. -/)]
theorem ultConstLowStep_atoms {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (k : ℕ) (hi : i < n) :
    ∀ v, (![X i, borrow X (BitSeq.ofNat k) i, borrow X (BitSeq.ofNat k) (i + 1)] v).size ≤
        M + carrySize n (M + 1) ∧
      (![X i, borrow X (BitSeq.ofNat k) i, borrow X (BitSeq.ofNat k) (i + 1)] v).depth ≤
        e + 4 := by
  intro v
  fin_cases v
  · exact ⟨(hX i hi).1.trans (Nat.le_add_right _ _), (hX i hi).2.trans (Nat.le_add_right _ _)⟩
  · obtain ⟨h1, h2⟩ := ultConst_size_depth_borrow_le hX k hi.le
    exact ⟨h1.trans (Nat.le_add_left _ _), h2⟩
  · obtain ⟨h1, h2⟩ := ultConst_size_depth_borrow_le hX k hi
    exact ⟨h1.trans (Nat.le_add_left _ _), h2⟩

-- HINT: [A] same shape as `ultConstMonoInv_bdd` above (a case distinction on the Boolean, then
-- HINT: the size and the depth of an explicit sequent by `bit_arith`). Here: for `f = false` the
-- HINT: list is empty (`List.not_mem_nil`); for `f = true` it is the one sequent
-- HINT: `[] ⟹ [borrow X (BitSeq.ofNat k) i]` (`List.mem_singleton`), whose depth and size are
-- HINT: those of the borrow, and the size plus `1`:
-- HINT: `ultConst_size_depth_borrow_le (hX : BitSeq.Bounded X n M e) (c : ℕ) (hi : i ≤ n) :
-- HINT:   (borrow X (BitSeq.ofNat c) i).size ≤ carrySize n (M + 1) ∧
-- HINT:   (borrow X (BitSeq.ofNat c) i).depth ≤ e + 4`.
@[blueprint "aux:arithimpl-modo-ultconstlowinv-bdd"
  (statement := /-- For an $(n,M,e)$-bounded $X$, a constant $k$, a Boolean $f$ and $i\le n$:
    the sequent $\Rightarrow B_i(X,\underline k)$ (present if $f$) has depth $\le e+4$ and
    size $\le\mathrm{carrySize}(n,M+1)+1$. -/)]
theorem ultConstLowInv_bdd {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (k : ℕ) (f : Bool) (hi : i ≤ n) :
    ∀ P ∈ (if f then [[] ⟹ [borrow X (BitSeq.ofNat k) i]] else []),
      P.depth ≤ e + 4 ∧ P.size ≤ carrySize n (M + 1) + 1 := by
  cases f with
  | false => simp
  | true =>
    intro P hP
    simp only [ite_true, List.mem_singleton] at hP
    subst hP
    obtain ⟨hsz, hdp⟩ := ultConst_size_depth_borrow_le hX k hi
    refine ⟨hdp, ?_⟩
    simp only [Sequent.size]
    simp
    omega

end UltConstLow

/-- A constant whose low `W` digits are `0` is not above the low `W` bits of any number:
`borrow X (ofNat c) W ⟹` (the zero law of the order for a prefix of a constant). -/
@[blueprint "aux:arithimpl-modo-borrowzero"
  (statement := /-- \emph{Nothing is below zero, for a prefix of a constant.} For an
    $(n,M,e)$-bounded $X$, $W\le n$ and a constant $c$ with $c\bmod2^W=0$: the sequent
    $B_W(X,\underline c)\Rightarrow$ is derivable (from any hypotheses) with depth $e+9$ and
    size $c_0\,((n+1)(M+1))^{c_0}$. -/)]
theorem ultConst_borrowZero_derives : ∃ c₀ : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X : BitSeq V) (c W n M e : ℕ), BitSeq.Bounded X n M e → W ≤ n → c % 2 ^ W = 0 →
      Derives hyps (e + 9) (c₀ * ((n + 1) * (M + 1)) ^ c₀)
        ([borrow X (BitSeq.ofNat c) W] ⟹ []) := by
  obtain ⟨cR, hR⟩ := ultConst_borrowRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c₀ hc => ⟨c₀, fun {V} hyps X c W n M e hX hW hc0 =>
    Derives.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    /-- The induction of `ultZeroLaw\_derivable` over the positions $i\le W$, with the step
    law of that proof; the bits $i<W$ of the constant are the formula $\bot$. Depth $e+9$. -/
    let Inv : ℕ → List (Sequent V) := fun i => [[borrow X (BitSeq.ofNat c) i] ⟹ []]
    have hX₁ : BitSeq.Bounded X n (M + 1) (e + 1) := hX.mono_bdd
    have hc₁ := ultConst_bounded_ofNat (V := V) c n M e
    have hline : ∀ i l, i ≤ l → l ≤ W →
        DerivesEach (hyps ∪ {P | ∃ j ≤ l, P ∈ Inv j}) (e + 9) _ (Inv i) := fun i l hil hl =>
      (DerivesEach.inv_line (hyps := hyps) (Inv := Inv) (i := l) (j := i) hil
        (fun P hP => (ultZeroInv_bdd hX₁ hc₁ (hil.trans (hl.trans hW)) P hP).1)
        (fun P hP => (ultZeroInv_bdd hX₁ hc₁ (hil.trans (hl.trans hW)) P hP).2)).mono_depth
    have h0 : DerivesEach hyps (e + 9) _ (Inv 0) :=
      DerivesEach.single (borrow_zero_derives X (BitSeq.ofNat c) (by omega))
    have hstep : ∀ i < W,
        DerivesEach (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 9) _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ ultZeroStepLaw_valid (k := 4) (by decide) _
        (ultZeroStepLaw_subst (X i) ((BitSeq.ofNat c : BitSeq V) i)
          (borrow X (BitSeq.ofNat c) i) (borrow X (BitSeq.ofNat c) (i + 1)))
        (ultZeroStep_atoms hX₁ hc₁ (hi.trans_le hW)) (by omega)
        ((hR _ X (BitSeq.ofNat c) n M e i hX hc₁ (hi.trans_le hW)).mono_depth.append
          (DerivesEach.cons
            (tallyVal_ofNat_false (ultConst_testBit_of_mod_eq_zero hc0 hi)).mono_depth
            (hline i i le_rfl hi.le)))
    have fin := ((DerivesEach.of_invariant Inv W (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
      (hline W W le_rfl le_rfl)).mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW) _) _)).head
    exact fin
  case hf => poly_bdd

section USubZero

variable {V : Type u}

/-- Subtracting zero: if the bit `y` of the subtrahend and the borrow `b` are false, the bit
`x ⊕ y ⊕ b` of the difference is `x`. -/
@[blueprint "aux:arithimpl-modo-usubzerolaw"
  (statement := /-- The law $(y\Rightarrow),(b\Rightarrow)\vdash
    x\oplus y\oplus b\Leftrightarrow x$ over three formulas. -/)]
def usubZeroLaw (x y b : Formula V) : Law V where
  hyps := [[y] ⟹ [], [b] ⟹ []]
  concl := Formula.iffSeqs (xor3 x y b) x

@[blueprint "aux:arithimpl-modo-usubzerolaw-valid"
  (statement := /-- The law of subtracting zero is valid over three atoms. -/)]
theorem usubZeroLaw_valid : (usubZeroLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-usubzerolaw-subst"
  (statement := /-- The law of subtracting zero at $x,y,b$ is the instance of the abstract
    law. -/)]
theorem usubZeroLaw_subst (x y b : Formula V) :
    (usubZeroLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![x, y, b] =
      usubZeroLaw x y b := rfl

-- HINT: [B] the shape of `ultZeroStep_atoms` in `AddLawsOrder.lean`,
-- HINT: `theorem ultZeroStep_atoms (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i < n) : ∀ v, (![X i, Y i, borrow X Y i, borrow X Y (i + 1)] v).size ≤ … ∧ … :=
-- HINT:   bdd_vecCons (bdd_mono (hX i hi)) <| bdd_vecCons (bdd_mono (hY i hi)) <|
-- HINT:     bdd_vecCons (bdd_mono (size_depth_borrow_le hX hY hi.le)) <| … bdd_vecEmpty`
-- HINT: (one `bdd_vecCons (bdd_mono h) <| …` per entry). Here the vector has three entries and
-- HINT: the second operand is a constant: `hX i hi` for `X i`;
-- HINT: `tallyVal_ofNat_bdd (c i : ℕ) : ((BitSeq.ofNat c : BitSeq V) i).size ≤ 1 ∧
-- HINT:   ((BitSeq.ofNat c : BitSeq V) i).depth ≤ 1` for the bit of the constant;
-- HINT: `ultConst_size_depth_borrow_le (hX : BitSeq.Bounded X n M e) (c : ℕ) (hi : i ≤ n) :
-- HINT:   (borrow X (BitSeq.ofNat c) i).size ≤ carrySize n (M + 1) ∧
-- HINT:   (borrow X (BitSeq.ofNat c) i).depth ≤ e + 4` for the borrow (with `hi.le`). The size
-- HINT: bound has the summand `1` for the constant bit.
@[blueprint "aux:arithimpl-modo-usubzero-atoms"
  (statement := /-- For an $(n,M,e)$-bounded $X$, a constant $c$ and $i<n$: the three formulas
    $X_i$, $\underline c_i$, $B_i(X,\underline c)$ have size
    $\le M+1+\mathrm{carrySize}(n,M+1)$ and depth $\le e+4$. -/)]
theorem usubZero_atoms {X : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e) (c : ℕ)
    (hi : i < n) :
    ∀ v, (![X i, (BitSeq.ofNat c : BitSeq V) i, borrow X (BitSeq.ofNat c) i] v).size ≤
        M + 1 + carrySize n (M + 1) ∧
      (![X i, (BitSeq.ofNat c : BitSeq V) i, borrow X (BitSeq.ofNat c) i] v).depth ≤
        e + 4 := by
  intro v
  fin_cases v
  · change (X i).size ≤ M + 1 + carrySize n (M + 1) ∧ (X i).depth ≤ e + 4
    exact ⟨(hX i hi).1.trans (by omega), (hX i hi).2.trans (by omega)⟩
  · change ((BitSeq.ofNat c : BitSeq V) i).size ≤ M + 1 + carrySize n (M + 1) ∧
        ((BitSeq.ofNat c : BitSeq V) i).depth ≤ e + 4
    exact ⟨(tallyVal_ofNat_bdd (V := V) c i).1.trans (by omega),
      (tallyVal_ofNat_bdd (V := V) c i).2.trans (by omega)⟩
  · change (borrow X (BitSeq.ofNat c) i).size ≤ M + 1 + carrySize n (M + 1) ∧
        (borrow X (BitSeq.ofNat c) i).depth ≤ e + 4
    exact ⟨(ultConst_size_depth_borrow_le hX c hi.le).1.trans (by omega),
      (ultConst_size_depth_borrow_le hX c hi.le).2⟩

end USubZero

/-- Subtracting a constant whose low `n` digits are `0` does not change the first `n` bits:
`X - c ≡ₙ X`. -/
@[blueprint "aux:arithimpl-modo-usubconstzero"
  (statement := /-- \emph{Subtracting zero, in PTK.} For an $(n,M,e)$-bounded $X$ and a
    constant $c$ with $c\bmod2^n=0$: $X-\underline c\equiv_nX$ is derivable (from any
    hypotheses) with depth $e+10$ and size $c_0\,((n+1)(M+1))^{c_0}$. -/)]
theorem usubConstZero_derivesEach : ∃ c₀ : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X : BitSeq V) (c n M e : ℕ), BitSeq.Bounded X n M e → c % 2 ^ n = 0 →
      DerivesEach hyps (e + 10) (c₀ * ((n + 1) * (M + 1)) ^ c₀)
        (BitSeq.eqSeqs (usub X (BitSeq.ofNat c)) X n) := by
  obtain ⟨cZ, hZ⟩ := ultConst_borrowZero_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c₀ hc => ⟨c₀, fun {V} hyps X c n M e hX hc0 =>
    DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    /-- At a position $j<n$: the bit $j$ of the constant is $\bot$, the borrow into $j$ is
    refuted by the zero law for the prefix, and the law of subtracting zero (depth $4$ at
    atoms of depth $e+4$). -/
    have fin := DerivesEach.eqSeqs (X := usub X (BitSeq.ofNat c)) (Y := X) (hyps := hyps)
      (d := e + 10) (n := n) fun j hj =>
        Law.step_of_abstract _ usubZeroLaw_valid (k := 6) (by decide) _
          (usubZeroLaw_subst (X j) ((BitSeq.ofNat c : BitSeq V) j)
            (borrow X (BitSeq.ofNat c) j))
          (usubZero_atoms hX c hj) (by omega)
          (DerivesEach.cons
            (tallyVal_ofNat_false (ultConst_testBit_of_mod_eq_zero hc0 hj)).mono_depth
            (DerivesEach.single ((hZ hyps X c j n M e hX hj.le
              (ultConst_mod_eq_zero_of_le hc0 hj.le)).mono_depth)))
    exact fin
  case hf => poly_bdd

-- PLAN (carried out; change: no highest position is chosen: the induction runs over all
-- positions `W, …, n` with the invariant "`⟹ β i` if `k` has a digit `1` at one of the
-- positions `W, …, i - 1`" (`ultConstLowFlag`)).
-- `β i := borrow X (ofNat k) i`. Let `j` be the highest position `< n` at which `k`
-- has the bit `1`; `W ≤ j` because `2^W ≤ k`. The borrow recurrence at `j`:
-- `β (j + 1) ⟺ maj3 (¬X j) ⊤ (β j)`, and `X j ⟹` is a hypothesis: `⟹ β (j + 1)`. Above `j`
-- the bits of `k` are `0` and the bits of `X` are false: `β (i + 1) ⟺ maj3 (¬X i) ⊥ (β i)`
-- keeps the borrow true (unrolled induction over `j < i ≤ n`, one sequent `⟹ β i`).
@[blueprint "lem:arith-mod-ultconstlow-derivable"
  (statement := /-- \emph{Bit length gives a bound, in PTK:} for $2^W\le k<2^n$, the law
    $(X_i\Rightarrow)\ (W\le i<n)\vdash(\Rightarrow X<_n\underline k)$ is derivable with depth
    $e+12$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem ultConstLowLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X : BitSeq V) (W k n M e : ℕ),
    2 ^ W ≤ k → k < 2 ^ n → BitSeq.Bounded X n M e →
      (ultConstLowLaw X W k n).Derivable (e + 12) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := ultConst_borrowRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X W k n M e hWk hkn hX =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $B_i=B_i(X,\underline k)$ and $f_t$ the flag "the constant has a digit $1$
    at one of the positions $W,\dots,W+t-1$". Unrolled induction over $t\le n-W$ (the
    positions $W,\dots,n$); the invariant at $t$ is the sequent $\Rightarrow B_{W+t}$ if
    $f_t$, and nothing otherwise. The derivation has depth $e+8$. -/
    have hWn : W ≤ n := by
      by_contra h
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_le h)
      omega
    let H : Set (Sequent V) := {H | H ∈ (ultConstLowLaw X W k n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      if ultConstLowFlag k W t then [[] ⟹ [borrow X (BitSeq.ofNat k) (W + t)]] else []
    /-- The hypotheses $X_i\Rightarrow$ ($W\le i<n$) of the law, and the lines of the
    invariants. -/
    have hz : ∀ l, DerivesEach (H ∪ {P | ∃ j ≤ l, P ∈ Inv j}) (e + 12) _
        (BitSeq.zeroSeqs X W n) := fun l =>
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl hP) (fun i _ hb => hX i hb)).mono_depth
    have hline : ∀ t l, t ≤ l → l ≤ n - W →
        DerivesEach (H ∪ {P | ∃ j ≤ l, P ∈ Inv j}) (e + 12) _ (Inv t) := fun t l htl hl =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := l) (j := t) htl
        (fun P hP => (ultConstLowInv_bdd hX k _ (by omega : W + t ≤ n) P hP).1)
        (fun P hP => (ultConstLowInv_bdd hX k _ (by omega : W + t ≤ n) P hP).2)).mono_depth
    /-- Base: $f_0=0$, nothing to derive. -/
    have h0 : DerivesEach H (e + 12) _ (Inv 0) := DerivesEach.nil
    /-- Step ($t<n-W$, position $i=W+t<n$): the step law at the bit $i$ of the constant and
    the flag $f_t$; its hypotheses are the borrow recurrence at $i$, the hypothesis
    $X_i\Rightarrow$ and the line of $\mathrm{Inv}_t$ ($f_{t+1}$ is the disjunction of the
    bit and of $f_t$ by definition). -/
    have hstep : ∀ t < n - W,
        DerivesEach (H ∪ {P | ∃ j ≤ t, P ∈ Inv j}) (e + 12) _ (Inv (t + 1)) := fun t ht =>
      (Law.step_of_abstract _
        (ultConstLowStepLaw_valid (k.testBit (W + t)) (ultConstLowFlag k W t)) (k := 4)
        (ultConstLowStepLaw_depth _ _) _
        (ultConstLowStepLaw_subst (k.testBit (W + t)) (ultConstLowFlag k W t) (X (W + t))
          (borrow X (BitSeq.ofNat k) (W + t)) (borrow X (BitSeq.ofNat k) (W + t + 1)))
        (ultConstLowStep_atoms hX k (by omega : W + t < n)) (by omega)
        (((hR _ X (BitSeq.ofNat k) n M e (W + t) hX (ultConst_bounded_ofNat k n M e)
            (by omega)).mono_depth.append
          (DerivesEach.single ((hz t).zeroSeqs_bit (Nat.le_add_right W t) (by omega)))).append
          (hline t t le_rfl ht.le))).mono_bounds le_rfl
        (Nat.mul_le_mul_right _ (ultConstLowStepConst_ge _ _))
    /-- End: $f_{n-W}=1$ because $2^W\le k<2^n$, so the line of $\mathrm{Inv}_{n-W}$ is the
    conclusion $\Rightarrow B_n$. -/
    have hend : DerivesEach (H ∪ {P | ∃ j ≤ n - W, P ∈ Inv j}) (e + 12) _
        [[] ⟹ [borrow X (BitSeq.ofNat k) n]] := (by
      have h := hline (n - W) (n - W) le_rfl le_rfl
      have e1 : Inv (n - W) = [[] ⟹ [borrow X (BitSeq.ofNat k) n]] := by
        change (if ultConstLowFlag k W (n - W) then
          [[] ⟹ [borrow X (BitSeq.ofNat k) (W + (n - W))]] else []) = _
        rw [ultConstLowFlag_eq_true hWk hkn, Nat.add_sub_of_le hWn]
        rfl
      rw [e1] at h
      exact h)
    have fin := (DerivesEach.of_invariant Inv (n - W) (ℓ := 1)
      (fun t _ => by
        change (if ultConstLowFlag k W t then _ else _ : List (Sequent V)).length ≤ 1
        split <;> simp) h0 hstep hend).mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le n W)) _)
        _)
    exact fin
  case hf => poly_bdd

-- PLAN (carried out; change: one induction downwards instead of one induction per position:
-- the invariant `⟹ β i'` for `i' = n, …, W + 1`, from which `X i ⟹` at every position by one
-- more step; at the position `W` with the digit `1`, `β W ⟹` by `ultConst_borrowZero_derives`).
-- For a position `i` with `W ≤ i < n`: from `⟹ X i` the comparison is refuted. Either
-- `k = 2^W` and `i = W` (the constant has the bit `W` and no bit above or below), or the bit
-- `i` of `k` is `0` and so are all higher bits. Invariant over `i' = i + 1, …, n`:
-- `X i ⟹` or rather the sequent `X i, β i' ⟹` ("with the bit `i` set there is no borrow
-- from `i + 1` on"): at `i' = i + 1` from the borrow recurrence at `i`
-- (`β (i + 1) ⟺ maj3 (¬X i) k_i (β i)`: with `X i` true and `k_i = 0` it is false; with
-- `k_i = 1`, i.e. `k = 2^W`, `i = W`: `β (W + 1) ⟺ β W`, and `β W` is false because the low
-- bits of `k` are `0`: `ultZeroLaw_derivable`-type, `borrow_zero_derives`); above `i` the
-- bits of `k` are `0`: `β (i' + 1) ⟹ β i'` (schema). A cut with the hypothesis `⟹ β n`
-- gives `X i ⟹`. `n - W` conclusions, each an induction of length `≤ n`.
@[blueprint "lem:arith-mod-ultconsthigh-derivable"
  (statement := /-- \emph{A bound gives the bit length, in PTK:} for $k\le2^W$, the law
    $(\Rightarrow X<_n\underline k)\vdash(X_i\Rightarrow)\ (W\le i<n)$ is derivable with depth
    $e+12$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem ultConstHighLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X : BitSeq V) (W k n M e : ℕ),
    k ≤ 2 ^ W → BitSeq.Bounded X n M e →
      (ultConstHighLaw X W k n).Derivable (e + 12) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := ultConst_borrowRec_derivesEach.{u}
  obtain ⟨cZ, hZ⟩ := ultConst_borrowZero_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X W k n M e hk hX =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $B_i=B_i(X,\underline k)$. Unrolled induction downwards, over
    $t\le n-1-W$: the invariant at $t$ is the sequent $\Rightarrow B_{n-t}$ (the positions
    $n,\dots,W+1$). The derivation has depth $e+9$ (the zero law for the prefix of the
    constant). -/
    let H : Set (Sequent V) := {H | H ∈ (ultConstHighLaw X W k n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t => [[] ⟹ [borrow X (BitSeq.ofNat k) (n - t)]]
    /-- One position $i$ with $W\le i<n$: the step law at the bit $i$ of the constant, from
    $\Rightarrow B_{i+1}$ and the borrow recurrence at $i$; if the bit is $1$ then $k=2^i$,
    and $B_i\Rightarrow$ by the zero law for the prefix. It gives $X_i\Rightarrow$, and
    $\Rightarrow B_i$ if the bit is $0$. -/
    have hS : ∀ (hyps' : Set (Sequent V)) (i : ℕ), W ≤ i → i < n → ∀ {s : ℕ},
        Derives hyps' (e + 12) s ([] ⟹ [borrow X (BitSeq.ofNat k) (i + 1)]) →
        DerivesEach hyps' (e + 12) _
          (ultConstHighStepLaw (k.testBit i) (X i) (borrow X (BitSeq.ofNat k) i)
            (borrow X (BitSeq.ofNat k) (i + 1))).concl :=
      fun hyps' i hWi hin s hl =>
        (Law.step_of_abstract _ (ultConstHighStepLaw_valid (k.testBit i)) (k := 4)
          (ultConstHighStepLaw_depth _) _
          (ultConstHighStepLaw_subst (k.testBit i) (X i) (borrow X (BitSeq.ofNat k) i)
            (borrow X (BitSeq.ofNat k) (i + 1)))
          (ultConstLowStep_atoms hX k hin) (by omega)
          (((hR hyps' X (BitSeq.ofNat k) n M e i hX (ultConst_bounded_ofNat k n M e)
              hin).mono_depth.append (DerivesEach.single hl)).append
            (DerivesEach.ultConst_ite_of_imp fun hb => DerivesEach.single
              ((hZ hyps' X k i n M e hX hin.le
                (ultConstHigh_mod_eq_zero hk hWi hb)).mono_depth)))).mono_bounds le_rfl
          (Nat.mul_le_mul_right _ (ultConstHighStepConst_ge _))
    have hline : ∀ t l, t ≤ l →
        DerivesEach (H ∪ {P | ∃ j ≤ l, P ∈ Inv j}) (e + 12) _
          [[] ⟹ [borrow X (BitSeq.ofNat k) (n - t)]] := fun t l htl =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := l) (j := t) htl
        (fun P hP => (ultConstLowInv_bdd hX k true (Nat.sub_le n t) P hP).1)
        (fun P hP => (ultConstLowInv_bdd hX k true (Nat.sub_le n t) P hP).2)).mono_depth
    /-- Base: $\Rightarrow B_n$ is the hypothesis of the law. -/
    have h0 : DerivesEach H (e + 12) _ (Inv 0) :=
      DerivesEach.single (Derives.hyp_le (List.mem_singleton_self _)
        ((ultConstLowInv_bdd hX k true (le_refl n) _ (List.mem_singleton_self _)).1.trans
          (by omega))
        (ultConstLowInv_bdd hX k true (le_refl n) _ (List.mem_singleton_self _)).2)
    /-- Step ($t<n-1-W$): the position $i=n-(t+1)>W$, where the bit of the constant is $0$
    ($k\le2^W<2^i$). -/
    have hstep : ∀ t < n - 1 - W,
        DerivesEach (H ∪ {P | ∃ j ≤ t, P ∈ Inv j}) (e + 12) _ (Inv (t + 1)) := fun t ht => by
      have hl := (hline t t le_rfl).head
      have e1 : n - t = n - (t + 1) + 1 := by omega
      rw [e1] at hl
      have hb : k.testBit (n - (t + 1)) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_le_of_lt hk
          (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
      exact DerivesEach.ultConst_of_ite_false hb
        (hS _ (n - (t + 1)) (by omega) (by omega) hl).tail
    /-- Conclusions: for $W\le i<n$ the sequent $X_i\Rightarrow$, from the line
    $\Rightarrow B_{i+1}$ of $\mathrm{Inv}_{n-1-i}$. -/
    have hQ : DerivesEach (H ∪ {P | ∃ j ≤ n - 1 - W, P ∈ Inv j}) (e + 12) _
        (BitSeq.zeroSeqs X W n) :=
      DerivesEach.zeroSeqs fun i hWi hin => by
        have hl := (hline (n - 1 - i) (n - 1 - W) (by omega)).head
        have e1 : n - (n - 1 - i) = i + 1 := by omega
        rw [e1] at hl
        exact (hS _ i hWi hin hl).head
    have fin := (DerivesEach.of_invariant Inv (n - 1 - W) (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
      hQ).mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show n - 1 - W ≤ n by omega)) _) _)
    exact fin
  case hf => poly_bdd

/-! ### The rank indicators -/

section Rank

variable {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ}

/-! #### The formulas `geC`, `umodC` by cases; arithmetic of the multiples -/

@[blueprint "aux:arithimpl-modo-gec-of-lt"
  (statement := /-- For $c<2^n$: $(X\ge_nc)$ is the formula $\neg(X<_n\underline c)$. -/)]
theorem rank_geC_of_lt {X : BitSeq V} {c n : ℕ} (h : c < 2 ^ n) :
    geC X c n = neg (ult X (BitSeq.ofNat c) n) := ite_eq_left h

@[blueprint "aux:arithimpl-modo-gec-of-le"
  (statement := /-- For $c\ge2^n$: $(X\ge_nc)$ is the formula $\bot$. -/)]
theorem rank_geC_of_le {X : BitSeq V} {c n : ℕ} (h : 2 ^ n ≤ c) :
    geC X c n = Formula.bot := ite_eq_right (not_lt.2 h)

@[blueprint "aux:arithimpl-modo-umodc-of-lt"
  (statement := /-- For $j<n$: the bit $j$ of $[X]^n_Q$ is the disjunction over
    $i\le\lfloor2^n/Q\rfloor$ of
    $(\mathrm{rk}_{Q,n}(X)=i)\wedge(X-\underline{iQ})_j$. -/)]
theorem rank_umodC_of_lt (Q : ℕ) {n j : ℕ} (h : j < n) (X : BitSeq V) :
    umodC Q n X j = Formula.or ((List.range (2 ^ n / Q + 1)).map fun i =>
      Formula.and [rankIs Q n X i, usub X (BitSeq.ofNat (i * Q)) j]) := by
  simp only [umodC, h, ↓reduceIte]

-- HINT: [C] a fact about natural numbers (no formulas). From
-- HINT: `Nat.div_lt_iff_lt_mul {k x y : ℕ} (Hk : 0 < k) : x / k < y ↔ x < y * k` at
-- HINT: `x := 2 ^ n`, `k := Q`, `y := 2 ^ n / Q + 1` and `Nat.lt_succ_self`:
-- HINT: `2 ^ n < (2 ^ n / Q + 1) * Q`; from `¬i < 2 ^ n / Q + 1`, i.e. `2 ^ n / Q + 1 ≤ i`, and
-- HINT: `Nat.mul_le_mul_right {n m : ℕ} (k : ℕ) (h : n ≤ m) : n * k ≤ m * k`:
-- HINT: `(2 ^ n / Q + 1) * Q ≤ i * Q`. Chain the two (`omega` works once both facts are
-- HINT: hypotheses, the three products being atoms).
@[blueprint "aux:arithimpl-modo-rank-mul-ge"
  (statement := /-- For $Q\ge1$ and $i>\lfloor2^n/Q\rfloor$: $iQ\ge2^n$. -/)]
theorem rank_two_pow_le_mul {Q n i : ℕ} (hQ : 0 < Q) (hi : ¬i < 2 ^ n / Q + 1) :
    2 ^ n ≤ i * Q := by
  have h1 : 2 ^ n < (2 ^ n / Q + 1) * Q := by
    have := Nat.lt_succ_self (2 ^ n / Q)
    rwa [Nat.div_lt_iff_lt_mul hQ] at this
  have h2 : (2 ^ n / Q + 1) * Q ≤ i * Q :=
    Nat.mul_le_mul_right Q (not_lt.1 hi)
  omega

/-! #### (ii) Sizes and depths, at a horizon `m ≥ n` -/

@[blueprint "aux:arithimpl-modo-carrysize-mono"
  (statement := /-- $\mathrm{carrySize}(n,M)\le\mathrm{carrySize}(m,M)$ for $n\le m$. -/)]
theorem rank_carrySize_mono {n m : ℕ} (h : n ≤ m) (M : ℕ) : carrySize n M ≤ carrySize m M := by
  unfold carrySize
  exact Nat.add_le_add_right (Nat.mul_le_mul h (Nat.mul_le_mul_right _ h)) 1

@[blueprint "aux:arithimpl-modo-rank-ult-bdd"
  (statement := /-- For an $(n,M,e)$-bounded $X$, $n\le m$ and a constant $c$:
    $|X<_n\underline c|\le\mathrm{carrySize}(m,M+1)$ and
    $\mathrm{dp}(X<_n\underline c)\le e+4$. -/)]
theorem rank_ult_bdd {X : BitSeq V} {n m M e : ℕ} (hX : BitSeq.Bounded X n M e) (hn : n ≤ m)
    (c : ℕ) :
    (ult X (BitSeq.ofNat c) n).size ≤ carrySize m (M + 1) ∧
      (ult X (BitSeq.ofNat c) n).depth ≤ e + 4 :=
  ⟨(ultConst_size_depth_borrow_le hX c (le_refl n)).1.trans (rank_carrySize_mono hn _),
    (ultConst_size_depth_borrow_le hX c (le_refl n)).2⟩

@[blueprint "aux:arithimpl-modo-rank-gec-bdd"
  (statement := /-- For an $(n,M,e)$-bounded $X$, $n\le m$ and a constant $c$:
    $|X\ge_nc|\le\mathrm{carrySize}(m,M+1)+1$ and $\mathrm{dp}(X\ge_nc)\le e+5$. -/)]
theorem rank_geC_bdd {X : BitSeq V} {n m M e : ℕ} (hX : BitSeq.Bounded X n M e) (hn : n ≤ m)
    (c : ℕ) :
    (geC X c n).size ≤ carrySize m (M + 1) + 1 ∧ (geC X c n).depth ≤ e + 5 := by
  have h := rank_ult_bdd hX hn c
  unfold geC
  split_ifs
  · rw [size_neg, depth_neg]
    omega
  · simp

-- HINT: [A] same shape as `rank_geC_bdd` above: take the bounds of the parts, unfold the
-- HINT: definition, rewrite the size and the depth, finish with `omega`. Here the formula is
-- HINT: `rankIs Q n X i`, by definition
-- HINT: `Formula.and [geC X (i * Q) n, neg (geC X ((i + 1) * Q) n)]` (no case distinction); the
-- HINT: parts are bounded by `rank_geC_bdd hX hn (i * Q)` and `rank_geC_bdd hX hn ((i + 1) * Q)`
-- HINT: (size `≤ carrySize m (M + 1) + 1`, depth `≤ e + 5`). Rewriting: `simp only` with
-- HINT: `rankIs`, `size_thr`, `size_neg`, `sizeList_cons`, `sizeList_nil`, `depth_thr`,
-- HINT: `depth_neg`, `depthList_cons`, `depthList_nil`. Count: the size is
-- HINT: `(g + (g' + 1)) + 1` with `g, g' ≤ carrySize m (M + 1) + 1`; the depth is
-- HINT: `max (e + 5) (e + 5 + 1) + 1`.
@[blueprint "aux:arithimpl-modo-rank-rankis-bdd"
  (statement := /-- For an $(n,M,e)$-bounded $X$ and $n\le m$: the rank indicators
    $\mathrm{rk}_{Q,n}(X)=i$ have size $\le2\,\mathrm{carrySize}(m,M+1)+4$ and depth
    $\le e+7$. -/)]
theorem rank_rankIs_bdd {X : BitSeq V} {n m M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (hn : n ≤ m) (Q i : ℕ) :
    (rankIs Q n X i).size ≤ 2 * carrySize m (M + 1) + 4 ∧ (rankIs Q n X i).depth ≤ e + 7 := by
  have h1 := rank_geC_bdd hX hn (i * Q)
  have h2 := rank_geC_bdd hX hn ((i + 1) * Q)
  simp only [rankIs, Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
    Formula.sizeList_nil, Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
    Formula.depthList_nil]
  omega

@[blueprint "aux:arithimpl-modo-rank-usub-bounded"
  (statement := /-- For an $(n,M,e)$-bounded $X$, $n\le m$ and a constant $c$: the difference
    $X-\underline c$ is $(n,\ 12(M+2)m^2,\ e+9)$-bounded. -/)]
theorem rank_usub_bounded {X : BitSeq V} {n m M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (hn : n ≤ m) (c : ℕ) :
    BitSeq.Bounded (usub X (BitSeq.ofNat c)) n (12 * (M + 1 + 1) * m ^ 2) (e + 1 + 8) :=
  (bounded_usub hX.mono_bdd (ultConst_bounded_ofNat c n M e)).mono le_rfl
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)) le_rfl

-- HINT: [A] same shape as `rank_usub_bounded` above (the bound of the operation at the common
-- HINT: bound `(M + 1, e + 1)` of `X` and of the constant, then the size relaxed from the
-- HINT: horizon `n` to `m` with `BitSeq.Bounded.mono`); here the operation is the sum:
-- HINT: `bounded_uadd (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e) :
-- HINT:   BitSeq.Bounded (uadd X Y) n (12 * (M + 1) * n ^ 2) (e + 7)`.
@[blueprint "aux:arithimpl-modo-rank-uadd-bounded"
  (statement := /-- For an $(n,M,e)$-bounded $X$, $n\le m$ and a constant $c$: the sum
    $X+\underline c$ is $(n,\ 12(M+2)m^2,\ e+8)$-bounded. -/)]
theorem rank_uadd_bounded {X : BitSeq V} {n m M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (hn : n ≤ m) (c : ℕ) :
    BitSeq.Bounded (uadd X (BitSeq.ofNat c)) n (12 * (M + 1 + 1) * m ^ 2) (e + 1 + 7) := by
  have h := bounded_uadd hX.mono_bdd (ultConst_bounded_ofNat c n M e)
  refine h.mono le_rfl ?_ le_rfl
  have h1 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hn 2
  exact Nat.mul_le_mul_left _ h1

-- HINT: [B] the shape of `exactCoverInv_bdd` in `SumLawsCount.lean`:
-- HINT: `theorem exactCoverInv_bdd (hAs : …) (hn : As.length ≤ n) (hi : i ≤ n + 1) :
-- HINT:   ([] ⟹ thr i As :: (List.range i).map fun u => Formula.exact u As).depth ≤ e + 3 ∧
-- HINT:   (…).size ≤ n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1 := by
-- HINT:   have h₁ := exactCover_thr_bdd hAs hn i
-- HINT:   have h₂ := sizeList_depthList_range_map_le (X := fun u => Formula.exact u As)
-- HINT:     (n := n + 1) (M := 2 * (n * M) + 4) (e := e + 3)
-- HINT:     (fun k _ => exactCover_exact_bdd hAs hn k) hi
-- HINT:   exact ⟨by seq_arith, by seq_arith⟩`,
-- HINT: with `sizeList_depthList_range_map_le (hX : BitSeq.Bounded X n M e) (hi : i ≤ n) :
-- HINT:   sizeList ((List.range i).map X) ≤ n * M ∧ depthList ((List.range i).map X) ≤ e`
-- HINT: (`BitSeq.Bounded X n M e` is `∀ k < n, (X k).size ≤ M ∧ (X k).depth ≤ e`). Here the first
-- HINT: formula is `geC X (i * Q) n`, bounded by `rank_geC_bdd hX hn (i * Q)` (size
-- HINT: `≤ carrySize m (M + 1) + 1`, depth `≤ e + 5`), and the family is `rankIs Q n X`, bounded
-- HINT: by `rank_rankIs_bdd hX hn Q k` (size `≤ 2 * carrySize m (M + 1) + 4`, depth `≤ e + 7`);
-- HINT: the horizon of the list is `m + 1`.
@[blueprint "aux:arithimpl-modo-rankcoverinv-bdd"
  (statement := /-- For an $(n,M,e)$-bounded $X$, $n\le m$ and $i\le m+1$: the sequent
    $\Rightarrow(X\ge_niQ),\ (\mathrm{rk}=0),\dots,(\mathrm{rk}=i-1)$ has depth $\le e+7$ and
    size $\le\mathrm{carrySize}(m,M+1)+1+(m+1)(2\,\mathrm{carrySize}(m,M+1)+4)+1$. -/)]
theorem rankCoverInv_bdd {X : BitSeq V} {n m M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hn : n ≤ m) (Q : ℕ) (hi : i ≤ m + 1) :
    ([] ⟹ geC X (i * Q) n :: (List.range i).map (rankIs Q n X)).depth ≤ e + 7 ∧
      ([] ⟹ geC X (i * Q) n :: (List.range i).map (rankIs Q n X)).size ≤
        carrySize m (M + 1) + 1 + (m + 1) * (2 * carrySize m (M + 1) + 4) + 1 := by
  have h₁ := rank_geC_bdd hX hn (i * Q)
  have h₂ := sizeList_depthList_range_map_le (X := rankIs Q n X) (n := m + 1)
    (M := 2 * carrySize m (M + 1) + 4) (e := e + 7)
    (fun k _ => rank_rankIs_bdd hX hn Q k) hi
  exact ⟨by seq_arith, by seq_arith⟩

/-! #### From a rank to the comparisons and back -/

@[blueprint "aux:arithimpl-modo-rank-left"
  (statement := /-- From $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\ \Rightarrow
    (\mathrm{rk}_{Q,n}(X)=i)$, with $|\mathrm{rk}_{Q,n}(X)=i|\le N$:
    $\mathsf{PTK}[d,4(t+6N)]\vdash_{\mathcal H}\ \Rightarrow(X\ge_niQ)$ (conjunction
    elimination). -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_left {X : BitSeq V} {Q n i N : ℕ}
    (h : Derives hyps d t ([] ⟹ [rankIs Q n X i])) (hN : (rankIs Q n X i).size ≤ N) :
    Derives hyps d (4 * (t + 6 * N)) ([] ⟹ [geC X (i * Q) n]) := by
  have hd : (rankIs Q n X i).depth ≤ d := by
    have hd := h.depth_le
    simp only [Sequent.depth_mk, depthList_cons, depthList_nil] at hd
    omega
  exact h.ultConst_mp (Derives.and_elim_le
    (As := [geC X (i * Q) n, neg (geC X ((i + 1) * Q) n)]) (N := N) (by simp) hd hN)

@[blueprint "aux:arithimpl-modo-rank-right"
  (statement := /-- From $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\ \Rightarrow
    (\mathrm{rk}_{Q,n}(X)=i)$, with $|\mathrm{rk}_{Q,n}(X)=i|\le N$:
    $\mathsf{PTK}[d,4(4(t+6N)+4N+4)]\vdash_{\mathcal H}(X\ge_n(i+1)Q)\Rightarrow$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_right {X : BitSeq V} {Q n i N : ℕ}
    (h : Derives hyps d t ([] ⟹ [rankIs Q n X i])) (hN : (rankIs Q n X i).size ≤ N) :
    Derives hyps d (4 * (4 * (t + 6 * N) + (4 * N + 4))) ([geC X ((i + 1) * Q) n] ⟹ []) := by
  have hd : (rankIs Q n X i).depth ≤ d := by
    have hd := h.depth_le
    simp only [Sequent.depth_mk, depthList_cons, depthList_nil] at hd
    omega
  have hs : (geC X ((i + 1) * Q) n).size ≤ N := by
    have := hN
    simp only [rankIs, size_thr, size_neg, sizeList_cons, sizeList_nil] at this
    omega
  exact (h.ultConst_mp (Derives.and_elim_le
    (As := [geC X (i * Q) n, neg (geC X ((i + 1) * Q) n)]) (N := N) (by simp) hd
    hN)).ultConst_of_negR hs

@[blueprint "aux:arithimpl-modo-rank-intro"
  (statement := /-- From $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\ \Rightarrow(X\ge_niQ)$ and
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}(X\ge_n(i+1)Q)\Rightarrow$, with the rank indicator of
    size $\le N$ and depth $\le d$:
    $\mathsf{PTK}[d,2(s+t+N+2)+N+1]\vdash_{\mathcal H}\ \Rightarrow
    (\mathrm{rk}_{Q,n}(X)=i)$ (negation right and conjunction right). -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_intro {X : BitSeq V} {Q n i N : ℕ}
    (h₁ : Derives hyps d s ([] ⟹ [geC X (i * Q) n]))
    (h₂ : Derives hyps d t ([geC X ((i + 1) * Q) n] ⟹ []))
    (hN : (rankIs Q n X i).size ≤ N) (hd : (rankIs Q n X i).depth ≤ d) :
    Derives hyps d (2 * (s + t + N + 2) + (N + 1)) ([] ⟹ [rankIs Q n X i]) := by
  have hs : (geC X ((i + 1) * Q) n).size ≤ N := by
    have := hN
    simp only [rankIs, size_thr, size_neg, sizeList_cons, sizeList_nil] at this
    omega
  have hd' : (geC X ((i + 1) * Q) n).depth + 1 ≤ d := by
    have := hd
    simp only [rankIs, depth_thr, depth_neg, depthList_cons, depthList_nil] at this
    omega
  exact Derives.andR_uniform (As := [geC X (i * Q) n, neg (geC X ((i + 1) * Q) n)]) (Γ := [])
    (Δ := []) (m := 2) (N := N + 1) (t := s + t + N + 2)
    (fun A hA => by
      rcases List.mem_cons.1 hA with rfl | hA
      · exact h₁.mono_bounds le_rfl (by omega)
      · rw [List.mem_singleton.1 hA]
        exact (h₂.ultConst_negR hs hd').mono_bounds le_rfl (by omega))
    (by simp)
    (by
      change ([] ⟹ [rankIs Q n X i]).depth ≤ d
      seq_arith)
    (by
      change ([] ⟹ [rankIs Q n X i]).size ≤ N + 1
      seq_arith)

@[blueprint "aux:arithimpl-modo-gec-of-not-ult"
  (statement := /-- For $c<2^n$: from $(X<_n\underline c)\Rightarrow$ (size $t$) the sequent
    $\Rightarrow(X\ge_nc)$ with size $t+N+2$, for $|X<_n\underline c|\le N$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_geC_of_not_ult {X : BitSeq V} {c n N : ℕ}
    (hc : c < 2 ^ n) (h : Derives hyps d t ([ult X (BitSeq.ofNat c) n] ⟹ []))
    (hN : (ult X (BitSeq.ofNat c) n).size ≤ N) (hd : (ult X (BitSeq.ofNat c) n).depth + 1 ≤ d) :
    Derives hyps d (t + (N + 2)) ([] ⟹ [geC X c n]) := by
  rw [rank_geC_of_lt hc]
  exact h.ultConst_negR hN hd

@[blueprint "aux:arithimpl-modo-not-gec-of-ult"
  (statement := /-- For $c<2^n$: from $\Rightarrow(X<_n\underline c)$ (size $t$) the sequent
    $(X\ge_nc)\Rightarrow$ with size $t+N+2$, for $|X<_n\underline c|\le N$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_not_geC_of_ult {X : BitSeq V} {c n N : ℕ}
    (hc : c < 2 ^ n) (h : Derives hyps d t ([] ⟹ [ult X (BitSeq.ofNat c) n]))
    (hN : (ult X (BitSeq.ofNat c) n).size ≤ N) (hd : (ult X (BitSeq.ofNat c) n).depth + 1 ≤ d) :
    Derives hyps d (t + (N + 2)) ([geC X c n] ⟹ []) := by
  rw [rank_geC_of_lt hc]
  exact h.ultConst_negL hN hd

@[blueprint "aux:arithimpl-modo-not-ult-of-gec"
  (statement := /-- For $c<2^n$: from $\Rightarrow(X\ge_nc)$ (size $t$) the sequent
    $(X<_n\underline c)\Rightarrow$ with size $4(t+4N+4)$, for $|X<_n\underline c|\le N$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_not_ult_of_geC {X : BitSeq V} {c n N : ℕ}
    (hc : c < 2 ^ n) (h : Derives hyps d t ([] ⟹ [geC X c n]))
    (hN : (ult X (BitSeq.ofNat c) n).size ≤ N) :
    Derives hyps d (4 * (t + (4 * N + 4))) ([ult X (BitSeq.ofNat c) n] ⟹ []) := by
  rw [rank_geC_of_lt hc] at h
  exact h.ultConst_of_negR hN

@[blueprint "aux:arithimpl-modo-ult-of-not-gec"
  (statement := /-- For $c<2^n$: from $(X\ge_nc)\Rightarrow$ (size $t$) the sequent
    $\Rightarrow(X<_n\underline c)$ with size $4(4N+4+t)$, for $|X<_n\underline c|\le N$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_ult_of_not_geC {X : BitSeq V} {c n N : ℕ}
    (hc : c < 2 ^ n) (h : Derives hyps d t ([geC X c n] ⟹ []))
    (hN : (ult X (BitSeq.ofNat c) n).size ≤ N) :
    Derives hyps d (4 * (4 * N + 4 + t)) ([] ⟹ [ult X (BitSeq.ofNat c) n]) := by
  rw [rank_geC_of_lt hc] at h
  exact h.ultConst_of_negL hN

@[blueprint "aux:arithimpl-modo-not-gec-of-le"
  (statement := /-- For $c\ge2^n$: $(X\ge_nc)\Rightarrow$ is an initial sequent (the formula
    is $\bot$). -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_not_geC_of_le {X : BitSeq V} {c n : ℕ}
    (hc : 2 ^ n ≤ c) : Derives hyps 1 2 ([geC X c n] ⟹ []) := by
  rw [rank_geC_of_le hc]
  exact Derives.bot_nil

@[blueprint "aux:arithimpl-modo-gec-anti"
  (statement := /-- \emph{The comparison with a constant is antitone in the constant.} For
    $c\le c'$: if $(X<_n\underline c)\Rightarrow(X<_n\underline{c'})$ is derivable with size
    $t$ whenever $c'<2^n$, then $(X\ge_nc')\Rightarrow(X\ge_nc)$ is derivable with size
    $t+3(2N+3)+2+(2N+3)$, for comparisons of size $\le N$ and depth $<d$ (contraposition; if
    $c'\ge2^n$ the antecedent is $\bot$). -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_geC_anti {X : BitSeq V} {c c' n N : ℕ}
    (hcc' : c ≤ c')
    (h : c' < 2 ^ n →
      Derives hyps d t ([ult X (BitSeq.ofNat c) n] ⟹ [ult X (BitSeq.ofNat c') n]))
    (hN : ∀ a, (ult X (BitSeq.ofNat a) n).size ≤ N ∧ (ult X (BitSeq.ofNat a) n).depth + 1 ≤ d)
    (hd : 1 ≤ d) :
    Derives hyps d (t + (2 * N + 3) + (2 * N + 3) + (2 * N + 3) + (2 + (2 * N + 3)))
      ([geC X c' n] ⟹ [geC X c n]) := by
  by_cases hc : c' < 2 ^ n
  · rw [rank_geC_of_lt hc, rank_geC_of_lt (lt_of_le_of_lt hcc' hc)]
    exact ((h hc).ultConst_contrapose (hN c).1 (hN c').1 (hN c).2 (hN c').2).mono_bounds le_rfl
      (by omega)
  · rw [rank_geC_of_le (not_lt.1 hc)]
    have hg : (geC X c n).size ≤ N + 1 ∧ (geC X c n).depth ≤ d := by
      have h1 := hN c
      unfold geC
      split_ifs
      · rw [size_neg, depth_neg]
        omega
      · simp
        omega
    exact ((Derives.bot_nil (hyps := hyps)).mono_depth hd).weaken_le
      (Γ' := [Formula.bot]) (Δ' := [geC X c n]) (L := 2 * N + 3) (List.Subset.refl _)
      (List.nil_subset _) (by seq_arith) (by seq_arith) |>.mono_bounds le_rfl (by omega)

@[blueprint "aux:arithimpl-modo-rank-high-contra"
  (statement := /-- \emph{A comparison that is refuted and proved.} From
    $\Rightarrow(X\ge_nc)$ (size $s$) and, if $c<2^n$, $\Rightarrow(X<_n\underline c)$ (size
    $t$): the empty sequent, with size $4(t+4(s+4N+4))+4(s+2)$ for
    $|X<_n\underline c|\le N$ (if $c\ge2^n$ the formula $(X\ge_nc)$ is $\bot$). -/)]
theorem _root_.TC0SubExp.PTK.Derives.rank_high_contra {X : BitSeq V} {c n N : ℕ}
    (hG : Derives hyps d s ([] ⟹ [geC X c n]))
    (hlow : c < 2 ^ n → Derives hyps d t ([] ⟹ [ult X (BitSeq.ofNat c) n]))
    (hN : (ult X (BitSeq.ofNat c) n).size ≤ N) (hd : 1 ≤ d) :
    Derives hyps d (4 * (t + 4 * (s + (4 * N + 4))) + 4 * (s + 2)) ([] ⟹ []) := by
  by_cases hc : c < 2 ^ n
  · exact ((hlow hc).ultConst_contra (hG.rank_not_ult_of_geC hc hN)).mono_bounds le_rfl
      (by omega)
  · exact (hG.ultConst_contra ((Derives.rank_not_geC_of_le (not_lt.1 hc)).mono_depth
      hd)).mono_bounds le_rfl (by omega)

@[blueprint "aux:arithimpl-modo-rank-ult-congr"
  (statement := /-- \emph{Congruence of the comparison with a constant, at a horizon
    $m\ge n$.} For $X,X'$ whose first $n$ bits have size $\le M$ and depth $\le e$
    ($M,e\ge1$): from $X\equiv_nX'$ (size $s$) the two sequents of
    $(X<_n\underline c)\Leftrightarrow(X'<_n\underline c)$ are derivable with depth
    $d\ge e+4$ and size $N(s+2M+1)+3840N^6(M+1)^5$, $N=\mathrm{carrySize}(m,2)$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.rank_ult_congr {X X' : BitSeq V} {n m M e : ℕ}
    (c : ℕ) (h : DerivesEach hyps d s (BitSeq.eqSeqs X X' n)) (bX : BitSeq.Bounded X n M e)
    (bX' : BitSeq.Bounded X' n M e) (hM : 1 ≤ M) (he : 1 ≤ e) (hn : n ≤ m) (hd : e + 4 ≤ d) :
    DerivesEach hyps d
      (carrySize m 2 * (s + (2 * M + 1)) + 3840 * carrySize m 2 ^ 6 * (M + 1) ^ 5)
      (Formula.iffSeqs (ult X (BitSeq.ofNat c) n) (ult X' (BitSeq.ofNat c) n)) := by
  have bc : BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n M e := fun i _ =>
    bdd_mono (tallyVal_ofNat_bdd c i)
  have hc := rank_carrySize_mono hn 2
  exact (DerivesEach.ult_congr h ((DerivesEach.eqSeqs_refl bc).mono_depth (by omega)) bX bX'
    bc bc hd).mono_bounds le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ hc)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 6))))

-- HINT: [B] the shape of `length_uaddZeroLaw_hyps` in `AddLawsUnsigned.lean`,
-- HINT: `theorem length_uaddZeroLaw_hyps (X Z : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
-- HINT:   (uaddZeroLaw X Z n).hyps.length ≤ m := by
-- HINT:   simp only [uaddZeroLaw, BitSeq.length_zeroSeqs]
-- HINT:   omega`,
-- HINT: with `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) :
-- HINT:   (BitSeq.zeroSeqs X a b).length = b - a`. Here the law is `ultConstLowLaw X W k n`, whose
-- HINT: hypotheses are the list `BitSeq.zeroSeqs X W n` (of length `n - W ≤ n ≤ m`).
@[blueprint "aux:arithimpl-modo-length-ultconstlow-hyps"
  (statement := /-- The law "bit length gives a bound" at a horizon $n\le m$ has at most $m$
    hypothesis sequents. -/)]
theorem length_ultConstLowLaw_hyps (X : BitSeq V) (W k : ℕ) {n m : ℕ} (hn : n ≤ m) :
    (ultConstLowLaw X W k n).hyps.length ≤ m := by
  simp only [ultConstLowLaw, BitSeq.length_zeroSeqs]
  omega

/-! #### The cover of the ranks -/

-- GENERAL: (suggested name `Derives.cover_cut`) `exactCover_cut` of `SumLawsCount` for arbitrary
-- families `T`, `C` in place of the thresholds and the exact counts.
@[blueprint "aux:arithimpl-modo-rankcover-cut"
  (statement := /-- \emph{The structural part of the step of a cover.} For families
    $T_v,C_v$ of formulas: from
    $\mathsf{PTK}[D,s_1]\vdash_{\mathcal H}\ \Rightarrow T_v,C_0,\dots,C_{v-1}$ and
    $\mathsf{PTK}[D,s_2]\vdash_{\mathcal H}T_v\Rightarrow C_v,T_{v+1}$ infer
    $\mathsf{PTK}[D,\ s_1+s_2+5L]\vdash_{\mathcal H}\ \Rightarrow T_{v+1},C_0,\dots,C_v$, if
    the conclusion has depth $\le D$ and size $\le L$ and $|T_v|\le L$ (one cut on $T_v$). -/)]
theorem rankCover_cut (T C : ℕ → Formula V) (v : ℕ) {D s₁ s₂ L : ℕ}
    (h₁ : Derives hyps D s₁ ([] ⟹ T v :: (List.range v).map C))
    (h₂ : Derives hyps D s₂ ([T v] ⟹ [C v, T (v + 1)]))
    (hd : ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C).depth ≤ D)
    (hL : ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C).size ≤ L)
    (hA : (T v).size ≤ L) :
    Derives hyps D (s₁ + s₂ + 5 * L) ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C) :=
  Derives.cut_le (Γ₁ := []) (Δ₁ := (List.range v).map C) (Γ₂ := [])
    (Δ₂ := [C v, T (v + 1)]) h₁ h₂ (List.Subset.refl _) (List.Subset.refl _)
    (fun A hA => List.mem_cons_of_mem _ (by
      rw [List.range_succ, List.map_append]
      exact List.mem_append_left _ hA))
    (fun A hA => by
      rcases List.mem_cons.1 hA with rfl | hA
      · exact List.mem_cons_of_mem _
          (List.mem_map.2 ⟨v, List.mem_range.2 (Nat.lt_succ_self v), rfl⟩)
      · rw [List.mem_singleton.1 hA]
        exact List.mem_cons_self)
    hd hL hA

/-- The step of the exclusion of two ranks `j < i`: from `gᵢ ⟹ gⱼ₊₁` (the comparison is
antitone and `(j + 1) Q ≤ i Q`), the two rank indicators exclude each other. -/
@[blueprint "aux:arithimpl-modo-rankexcllaw"
  (statement := /-- The law $(g_i\Rightarrow g_{j+1})\vdash
    \bigl((g_j\wedge\neg g_{j+1}),(g_i\wedge\neg g_{i+1})\Rightarrow\bigr)$ over four
    formulas. -/)]
def rankExclLaw (gj gj1 gi gi1 : Formula V) : Law V where
  hyps := [[gi] ⟹ [gj1]]
  concl := [[Formula.and [gj, neg gj1], Formula.and [gi, neg gi1]] ⟹ []]

@[blueprint "aux:arithimpl-modo-rankexcllaw-valid"
  (statement := /-- The law of the exclusion of two ranks is valid over four atoms. -/)]
theorem rankExclLaw_valid :
    (rankExclLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-rankexcllaw-subst"
  (statement := /-- The law of the exclusion of two ranks at four formulas is the instance of
    the abstract law. -/)]
theorem rankExclLaw_subst (gj gj1 gi gi1 : Formula V) :
    (rankExclLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![gj, gj1, gi, gi1] =
      rankExclLaw gj gj1 gi gi1 := rfl

end Rank


-- PLAN (carried out; `⟹ G 0` by `ultConst_borrowZero_derives`, of depth `e + 9`:
-- `ultZeroLaw_derivable` has depth `e + 15` at a constant).
-- `G i := geC X (i * Q) n`, `K := 2 ^ n / Q + 1`; `rankIs Q n X i = G i ∧ ¬G (i + 1)`.
-- Cover: `⟹ G 0` (`geC X 0 n = ¬(X <ₙ 0)`: `ultZeroLaw_derivable`), `G K ⟹` (`K * Q ≥ 2^n`,
-- so `geC` is the formula `⊥`: `Derives.bot_nil`), and the chain of `exactCoverLaw_derivable`
-- (the 2-atom schema `a ⟹ (a ∧ ¬b), b` at `a = G i`, `b = G (i + 1)`, growing succedents).
-- Exclusion of `j < i < K`: `rankIs i` gives `G i`, `rankIs j` gives `¬G (j + 1)`, and
-- `G i ⟹ G (j + 1)` because `(j + 1) Q ≤ i Q` (`ultConstMonoLaw_derivable`, contraposed; if
-- `i Q ≥ 2^n` the formula `G i` is `⊥`). `K²/2` exclusions.
@[blueprint "lem:arith-mod-rankonehot-derivable"
  (statement := /-- \emph{Exactly one rank, in PTK:} for $Q\ge1$, the law
    $\vdash\mathrm{OneHot}_{\lfloor2^n/Q\rfloor+1}(i\mapsto\mathrm{rk}_{Q,n}(X)=i)$ is derivable
    with depth $e+12$ and size $c\,((n+\lfloor2^n/Q\rfloor+1)(M+1))^c$. -/)]
theorem rankOneHotLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
    1 ≤ Q → BitSeq.Bounded X n M e →
      (rankOneHotLaw Q n X).Derivable (e + 12)
        (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cM, hMono⟩ := ultConstMonoLaw_derivable.{u}
  obtain ⟨cZ, hZ⟩ := ultConst_borrowZero_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} Q n X M e hQ hX => ?main⟩
  case main =>
    /-- The horizon of the sizes is $m=n+\lfloor2^n/Q\rfloor$; the number of ranks is
    $\lfloor2^n/Q\rfloor+1\le m+1$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
    have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
    /-- Notation: $G_v=(X\ge_nvQ)$, $R_v=(\mathrm{rk}_{Q,n}(X)=v)=G_v\wedge\neg G_{v+1}$.
    Depth $e+12$ (monotonicity in the constant, as stated). -/
    let H : Set (Sequent V) := {H | H ∈ (rankOneHotLaw Q n X).hyps}
    have bG := fun c => rank_geC_bdd hX hnm c
    have bU := fun c => rank_ult_bdd hX hnm c
    /-- The comparison is antitone in the constant: $G_{c'}\Rightarrow G_c$ for $c\le c'$
    (the contraposition of monotonicity in the constant). -/
    have hanti : ∀ c c', c ≤ c' → Derives H (e + 12) _ ([geC X c' n] ⟹ [geC X c n]) :=
      fun c c' hcc' => Derives.rank_geC_anti (N := carrySize m (M + 1)) hcc'
        (fun h => (((hMono X c c' n M e hcc' h hX).apply_nil rfl).mono_bounds le_rfl
          (polyBound_mono hnm le_rfl)).head)
        (fun a => ⟨(bU a).1, by have := (bU a).2; omega⟩) (by omega)
    /-- The cover, by an unrolled induction over $v\le\lfloor2^n/Q\rfloor+1$ with the
    invariant $\Rightarrow G_v,R_0,\dots,R_{v-1}$ (growing succedents, as for the exact
    counts). Base: $\Rightarrow G_0$, the zero law of the order. -/
    let Inv : ℕ → List (Sequent V) := fun v =>
      [[] ⟹ geC X (v * Q) n :: (List.range v).map (rankIs Q n X)]
    have hline : ∀ i k, i ≤ k → k ≤ m + 1 →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 12) _
          [[] ⟹ geC X (i * Q) n :: (List.range i).map (rankIs Q n X)] := fun i k hik hk =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 7)
        (s := carrySize m (M + 1) + 1 + (m + 1) * (2 * carrySize m (M + 1) + 4) + 1) hik
        (fun P hP => by
          rw [List.mem_singleton.1 hP]
          exact (rankCoverInv_bdd hX hnm Q (hik.trans hk)).1)
        (fun P hP => by
          rw [List.mem_singleton.1 hP]
          exact (rankCoverInv_bdd hX hnm Q (hik.trans hk)).2)).mono_depth
    have h0 : DerivesEach H (e + 12) _ (Inv 0) :=
      DerivesEach.single (Derives.rank_geC_of_not_ult (N := carrySize m (M + 1))
        (by rw [Nat.zero_mul]; exact Nat.two_pow_pos n)
        ((hZ H X (0 * Q) n n M e hX le_rfl (by simp)).mono_bounds (by omega)
          (polyBound_mono hnm le_rfl)) (bU _).1
        (by have := (bU (0 * Q)).2; omega))
    /-- Step, propositional part: $G_v\Rightarrow R_v,G_{v+1}$ (the step law of the exact
    cover). -/
    have hS : ∀ v, ∀ hyps' : Set (Sequent V), DerivesEach hyps' (e + 12) _
        [[geC X (v * Q) n] ⟹ [rankIs Q n X v, geC X ((v + 1) * Q) n]] := fun v hyps' =>
      Law.step_of_abstract _ exactCoverStepLaw_valid (k := 4) (by decide) _
        (exactCoverStepLaw_subst (geC X (v * Q) n) (geC X ((v + 1) * Q) n))
        (bdd_vecCons (bG (v * Q)) <| bdd_vecCons (bG ((v + 1) * Q)) bdd_vecEmpty) (by omega)
        DerivesEach.nil
    /-- Step, structural part: a cut on $G_v$ with the line of the invariant. -/
    have hstep : ∀ v < 2 ^ n / Q + 1,
        DerivesEach (H ∪ {P | ∃ j ≤ v, P ∈ Inv j}) (e + 12) _ (Inv (v + 1)) := fun v hv =>
      DerivesEach.single (rankCover_cut (fun v => geC X (v * Q) n) (rankIs Q n X) v
        (L := carrySize m (M + 1) + 1 + (m + 1) * (2 * carrySize m (M + 1) + 4) + 1)
        (hline v v le_rfl (by omega)).head (hS v _).head
        ((rankCoverInv_bdd hX hnm Q (show v + 1 ≤ m + 1 by omega)).1.trans (by omega))
        (rankCoverInv_bdd hX hnm Q (show v + 1 ≤ m + 1 by omega)).2
        ((bG (v * Q)).1.trans (by omega)))
    /-- End: $G_K$ with $K=\lfloor2^n/Q\rfloor+1$ is the formula $\bot$ ($KQ>2^n$); it is cut
    out of the line of $\mathrm{Inv}_K$. -/
    have hlast : Derives (H ∪ {P | ∃ j ≤ 2 ^ n / Q + 1, P ∈ Inv j}) (e + 12) _
        ([] ⟹ (List.range (2 ^ n / Q + 1)).map (rankIs Q n X)) :=
      Derives.cut_le (Γ₁ := []) (Δ₁ := (List.range (2 ^ n / Q + 1)).map (rankIs Q n X))
        (Γ₂ := []) (Δ₂ := [])
        (L := carrySize m (M + 1) + 1 + (m + 1) * (2 * carrySize m (M + 1) + 4) + 1)
        (hline (2 ^ n / Q + 1) (2 ^ n / Q + 1) le_rfl (by omega)).head
        ((Derives.rank_not_geC_of_le
          (rank_two_pow_le_mul hQ (lt_irrefl (2 ^ n / Q + 1)))).mono_depth (by omega))
        (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _) (List.nil_subset _)
        (by
          have h := (rankCoverInv_bdd hX hnm Q (show 2 ^ n / Q + 1 ≤ m + 1 by omega)).1
          seq_arith)
        (by
          have h := (rankCoverInv_bdd hX hnm Q (show 2 ^ n / Q + 1 ≤ m + 1 by omega)).2
          seq_arith)
        ((bG ((2 ^ n / Q + 1) * Q)).1.trans (by omega))
    have hcover : Derives H (e + 12) _
        ([] ⟹ (List.range (2 ^ n / Q + 1)).map (rankIs Q n X)) :=
      ((DerivesEach.of_invariant Inv (2 ^ n / Q + 1) (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
        (DerivesEach.single hlast)).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (show 2 ^ n / Q + 1 ≤ m + 1 by omega)) _) _)).head
    /-- Exclusions ($j<i$): $R_i$ gives $G_i$, $R_j$ gives $\neg G_{j+1}$, and
    $G_i\Rightarrow G_{j+1}$ because $(j+1)Q\le iQ$. -/
    have hexcl : ∀ i < 2 ^ n / Q + 1, ∀ j < i,
        Derives H (e + 12) _ ([rankIs Q n X j, rankIs Q n X i] ⟹ []) := fun i _ j hj =>
      (Law.step_of_abstract _ rankExclLaw_valid (k := 4) (by decide) _
        (rankExclLaw_subst (geC X (j * Q) n) (geC X ((j + 1) * Q) n) (geC X (i * Q) n)
          (geC X ((i + 1) * Q) n))
        (bdd_vecCons (bG (j * Q)) <| bdd_vecCons (bG ((j + 1) * Q)) <|
          bdd_vecCons (bG (i * Q)) <| bdd_vecCons (bG ((i + 1) * Q)) bdd_vecEmpty) (by omega)
        (DerivesEach.single (hanti ((j + 1) * Q) (i * Q)
          (Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hj))))).head
    have fin := DerivesEach.oneHotSeqs_intro hcover hexcl
    exact fin
  case hf => poly_bdd

section UmodCase

variable {V : Type u}

/-- A disjunct of the reduction in its rank: from `⟹ r` conclude `u ⟹ r ∧ u`. -/
@[blueprint "aux:arithimpl-modo-umodcaseintrolaw"
  (statement := /-- The law $(\Rightarrow r)\vdash(u\Rightarrow r\wedge u)$ over two
    formulas. -/)]
def umodCaseIntroLaw (r u : Formula V) : Law V where
  hyps := [[] ⟹ [r]]
  concl := [[u] ⟹ [Formula.and [r, u]]]

/-- A disjunct of the reduction in another rank: from `r ⟹` conclude `r ∧ u ⟹ u'`. -/
@[blueprint "aux:arithimpl-modo-umodcaseelimlaw"
  (statement := /-- The law $(r\Rightarrow)\vdash(r\wedge u\Rightarrow u')$ over three
    formulas. -/)]
def umodCaseElimLaw (r u u' : Formula V) : Law V where
  hyps := [[r] ⟹ []]
  concl := [[Formula.and [r, u]] ⟹ [u']]

@[blueprint "aux:arithimpl-modo-umodcaseintrolaw-valid"
  (statement := /-- The law $(\Rightarrow r)\vdash(u\Rightarrow r\wedge u)$ is valid over two
    atoms. -/)]
theorem umodCaseIntroLaw_valid : (umodCaseIntroLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-umodcaseelimlaw-valid"
  (statement := /-- The law $(r\Rightarrow)\vdash(r\wedge u\Rightarrow u')$ is valid over
    three atoms. -/)]
theorem umodCaseElimLaw_valid :
    (umodCaseElimLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-umodcaseintrolaw-subst"
  (statement := /-- The law $(\Rightarrow r)\vdash(u\Rightarrow r\wedge u)$ at $r,u$ is the
    instance of the abstract law. -/)]
theorem umodCaseIntroLaw_subst (r u : Formula V) :
    (umodCaseIntroLaw (var 0) (var 1) : Law (Fin 2)).subst ![r, u] = umodCaseIntroLaw r u :=
  rfl

@[blueprint "aux:arithimpl-modo-umodcaseelimlaw-subst"
  (statement := /-- The law $(r\Rightarrow)\vdash(r\wedge u\Rightarrow u')$ at $r,u,u'$ is
    the instance of the abstract law. -/)]
theorem umodCaseElimLaw_subst (r u u' : Formula V) :
    (umodCaseElimLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![r, u, u'] =
      umodCaseElimLaw r u u' := rfl

end UmodCase

-- PLAN (carried out).
-- For `j < n`, `umodC Q n X j = ⋁_{i' < K} (rankIs i' ∧ (X - i' Q)_j)`. From the
-- hypothesis `⟹ rankIs i` and the exclusions of `rankOneHotLaw_derivable`, every
-- `rankIs i'`, `i' ≠ i`, is refuted. `⟸`: `Derives.or_intro_le` of the disjunct `i` (if
-- `i < K`; otherwise `rankIs i` is refutable, `geC` being `⊥`, and the hypothesis is
-- contradictory). `⟹`: `Derives.count_orL_range` / `orL_uniform`, the disjunct `i` by
-- `and`-elimination, the others refuted.
@[blueprint "lem:arith-mod-umodcase-derivable"
  (statement := /-- \emph{The reduction in a known rank, in PTK:} for $Q\ge1$, the law
    $(\Rightarrow\mathrm{rk}_{Q,n}(X)=i)\vdash[X]^n_Q\equiv_nX-\underline{iQ}$ is derivable
    with depth $e+14$ and size $c\,((n+\lfloor2^n/Q\rfloor+1)(M+1))^c$. -/)]
theorem umodCaseLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (Q n : ℕ) (X : BitSeq V)
    (i M e : ℕ), 1 ≤ Q → BitSeq.Bounded X n M e →
      (umodCaseLaw Q n X i).Derivable (e + 14)
        (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cO, hOne⟩ := rankOneHotLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} Q n X i M e hQ hX => ?main⟩
  case main =>
    obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
    have hO := hOne Q n X M e hQ hX
    rw [← hm] at hO ⊢
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
    have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
    /-- Notation: $R_{i'}=(\mathrm{rk}_{Q,n}(X)=i')$, $U_{i'}=X-\underline{i'Q}$; the bit $j<n$
    of $[X]^n_Q$ is $\bigvee_{i'}(R_{i'}\wedge(U_{i'})_j)$. The hypothesis of the law is
    $\Rightarrow R_i$. Depth $e+12$ (the exclusions of the ranks, as stated; the two small
    laws at atoms of depth $e+9$). -/
    let H : Set (Sequent V) := {H | H ∈ (umodCaseLaw Q n X i).hyps}
    have bR := fun i' => rank_rankIs_bdd hX hnm Q i'
    have bU := fun c => rank_usub_bounded hX hnm c
    have bC := fun j => size_depth_umodC_le (Q := Q)
      (hX.mono_bdd : BitSeq.Bounded X n (M + 1) (e + 1)) (Nat.succ_pos M) (Nat.succ_pos e) hnm
      hKm j
    have hr : Derives H (e + 14) (2 * carrySize m (M + 1) + 5) ([] ⟹ [rankIs Q n X i]) :=
      Derives.hyp_le (List.mem_singleton_self _) (by have := (bR i).2; seq_arith)
        (by have := (bR i).1; seq_arith)
    have hone : DerivesEach H (e + 14) _ (oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)) :=
      (hO.apply_nil rfl).mono_depth
    /-- A disjunct $R_{i'}\wedge(U_{i'})_j$ implies $(U_i)_j$: for $i'=i$ by conjunction
    elimination; for $i'\ne i$ the rank $i'$ is refuted by its exclusion with the rank
    $i$. -/
    have hdis : ∀ i' < 2 ^ n / Q + 1, i < 2 ^ n / Q + 1 → ∀ j < n, Derives H (e + 14) _
        ([Formula.and [rankIs Q n X i', usub X (BitSeq.ofNat (i' * Q)) j]] ⟹
          [usub X (BitSeq.ofNat (i * Q)) j]) := fun i' hi' hi j hj =>
      Derives.count_dichotomy (i' = i)
        (fun h => by
          rw [h]
          exact Derives.and_elim_le
            (As := [rankIs Q n X i, usub X (BitSeq.ofNat (i * Q)) j])
            (N := 2 * carrySize m (M + 1) + 4 + 12 * (M + 1 + 1) * m ^ 2 + 1) (by simp)
            (by have h1 := bR i; have h2 := bU (i * Q) j hj; bit_arith)
            (by have h1 := bR i; have h2 := bU (i * Q) j hj; bit_arith))
        (fun h => (Law.step_of_abstract _ umodCaseElimLaw_valid (k := 3) (by decide) _
          (umodCaseElimLaw_subst (rankIs Q n X i') (usub X (BitSeq.ofNat (i' * Q)) j)
            (usub X (BitSeq.ofNat (i * Q)) j))
          (M := 2 * carrySize m (M + 1) + 4 + 12 * (M + 1 + 1) * m ^ 2) (e := e + 9)
          (bdd_vecCons (bdd_mono (bR i')) <| bdd_vecCons (bdd_mono (bU (i' * Q) j hj)) <|
            bdd_vecCons (bdd_mono (bU (i * Q) j hj)) bdd_vecEmpty) (by omega)
          (DerivesEach.single (hone.oneHot_refute hr hi hi' h))).head)
    /-- $([X]^n_Q)_j\Rightarrow(U_i)_j$: disjunction left over the ranks. -/
    have hfwd : i < 2 ^ n / Q + 1 → ∀ j < n, Derives H (e + 14) _
        ([umodC Q n X j] ⟹ [usub X (BitSeq.ofNat (i * Q)) j]) := fun hi j hj => (by
      rw [rank_umodC_of_lt Q hj X]
      exact Derives.orL_uniform (Γ := []) (Δ := [usub X (BitSeq.ofNat (i * Q)) j])
        (m := m + 1) (N := indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2 + 1)
        (fun A hA => by
          obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hA
          exact hdis i' (List.mem_range.1 hi') hi j hj)
        (by rw [List.length_map, List.length_range]; omega)
        (by
          rw [← rank_umodC_of_lt Q hj X]
          have h1 := bC j
          have h2 := bU (i * Q) j hj
          seq_arith)
        (by
          rw [← rank_umodC_of_lt Q hj X]
          have h1 := bC j
          have h2 := bU (i * Q) j hj
          seq_arith))
    /-- $(U_i)_j\Rightarrow([X]^n_Q)_j$: the disjunct of the rank $i$, by the hypothesis
    $\Rightarrow R_i$, and disjunction right. -/
    have hbackw : i < 2 ^ n / Q + 1 → ∀ j < n, Derives H (e + 14) _
        ([usub X (BitSeq.ofNat (i * Q)) j] ⟹ [umodC Q n X j]) := fun hi j hj => (by
      rw [rank_umodC_of_lt Q hj X]
      exact (Law.step_of_abstract (hyps := H) (D := e + 14) _ umodCaseIntroLaw_valid (k := 3)
        (by decide) _
        (umodCaseIntroLaw_subst (rankIs Q n X i) (usub X (BitSeq.ofNat (i * Q)) j))
        (M := 2 * carrySize m (M + 1) + 4 + 12 * (M + 1 + 1) * m ^ 2) (e := e + 9)
        (bdd_vecCons (bdd_mono (bR i)) <| bdd_vecCons (bdd_mono (bU (i * Q) j hj))
          bdd_vecEmpty) (by omega)
        (DerivesEach.single hr)).head.cut_append_le
        (Γ₁ := [usub X (BitSeq.ofNat (i * Q)) j]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [Formula.or ((List.range (2 ^ n / Q + 1)).map fun i =>
          Formula.and [rankIs Q n X i, usub X (BitSeq.ofNat (i * Q)) j])])
        (Derives.or_intro_le (N := indUmodCSize m (M + 1))
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
          (by rw [← rank_umodC_of_lt Q hj X]; exact (bC j).2.trans (by omega))
          (by rw [← rank_umodC_of_lt Q hj X]; exact (bC j).1)))
    /-- A rank $i>\lfloor2^n/Q\rfloor$ is contradictory: $(X\ge_niQ)$ is the formula
    $\bot$. -/
    have hempty : ¬i < 2 ^ n / Q + 1 → Derives H (e + 14) _ ([] ⟹ []) := fun hi =>
      (hr.rank_left (bR i).1).ultConst_contra
        ((Derives.rank_not_geC_of_le (rank_two_pow_le_mul hQ hi)).mono_depth (by omega))
    have fin := DerivesEach.count_dichotomy (i < 2 ^ n / Q + 1)
      (fun hi => DerivesEach.eqSeqs (X := umodC Q n X) (Y := usub X (BitSeq.ofNat (i * Q)))
        (hyps := H) (d := e + 14) (n := n) fun j hj =>
          DerivesEach.iffSeqs (hfwd hi j hj) (hbackw hi j hj))
      (fun hi => DerivesEach.eqSeqs (X := umodC Q n X) (Y := usub X (BitSeq.ofNat (i * Q)))
        (hyps := H) (d := e + 14) (n := n) fun j hj =>
          DerivesEach.iffSeqs_of_empty (hempty hi)
            (M := indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2) (bdd_mono (bC j))
            (bdd_mono (bU (i * Q) j hj)))
    exact fin
  case hf => poly_bdd

/-! ### The calculus of congruences modulo `Q` -/

-- PLAN (carried out, with `DerivesEach.by_cases_oneHot`).
-- Flat case distinction over the rank (`DerivesEach.by_cases_range` with the cover of
-- `rankOneHotLaw_derivable`). A rank `i` with `i Q ≥ 2^(n-1)` is refuted: `X < 2^(n-1)` by
-- the hypothesis, so `⟹ X <ₙ i Q` (`ultConstLowLaw_derivable`; if `i Q ≥ 2^n` the formula
-- `geC X (i Q) n` is `⊥`). For a rank `i` with `i Q < 2^(n-1)`: `(i + 1) Q < 2^n` (from
-- `Q ≤ 2^(n-1)`), so both comparisons of the rank are `ult` formulas. With
-- `D := usub X (ofNat (i Q))`:
--  1. `umodC Q n X ≡ₙ D` (`umodCaseLaw_derivable`);
--  2. `uadd D (ofNat (i Q)) ≡ₙ X` and `carry D (ofNat (i Q)) n ⟺ borrow X (ofNat (i Q)) n`
--     (`usubAddLaw_derivable`); the borrow is false in the rank `i`, so there is no carry;
--  3. `ult (uadd D (ofNat (i Q))) (ofNat (Q + i Q)) n ⟺ ult D (ofNat Q) n`
--     (`ultAddConstLaw_derivable` with `a = Q`, `k = i Q`, `Q + i Q < 2^n`);
--  4. `ult X (ofNat ((i + 1) Q)) n` is true in the rank `i`; congruence of `ult` under 2 and
--     under 1 (`Derives.subst_congr` at formal bits), and `(i + 1) * Q = Q + i * Q`.
@[blueprint "lem:arith-mod-umodlt-derivable"
  (statement := /-- \emph{The remainder is below the modulus, in PTK:} for
    $1\le Q\le2^{n-1}$, the law $(X_{n-1}\Rightarrow)\vdash(\Rightarrow[X]^n_Q<_n\underline Q)$
    is derivable with depth $e+28$ and size $c\,((n+\lfloor2^n/Q\rfloor+1)(M+1))^c$. -/)]
theorem umodLtLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
    1 ≤ Q → 1 ≤ n → Q ≤ 2 ^ (n - 1) → BitSeq.Bounded X n M e →
      (umodLtLaw Q n X).Derivable (e + 28)
        (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cO, hOne⟩ := rankOneHotLaw_derivable.{u}
  obtain ⟨cC, hCase⟩ := umodCaseLaw_derivable.{u}
  obtain ⟨cS, hSub⟩ := usubAddLaw_derivable.{u}
  obtain ⟨cA, hAdd⟩ := ultAddConstLaw_derivable.{u}
  obtain ⟨cL, hLow⟩ := ultConstLowLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} Q n X M e hQ hn hQn hX => ?main⟩
  case main =>
    obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
    have hO := hOne Q n X M e hQ hX
    have hC : ∀ i, (umodCaseLaw Q n X i).Derivable (e + 14)
        (cC * ((m + 1) * (M + 1)) ^ cC) := fun i => by
      rw [hm]
      exact hCase Q n X i M e hQ hX
    rw [← hm] at hO ⊢
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
    have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
    /-- Flat case distinction over the rank $b$ of $X$. Notation in a case:
    $D=X-\underline{bQ}$. Depth $e+27$ (the translation by a constant at the operand $D$ of
    depth $e+9$, as stated). -/
    let H : Set (Sequent V) := {H | H ∈ (umodLtLaw Q n X).hyps}
    have bR := fun i => rank_rankIs_bdd hX hnm Q i
    have bU := fun c => rank_ult_bdd hX hnm c
    have bD := fun c => rank_usub_bounded hX hnm c
    have hX₁ : BitSeq.Bounded X n (M + 1) (e + 1) := hX.mono_bdd
    have bC := fun j => size_depth_umodC_le (Q := Q) hX₁ (Nat.succ_pos M) (Nat.succ_pos e)
      hnm hKm j
    have bGoal := rank_ult_bdd (X := umodC Q n X) (fun j _ => bC j) hnm Q
    have hone : DerivesEach H (e + 28) _ (oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)) :=
      (hO.apply_nil rfl).mono_depth
    have hcase : ∀ b < 2 ^ n / Q + 1,
        DerivesEach (insert ([] ⟹ [rankIs Q n X b]) H) (e + 28) _
          [[] ⟹ [ult (umodC Q n X) (BitSeq.ofNat Q) n]] := fun b _ => by
      /-- The hypothesis of the case, $\Rightarrow(\mathrm{rk}=b)$, gives
      $\Rightarrow(X\ge_nbQ)$ and $(X\ge_n(b+1)Q)\Rightarrow$. -/
      have hr : Derives (insert ([] ⟹ [rankIs Q n X b]) H) (e + 28)
          (2 * carrySize m (M + 1) + 5) ([] ⟹ [rankIs Q n X b]) :=
        Derives.hyp_le (Set.mem_insert _ _) (by have := (bR b).2; seq_arith)
          (by have := (bR b).1; seq_arith)
      have hG := hr.rank_left (bR b).1
      have hG1 := hr.rank_right (bR b).1
      have hz : DerivesEach (insert ([] ⟹ [rankIs Q n X b]) H) (e + 28) _
          (BitSeq.zeroSeqs X (n - 1) n) :=
        (DerivesEach.zeroSeqs_of_hyps (fun _ hP => Set.mem_insert_of_mem _ hP)
          (fun i _ hb => hX i hb)).mono_depth
      exact DerivesEach.count_dichotomy (b * Q < 2 ^ (n - 1))
        (fun hlt => by
          /-- A rank with $bQ<2^{n-1}$: then $(b+1)Q<2^n$, and both comparisons of the rank
          are comparisons with constants. -/
          have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := Nat.two_pow_pred_add_two_pow_pred hn
          have e1 : (b + 1) * Q = Q + b * Q := by rw [Nat.succ_mul, Nat.add_comm]
          have hbn : b * Q < 2 ^ n := by omega
          have hsum : Q + b * Q < 2 ^ n := by omega
          have hb1 : (b + 1) * Q < 2 ^ n := by omega
          have hu := hG.rank_not_ult_of_geC hbn (bU _).1
          have hu1 := hG1.rank_ult_of_not_geC hb1 (bU _).1
          rw [e1] at hu1
          /-- 1. $[X]^n_Q\equiv_nD$ (the reduction in the rank $b$). -/
          have h1 := (hC b).apply (r := 1) (D := e + 28) (by omega) (le_refl _)
            (DerivesEach.single hr)
          /-- 2. $D+\underline{bQ}\equiv_nX$, and the carry out of this sum is the borrow of
          $X-\underline{bQ}$, which is false in the rank $b$. -/
          have h2 := ((hSub X (BitSeq.ofNat (b * Q)) n (M + 1) (e + 1) hX₁
            (ultConst_bounded_ofNat (b * Q) n M e)).apply_nil
            (hyps := insert ([] ⟹ [rankIs Q n X b]) H) rfl).mono_bounds
            (show e + 1 + 23 ≤ e + 28 by omega) (polyBound_mono hnm le_rfl)
          have hcar := h2.right.iff_mp.ultConst_mt hu
          /-- 3. Translation by the constant $bQ$:
          $(D+\underline{bQ}<_n\underline{Q+bQ})\Leftrightarrow(D<_n\underline Q)$. -/
          have h3 := ((hAdd (usub X (BitSeq.ofNat (b * Q))) Q (b * Q) n _ _ hsum
            (bD (b * Q))).apply (r := 1) (D := e + 28) (by omega) (le_refl _)
            (DerivesEach.single hcar)).mono_bounds le_rfl
            (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)
          /-- 4. $X<_n\underline{(b+1)Q}$ is true in the rank $b$; congruence of the
          comparison under 2, then 3, then congruence under 1. -/
          have h4 := DerivesEach.rank_ult_congr (m := m)
            (M := M + 1 + 12 * (12 * (M + 1 + 1) * m ^ 2 + 1 + 1) * m ^ 2)
            (e := e + 1 + 8 + 1 + 7) (Q + b * Q) h2.left
            ((rank_uadd_bounded (bD (b * Q)) hnm (b * Q)).mono_bdd) hX.mono_bdd (by omega)
            (by omega) hnm (by omega)
          have hs1 := hu1.ultConst_mp h4.iff_mpr
          have hs2 := hs1.ultConst_mp h3.iff_mp
          have h5 := DerivesEach.rank_ult_congr (m := m)
            (M := indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2 + 1) (e := e + 1 + 10) Q h1
            (fun j _ => bdd_mono (bC j)) ((bD (b * Q)).mono_bdd) (by omega) (by omega) hnm
            (by omega)
          exact DerivesEach.single (hs2.ultConst_mp h5.iff_mpr))
        (fun hge => by
          /-- A rank with $bQ\ge2^{n-1}$ is contradictory: $X<_n\underline{bQ}$ by the bit
          length of $X$. -/
          exact DerivesEach.single ((Derives.rank_high_contra hG
            (fun h2 => (((hLow X (n - 1) (b * Q) n M e (not_lt.1 hge) h2 hX).apply (r := m)
              (by omega) (length_ultConstLowLaw_hyps X _ _ hnm) hz).mono_bounds le_rfl
              (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)).head)
            (bU _).1 (by omega)).ultConst_exfalso bGoal.1 (bGoal.2.trans (by omega))))
    have fin := DerivesEach.by_cases_oneHot (rankIs Q n X) hone hcase (Nat.succ_pos _)
      (show 2 ^ n / Q + 1 ≤ m + 1 by omega) (fun r _ => (bR r).1)
    exact fin
  case hf => poly_bdd

-- PLAN (carried out; changes: `⟹ G 0` by `ultConst_borrowZero_derives`, and
-- `usub X (ofNat 0) ≡ₙ X` bit by bit (`usubConstZero_derivesEach`, depth `e + 10`):
-- `usubAddLaw_derivable` at a constant has depth `e + 24`, more than the offset `16`).
-- The rank is `0`: `⟹ G 0` (`ultZeroLaw_derivable`) and `G 1 ⟹` (the hypothesis
-- `⟹ X <ₙ Q`; `Q < 2^n`, so `geC X Q n` is the negated comparison). `umodCaseLaw_derivable`
-- with `i = 0`: `umodC Q n X ≡ₙ usub X (ofNat 0)`; and `usub X (ofNat 0) ≡ₙ X`
-- (`usubAddLaw_derivable` and `uaddZeroLaw_derivable`: `(X - 0) + 0 ≡ X` and
-- `(X - 0) + 0 ≡ X - 0`).
@[blueprint "lem:arith-mod-umodid-derivable"
  (statement := /-- \emph{A number below the modulus is its remainder, in PTK:} for
    $1\le Q<2^n$, the law $(\Rightarrow X<_n\underline Q)\vdash[X]^n_Q\equiv_nX$ is derivable
    with depth $e+16$ and size $c\,((n+\lfloor2^n/Q\rfloor+1)(M+1))^c$. -/)]
theorem umodIdLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
    1 ≤ Q → Q < 2 ^ n → BitSeq.Bounded X n M e →
      (umodIdLaw Q n X).Derivable (e + 16)
        (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cC, hCase⟩ := umodCaseLaw_derivable.{u}
  obtain ⟨cZ, hZ⟩ := ultConst_borrowZero_derives.{u}
  obtain ⟨cD, hD⟩ := usubConstZero_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} Q n X M e hQ hQn hX => ?main⟩
  case main =>
    obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
    have hC := hCase Q n X 0 M e hQ hX
    rw [← hm] at hC ⊢
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
    /-- The rank of $X$ is $0$: $\Rightarrow(X\ge_n0)$ by the zero law of the order, and
    $(X\ge_nQ)\Rightarrow$ by the hypothesis $\Rightarrow(X<_n\underline Q)$. Then the
    reduction in the rank $0$ and $X-\underline0\equiv_nX$. Depth $e+14$. -/
    let H : Set (Sequent V) := {H | H ∈ (umodIdLaw Q n X).hyps}
    have bU := fun c => rank_ult_bdd hX hnm c
    have bR := rank_rankIs_bdd hX hnm Q 0
    have hlt : Derives H (e + 16) (carrySize m (M + 1) + 1)
        ([] ⟹ [ult X (BitSeq.ofNat Q) n]) :=
      Derives.hyp_le (List.mem_singleton_self _) (by have := (bU Q).2; seq_arith)
        (by have := (bU Q).1; seq_arith)
    have hG0 : Derives H (e + 16) _ ([] ⟹ [geC X (0 * Q) n]) :=
      Derives.rank_geC_of_not_ult (N := carrySize m (M + 1))
        (by rw [Nat.zero_mul]; exact Nat.two_pow_pos n)
        ((hZ H X (0 * Q) n n M e hX le_rfl (by simp)).mono_bounds (by omega)
          (polyBound_mono hnm le_rfl)) (bU _).1 (by have := (bU (0 * Q)).2; omega)
    have hG1 : Derives H (e + 16) _ ([geC X ((0 + 1) * Q) n] ⟹ []) := (by
      have e1 : (0 + 1) * Q = Q := by rw [Nat.zero_add, Nat.one_mul]
      rw [e1]
      exact Derives.rank_not_geC_of_ult (N := carrySize m (M + 1)) hQn hlt (bU Q).1
        (by have := (bU Q).2; omega))
    have hr : Derives H (e + 16) _ ([] ⟹ [rankIs Q n X 0]) :=
      Derives.rank_intro hG0 hG1 bR.1 (bR.2.trans (by omega))
    have h1 : DerivesEach H (e + 16) _
        (BitSeq.eqSeqs (umodC Q n X) (usub X (BitSeq.ofNat (0 * Q))) n) :=
      hC.apply (r := 1) (by omega) (le_refl _) (DerivesEach.single hr)
    have h2 : DerivesEach H (e + 16) _ (BitSeq.eqSeqs (usub X (BitSeq.ofNat (0 * Q))) X n) :=
      (hD H X (0 * Q) n M e hX (by simp)).mono_bounds (by omega) (polyBound_mono hnm le_rfl)
    have fin := h1.eqSeqs_trans h2
    exact fin
  case hf => poly_bdd

-- PLAN (carried out; change in step 3: `usub X' (ofNat (j Q + i Q)) ≡ₙ usub X (ofNat (j Q))`
-- is `usubAddConst_derivesEach` (depth `e + 19`, from the invariant of the translation by a
-- constant): the chain through `usubAddLaw_derivable` at the operand `X'` of depth `e + 8`
-- has depth `e + 31`, more than the offset `24`).
-- `X' := uadd X (ofNat (i Q))`; no carry out of `X + i Q` (`uaddHighLaw_derivable`
-- with `W = n - 1`: both operands have the bit `n - 1` false). Flat case distinction over
-- the rank `j` of `X` (ranks with `j Q ≥ 2^(n-1)` are refuted, `ultConstLowLaw_derivable`).
-- In a rank `j`:
--  1. the rank of `X'` is `i + j`: `ult X' (ofNat (j Q + i Q)) n ⟺ ult X (ofNat (j Q)) n`
--     (`ultAddConstLaw_derivable`; `j Q + i Q < 2^n`), and the same with `j + 1` if
--     `(j + 1) Q + i Q < 2^n`; otherwise `geC X' ((i + j + 1) Q) n` is the formula `⊥` and
--     there is nothing to prove. `(i + j) * Q = j * Q + i * Q` is a Lean equation between the
--     constants;
--  2. `umodC Q n X' ≡ₙ usub X' (ofNat ((i + j) Q))` and `umodC Q n X ≡ₙ usub X (ofNat (j Q))`
--     (`umodCaseLaw_derivable`);
--  3. `usub X' (ofNat ((i + j) Q)) ≡ₙ usub X (ofNat (j Q))`: both, added to
--     `ofNat ((i + j) Q)`, give `X'` (`usubAddLaw_derivable`; `ofNatAddLaw_derivable` for
--     `j Q + i Q`, `uaddAssocLaw_derivable`, `uaddCongr_derivesEach`), then
--     `uaddCancelLaw_derivable`.
@[blueprint "lem:arith-mod-umodaddmul-derivable"
  (statement := /-- \emph{Multiples of the modulus do not change the remainder, in PTK:} for
    $Q\ge1$ and $iQ<2^{n-1}$, the law
    $(X_{n-1}\Rightarrow)\vdash[X+\underline{iQ}]^n_Q\equiv_n[X]^n_Q$ is derivable with depth
    $e+24$ and size $c\,((n+\lfloor2^n/Q\rfloor+1)(M+1))^c$. -/)]
theorem umodAddMulLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (Q n : ℕ) (X : BitSeq V)
    (i M e : ℕ), 1 ≤ Q → 1 ≤ n → i * Q < 2 ^ (n - 1) → BitSeq.Bounded X n M e →
      (umodAddMulLaw Q n X i).Derivable (e + 24)
        (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cO, hOne⟩ := rankOneHotLaw_derivable.{u}
  obtain ⟨cC, hCase⟩ := umodCaseLaw_derivable.{u}
  obtain ⟨cA, hAdd⟩ := ultAddConstLaw_derivable.{u}
  obtain ⟨cL, hLow⟩ := ultConstLowLaw_derivable.{u}
  obtain ⟨cH, hHigh⟩ := uaddHighLaw_derivable.{u}
  obtain ⟨cT, hTr⟩ := usubAddConst_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} Q n X i M e hQ hn hiQ hX => ?main⟩
  case main =>
    obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
    have hO := hOne Q n X M e hQ hX
    have hC : ∀ (Z : BitSeq V) (j M' e' : ℕ), BitSeq.Bounded Z n M' e' →
        (umodCaseLaw Q n Z j).Derivable (e' + 14) (cC * ((m + 1) * (M' + 1)) ^ cC) :=
      fun Z j M' e' hZ => by
        rw [hm]
        exact hCase Q n Z j M' e' hQ hZ
    rw [← hm] at hO ⊢
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
    have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
    /-- Notation: $X'=X+\underline{iQ}$. Flat case distinction over the rank $b$ of $X$; in
    a case the rank of $X'$ is $i+b$. Depth $e+22$ (the reduction in a rank at the operand
    $X'$ of depth $e+8$, as stated). -/
    let H : Set (Sequent V) := {H | H ∈ (umodAddMulLaw Q n X i).hyps}
    have bR := fun j => rank_rankIs_bdd hX hnm Q j
    have bU := fun c => rank_ult_bdd hX hnm c
    have hX₁ : BitSeq.Bounded X n (M + 1) (e + 1) := hX.mono_bdd
    have bX' := rank_uadd_bounded hX hnm (i * Q)
    have bR' := fun j => rank_rankIs_bdd bX' hnm Q j
    have bU' := fun c => rank_ult_bdd bX' hnm c
    have bC := fun j => size_depth_umodC_le (Q := Q) hX₁ (Nat.succ_pos M) (Nat.succ_pos e)
      hnm hKm j
    have bC' := fun j => size_depth_umodC_le (Q := Q)
      (bX'.mono_bdd : BitSeq.Bounded (uadd X (BitSeq.ofNat (i * Q))) n
        (12 * (M + 1 + 1) * m ^ 2 + 1) (e + 1 + 7)) (Nat.succ_pos _) (by omega) hnm hKm j
    have hone : DerivesEach H (e + 24) _ (oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)) :=
      (hO.apply_nil rfl).mono_depth
    have hcase : ∀ b < 2 ^ n / Q + 1,
        DerivesEach (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
          (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat (i * Q)))) (umodC Q n X) n) :=
      fun b _ => by
        have hr : Derives (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24)
            (2 * carrySize m (M + 1) + 5) ([] ⟹ [rankIs Q n X b]) :=
          Derives.hyp_le (Set.mem_insert _ _) (by have := (bR b).2; seq_arith)
            (by have := (bR b).1; seq_arith)
        have hG := hr.rank_left (bR b).1
        have hG1 := hr.rank_right (bR b).1
        have hz : DerivesEach (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
            (BitSeq.zeroSeqs X (n - 1) n) :=
          (DerivesEach.zeroSeqs_of_hyps (fun _ hP => Set.mem_insert_of_mem _ hP)
            (fun i _ hb => hX i hb)).mono_depth
        exact DerivesEach.count_dichotomy (b * Q < 2 ^ (n - 1))
          (fun hlt => by
            have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n :=
              Nat.two_pow_pred_add_two_pow_pred hn
            have hbn : b * Q < 2 ^ n := by omega
            have hsum : b * Q + i * Q < 2 ^ n := by omega
            have e1 : (i + b) * Q = b * Q + i * Q := by rw [Nat.add_mul, Nat.add_comm]
            have hu := hG.rank_not_ult_of_geC hbn (bU _).1
            /-- No carry out of $X+\underline{iQ}$: both operands have the bit $n-1$
            false. -/
            have hzC : DerivesEach (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                (BitSeq.zeroSeqs (BitSeq.ofNat (i * Q) : BitSeq V) (n - 1) n) :=
              DerivesEach.zeroSeqs fun p hp1 _ =>
                (tallyVal_ofNat_false (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hiQ
                  (Nat.pow_le_pow_right (by norm_num) hp1)))).mono_depth
            have hhigh := ((hHigh X (BitSeq.ofNat (i * Q)) (n - 1) n (M + 1) (e + 1) hX₁
              (ultConst_bounded_ofNat (i * Q) n M e)).apply (r := 2 * m) (D := e + 24)
              (by omega) (length_uaddHighLaw_hyps _ _ _ hnm) (hz.append hzC)).mono_bounds
              le_rfl (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)
            have hcar : Derives (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                ([carry X (BitSeq.ofNat (i * Q)) n] ⟹ []) :=
              hhigh.right.zeroSeqs_bit (show n - 1 + 1 ≤ n by omega) (Nat.lt_succ_self n)
            /-- The rank of $X'$ is $i+b$. Lower comparison: translation by $iQ$ of
            $X<_n\underline{bQ}$, which is false in the rank $b$. -/
            have h3 := ((hAdd X (b * Q) (i * Q) n M e hsum hX).apply (r := 1) (D := e + 24)
              (by omega) (le_refl _) (DerivesEach.single hcar)).mono_bounds le_rfl
              (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)
            have hu' := h3.iff_mp.ultConst_mt hu
            have hG' : Derives (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                ([] ⟹ [geC (uadd X (BitSeq.ofNat (i * Q))) ((i + b) * Q) n]) := (by
              rw [e1]
              exact Derives.rank_geC_of_not_ult hsum hu' (bU' _).1
                (by have := (bU' (b * Q + i * Q)).2; omega))
            /-- Upper comparison: translation by $iQ$ of $X<_n\underline{(b+1)Q}$, which is
            true in the rank $b$; if $(i+b+1)Q\ge2^n$ the comparison is the formula
            $\bot$. -/
            have hG1' : Derives (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                ([geC (uadd X (BitSeq.ofNat (i * Q))) ((i + b + 1) * Q) n] ⟹ []) :=
              Derives.count_dichotomy ((i + b + 1) * Q < 2 ^ n)
                (fun h4 => by
                  have e2 : (i + b + 1) * Q = (b + 1) * Q + i * Q := by ring
                  have hb1 : (b + 1) * Q < 2 ^ n := by omega
                  have hsum' : (b + 1) * Q + i * Q < 2 ^ n := by omega
                  have hu1 := hG1.rank_ult_of_not_geC hb1 (bU _).1
                  have h3' := ((hAdd X ((b + 1) * Q) (i * Q) n M e hsum' hX).apply (r := 1)
                    (D := e + 24) (by omega) (le_refl _)
                    (DerivesEach.single hcar)).mono_bounds le_rfl
                    (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)
                  have hu1' := hu1.ultConst_mp h3'.iff_mpr
                  rw [e2]
                  exact Derives.rank_not_geC_of_ult hsum' hu1' (bU' _).1
                    (by have := (bU' ((b + 1) * Q + i * Q)).2; omega))
                (fun h4 => (Derives.rank_not_geC_of_le (not_lt.1 h4)).mono_depth (by omega))
            have hr' : Derives (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                ([] ⟹ [rankIs Q n (uadd X (BitSeq.ofNat (i * Q))) (i + b)]) :=
              Derives.rank_intro hG' hG1' (bR' (i + b)).1 ((bR' (i + b)).2.trans (by omega))
            /-- The two reductions in their ranks, and the translation of the difference by
            the constant $iQ$: $X'-\underline{(i+b)Q}\equiv_nX-\underline{bQ}$. -/
            have h5 : DerivesEach (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat (i * Q))))
                  (usub (uadd X (BitSeq.ofNat (i * Q))) (BitSeq.ofNat ((i + b) * Q))) n) :=
              (hC (uadd X (BitSeq.ofNat (i * Q))) (i + b) _ _ bX').apply (r := 1)
                (by omega) (le_refl _) (DerivesEach.single hr')
            have h6 := (hC X b M e hX).apply (r := 1) (D := e + 24) (by omega) (le_refl _)
              (DerivesEach.single hr)
            have h7 := (hTr (insert ([] ⟹ [rankIs Q n X b]) H) X (b * Q) (i * Q) n M e
              hX).mono_bounds (show e + 19 ≤ e + 24 by omega) (polyBound_mono hnm le_rfl)
            rw [e1] at h5
            exact h5.eqSeqs_trans (h7.eqSeqs_trans h6.eqSeqs_symm))
          (fun hge => by
            /-- A rank with $bQ\ge2^{n-1}$ is contradictory. -/
            have hemp := Derives.rank_high_contra hG
              (fun h2 => (((hLow X (n - 1) (b * Q) n M e (not_lt.1 hge) h2 hX).apply (r := m)
                (by omega) (length_ultConstLowLaw_hyps X _ _ hnm) hz).mono_bounds le_rfl
                (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)).head)
              (bU _).1 (by omega)
            exact DerivesEach.eqSeqs (X := umodC Q n (uadd X (BitSeq.ofNat (i * Q))))
              (Y := umodC Q n X) (n := n) fun j _ =>
                DerivesEach.iffSeqs_of_empty hemp
                  (M := indUmodCSize m (12 * (M + 1 + 1) * m ^ 2 + 1) +
                    indUmodCSize m (M + 1))
                  (bdd_mono (bC' j)) (bdd_mono (bC j)))
    have fin := DerivesEach.by_cases_oneHot (rankIs Q n X) hone hcase (Nat.succ_pos _)
      (show 2 ^ n / Q + 1 ≤ m + 1 by omega) (fun r _ => (bR r).1)
    exact fin
  case hf => poly_bdd

section UmodAdd

variable {V : Type u}

/-- One step downwards for a difference without borrow out: if the bit `y` of the constant and
the bit `x` of the number are false and there is no borrow into the next position (`c`), there
is no borrow into this position (`b`), and the bit `x ⊕ y ⊕ b` of the difference is false. -/
@[blueprint "aux:arithimpl-modo-usubdownlaw"
  (statement := /-- The law $c\Leftrightarrow\mathrm{maj}(\neg x,y,b),\ (y\Rightarrow),\
    (x\Rightarrow),\ (c\Rightarrow)\vdash(b\Rightarrow),\ (x\oplus y\oplus b\Rightarrow)$ over
    four formulas ($x,y$: the bits of the number and of the constant at a position; $b,c$:
    the borrows into this and into the next position). -/)]
def usubDownLaw (x y b c : Formula V) : Law V where
  hyps := Formula.iffSeqs c (maj3 (neg x) y b) ++ [[y] ⟹ [], [x] ⟹ [], [c] ⟹ []]
  concl := [[b] ⟹ [], [xor3 x y b] ⟹ []]

@[blueprint "aux:arithimpl-modo-usubdownlaw-valid"
  (statement := /-- The law of one step downwards for a difference is valid over four
    atoms. -/)]
theorem usubDownLaw_valid :
    (usubDownLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modo-usubdownlaw-subst"
  (statement := /-- The law of one step downwards for a difference at $x,y,b,c$ is the
    instance of the abstract law. -/)]
theorem usubDownLaw_subst (x y b c : Formula V) :
    (usubDownLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![x, y, b, c] =
      usubDownLaw x y b c := rfl

-- HINT: [B] the shape of `length_uaddZeroLaw_hyps` in `AddLawsUnsigned.lean`,
-- HINT: `theorem length_uaddZeroLaw_hyps (X Z : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
-- HINT:   (uaddZeroLaw X Z n).hyps.length ≤ m := by
-- HINT:   simp only [uaddZeroLaw, BitSeq.length_zeroSeqs]
-- HINT:   omega`,
-- HINT: with `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) :
-- HINT:   (BitSeq.zeroSeqs X a b).length = b - a`. Here the law is `umodAddMulLaw Q n X i`, whose
-- HINT: hypotheses are the list `BitSeq.zeroSeqs X (n - 1) n`, of length `n - (n - 1) ≤ 1`.
@[blueprint "aux:arithimpl-modo-length-umodaddmul-hyps"
  (statement := /-- The law "multiples of the modulus do not change the remainder" has at
    most one hypothesis sequent. -/)]
theorem length_umodAddMulLaw_hyps (Q n : ℕ) (X : BitSeq V) (i : ℕ) :
    (umodAddMulLaw Q n X i).hyps.length ≤ 1 := by
  simp only [umodAddMulLaw, BitSeq.length_zeroSeqs]
  omega

end UmodAdd

-- PLAN (carried out, with `DerivesEach.by_cases_oneHot₂`; change in step 4: the bits `n - 2`,
-- `n - 1` of `X₀ ≡ₙ X - i Q` are refuted directly, by two steps of the borrow recurrence
-- downwards from the false borrow out (`usubDownLaw`); `umodLtLaw` and `ultConstHighLaw` are
-- not used, and no distinction of the ranks `0` is needed).
-- Flat case distinction over the ranks `(i, i')` of `X` and `Y`
-- (`DerivesEach.by_cases_range₂` with the two covers; ranks with `i Q ≥ 2^(n-2)` are
-- refuted). In a case, with `X₀ := umodC Q n X`, `Y₀ := umodC Q n Y`:
--  1. `uadd X₀ (ofNat (i Q)) ≡ₙ X`, `uadd Y₀ (ofNat (i' Q)) ≡ₙ Y` (`umodCaseLaw_derivable`,
--     `usubAddLaw_derivable`);
--  2. `uadd X Y ≡ₙ uadd (uadd X₀ Y₀) (ofNat ((i + i') Q))` (`uaddCongr_derivesEach`,
--     `uaddInterchangeLaw_derivable`, `ofNatAddLaw_derivable`);
--  3. `umodC Q n (uadd X Y) ≡ₙ umodC Q n (uadd (uadd X₀ Y₀) (ofNat ((i + i') Q)))`
--     (congruence of `umodC` in its operand: `Derives.subst_congr` at formal bits);
--  4. `umodAddMulLaw_derivable` at the operand `uadd X₀ Y₀` with the multiple `(i + i') Q`:
--     `(i + i') Q < 2^(n-1)`, and `uadd X₀ Y₀` has the bit `n - 1` false: `X₀, Y₀ < Q`
--     (`umodLtLaw_derivable`) hence without bits from `⌈log₂ Q⌉` on
--     (`ultConstHighLaw_derivable`), and `⌈log₂ Q⌉ + 1 ≤ n - 1` when some rank `i ≥ 1` exists
--     below `2^(n-2)`; if both ranks are `0`, `X₀ ≡ X`, `Y₀ ≡ Y` and 3 suffices
--     (alternatively bound `X₀`, `Y₀` by the bit length of `X`, `Y` through 1 and
--     `uaddHighCancelLaw_derivable`).
-- Depth: `umodAddMulLaw_derivable` at an operand of depth `e + 17`.
@[blueprint "lem:arith-mod-umodadd-derivable"
  (statement := /-- \emph{Addition modulo the constant, in PTK:} for $Q\ge1$ and $n\ge2$, the
    law $(X_i\Rightarrow),(Y_i\Rightarrow)\ (n-2\le i<n)\vdash
    [X+Y]^n_Q\equiv_n\bigl[[X]^n_Q+[Y]^n_Q\bigr]^n_Q$ is derivable with depth $e+44$ and size
    $c\,((n+\lfloor2^n/Q\rfloor+1)(M+1))^c$. -/)]
theorem umodAddLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (Q n : ℕ) (X Y : BitSeq V) (M e : ℕ),
    1 ≤ Q → 2 ≤ n → BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      (umodAddLaw Q n X Y).Derivable (e + 44)
        (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cO, hOne⟩ := rankOneHotLaw_derivable.{u}
  obtain ⟨cC, hCase⟩ := umodCaseLaw_derivable.{u}
  obtain ⟨cS, hSub⟩ := usubAddLaw_derivable.{u}
  obtain ⟨cL, hLow⟩ := ultConstLowLaw_derivable.{u}
  obtain ⟨cH, hHigh⟩ := uaddHighLaw_derivable.{u}
  obtain ⟨cG, hCongr⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨cI, hInter⟩ := uaddInterchangeLaw_derivable.{u}
  obtain ⟨cN, hNat⟩ := ofNatAddLaw_derivable.{u}
  obtain ⟨cM, hMul⟩ := umodAddMulLaw_derivable.{u}
  obtain ⟨cR, hR⟩ := ultConst_borrowRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} Q n X Y M e hQ hn hX hY => ?main⟩
  case main =>
    obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
    have hOX := hOne Q n X M e hQ hX
    have hOY := hOne Q n Y M e hQ hY
    have hC : ∀ (Z : BitSeq V) (j : ℕ), BitSeq.Bounded Z n M e →
        (umodCaseLaw Q n Z j).Derivable (e + 14) (cC * ((m + 1) * (M + 1)) ^ cC) :=
      fun Z j hZ => by
        rw [hm]
        exact hCase Q n Z j M e hQ hZ
    have hMu : ∀ (Z : BitSeq V) (j M' e' : ℕ), j * Q < 2 ^ (n - 1) → BitSeq.Bounded Z n M' e' →
        (umodAddMulLaw Q n Z j).Derivable (e' + 24) (cM * ((m + 1) * (M' + 1)) ^ cM) :=
      fun Z j M' e' hj hZ => by
        rw [hm]
        exact hMul Q n Z j M' e' hQ (by omega) hj hZ
    rw [← hm] at hOX hOY ⊢
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
    have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
    have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n :=
      Nat.two_pow_pred_add_two_pow_pred (by omega)
    have h2n' : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
      have h := Nat.two_pow_pred_add_two_pow_pred (w := n - 1) (by omega)
      rwa [show n - 1 - 1 = n - 2 by omega] at h
    /-- Flat case distinction over the ranks $(b,b')$ of $X$ and $Y$. Notation in a case:
    $X_0=[X]^n_Q$, $Y_0=[Y]^n_Q$, $Z=X_0+Y_0$. Depth $e+43$ (the interchange law at operands
    of depth $e+11$; "multiples of the modulus" at the operand $Z$ of depth $e+18$, as
    stated: $e+42$). -/
    let H : Set (Sequent V) := {H | H ∈ (umodAddLaw Q n X Y).hyps}
    /-- Bounds of sums and of constants at the horizon $m$; congruence of the sum with sizes
    at the horizon $m$. -/
    have bAdd : ∀ {A B : BitSeq V} {M' e' : ℕ}, BitSeq.Bounded A n M' e' →
        BitSeq.Bounded B n M' e' →
        BitSeq.Bounded (uadd A B) n (12 * (M' + 1) * m ^ 2) (e' + 7) := fun hA hB =>
      (bounded_uadd hA hB).mono le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm 2))
        le_rfl
    have bConst : ∀ (c M' e' : ℕ), 1 ≤ M' → 1 ≤ e' →
        BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n M' e' := fun c M' e' h1 h2 i _ =>
      bdd_mono (tallyVal_ofNat_bdd c i)
    have hCg : ∀ (hyps' : Set (Sequent V)) (A A' B B' : BitSeq V) (M' e' : ℕ) {s₁ s₂ : ℕ},
        BitSeq.Bounded A n M' e' → BitSeq.Bounded A' n M' e' → BitSeq.Bounded B n M' e' →
        BitSeq.Bounded B' n M' e' → e' + 15 ≤ e + 44 →
        DerivesEach hyps' (e + 44) s₁ (BitSeq.eqSeqs A A' n) →
        DerivesEach hyps' (e + 44) s₂ (BitSeq.eqSeqs B B' n) →
        DerivesEach hyps' (e + 44) (4 * m * (s₁ + s₂) + cG * ((m + 1) * (M' + 1)) ^ cG)
          (BitSeq.eqSeqs (uadd A B) (uadd A' B') n) :=
      fun hyps' A A' B B' M' e' s₁ s₂ hA hA' hB hB' hd h₁ h₂ =>
        (hCongr hyps' A A' B B' n M' e' (e + 44) s₁ s₂ hA hA' hB hB' hd h₁ h₂).mono_bounds
          le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hnm))
            (polyBound_mono hnm le_rfl))
    /-- One step downwards: without a borrow into the position $i+1$ of $Z-\underline c$, with
    $Z_i$ false and the bit $i$ of $c$ equal to $0$, there is no borrow into $i$ and the bit
    $i$ of the difference is false. -/
    have hdown : ∀ (hyps' : Set (Sequent V)) (Z : BitSeq V) (c i : ℕ), BitSeq.Bounded Z n M e →
        i < n → c.testBit i = false → ∀ {s₁ s₂ : ℕ},
        Derives hyps' (e + 44) s₁ ([Z i] ⟹ []) →
        Derives hyps' (e + 44) s₂ ([borrow Z (BitSeq.ofNat c) (i + 1)] ⟹ []) →
        DerivesEach hyps' (e + 44) _
          [[borrow Z (BitSeq.ofNat c) i] ⟹ [], [usub Z (BitSeq.ofNat c) i] ⟹ []] :=
      fun hyps' Z c i hZ hi hb s₁ s₂ hx hβ => by
        have hZ₁ : BitSeq.Bounded Z n (M + 1) (e + 1) := hZ.mono_bdd
        have hc₁ := ultConst_bounded_ofNat (V := V) c n M e
        exact Law.step_of_abstract _ usubDownLaw_valid (k := 6) (by decide) _
          (usubDownLaw_subst (Z i) ((BitSeq.ofNat c : BitSeq V) i)
            (borrow Z (BitSeq.ofNat c) i) (borrow Z (BitSeq.ofNat c) (i + 1)))
          (M := M + 1 + carrySize m (M + 1 + 1)) (e := e + 1 + 4)
          (fun v => ⟨(ultZeroStep_atoms hZ₁ hc₁ hi v).1.trans
            (Nat.add_le_add_left (rank_carrySize_mono hnm _) _),
            (ultZeroStep_atoms hZ₁ hc₁ hi v).2⟩)
          (by omega)
          (((hR hyps' Z (BitSeq.ofNat c) n M e i hZ hc₁ hi).mono_bounds (by omega)
            (polyBound_mono hnm le_rfl)).append
            (DerivesEach.cons (tallyVal_ofNat_false hb).mono_depth
              (DerivesEach.cons hx (DerivesEach.single hβ))))
    /-- A rank $b$ of $Z\in\{X,Y\}$ with $bQ\ge2^{n-2}$ is contradictory (bit length). -/
    have hrefute : ∀ (hyps' : Set (Sequent V)) (Z : BitSeq V) (b : ℕ),
        BitSeq.Bounded Z n M e → ∀ {s₁ s₂ : ℕ},
        Derives hyps' (e + 44) s₁ ([] ⟹ [rankIs Q n Z b]) →
        DerivesEach hyps' (e + 44) s₂ (BitSeq.zeroSeqs Z (n - 2) n) →
        ¬b * Q < 2 ^ (n - 2) → Derives hyps' (e + 44) _ ([] ⟹ []) :=
      fun hyps' Z b hZ s₁ s₂ hr hz hge =>
        Derives.rank_high_contra (hr.rank_left (rank_rankIs_bdd hZ hnm Q b).1)
          (fun h2 => (((hLow Z (n - 2) (b * Q) n M e (not_lt.1 hge) h2 hZ).apply (r := m)
            (by omega) (length_ultConstLowLaw_hyps Z _ _ hnm) hz).mono_bounds le_rfl
            (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)).head)
          (rank_ult_bdd hZ hnm _).1 (by omega)
    /-- One operand $Z\in\{X,Y\}$ in a rank $b$ with $bQ<2^{n-2}$, with $Z_0=[Z]^n_Q$:
    $Z_0+\underline{bQ}\equiv_nZ$ (the reduction in the rank, $(Z-\underline{bQ})+
    \underline{bQ}\equiv_nZ$, congruence of the sum), and the bits $n-2,n-1$ of $Z_0$ are
    false (two steps downwards from the false borrow out of $Z-\underline{bQ}$). -/
    have hside : ∀ (hyps' : Set (Sequent V)) (Z : BitSeq V) (b : ℕ), BitSeq.Bounded Z n M e →
        ∀ {s₁ s₂ : ℕ}, Derives hyps' (e + 44) s₁ ([] ⟹ [rankIs Q n Z b]) →
        DerivesEach hyps' (e + 44) s₂ (BitSeq.zeroSeqs Z (n - 2) n) → b * Q < 2 ^ (n - 2) →
        DerivesEach hyps' (e + 44) _
            (BitSeq.eqSeqs (uadd (umodC Q n Z) (BitSeq.ofNat (b * Q))) Z n) ∧
          DerivesEach hyps' (e + 44) _ (BitSeq.zeroSeqs (umodC Q n Z) (n - 2) n) :=
      fun hyps' Z b hZ s₁ s₂ hr hz hb => by
        have hZ₁ : BitSeq.Bounded Z n (M + 1) (e + 1) := hZ.mono_bdd
        have hbn : b * Q < 2 ^ n := by omega
        have bZ₀ : BitSeq.Bounded (umodC Q n Z) n (indUmodCSize m (M + 1)) (e + 1 + 10) :=
          fun j _ => size_depth_umodC_le (Q := Q) hZ₁ (Nat.succ_pos M) (Nat.succ_pos e) hnm
            hKm j
        have bD := rank_usub_bounded hZ hnm (b * Q)
        have hG := hr.rank_left (rank_rankIs_bdd hZ hnm Q b).1
        have hu := hG.rank_not_ult_of_geC hbn (rank_ult_bdd hZ hnm _).1
        have h1 : DerivesEach hyps' (e + 44) _
            (BitSeq.eqSeqs (umodC Q n Z) (usub Z (BitSeq.ofNat (b * Q))) n) :=
          (hC Z b hZ).apply (r := 1) (by omega) (le_refl _) (DerivesEach.single hr)
        have h2 := ((hSub Z (BitSeq.ofNat (b * Q)) n (M + 1) (e + 1) hZ₁
          (ultConst_bounded_ofNat (b * Q) n M e)).apply_nil (hyps := hyps') rfl).mono_bounds
          (show e + 1 + 23 ≤ e + 44 by omega) (polyBound_mono hnm le_rfl)
        have bc := bConst (b * Q) (indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2 + 1)
          (e + 1 + 10) (by omega) (by omega)
        have h3 := (hCg hyps' (umodC Q n Z) (usub Z (BitSeq.ofNat (b * Q)))
          (BitSeq.ofNat (b * Q)) (BitSeq.ofNat (b * Q))
          (indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2 + 1) (e + 1 + 10) bZ₀.mono_bdd
          bD.mono_bdd bc bc (by omega) h1
          (DerivesEach.eqSeqs_refl bc).mono_depth).eqSeqs_trans h2.left
        have hbit : ∀ p, n - 2 ≤ p → (b * Q).testBit p = false := fun p hp =>
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb
            (Nat.pow_le_pow_right (by norm_num) hp))
        have hβ1 : Derives hyps' (e + 44) _
            ([borrow Z (BitSeq.ofNat (b * Q)) (n - 1 + 1)] ⟹ []) := (by
          rw [show n - 1 + 1 = n by omega]
          exact hu)
        have d1 := hdown hyps' Z (b * Q) (n - 1) hZ (by omega) (hbit _ (by omega))
          (hz.zeroSeqs_bit (by omega) (by omega)) hβ1
        have hβ2 : Derives hyps' (e + 44) _
            ([borrow Z (BitSeq.ofNat (b * Q)) (n - 2 + 1)] ⟹ []) := (by
          rw [show n - 2 + 1 = n - 1 by omega]
          exact d1.head)
        have d2 := hdown hyps' Z (b * Q) (n - 2) hZ (by omega) (hbit _ le_rfl)
          (hz.zeroSeqs_bit le_rfl (by omega)) hβ2
        have hDz : DerivesEach hyps' (e + 44) _
            (BitSeq.zeroSeqs (usub Z (BitSeq.ofNat (b * Q))) (n - 2) n) :=
          DerivesEach.zeroSeqs fun p hp1 hp2 => Derives.count_dichotomy (p = n - 1)
            (fun h => by
              rw [h]
              exact d1.tail.head)
            (fun h => by
              rw [show p = n - 2 by omega]
              exact d2.tail.head)
        exact ⟨h3, h1.zeroSeqs_of_eqSeqs_zeroSeqs hDz⟩
    have bRX := fun j => rank_rankIs_bdd hX hnm Q j
    have bRY := fun j => rank_rankIs_bdd hY hnm Q j
    have bX₀ : BitSeq.Bounded (umodC Q n X) n (indUmodCSize m (M + 1)) (e + 1 + 10) :=
      fun j _ => size_depth_umodC_le (Q := Q) (hX.mono_bdd : BitSeq.Bounded X n (M + 1) (e + 1))
        (Nat.succ_pos M) (Nat.succ_pos e) hnm hKm j
    have bY₀ : BitSeq.Bounded (umodC Q n Y) n (indUmodCSize m (M + 1)) (e + 1 + 10) :=
      fun j _ => size_depth_umodC_le (Q := Q) (hY.mono_bdd : BitSeq.Bounded Y n (M + 1) (e + 1))
        (Nat.succ_pos M) (Nat.succ_pos e) hnm hKm j
    have bZ := bAdd bX₀ bY₀
    have bXY := bAdd hX hY
    have bL := fun j => size_depth_umodC_le (Q := Q)
      (bXY.mono_bdd : BitSeq.Bounded (uadd X Y) n (12 * (M + 1) * m ^ 2 + 1) (e + 7 + 1))
      (Nat.succ_pos _) (Nat.succ_pos _) hnm hKm j
    have bRt := fun j => size_depth_umodC_le (Q := Q)
      (bZ.mono_bdd : BitSeq.Bounded (uadd (umodC Q n X) (umodC Q n Y)) n
        (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 1) (e + 1 + 10 + 7))
      (Nat.succ_pos _) (by omega) hnm hKm j
    have honeX : DerivesEach H (e + 44) _ (oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)) :=
      (hOX.apply_nil rfl).mono_depth
    have honeY : DerivesEach H (e + 44) _ (oneHotSeqs (rankIs Q n Y) (2 ^ n / Q + 1)) :=
      (hOY.apply_nil rfl).mono_depth
    have hcase : ∀ b < 2 ^ n / Q + 1, ∀ b' < 2 ^ n / Q + 1,
        DerivesEach (insert ([] ⟹ [rankIs Q n Y b']) (insert ([] ⟹ [rankIs Q n X b]) H))
          (e + 44) _
          (BitSeq.eqSeqs (umodC Q n (uadd X Y))
            (umodC Q n (uadd (umodC Q n X) (umodC Q n Y))) n) := fun b _ b' _ => by
      let H'' : Set (Sequent V) :=
        insert ([] ⟹ [rankIs Q n Y b']) (insert ([] ⟹ [rankIs Q n X b]) H)
      have hrX : Derives H'' (e + 44) (2 * carrySize m (M + 1) + 5) ([] ⟹ [rankIs Q n X b]) :=
        Derives.hyp_le (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          (by have := (bRX b).2; seq_arith) (by have := (bRX b).1; seq_arith)
      have hrY : Derives H'' (e + 44) (2 * carrySize m (M + 1) + 5)
          ([] ⟹ [rankIs Q n Y b']) :=
        Derives.hyp_le (Set.mem_insert _ _) (by have := (bRY b').2; seq_arith)
          (by have := (bRY b').1; seq_arith)
      have hzX : DerivesEach H'' (e + 44) _ (BitSeq.zeroSeqs X (n - 2) n) :=
        (DerivesEach.zeroSeqs_of_hyps
          (fun _ hP => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (List.mem_append_left _ hP))) (fun i _ hb => hX i hb)).mono_depth
      have hzY : DerivesEach H'' (e + 44) _ (BitSeq.zeroSeqs Y (n - 2) n) :=
        (DerivesEach.zeroSeqs_of_hyps
          (fun _ hP => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (List.mem_append_right _ hP))) (fun i _ hb => hY i hb)).mono_depth
      exact DerivesEach.count_dichotomy (b * Q < 2 ^ (n - 2) ∧ b' * Q < 2 ^ (n - 2))
        (fun hbb => by
          obtain ⟨hb, hb'⟩ := hbb
          obtain ⟨hX3, hX0z⟩ := hside H'' X b hX hrX hzX hb
          obtain ⟨hY3, hY0z⟩ := hside H'' Y b' hY hrY hzY hb'
          have e3 : (b + b') * Q = b * Q + b' * Q := Nat.add_mul _ _ _
          have hjj : (b + b') * Q < 2 ^ (n - 1) := by omega
          /-- 2. $X+Y\equiv_n(X_0+\underline{bQ})+(Y_0+\underline{b'Q})\equiv_n
          Z+(\underline{bQ}+\underline{b'Q})\equiv_nZ+\underline{bQ+b'Q}$: congruence,
          interchange, addition of constants. -/
          have t1 := hCg H'' X (uadd (umodC Q n X) (BitSeq.ofNat (b * Q))) Y
            (uadd (umodC Q n Y) (BitSeq.ofNat (b' * Q)))
            (M + 12 * (indUmodCSize m (M + 1) + 1 + 1) * m ^ 2) (e + 1 + 10 + 1 + 7)
            hX.mono_bdd (rank_uadd_bounded bX₀ hnm (b * Q)).mono_bdd hY.mono_bdd
            (rank_uadd_bounded bY₀ hnm (b' * Q)).mono_bdd (by omega) hX3.eqSeqs_symm
            hY3.eqSeqs_symm
          have t2 := ((hInter (umodC Q n X) (BitSeq.ofNat (b * Q)) (umodC Q n Y)
            (BitSeq.ofNat (b' * Q)) n (indUmodCSize m (M + 1) + 1) (e + 1 + 10) bX₀.mono_bdd
            (bConst _ _ _ (by omega) (by omega)) bY₀.mono_bdd
            (bConst _ _ _ (by omega) (by omega))).apply_nil (hyps := H'') rfl).mono_bounds
            (show e + 1 + 10 + 32 ≤ e + 44 by omega) (polyBound_mono hnm le_rfl)
          have t3c := (((hNat V (b * Q) (b' * Q) n).apply_nil (hyps := H'')
            rfl).left).mono_bounds (show 10 ≤ e + 44 by omega)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hnm 1) _))
          have bcc := bAdd (bConst (b * Q) 1 1 le_rfl le_rfl) (bConst (b' * Q) 1 1 le_rfl le_rfl)
          have t3 := hCg H'' (uadd (umodC Q n X) (umodC Q n Y))
            (uadd (umodC Q n X) (umodC Q n Y))
            (uadd (BitSeq.ofNat (b * Q)) (BitSeq.ofNat (b' * Q)))
            (BitSeq.ofNat (b * Q + b' * Q))
            (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 12 * (1 + 1) * m ^ 2 + 1)
            (e + 1 + 10 + 7) bZ.mono_bdd bZ.mono_bdd bcc.mono_bdd
            (bConst _ _ _ (by omega) (by omega)) (by omega)
            (DerivesEach.eqSeqs_refl (bZ.mono_bdd : BitSeq.Bounded
              (uadd (umodC Q n X) (umodC Q n Y)) n
              (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 12 * (1 + 1) * m ^ 2 + 1)
              (e + 1 + 10 + 7))).mono_depth t3c
          have tsum := t1.eqSeqs_trans (t2.eqSeqs_trans t3)
          /-- 3. Congruence of the reduction in its operand. -/
          have h3 := DerivesEach.umodC_congr Q (n' := n) (m := m)
            (M := 12 * (M + 1) * m ^ 2 +
              12 * (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 1 + 1) * m ^ 2)
            (e := e + 1 + 10 + 7 + 1 + 7) tsum bXY.mono_bdd
            (rank_uadd_bounded bZ hnm (b * Q + b' * Q)).mono_bdd hnm hKm (by omega)
          /-- 4. The multiple $(b+b')Q$ does not change the remainder of $Z$: the bit $n-1$
          of $Z$ is false because the bits $n-2,n-1$ of $X_0,Y_0$ are. -/
          have hZz : DerivesEach H'' (e + 44) _
              (BitSeq.zeroSeqs (uadd (umodC Q n X) (umodC Q n Y)) (n - 1) n) :=
            ((((hHigh (umodC Q n X) (umodC Q n Y) (n - 2) n _ _ bX₀ bY₀).apply (r := 2 * m)
              (by omega) (length_uaddHighLaw_hyps _ _ _ hnm)
              (hX0z.append hY0z)).mono_bounds le_rfl
              (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)).left).zeroSeqs_mono
              (by omega) le_rfl
          have h4 : DerivesEach H'' (e + 44) _
              (BitSeq.eqSeqs
                (umodC Q n (uadd (uadd (umodC Q n X) (umodC Q n Y))
                  (BitSeq.ofNat ((b + b') * Q))))
                (umodC Q n (uadd (umodC Q n X) (umodC Q n Y))) n) :=
            (hMu (uadd (umodC Q n X) (umodC Q n Y)) (b + b') _ _ hjj bZ).apply (r := 1)
              (by omega) (length_umodAddMulLaw_hyps Q n _ _) hZz
          rw [e3] at h4
          exact h3.eqSeqs_trans h4)
        (fun hbb => by
          /-- A rank with $bQ\ge2^{n-2}$ or $b'Q\ge2^{n-2}$ is contradictory. -/
          have hemp := Derives.count_dichotomy (b * Q < 2 ^ (n - 2))
            (fun hb => hrefute H'' Y b' hY hrY hzY fun hb' => hbb ⟨hb, hb'⟩)
            (fun hb => hrefute H'' X b hX hrX hzX hb)
          exact DerivesEach.eqSeqs (X := umodC Q n (uadd X Y))
            (Y := umodC Q n (uadd (umodC Q n X) (umodC Q n Y))) (n := n) fun j _ =>
              DerivesEach.iffSeqs_of_empty hemp
                (M := indUmodCSize m (12 * (M + 1) * m ^ 2 + 1) +
                  indUmodCSize m (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 1))
                (bdd_mono (bL j)) (bdd_mono (bRt j)))
    have fin := DerivesEach.by_cases_oneHot₂ (rankIs Q n X) (rankIs Q n Y) honeX honeY hcase
      (Nat.succ_pos _) (Nat.succ_pos _) (show 2 ^ n / Q + 1 ≤ m + 1 by omega)
      (show 2 ^ n / Q + 1 ≤ m + 1 by omega) (fun r _ => (bRX r).1) (fun r _ => (bRY r).1)
    exact fin
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
