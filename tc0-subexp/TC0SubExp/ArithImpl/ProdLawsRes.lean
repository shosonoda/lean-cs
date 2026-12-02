import TC0SubExp.ArithImpl.ModLaws
import TC0SubExp.ArithImpl.ProdSem
import TC0SubExp.ArithImpl.ProdLawDefs
import TC0SubExp.ArithImpl.LawCalcInd

/-!
# The iterated-multiplication family: the product of residues

Theorem module (`ProdLawsRes` ← `ModLaws`, `LawCalcInd`): the derivability of the three laws
of `TC0SubExp.ArithImpl.ProdLawDefs` about the residue of the product modulo one prime. Every
law is tested for validity on all assignments for small parameters in
`TC0SubExp.ArithImpl.ProdTest` (and `prodResConsLaw` is rejected for a composite modulus and
without its hypotheses). The toolkit is
`TC0SubExp.ArithImpl.LawCalcInd`.

No multiplication of the package occurs here: the laws speak of indicator families (formulas
`ρ r`, `r < q`, of size `≤ M` and depth `≤ e`). A law is derivable with depth `e + K` and size
`c · ((q + m + 1)(M + 1))^c`, `m` the number of families.

1. `prodResNilLaw_derivable`: the empty product (closed formulas);
2. `prodResOneHotLaw_derivable`: the residue of the product is an indicator family, for
   arbitrary families;
3. `prodResConsLaw_derivable`: **the recurrence at the level of residues**, including zero
   residues (Bonet–Pitassi–Raz, Lemma 7.37 with Claim 7.38, for one more factor; the text of
   Bonet–Pitassi–Raz does not treat the residue `0`).

## The method: the state of the product modulo `q`

The family `prodRes q ρs` depends on the families `ρs` only through two things: the zero flag
`Z = zeroFlag ρs` and the number of true formulas of the logarithm list `Λ = logList q ρs`.
A *state* is a truth value `z` of `Z` and an exact count `v` of `Λ`; in a state the family
`prodRes q ρs` is decided as the indicator family of

`prodResVal q z v` `=` `0` if `z`, and `expTab q (v mod (q - 1))` otherwise

(`prodRes_decSeq_derives`: the zero flag for the residue `0`; `modIsValLaw_derivable` and a
conjunction of two decided formulas for the residues `r ≠ 0`). The three laws follow:

* the empty product is in the state `(⊥, 0)`, and `prodResVal q ⊥ 0 = 1`;
* *exactly one residue*: flat case distinction over the count `v` of `Λ`
  (`DerivesEach.pres_by_cases_count`, with the cover `exactCoverLaw_derivable`) and a case
  distinction on the formula `Z` (`DerivesEach.pres_by_cases_decSeq`); in each of the
  `2 (|Λ| + 1)` states the family is decided as an indicator family
  (`DerivesEach.oneHotSeqs_of_decSeq`);
* *the recurrence*: in addition a flat case distinction over the residue `b` of the new
  factor (`DerivesEach.by_cases_oneHot_decSeq`). In a case `(b, v, z)`
  (`prodResCons_decSeq_derivesEach`) the longer list is in the state
  `(b = 0 ∨ z, v + dlog q b)` (`Derives.decSeq_or_cons`, `Derives.count_thr_range_decSeq` for
  the logarithm block of the new factor), the product `mulInd q (prodRes q ρs) ρ` is decided
  as the indicator family of `prodResVal q z v · b mod q` (`Derives.decSeq_mulInd`), and the
  two values agree (`prodResVal_cons`, a fact about natural numbers).

The old families `ρs` are arbitrary: only the new factor has to be an indicator family.
The derivations have depth `e + 9`.

## Holes

The lemmas with a `-- HINT:` comment were proved by the fill pipeline: the facts
about the constants (`prodResVal_zero_iff`, `prodResVal_iff`, `prodResVal_cons`,
`prodResCons_countP`) and four bounds (`prodResLog_mem_bdd`, `prodResLog_length_le`,
`prodResMod_bdd`, `prodResAnd_atoms`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### The residue selected by a state -/

/-- The residue selected by a state of the product modulo `q`: `0` if the zero flag `z` is
set, and the power `expTab q (v mod (q - 1))` of the primitive root for the logarithm sum `v`
otherwise. -/
@[blueprint "aux:arithimpl-pres-val"
  (statement := /-- For a modulus $q$, a truth value $z$ (the zero flag) and $v\in\mathbb N$
    (the logarithm sum), the \emph{residue selected by the state} $(z,v)$ is
    $a_q(z,v):=0$ if $z$ holds, and $a_q(z,v):=\exp_q(v\bmod(q-1))$ otherwise. -/)]
def prodResVal (q : ℕ) (z : Prop) [Decidable z] (v : ℕ) : ℕ :=
  if z then 0 else CRT.expTab q (v % (q - 1))

@[blueprint "aux:arithimpl-pres-val-lt"
  (statement := /-- For $q\ge1$: $a_q(z,v)<q$. -/)]
theorem prodResVal_lt {q : ℕ} (hq : 0 < q) (z : Prop) [Decidable z] (v : ℕ) :
    prodResVal q z v < q := by
  unfold prodResVal
  split_ifs
  · exact hq
  · exact CRT.expTab_lt hq _

@[blueprint "aux:arithimpl-pres-val-nil"
  (statement := /-- For $q\ge2$: $a_q(\bot,0)=1$ (the state of the empty product). -/)]
theorem prodResVal_nil {q : ℕ} (hq : 2 ≤ q) : prodResVal q False 0 = 1 := by
  rw [prodResVal, ite_eq_right not_false, Nat.zero_mod, CRT.expTab_zero hq]

-- HINT: [C] a fact about natural numbers; no derivation occurs. `prodResVal q z v` is by
-- HINT: definition `if z then 0 else CRT.expTab q (v % (q - 1))`: unfold it and distinguish the
-- HINT: two cases of `z` (`by_cases hz : z`, then rewrite the `if` with
-- HINT: `ite_eq_left (h : c) : (if c then t else e) = t` resp.
-- HINT: `ite_eq_right (h : ¬c) : (if c then t else e) = e`; `if_pos` and `if_neg` are deprecated).
-- HINT: If `z` holds both sides hold. If `z` fails the right-hand side fails,
-- HINT: because the table of powers has no entry `0`:
-- HINT: `CRT.expTab_pos {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < CRT.expTab q k`
-- HINT: (after `have h := CRT.expTab_pos hq (v % (q - 1))` the equation `0 = CRT.expTab q _` is
-- HINT: refuted by `omega`).
@[blueprint "aux:arithimpl-pres-val-zero-iff"
  (statement := /-- For a prime $q$: the zero flag $z$ holds iff $a_q(z,v)=0$ (a power of
    the primitive root is not $0$). -/)]
theorem prodResVal_zero_iff {q : ℕ} (hq : q.Prime) (z : Prop) [Decidable z] (v : ℕ) :
    z ↔ 0 = prodResVal q z v := by
  by_cases hz : z
  · rw [prodResVal, ite_eq_left hz]
    exact ⟨fun _ => rfl, fun _ => hz⟩
  · rw [prodResVal, ite_eq_right hz]
    constructor
    · exact fun h => absurd h hz
    · intro h
      have hpos := CRT.expTab_pos hq (v % (q - 1))
      omega

-- HINT: [C] a fact about natural numbers; no derivation occurs. `prodResVal q z v` is by
-- HINT: definition `if z then 0 else CRT.expTab q (v % (q - 1))`. Two cases of `z`; the `if` is
-- HINT: rewritten with `ite_eq_left (h : c) : (if c then t else e) = t` resp.
-- HINT: `ite_eq_right (h : ¬c) : (if c then t else e) = e`.
-- HINT: If `z` holds: the left-hand side fails (its first conjunct), and the right-hand side
-- HINT: is `r = 0`, which fails by `hr0`. If `z` fails: the right-hand side is
-- HINT: `r = CRT.expTab q (v % (q - 1))`, and the two directions are the two halves of "the
-- HINT: logarithm table is the inverse of the table of powers":
-- HINT: `CRT.expTab_dlog {q r : ℕ} (hq : q.Prime) (hr0 : 0 < r) (hrq : r < q) :
-- HINT:   CRT.expTab q (CRT.dlog q r) = r` (from left to right: rewrite with the equation
-- HINT: `v % (q - 1) = CRT.dlog q r`; `0 < r` is `Nat.pos_of_ne_zero hr0`), and
-- HINT: `CRT.dlog_expTab {q k : ℕ} (hq : q.Prime) (hk : k < q - 1) :
-- HINT:   CRT.dlog q (CRT.expTab q k) = k` (from right to left, at `k = v % (q - 1)`, which is
-- HINT: below `q - 1` by `Nat.mod_lt _ h` with `h : 0 < q - 1` from `hq.two_le : 2 ≤ q`).
@[blueprint "aux:arithimpl-pres-val-iff"
  (statement := /-- For a prime $q$ and $0<r<q$: the zero flag fails and
    $v\bmod(q-1)=\log_q(r)$ iff $r=a_q(z,v)$ (the table of powers is read backwards). -/)]
theorem prodResVal_iff {q r : ℕ} (hq : q.Prime) (z : Prop) [Decidable z] (v : ℕ) (hr : r < q)
    (hr0 : r ≠ 0) : (¬z ∧ v % (q - 1) = CRT.dlog q r) ↔ r = prodResVal q z v := by
  by_cases hz : z
  · rw [prodResVal, ite_eq_left hz]
    exact iff_of_false (fun h => h.1 hz) (fun h => hr0 h)
  · rw [prodResVal, ite_eq_right hz]
    constructor
    · rintro ⟨-, hv⟩
      rw [hv]
      exact (CRT.expTab_dlog hq (Nat.pos_of_ne_zero hr0) hr).symm
    · intro h
      refine ⟨hz, ?_⟩
      rw [h]
      exact (CRT.dlog_expTab hq (Nat.mod_lt _ (by have := hq.two_le; omega))).symm

-- HINT: [C] a fact about natural numbers; no derivation occurs: the state of the product
-- HINT: with one more factor of residue `b`. `prodResVal q z v` is by definition
-- HINT: `if z then 0 else CRT.expTab q (v % (q - 1))` (on the left with the proposition
-- HINT: `0 = b ∨ z` in place of `z`). The `if`s are rewritten with
-- HINT: `ite_eq_left (h : c) : (if c then t else e) = t` and
-- HINT: `ite_eq_right (h : ¬c) : (if c then t else e) = e`. Three cases.
-- HINT: (1) `z` holds: the left-hand side is `0` (the condition holds by `Or.inr hz`), the
-- HINT: right-hand side is `0 * b % q = 0` (`Nat.zero_mul`, `Nat.zero_mod`).
-- HINT: (2) `z` fails and `b = 0`: the left-hand side is `0` (the condition holds by
-- HINT: `Or.inl rfl` after `subst`), the right-hand side is `_ * 0 % q = 0` (`Nat.mul_zero`,
-- HINT: `Nat.zero_mod`).
-- HINT: (3) `z` fails and `b ≠ 0`: `0 = b ∨ z` fails, so the claim is
-- HINT: `CRT.expTab q ((v + CRT.dlog q b) % (q - 1)) = CRT.expTab q (v % (q - 1)) * b % q`.
-- HINT: Remove both reductions modulo `q - 1` with `CRT.expTab_mod {q : ℕ} (hq : q.Prime)
-- HINT:   (a : ℕ) : CRT.expTab q (a % (q - 1)) = CRT.expTab q a`, split the sum with
-- HINT: `CRT.expTab_add (q a b : ℕ) : CRT.expTab q (a + b) = CRT.expTab q a * CRT.expTab q b % q`,
-- HINT: and use `CRT.expTab_dlog {q r : ℕ} (hq : q.Prime) (hr0 : 0 < r) (hrq : r < q) :
-- HINT:   CRT.expTab q (CRT.dlog q r) = r` at `r = b` (`0 < b` from `b ≠ 0`, `b < q` is `hb`).
@[blueprint "aux:arithimpl-pres-val-cons"
  (statement := /-- \emph{The state of the product with one more factor.} For a prime $q$ and
    a residue $b<q$: $a_q(b=0\vee z,\ v+\log_q(b))=a_q(z,v)\cdot b\bmod q$. (If $z$ or $b=0$
    both sides are $0$; otherwise $\exp_q(v+\log_q(b))=\exp_q(v)\,b\bmod q$.) -/)]
theorem prodResVal_cons {q b : ℕ} (hq : q.Prime) (z : Prop) [Decidable z] (v : ℕ) (hb : b < q) :
    prodResVal q (0 = b ∨ z) (v + CRT.dlog q b) = prodResVal q z v * b % q := by
  by_cases hz : z
  · rw [prodResVal, ite_eq_left (Or.inr hz), prodResVal, ite_eq_left hz]
    simp
  · by_cases hb0 : b = 0
    · subst hb0
      rw [prodResVal, ite_eq_left (Or.inl rfl), prodResVal, ite_eq_right hz]
      simp
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      rw [prodResVal, ite_eq_right (fun h => h.elim (fun h => hb0 h.symm) hz),
        prodResVal, ite_eq_right hz]
      rw [CRT.expTab_mod hq, CRT.expTab_mod hq, CRT.expTab_add, CRT.expTab_dlog hq hbpos hb]

-- HINT: [C] a fact about natural numbers; no derivation occurs. The count of an initial
-- HINT: segment is `countP_range_succ_le (n d : ℕ) :
-- HINT:   (List.range n).countP (fun a => decide (a + 1 ≤ d)) = min n d` (in `ProdSem.lean`,
-- HINT: imported): rewrite with it at `n = q - 2`, `d = CRT.dlog q b`. The minimum is the second
-- HINT: argument because of
-- HINT: `CRT.dlog_lt {q : ℕ} (hq : 2 ≤ q) (r : ℕ) : CRT.dlog q r < q - 1`
-- HINT: (`have h := CRT.dlog_lt hq b`, then `omega`, which understands `min` and `q - 2`).
@[blueprint "aux:arithimpl-pres-cons-countp"
  (statement := /-- For $q\ge2$ and every $b$: among $a=0,\dots,q-3$ exactly $\log_q(b)$
    satisfy $a+1\le\log_q(b)$ (the number of true formulas of the logarithm block of an
    indicator family of $b$; $\log_q(b)\le q-2$). -/)]
theorem prodResCons_countP {q : ℕ} (hq : 2 ≤ q) (b : ℕ) :
    (List.range (q - 2)).countP (fun a => decide (a + 1 ≤ CRT.dlog q b)) = CRT.dlog q b := by
  rw [countP_range_succ_le]
  have h := CRT.dlog_lt hq b
  omega

/-! ### (ii) Sizes and depths -/

section Bounds

variable {V : Type u}

@[blueprint "aux:arithimpl-pres-zero-list-bdd"
  (statement := /-- For $q\ge1$ and at most $n$ families with members of size $\le M$ and
    depth $\le e$: the list $\rho^{(1)}_0,\dots,\rho^{(m)}_0$ of the members of index $0$ has
    total size $\le nM$ and depth $\le e$. -/)]
theorem prodResZero_list_bdd {q : ℕ} (hq : 0 < q) {ρs : List (ℕ → Formula V)} {n M e : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hl : ρs.length ≤ n) :
    sizeList (ρs.map fun ρ => ρ 0) ≤ n * M ∧ depthList (ρs.map fun ρ => ρ 0) ≤ e :=
  exactCover_list_bdd
    (fun A hA => by
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hA
      exact h ρ hρ 0 hq)
    (by rwa [List.length_map])

@[blueprint "aux:arithimpl-pres-zero-bdd"
  (statement := /-- For $q\ge1$ and at most $n$ families with members of size $\le M$ and
    depth $\le e$: the zero flag has size $\le nM+1$ and depth $\le e+1$. -/)]
theorem prodResZero_bdd {q : ℕ} (hq : 0 < q) {ρs : List (ℕ → Formula V)} {n M e : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hl : ρs.length ≤ n) :
    (zeroFlag ρs).size ≤ n * M + 1 ∧ (zeroFlag ρs).depth ≤ e + 1 := by
  have h1 := prodResZero_list_bdd hq h hl
  rw [zeroFlag, size_thr, depth_thr]
  omega

-- HINT: [B] a bound for every member of a list; the template is `depthList_logList_le` in
-- HINT: `ProdSem.lean` (imported):
-- HINT: `depthList_logList_le {q : ℕ} {ρs : List (ℕ → Formula V)} {e : ℕ}
-- HINT:   (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).depth ≤ e) : depthList (logList q ρs) ≤ e + 1`.
-- HINT: Its proof takes a member `A` with `hA : A ∈ logList q ρs` and unfolds the membership by
-- HINT: `simp only [logList, logBlock, List.mem_flatMap, List.mem_map, List.mem_range] at hA`,
-- HINT: which leaves `∃ ρ ∈ ρs, ∃ a < q - 2, geInd q (CRT.dlog q) ρ (a + 1) = A`
-- HINT: (`obtain ⟨ρ, hρ, a, -, rfl⟩ := hA`). Here the same is done after `intro A hA`, and
-- HINT: both bounds of the member `geInd q (CRT.dlog q) ρ (a + 1)` are needed:
-- HINT: `indSize_geInd_le {ρ : ℕ → Formula V} {k M : ℕ} (h : ∀ r < k, (ρ r).size ≤ M)
-- HINT:   (f : ℕ → ℕ) (a : ℕ) : (geInd k f ρ a).size ≤ k * M + 1` and
-- HINT: `depth_geInd_le {ρ : ℕ → Formula V} {k e : ℕ} (h : ∀ r < k, (ρ r).depth ≤ e)
-- HINT:   (f : ℕ → ℕ) (a : ℕ) : (geInd k f ρ a).depth ≤ e + 1`,
-- HINT: with the hypotheses `fun r hr => (h ρ hρ r hr).1` and `fun r hr => (h ρ hρ r hr).2`.
-- HINT: What differs from the template: the size `q * M + 1` has to be relaxed to `n * M + 1`
-- HINT: (`Nat.mul_le_mul_right M hqn : q * M ≤ n * M`, then `omega`).
@[blueprint "aux:arithimpl-pres-log-mem-bdd"
  (statement := /-- For $q\le n$ and families with members of size $\le M$ and depth $\le e$:
    every formula of the logarithm list has size $\le nM+1$ and depth $\le e+1$. -/)]
theorem prodResLog_mem_bdd {q : ℕ} {ρs : List (ℕ → Formula V)} {n M e : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hqn : q ≤ n) :
    ∀ A ∈ logList q ρs, A.size ≤ n * M + 1 ∧ A.depth ≤ e + 1 := by
  intro A hA
  simp only [logList, logBlock, List.mem_flatMap, List.mem_map, List.mem_range] at hA
  obtain ⟨ρ, hρ, a, -, rfl⟩ := hA
  have h1 := indSize_geInd_le (fun r hr => (h ρ hρ r hr).1) (CRT.dlog q) (a + 1)
  have h2 := depth_geInd_le (fun r hr => (h ρ hρ r hr).2) (CRT.dlog q) (a + 1)
  have h3 : q * M ≤ n * M := Nat.mul_le_mul_right M hqn
  exact ⟨by omega, by omega⟩

-- HINT: [B] the length of a list; the template is `length_logList` in `ProdSize.lean` (not
-- HINT: imported here):
-- HINT: `length_logList (q : ℕ) (ρs : List (ℕ → Formula V)) :
-- HINT:   (logList q ρs).length = ρs.length * (q - 2)`,
-- HINT: proved by induction on `ρs` (`nil`: `simp [logList]`; `cons ρ ρs ih`: with
-- HINT: `have e : logList q (ρ :: ρs) = logBlock q ρ ++ logList q ρs := rfl`, then
-- HINT: `List.length_append`, the length `q - 2` of a block (`simp [logBlock]` proves
-- HINT: `(logBlock q ρ).length = q - 2`), `ih`, `List.length_cons`, `Nat.succ_mul`, `omega`).
-- HINT: Here either repeat that induction for the equality and then relax, or use the bound
-- HINT: for a `flatMap` (in `LawCalcInd.lean`, imported; `logList q ρs` is
-- HINT: `ρs.flatMap (logBlock q)` by definition):
-- HINT: `length_flatMap_le (l : List ι) (f : ι → List α) {B : ℕ}
-- HINT:   (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B`
-- HINT: at `B = n` (a block has `q - 2 ≤ q ≤ n` formulas).
-- HINT: Count: `ρs.length * (q - 2) ≤ n * n` by `Nat.mul_le_mul hl _`.
@[blueprint "aux:arithimpl-pres-log-length"
  (statement := /-- The logarithm list of at most $n$ families modulo $q\le n$ has at most
    $n^2$ formulas. -/)]
theorem prodResLog_length_le {q : ℕ} (ρs : List (ℕ → Formula V)) {n : ℕ} (hqn : q ≤ n)
    (hl : ρs.length ≤ n) : (logList q ρs).length ≤ n * n := by
  have hblock : ∀ x ∈ ρs, (logBlock q x).length ≤ n := by
    intro ρ _
    have h1 : (logBlock q ρ).length = q - 2 := by simp [logBlock]
    omega
  have h := length_flatMap_le ρs (logBlock q) hblock
  have h2 : ρs.length * n ≤ n * n := Nat.mul_le_mul hl (le_refl n)
  calc (logList q ρs).length = (ρs.flatMap (logBlock q)).length := rfl
    _ ≤ ρs.length * n := h
    _ ≤ n * n := h2

-- HINT: [A] same shape as `prodResZero_bdd` above: the bound of the underlying list, then the
-- HINT: size and the depth of the formula built on it, finished by `omega`. Here the list is
-- HINT: the logarithm list and the formula is `modIs`; nothing is unfolded, the two facts are
-- HINT: `size_modIs_le (q r : ℕ) (As : List (Formula V)) :
-- HINT:   (modIs q r As).size ≤ (As.length + 1) * (2 * sizeList As + 5) + 1` and
-- HINT: `depth_modIs_le (q r : ℕ) (As : List (Formula V)) :
-- HINT:   (modIs q r As).depth ≤ depthList As + 4`
-- HINT: (both in `ModSem.lean`, imported), at the modulus `q - 1`, `r = k`, `As = logList q ρs`.
-- HINT: The bounds of the list: `have hlen := prodResLog_length_le ρs hqn hl` (the length is
-- HINT: `≤ n * n`) and
-- HINT: `exactCover_list_bdd {As : List (Formula V)} {n M e : ℕ}
-- HINT:   (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) :
-- HINT:   sizeList As ≤ n * M ∧ depthList As ≤ e` (in `SumLawsCount.lean`, imported) applied to
-- HINT: `prodResLog_mem_bdd h hqn` and `hlen`: the total size is `≤ n * n * (n * M + 1)` and the
-- HINT: depth `≤ e + 1`. What differs from the template: the size is a product, so `omega`
-- HINT: needs the product of the two bounds as a fact,
-- HINT: `Nat.mul_le_mul (_ : As.length + 1 ≤ n * n + 1) (_ : 2 * sizeList As + 5 ≤
-- HINT:   2 * (n * n * (n * M + 1)) + 5)` (each factor by `omega`).
@[blueprint "aux:arithimpl-pres-mod-bdd"
  (statement := /-- For at most $n$ families modulo $q\le n$ with members of size $\le M$ and
    depth $\le e$ and logarithm list $\Lambda$: the formulas $\mathrm{Mod}_{q-1,k}(\Lambda)$
    have size $\le(n^2+1)(2n^2(nM+1)+5)+1$ and depth $\le e+5$. -/)]
theorem prodResMod_bdd {q : ℕ} {ρs : List (ℕ → Formula V)} {n M e : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hqn : q ≤ n)
    (hl : ρs.length ≤ n) (k : ℕ) :
    (modIs (q - 1) k (logList q ρs)).size ≤
        (n * n + 1) * (2 * (n * n * (n * M + 1)) + 5) + 1 ∧
      (modIs (q - 1) k (logList q ρs)).depth ≤ e + 5 := by
  have hlen := prodResLog_length_le ρs hqn hl
  have hmem := prodResLog_mem_bdd h hqn
  have hbdd := exactCover_list_bdd hmem hlen
  have hsize := size_modIs_le (q - 1) k (logList q ρs)
  have hdepth := depth_modIs_le (q - 1) k (logList q ρs)
  refine ⟨?_, ?_⟩
  · have h1 : (logList q ρs).length + 1 ≤ n * n + 1 := by omega
    have h2 : 2 * sizeList (logList q ρs) + 5 ≤ 2 * (n * n * (n * M + 1)) + 5 := by
      have := hbdd.1
      omega
    calc (modIs (q - 1) k (logList q ρs)).size
        ≤ ((logList q ρs).length + 1) * (2 * sizeList (logList q ρs) + 5) + 1 := hsize
      _ ≤ (n * n + 1) * (2 * (n * n * (n * M + 1)) + 5) + 1 := by
          exact Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1
  · have := hbdd.2
    omega

-- HINT: [B] the common bound of the formulas of a vector; the template is `exactCover_atoms`
-- HINT: in `SumLawsCount.lean` (imported):
-- HINT: `exactCover_atoms (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n)
-- HINT:   (u u' : ℕ) : ∀ w, (![thr u As, thr u' As] w).size ≤ n * M + 1 ∧
-- HINT:     (![thr u As, thr u' As] w).depth ≤ e + 1 :=
-- HINT:   bdd_vecCons (exactCover_thr_bdd hAs hn u) <|
-- HINT:     bdd_vecCons (exactCover_thr_bdd hAs hn u') bdd_vecEmpty`
-- HINT: (one `bdd_vecCons` per entry of the vector, closed by `bdd_vecEmpty`; the lemmas are
-- HINT: `bdd_vecCons (hA : A.size ≤ M ∧ A.depth ≤ e)
-- HINT:   (hu : ∀ v, (u v).size ≤ M ∧ (u v).depth ≤ e) :
-- HINT:   ∀ v, (Matrix.vecCons A u v).size ≤ M ∧ (Matrix.vecCons A u v).depth ≤ e` and
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) (hM : M ≤ M' := by omega)
-- HINT:   (he : e ≤ e' := by omega) : A.size ≤ M' ∧ A.depth ≤ e'`).
-- HINT: What differs: the two entries have different bounds,
-- HINT: `prodResZero_bdd hq h hl` (size `≤ n * M + 1`, depth `≤ e + 1`) and
-- HINT: `prodResMod_bdd h hqn hl k` (size `≤ (n * n + 1) * (2 * (n * n * (n * M + 1)) + 5) + 1`,
-- HINT: depth `≤ e + 5`), so each is relaxed with `bdd_mono` to the common bound, which is the
-- HINT: sum of the two sizes (the default arguments `by omega` of `bdd_mono` suffice).
@[blueprint "aux:arithimpl-pres-and-atoms"
  (statement := /-- For $1\le q\le n$ and at most $n$ families with members of size $\le M$
    and depth $\le e$, with zero flag $Z$ and logarithm list $\Lambda$: the two formulas $Z$,
    $\mathrm{Mod}_{q-1,k}(\Lambda)$ (the atoms of $\pi_r=\neg Z\wedge\mathrm{Mod}$) have size
    $\le nM+1+(n^2+1)(2n^2(nM+1)+5)+1$ and depth $\le e+5$. -/)]
theorem prodResAnd_atoms {q : ℕ} (hq : 0 < q) {ρs : List (ℕ → Formula V)} {n M e : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hqn : q ≤ n)
    (hl : ρs.length ≤ n) (k : ℕ) :
    ∀ w, (![zeroFlag ρs, modIs (q - 1) k (logList q ρs)] w).size ≤
        n * M + 1 + ((n * n + 1) * (2 * (n * n * (n * M + 1)) + 5) + 1) ∧
      (![zeroFlag ρs, modIs (q - 1) k (logList q ρs)] w).depth ≤ e + 5 := by
  have hZ := prodResZero_bdd hq h hl
  have hM := prodResMod_bdd h hqn hl k
  have h1 : ∀ w, (![zeroFlag ρs, modIs (q - 1) k (logList q ρs)] w).size ≤
      n * M + 1 + ((n * n + 1) * (2 * (n * n * (n * M + 1)) + 5) + 1) ∧
      (![zeroFlag ρs, modIs (q - 1) k (logList q ρs)] w).depth ≤ e + 5 :=
    bdd_vecCons (bdd_mono hZ (by omega) (by omega))
      (bdd_vecCons (bdd_mono hM (by omega) (by omega)) bdd_vecEmpty)
  exact h1

end Bounds

/-! ### Case distinctions that hand over a decided state -/

section General

variable {V : Type u}

-- GENERAL: (suggested name `DerivesEach.by_cases_decSeq`) the companion of
-- `DerivesEach.by_cases_oneHot_decSeq` for one formula: the two cases are one case with a
-- truth value `z`, and the case gets the decided state.
@[blueprint "aux:arithimpl-pres-by-cases-decseq"
  (statement := /-- \emph{Case distinction on a formula, with the decided state.} Let $A$ be
    a formula of size $\le M$ and depth $\le d$. If for every truth value $z$ each sequent of
    $L$ is derivable from $\mathcal H\cup\{\mathrm{dec}_z(A)\}$ with size $t$ (where
    $\mathrm{dec}_z(A)$ is then derivable with size $M+1$), then each sequent of $L$ is
    derivable from $\mathcal H$ with size $2t\,(3M+3)+5\,(t+M)$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.pres_by_cases_decSeq {hyps : Set (Sequent V)}
    {d t : ℕ} {Ps : List (Sequent V)} (A : Formula V) {M : ℕ}
    (hcase : ∀ (z : Prop) [Decidable z],
      Derives (insert (decSeq z A) hyps) d (M + 1) (decSeq z A) →
        DerivesEach (insert (decSeq z A) hyps) d t Ps)
    (hA : A.size ≤ M ∧ A.depth ≤ d) :
    DerivesEach hyps d ((t + t) * (3 * M + 3) + 5 * (t + M)) Ps := by
  have hst : ∀ (z : Prop) [Decidable z],
      Derives (insert (decSeq z A) hyps) d (M + 1) (decSeq z A) := fun z _ =>
    Derives.hyp_le (Set.mem_insert _ _)
      (by
        rw [(size_depth_decSeq z A).2]
        exact hA.2)
      (by
        rw [(size_depth_decSeq z A).1]
        omega)
  have h₁ := hcase True (hst True)
  have h₂ := hcase False (hst False)
  rw [decSeq_pos trivial] at h₁
  rw [decSeq_neg not_false] at h₂
  exact DerivesEach.by_cases_hyp_le A h₁ h₂ hA

-- GENERAL: (suggested name `DerivesEach.by_cases_count`) the flat case distinction over the
-- exact count of a list (`DerivesEach.by_cases_range` with `Derives.count_of_exact`), in the
-- form of `DerivesEach.by_cases_oneHot_decSeq`: the case gets the two thresholds.
@[blueprint "aux:arithimpl-pres-by-cases-count"
  (statement := /-- \emph{Flat case distinction over the exact count of a list, with the
    counting state.} Let $\mathbf A$ be a list of $\ell<m$ formulas of total size $\le L$. If
    the cover $\Rightarrow C_0(\mathbf A),\dots,C_\ell(\mathbf A)$ is derivable from
    $\mathcal H$ with size $s_0$ and, for every $v\le\ell$, each sequent of the list $P$ is
    derivable from $\mathcal H\cup\{\Rightarrow C_v(\mathbf A)\}$ with size $t$ (where
    $\Rightarrow T_v(\mathbf A)$ and $T_{v+1}(\mathbf A)\Rightarrow$ are then derivable with
    size $4\,(14L+29)+9L+17$), then each sequent of $P$ is derivable from $\mathcal H$ with
    size $s_0+(m+1)\,(t\,(3(2L+4)+9)+6m(2L+4))$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.pres_by_cases_count {hyps : Set (Sequent V)}
    {d t : ℕ} {Ps : List (Sequent V)} (As : List (Formula V)) {m L s₀ : ℕ}
    (hcover : Derives hyps d s₀
      ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As))
    (hL : sizeList As ≤ L) (hm : As.length + 1 ≤ m)
    (hcase : ∀ v ≤ As.length,
      Derives (insert ([] ⟹ [Formula.exact v As]) hyps) d
        (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([] ⟹ [thr v As]) →
      Derives (insert ([] ⟹ [Formula.exact v As]) hyps) d
        (4 * (2 * L + 5 + 6 * (2 * L + 4)) + 9 * L + 17) ([thr (v + 1) As] ⟹ []) →
      DerivesEach (insert ([] ⟹ [Formula.exact v As]) hyps) d t Ps) :
    DerivesEach hyps d
      (s₀ + (m + 1) * (t * (3 * (2 * L + 4) + 9) + 6 * (m * (2 * L + 4)))) Ps := by
  refine DerivesEach.by_cases_range (fun v => Formula.exact v As) hcover (fun v hv => ?_)
    (Nat.succ_pos _) hm (fun j _ => by unfold Formula.exact; seq_arith)
  /-- The case $v$: the hypothesis $\Rightarrow C_v(\mathbf A)$ gives the two thresholds. -/
  have hdp : (Formula.exact v As).depth ≤ d := by
    have h1 := hcover.depth_le
    have h2 := depth_le_depthList
      (List.mem_map_of_mem (f := fun v => Formula.exact v As) (List.mem_range.2 hv))
    seq_arith
  have hex : Derives (insert ([] ⟹ [Formula.exact v As]) hyps) d (2 * L + 5)
      ([] ⟹ [Formula.exact v As]) :=
    Derives.hyp_le (Set.mem_insert _ _) (by seq_arith) (by unfold Formula.exact; seq_arith)
  have hc := Derives.count_of_exact hex hL
  exact hcase v (by omega) hc.1 hc.2

end General

/-! ### The family `prodRes q ρs` in a state -/

@[blueprint "aux:arithimpl-pres-and-table"
  (statement := /-- The truth table of the abstract formula $\neg x_0\wedge x_1$. -/)]
theorem prodResAnd_table : ∀ x y : Bool,
    (Formula.and [neg (var 0), var 1] : Formula (Fin 2)).eval ![x, y] = (!x && y) := by
  decide

-- PLAN (carried out). `Z := zeroFlag ρs`, `Λ := logList q ρs`. `r = 0`: `prodRes q ρs 0` is
-- `Z` (`rfl`), decided by the hypothesis; `0 = prodResVal q z v ↔ z` (`prodResVal_zero_iff`).
-- `r ≠ 0`: `prodRes q ρs r = ¬Z ∧ modIs (q - 1) (dlog q r) Λ` (`ite_eq_right`);
-- `modIsValLaw_derivable` decides the second conjunct as `v % (q - 1) = dlog q r` (its
-- conclusion is a `decSeq`), the conjunction is the instance of `¬x₀ ∧ x₁` over two decided
-- atoms (`Derives.decSeq_subst_bool`, `prodResAnd_table`), and the truth value is
-- `r = prodResVal q z v` (`prodResVal_iff`). Depth: the members of `Λ` have depth `e + 1`,
-- `modIsValLaw` needs `e + 9`; the conjunction `e + 5 + 2`.
@[blueprint "aux:arithimpl-pres-decseq-derives"
  (statement := /-- \emph{The residue of the product in a state.} Let $q\le n$ be a prime and
    $\rho^{(1)},\dots,\rho^{(m)}$, $m\le n$, families of formulas of size $\le M$ and depth
    $\le e$, with zero flag $Z$, logarithm list $\Lambda$ and residue $\pi$ of the product. If
    $\mathrm{dec}_z(Z)$, $\Rightarrow T_v(\Lambda)$ and $T_{v+1}(\Lambda)\Rightarrow$ are
    derivable from $\mathcal H$ with depth $d\ge e+9$ and sizes $t_1,t_2,t_3$, then for every
    $r<q$ the sequent $\mathrm{dec}_{r=a_q(z,v)}(\pi_r)$ is derivable from $\mathcal H$ with
    depth $d$ and size $c\,((n+1)(M+t_1+t_2+t_3+1))^c$: in the state $(z,v)$ the family $\pi$
    is decided as the indicator family of $a_q(z,v)$. No hypothesis on the families is
    used. -/)]
theorem prodRes_decSeq_derives : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (ρs : List (ℕ → Formula V))
    (z : Prop) [Decidable z] (v n M e d t₁ t₂ t₃ : ℕ) (hyps : Set (Sequent V)), q.Prime →
    (∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) → q ≤ n → ρs.length ≤ n →
    e + 9 ≤ d →
    Derives hyps d t₁ (decSeq z (zeroFlag ρs)) →
    Derives hyps d t₂ ([] ⟹ [thr v (logList q ρs)]) →
    Derives hyps d t₃ ([thr (v + 1) (logList q ρs)] ⟹ []) →
    ∀ r < q, Derives hyps d (c * ((n + 1) * (M + (t₁ + t₂ + t₃) + 1)) ^ c)
      (decSeq (r = prodResVal q z v) (prodRes q ρs r)) := by
  obtain ⟨c₂, h₂⟩ := modIsValLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q ρs z _ v n M e d t₁ t₂ t₃ hyps
    hq hρ hqn hl hd hz hv₁ hv₂ r hr => ?main⟩
  case main =>
    /-- The sizes of the given derivations are put into the size parameter:
    $M_1=M+t_1+t_2+t_3$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (t₁ + t₂ + t₃) := ⟨_, rfl⟩
    rw [← hM₁]
    refine Derives.mono_bounds ?core le_rfl (hc n M₁)
    have hρ₁ : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M₁ ∧ (ρ r).depth ≤ e :=
      fun ρ hρs r hr => bdd_mono (hρ ρ hρs r hr)
    have hz₁ : Derives hyps d M₁ (decSeq z (zeroFlag ρs)) := hz.mono_bounds le_rfl (by omega)
    have hv₁' : Derives hyps d M₁ ([] ⟹ [thr v (logList q ρs)]) :=
      hv₁.mono_bounds le_rfl (by omega)
    have hv₂' : Derives hyps d M₁ ([thr (v + 1) (logList q ρs)] ⟹ []) :=
      hv₂.mono_bounds le_rfl (by omega)
    have bmem := prodResLog_mem_bdd hρ₁ hqn
    have blen := prodResLog_length_le ρs hqn hl
    /-- The residue $0$: $\pi_0$ is the zero flag. -/
    have h0 : r = 0 → Derives hyps d M₁ (decSeq (r = prodResVal q z v) (prodRes q ρs r)) :=
      fun h0 => by
        subst h0
        exact hz₁.decSeq_congr (prodResVal_zero_iff hq z v)
    /-- A residue $r\ne0$: $\pi_r=\neg Z\wedge\mathrm{Mod}_{q-1,\log_q(r)}(\Lambda)$; the
    second conjunct is decided by the residue of a known count. -/
    have hmod₀ := ((Law.Derivable.of_le
      (h₂ (q - 1) (CRT.dlog q r) (logList q ρs) v (n * M₁ + 1) (e + 1) bmem) le_rfl
      (polyBound_mono blen le_rfl)).apply (r := 2) (by omega) (by simp [modIsValLaw])
        (DerivesEach.cons hv₁' (DerivesEach.single hv₂'))).head
    /-- The two conjuncts are decided, with a common size $M_1+T$. -/
    obtain ⟨T, hT, hmod⟩ : ∃ T, T = _ ∧ Derives hyps d (M₁ + T)
        (decSeq (v % (q - 1) = CRT.dlog q r) (modIs (q - 1) (CRT.dlog q r) (logList q ρs))) :=
      ⟨_, rfl, hmod₀.mono_bounds le_rfl (Nat.le_add_left _ _)⟩
    have hz₂ : Derives hyps d (M₁ + T) (decSeq z (zeroFlag ρs)) :=
      hz₁.mono_bounds le_rfl (Nat.le_add_right _ _)
    have atoms := prodResAnd_atoms hq.pos hρ₁ hqn hl (CRT.dlog q r)
    have key := Derives.decSeq_subst_bool ![decide z, decide (v % (q - 1) = CRT.dlog q r)]
      ![zeroFlag ρs, modIs (q - 1) (CRT.dlog q r) (logList q ρs)]
      (Formula.and [neg (var 0), var 1]) (N := 4) (k := 2)
      (fun w _ => by
        fin_cases w
        · exact hz₂.decSeq_congr (by simp)
        · exact hmod.decSeq_congr (by simp))
      (fun w _ => atoms w) (by decide) (by omega)
    have h1 : ¬r = 0 → Derives hyps d _ (decSeq (r = prodResVal q z v) (prodRes q ρs r)) :=
      fun h0 => by
        have e1 : prodRes q ρs r = Formula.and [neg (zeroFlag ρs),
            modIs (q - 1) (CRT.dlog q r) (logList q ρs)] := ite_eq_right h0
        rw [e1]
        exact key.decSeq_congr (by
          rw [prodResAnd_table]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq]
          exact prodResVal_iff hq z v hr h0)
    have fin := Derives.count_dichotomy (r = 0) h0 h1
    subst hT
    exact fin
  case hf => poly_bdd

/-! ### The empty product -/

-- PLAN (carried out, by the state lemma instead of the evaluation of closed formulas). The
-- empty product is in the state `(⊥, 0)`: `zeroFlag [] = ⊥` is refuted (`Derives.bot_nil`),
-- `logList q [] = []` has the exact count `0` (`Derives.thr_zero`, `Derives.bot_nil`).
-- `prodRes_decSeq_derives` decides `prodRes q [] r` as `r = prodResVal q ⊥ 0`, and
-- `prodResVal q ⊥ 0 = 1` (`prodResVal_nil`). The conclusions of the law are `decSeq`s by
-- definition. Depth `9`.
@[blueprint "lem:arith-prod-prodresnil-derivable"
  (statement := /-- \emph{The empty product, in PTK:} for a prime $q$, the sequents
    $\Rightarrow\pi_1$ and $\pi_r\Rightarrow$ ($r<q$, $r\ne1$) for the residue $\pi$ of the
    empty product are derivable with depth $12$ and size $c\,(q+1)^c$. -/)]
theorem prodResNilLaw_derivable : ∃ c : ℕ, ∀ (V : Type u) (q : ℕ), q.Prime →
    (prodResNilLaw V q).Derivable 12 (c * (q + 1) ^ c) := by
  obtain ⟨c₃, h₃⟩ := prodRes_decSeq_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun V q hq => ?main⟩
  case main =>
    /-- The size is a function of $q$ alone (the second argument of the size function is a
    dummy variable $M=0$). -/
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 0 := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl
      ((hc q M).trans (le_of_eq (by rw [hM, Nat.zero_add, Nat.mul_one])))
    let H : Set (Sequent V) := {H | H ∈ (prodResNilLaw V q).hyps}
    /-- The state of the empty product: the zero flag $\bot$ is refuted and the empty
    logarithm list has the exact count $0$. -/
    have hz : Derives H 12 2 (decSeq False (zeroFlag ([] : List (ℕ → Formula V)))) :=
      Derives.decSeq_of_neg not_false (Derives.bot_nil.mono_bounds (by omega) le_rfl)
    have hv₁ : Derives H 12 2 ([] ⟹ [thr 0 (logList q ([] : List (ℕ → Formula V)))]) :=
      (Derives.thr_zero []).mono_bounds (by simp) (by simp)
    have hv₂ : Derives H 12 2 ([thr (0 + 1) (logList q ([] : List (ℕ → Formula V)))] ⟹ []) :=
      Derives.bot_nil.mono_bounds (by omega) le_rfl
    /-- In this state $\pi$ is decided as the indicator family of $a_q(\bot,0)=1$. -/
    have fin : DerivesEach H 12 _ ((List.range q).map fun r =>
        decSeq (r = 1) (prodRes q ([] : List (ℕ → Formula V)) r)) := fun P hP => (by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hP
      exact (h₃ q [] False 0 q M 0 12 2 2 2 H hq (by simp) le_rfl (Nat.zero_le _) (by omega)
        hz hv₁ hv₂ r (List.mem_range.1 hr)).decSeq_congr (by rw [prodResVal_nil hq.two_le]))
    exact fin
  case hf => poly_bdd

/-! ### Exactly one residue of the product -/

-- PLAN (carried out). `Z := zeroFlag ρs`, `Λ := logList q ρs` (at most `n²` formulas of size
-- `≤ n M + 1` and depth `≤ e + 1`, `n = q + m`). Flat case distinction over the exact count
-- `v` of `Λ` (`DerivesEach.pres_by_cases_count`, cover `exactCoverLaw_derivable`) and case
-- distinction on the formula `Z` (`DerivesEach.pres_by_cases_decSeq`). In the state `(z, v)`
-- every `prodRes q ρs r` is decided as `r = prodResVal q z v` (`prodRes_decSeq_derives`), and
-- a family that is decided as an indicator family is one-hot
-- (`DerivesEach.oneHotSeqs_of_decSeq`, `prodResVal_lt`). No hypothesis on the families is
-- used. Depth `e + 9`.
@[blueprint "lem:arith-prod-prodresonehot-derivable"
  (statement := /-- \emph{Exactly one residue of the product, in PTK:} for a prime $q$ and
    arbitrary families $\rho^{(1)},\dots,\rho^{(m)}$ of formulas of size $\le M$ and depth
    $\le e$, the law $\vdash\mathrm{OneHot}_q(\pi)$ for the residue $\pi$ of the product is
    derivable with depth $e+12$ and size $c\,((q+m+1)(M+1))^c$. -/)]
theorem prodResOneHotLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ)
    (ρs : List (ℕ → Formula V)) (M e : ℕ), q.Prime →
      (∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
      (prodResOneHotLaw q ρs).Derivable (e + 12)
        (c * ((q + ρs.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := exactCoverLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := prodRes_decSeq_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q ρs M e hq hρ => ?main⟩
  case main =>
    /-- The horizon is $n=q+m$; all budgets are expressions in $n$ and $M$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = q + ρs.length := ⟨_, rfl⟩
    rw [← hn]
    refine Law.Derivable.of_le ?core le_rfl (hc n M)
    have hqn : q ≤ n := by omega
    have hl : ρs.length ≤ n := by omega
    let H : Set (Sequent V) := {H | H ∈ (prodResOneHotLaw q ρs).hyps}
    have bmem := prodResLog_mem_bdd hρ hqn
    have blen := prodResLog_length_le ρs hqn hl
    have bL := exactCover_list_bdd bmem blen
    have bZ := prodResZero_bdd hq.pos hρ hl
    have bπ : ∀ r < q, (prodRes q ρs r).size ≤ indProdResSize n M ∧
        (prodRes q ρs r).depth ≤ e + 12 := fun r _ =>
      bdd_mono (size_depth_prodRes_le hq.pos hρ hl hqn r)
    /-- Some count of the logarithm list is exact. -/
    have cover : Derives H (e + 12) (c₁ * ((n * n + 1) * (n * M + 1 + 1)) ^ c₁)
        ([] ⟹ (List.range ((logList q ρs).length + 1)).map fun v =>
          Formula.exact v (logList q ρs)) :=
      ((h₁ (logList q ρs) (n * M + 1) (e + 1) bmem).apply_nil rfl).head.mono_bounds (by omega)
        (polyBound_mono blen le_rfl)
    /-- The states $(z,v)$: in each of them $\pi$ is decided as the indicator family of
    $a_q(z,v)<q$, hence one-hot. -/
    have fin := DerivesEach.pres_by_cases_count (logList q ρs) cover bL.1 (m := n * n + 1)
      (by omega) fun v _ hv₁ hv₂ =>
        DerivesEach.pres_by_cases_decSeq (zeroFlag ρs)
          (fun z _ hz => DerivesEach.oneHotSeqs_of_decSeq (b := prodResVal q z v)
            (fun r hr => h₃ q ρs z v n M e (e + 12) _ _ _ _ hq hρ hqn hl (by omega) hz
              (hv₁.mono_hyps (Set.subset_insert _ _)) (hv₂.mono_hyps (Set.subset_insert _ _))
              r hr)
            (prodResVal_lt hq.pos z v) bπ hqn)
          ⟨bZ.1, bZ.2.trans (by omega)⟩
    exact fin
  case hf => poly_bdd

/-! ### The recurrence at the level of residues -/

-- PLAN (carried out): the case `(b, v, z)` of the plan of `prodResConsLaw_derivable`, as a
-- statement relative to hypotheses. `Z := zeroFlag ρs`, `Λ := logList q ρs`;
-- `zeroFlag (ρ :: ρs) = ⋁ (ρ 0 :: …)` and `logList q (ρ :: ρs) = logBlock q ρ ++ Λ` (`rfl`).
--  1. `prodRes q ρs` is decided as the indicator family of `a₀ := prodResVal q z v`
--     (`prodRes_decSeq_derives`);
--  2. the block `logBlock q ρ` is decided, `geInd q (dlog q) ρ (a + 1)` as `a + 1 ≤ dlog q b`
--     (`Derives.decSeq_geInd`), so `logBlock q ρ ++ Λ` has the exact count `v + dlog q b`
--     (`Derives.count_thr_range_decSeq`, `prodResCons_countP`);
--  3. `zeroFlag (ρ :: ρs)` is decided as `0 = b ∨ z` (`Derives.decSeq_or_cons`);
--  4. `prodRes q (ρ :: ρs)` is decided as the indicator family of
--     `prodResVal q (0 = b ∨ z) (v + dlog q b)` (`prodRes_decSeq_derives` for the longer list);
--  5. `mulInd q (prodRes q ρs) ρ r` is decided as `a₀ b % q = r` (`Derives.decSeq_mulInd`);
--  6. the two truth values agree (`prodResVal_cons`): `DerivesEach.iffSeqs_of_decSeq`.
-- Depth: `prodRes` has depth `e + 6`, `Derives.decSeq_mulInd` needs `e + 8`; the state lemma
-- `e + 9`.
@[blueprint "aux:arithimpl-pres-cons-decseq-derives"
  (statement := /-- \emph{The recurrence at the level of residues, in a state.} Let $q\le n$
    be a prime, $\rho$ a family and $\rho^{(1)},\dots,\rho^{(m)}$, $m<n$, families of formulas
    of size $\le M$ and depth $\le e$, with zero flag $Z$ and logarithm list $\Lambda$ of
    $\rho^{(1)},\dots,\rho^{(m)}$. If $\rho$ is decided as the indicator family of $b<q$
    ($\mathrm{dec}_{r=b}(\rho_r)$, $r<q$, size $t_1$) and $\mathrm{dec}_z(Z)$,
    $\Rightarrow T_v(\Lambda)$, $T_{v+1}(\Lambda)\Rightarrow$ are derivable from $\mathcal H$
    with depth $d\ge e+9$ and sizes $t_2,t_3,t_4$, then
    $\pi'_r\Leftrightarrow(\pi\cdot_q\rho)_r$ ($r<q$) is derivable from $\mathcal H$ with depth
    $d$ and size $c\,((n+1)(M+t_1+t_2+t_3+t_4+1))^c$; here $\pi'$, $\pi$ are the residues of
    the products of $\rho,\rho^{(1)},\dots,\rho^{(m)}$ and of
    $\rho^{(1)},\dots,\rho^{(m)}$. -/)]
theorem prodResCons_decSeq_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (ρ : ℕ → Formula V)
    (ρs : List (ℕ → Formula V)) (z : Prop) [Decidable z] (b v n M e d t₁ t₂ t₃ t₄ : ℕ)
    (hyps : Set (Sequent V)), q.Prime →
    (∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
    (∀ ρ' ∈ ρs, ∀ r < q, (ρ' r).size ≤ M ∧ (ρ' r).depth ≤ e) → q ≤ n → ρs.length + 1 ≤ n →
    e + 9 ≤ d → b < q →
    (∀ r < q, Derives hyps d t₁ (decSeq (r = b) (ρ r))) →
    Derives hyps d t₂ (decSeq z (zeroFlag ρs)) →
    Derives hyps d t₃ ([] ⟹ [thr v (logList q ρs)]) →
    Derives hyps d t₄ ([thr (v + 1) (logList q ρs)] ⟹ []) →
    DerivesEach hyps d (c * ((n + 1) * (M + (t₁ + t₂ + t₃ + t₄) + 1)) ^ c)
      (BitSeq.eqSeqs (prodRes q (ρ :: ρs)) (mulInd q (prodRes q ρs) ρ) q) := by
  obtain ⟨c₃, h₃⟩ := prodRes_decSeq_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q ρ ρs z _ b v n M e d t₁ t₂ t₃ t₄
    hyps hq hρ hρs hqn hl hd hb hst hz hv₁ hv₂ => ?main⟩
  case main =>
    /-- The sizes of the given derivations are put into the size parameter:
    $M_1=M+t_1+t_2+t_3+t_4$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (t₁ + t₂ + t₃ + t₄) := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc n M₁)
    have hq2 := hq.two_le
    have hl' : ρs.length ≤ n := by omega
    have hlc : (ρ :: ρs).length ≤ n := hl
    have hρ₁ : ∀ r < q, (ρ r).size ≤ M₁ ∧ (ρ r).depth ≤ e := fun r hr => bdd_mono (hρ r hr)
    have hρs₁ : ∀ ρ' ∈ ρs, ∀ r < q, (ρ' r).size ≤ M₁ ∧ (ρ' r).depth ≤ e :=
      fun ρ' hρ' r hr => bdd_mono (hρs ρ' hρ' r hr)
    have hρc : ∀ ρ' ∈ ρ :: ρs, ∀ r < q, (ρ' r).size ≤ M₁ ∧ (ρ' r).depth ≤ e :=
      List.forall_mem_cons.2 ⟨hρ₁, hρs₁⟩
    have hst₁ : ∀ r < q, Derives hyps d M₁ (decSeq (r = b) (ρ r)) := fun r hr =>
      (hst r hr).mono_bounds le_rfl (by omega)
    have hz₁ : Derives hyps d M₁ (decSeq z (zeroFlag ρs)) := hz.mono_bounds le_rfl (by omega)
    have hv₁' : Derives hyps d M₁ ([] ⟹ [thr v (logList q ρs)]) :=
      hv₁.mono_bounds le_rfl (by omega)
    have hv₂' : Derives hyps d M₁ ([thr (v + 1) (logList q ρs)] ⟹ []) :=
      hv₂.mono_bounds le_rfl (by omega)
    /-- Step 1: the residue $\pi$ of the shorter product is decided as the indicator family
    of $a_0=a_q(z,v)$. -/
    have hold : ∀ a < q, Derives hyps d _
        (decSeq (a = prodResVal q z v) (prodRes q ρs a)) := fun a ha =>
      h₃ q ρs z v n M₁ e d M₁ M₁ M₁ hyps hq hρs₁ hqn hl' hd hz₁ hv₁' hv₂' a ha
    /-- Step 2: the logarithm block of the new factor is decided, and the longer logarithm
    list has the exact count $v+\log_q(b)$. -/
    have bLc := exactCover_list_bdd (prodResLog_mem_bdd hρc hqn)
      (prodResLog_length_le (ρ :: ρs) hqn hlc)
    have key := Derives.count_thr_range_decSeq (fun a => geInd q (CRT.dlog q) ρ (a + 1))
      (fun a => a + 1 ≤ CRT.dlog q b) (q - 2) (logList q ρs)
      (fun a _ => Derives.decSeq_geInd (CRT.dlog q) (a + 1) hst₁ hb hρ₁ hqn (by omega))
      hv₁' hv₂' ((Nat.add_le_add_right bLc.2 1).trans (by omega)) bLc.1
    rw [prodResCons_countP hq2 b] at key
    have hq2n : q - 2 ≤ n := by omega
    have key₁ := key.1.mono_bounds le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq2n) _)
    have key₂ := key.2.mono_bounds le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq2n) _)
    /-- Step 3: the zero flag of the longer list is decided as $b=0\vee z$. -/
    have bZc := prodResZero_list_bdd hq.pos hρc hlc
    have hz' := Derives.decSeq_or_cons (hst₁ 0 hq.pos) hz₁
      ((Nat.add_le_add_right bZc.2 1).trans (by omega)) bZc.1
    /-- Step 4: the residue $\pi'$ of the longer product is decided as the indicator family
    of $a_q(b=0\vee z,\ v+\log_q(b))$. -/
    have hnew : ∀ r < q, Derives hyps d _
        (decSeq (r = prodResVal q (0 = b ∨ z) (v + CRT.dlog q b)) (prodRes q (ρ :: ρs) r)) :=
      fun r hr => h₃ q (ρ :: ρs) (0 = b ∨ z) (v + CRT.dlog q b) n M₁ e d _ _ _ hyps hq hρc hqn
        hlc hd hz' key₁ key₂ r hr
    /-- Step 5: the product $\pi\cdot_q\rho$ is decided as the indicator family of
    $a_0b\bmod q$. -/
    have bπ : ∀ a < q, (prodRes q ρs a).size ≤ M₁ + indProdResSize n M₁ ∧
        (prodRes q ρs a).depth ≤ e + 6 := fun a _ =>
      bdd_mono (size_depth_prodRes_le hq.pos hρs₁ hl' hqn a)
    have bπc : ∀ r < q, (prodRes q (ρ :: ρs) r).size ≤ indProdResSize n M₁ ∧
        (prodRes q (ρ :: ρs) r).depth ≤ e + 6 := fun r _ =>
      size_depth_prodRes_le hq.pos hρc hlc hqn r
    have bρ : ∀ r < q, (ρ r).size ≤ M₁ + indProdResSize n M₁ ∧ (ρ r).depth ≤ e + 6 :=
      fun r hr => bdd_mono (hρ₁ r hr)
    have hmul : ∀ r < q, Derives hyps d _
        (decSeq (prodResVal q z v * b % q = r) (mulInd q (prodRes q ρs) ρ r)) := fun r _ =>
      Derives.decSeq_mulInd r hold hst₁ (prodResVal_lt hq.pos z v) hb bπ bρ hqn (by omega)
    have bmul : ∀ r < q, (mulInd q (prodRes q ρs) ρ r).size ≤
        n * (n * (2 * (M₁ + indProdResSize n M₁) + 1)) + 1 ∧
          (mulInd q (prodRes q ρs) ρ r).depth ≤ d := fun r _ =>
      bdd_mono (size_depth_mulInd_le bπ bρ r)
        (Nat.add_le_add_right (Nat.mul_le_mul hqn (Nat.mul_le_mul_right _ hqn)) 1) (by omega)
    /-- Step 6: the two families are decided in the same way, because
    $a_q(b=0\vee z,\ v+\log_q(b))=a_0b\bmod q$. -/
    have fin := DerivesEach.eqSeqs (X := prodRes q (ρ :: ρs))
      (Y := mulInd q (prodRes q ρs) ρ) (n := q) fun r hr =>
        DerivesEach.iffSeqs_of_decSeq (hnew r hr) (hmul r hr)
          (by rw [prodResVal_cons hq z v hb]; exact eq_comm)
          (bdd_mono (bπc r hr) (Nat.le_add_right _ _) (by omega))
          (bdd_mono (bmul r hr) (Nat.le_add_left _ _) le_rfl)
    exact fin
  case hf => poly_bdd

-- PLAN (carried out). `Z := zeroFlag ρs`, `Λ := logList q ρs`. Flat case distinction over the
-- residue `b < q` of the new factor (the hypotheses `oneHotSeqs ρ q`;
-- `DerivesEach.by_cases_oneHot_decSeq` hands over the decided state of `ρ`), over the exact
-- count `v` of `Λ` (`DerivesEach.pres_by_cases_count`, cover `exactCoverLaw_derivable`), and a
-- case distinction on the formula `Z` (`DerivesEach.pres_by_cases_decSeq`). The case
-- `(b, v, z)` is `prodResCons_decSeq_derivesEach`. `q (m q + 1) 2` cases of polynomial size;
-- depth `e + 9`.
@[blueprint "lem:arith-prod-prodrescons-derivable"
  (statement := /-- \emph{The recurrence at the level of residues, in PTK:} for a prime $q$, a
    family $\rho$ and families $\rho^{(1)},\dots,\rho^{(m)}$ of formulas of size $\le M$ and
    depth $\le e$, the law
    $\mathrm{OneHot}_q(\rho)\vdash\pi'_r\Leftrightarrow(\pi\cdot_q\rho)_r$ ($r<q$) is
    derivable with depth $e+12$ and size $c\,((q+m+1)(M+1))^c$; here $\pi'$, $\pi$ are the
    residues of the products of $\rho,\rho^{(1)},\dots,\rho^{(m)}$ and of
    $\rho^{(1)},\dots,\rho^{(m)}$. -/)]
theorem prodResConsLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (ρ : ℕ → Formula V)
    (ρs : List (ℕ → Formula V)) (M e : ℕ), q.Prime →
      (∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
      (∀ ρ' ∈ ρs, ∀ r < q, (ρ' r).size ≤ M ∧ (ρ' r).depth ≤ e) →
      (prodResConsLaw q ρ ρs).Derivable (e + 12)
        (c * ((q + ρs.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := exactCoverLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := prodResCons_decSeq_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q ρ ρs M e hq hρ hρs => ?main⟩
  case main =>
    /-- The horizon is $n=q+m$; all budgets are expressions in $n$ and $M$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = q + ρs.length := ⟨_, rfl⟩
    rw [← hn]
    refine Law.Derivable.of_le ?core le_rfl (hc n M)
    have hq2 := hq.two_le
    have hqn : q ≤ n := by omega
    have hl : ρs.length ≤ n := by omega
    have hl1 : ρs.length + 1 ≤ n := by omega
    let H : Set (Sequent V) := {H | H ∈ (prodResConsLaw q ρ ρs).hyps}
    have hone : DerivesEach H (e + 12) _ (oneHotSeqs ρ q) :=
      (DerivesEach.oneHotSeqs_of_hyps (fun _ h => h) hρ hqn).mono_depth
    have bmem := prodResLog_mem_bdd hρs hqn
    have blen := prodResLog_length_le ρs hqn hl
    have bL := exactCover_list_bdd bmem blen
    have bZ := prodResZero_bdd hq.pos hρs hl
    /-- Some count of the logarithm list of the old families is exact. -/
    have cover : Derives H (e + 12) (c₁ * ((n * n + 1) * (n * M + 1 + 1)) ^ c₁)
        ([] ⟹ (List.range ((logList q ρs).length + 1)).map fun v =>
          Formula.exact v (logList q ρs)) :=
      ((h₁ (logList q ρs) (n * M + 1) (e + 1) bmem).apply_nil rfl).head.mono_bounds (by omega)
        (polyBound_mono blen le_rfl)
    /-- The cases $(b,v,z)$: the residue of the new factor, the exact count of the logarithm
    list, the zero flag. -/
    have fin := DerivesEach.by_cases_oneHot_decSeq ρ hone (fun r hr => (hρ r hr).1) hq.pos hqn
      fun b hb hst =>
        DerivesEach.pres_by_cases_count (logList q ρs)
          (cover.mono_hyps (Set.subset_insert _ _)) bL.1 (m := n * n + 1) (by omega)
          fun v _ hv₁ hv₂ =>
            DerivesEach.pres_by_cases_decSeq (zeroFlag ρs)
              (fun z _ hz => h₄ q ρ ρs z b v n M e (e + 12) _ _ _ _ _ hq hρ hρs hqn hl1
                (by omega) hb
                (fun r hr => (hst r hr).mono_hyps
                  ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
                hz (hv₁.mono_hyps (Set.subset_insert _ _))
                (hv₂.mono_hyps (Set.subset_insert _ _)))
              ⟨bZ.1, bZ.2.trans (by omega)⟩
    exact fin
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
