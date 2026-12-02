import TC0SubExp.Uniform.Reduce.Spec
import TC0SubExp.Uniform.Reduce.Split
import TC0SubExp.Uniform.Top.Search
import TC0SubExp.Uniform.Top.Bounds

/-!
# The size construction of the top level (stage P2, part TS)

The first of the two constructions of the top level, as one function of the parsed input and the
pad, relative to a generator `boGen` for the bounded-occurrence case (`Reduce/Spec.lean`).

* `RawCNF.copyN`: the raw twin of `CNF.copy`, `CNF.copy_erase : G.copy.erase = G.erase.copyN`
  (through `RawCNF.relabelN`, the closed form of `CNF.relabel`, and
  `List.splitLengths_map_length_eq`, the closed form of `List.splitLengths`).
* `Uniform.trivialGen` (the line `⟹`) and `Uniform.sizeGen boGen`: on `((n, G), pad)`, `boGen`
  on the raw copy of the raw split of `G`, then the erased copy reduction, the erased clause
  splitting and the clamp to `n - 1` (part RS); the trivial candidate if `n = 0`, which is how
  the `0 < n` of the clamp is met (an unsatisfiable CNF on `0` variables contains the empty
  clause). No generator tests whether the empty clause is a clause.
* `Uniform.sizeThreshold_le`: the threshold of the bounded-occurrence instance
  `(F^sp)^cp` with the constant `c` is below the threshold of `F` with `7c` (the library's size
  lemmas of `exists_refutation_of_sparse_split`; `m' ≤ 3m`, `|(F^sp)^cp| ≤ 56 |F|`).
* `Uniform.sizeGen_spec`: from `BOGenSpec 4544 boGen`, a constant `c` such that on every pad
  above `2 ^ (c m / log₂ log₂ (m + 4)) (|F| + 2) ^ c` the size construction writes the erasure of
  a refutation of `F` of depth at most `4546` (`max (4544 + 2) 3`), for every unsatisfiable `F`.
* `Uniform.firstAccepted`, `Uniform.sizeComplete`, `Uniform.sizeTopGen_complete`: the first
  completeness hypothesis of `uniformMainTheorem_of_verified` for "the first accepted
  candidate", for every list of candidates that contains the size construction, with
  `pad_le_sizeBound`.

**Every statement about `sizeGen boGen` assumes `BOGenSpec 4544 boGen` and is conditional**
until a polynomial-time generator with that specification is constructed. The certificates are
in `SizeGenCert.lean`.
-/

namespace TC0SubExp

open Formula

/-! ### Splitting a list into blocks, in closed form -/

/-- `splitLengths` in closed form: the `i`-th block starts after the elements of the first `i`
blocks. -/
@[blueprint "uni:ts-split-lengths-closed"
  (statement := /-- Splitting a list $T$ into consecutive blocks of the lengths of the lists
    $L_0,\dots,L_{r-1}$: the $i$-th block consists of the $|L_i|$ elements of $T$ after the
    first $|L_0|+\dots+|L_{i-1}|$. -/)]
theorem List.splitLengths_map_length_eq {α β : Type*} (L : List (List α)) (T : List β) :
    (L.map List.length).splitLengths T = (List.range L.length).map fun i =>
      (T.drop (L.take i).flatten.length).take (L.getD i []).length := by
  induction L generalizing T with
  | nil => simp
  | cons C L ih =>
    rw [List.map_cons, List.splitLengths_cons, ih, List.length_cons, List.range_succ_eq_map]
    simp [List.drop_drop]

/-! ### The raw twin of the copy reduction of a CNF -/

/-- The literals of the relabelled CNF, in the order of the occurrences: `(p, sign of the p-th
literal occurrence)`. -/
@[blueprint "uni:ts-raw-lits"
  (statement := /-- For a raw CNF $G$ with $m$ literal occurrences: the list of the pairs
    $(p,b_p)$, $p=0,\dots,m-1$, where $b_p$ is the sign of the $p$-th literal occurrence. -/)]
def RawCNF.litsN (G : RawCNF) : List (ℕ × Bool) :=
  (List.range G.numLits).map fun p => (p, (G.flatten.getD p (0, false)).2)

/-- The raw twin of `CNF.relabel`: the clause `i` consists of the literals of `litsN` after the
occurrences of the first `i` clauses, as many as the clause `i` has. -/
@[blueprint "uni:ts-raw-relabel"
  (statement := /-- The \emph{raw relabelling} of a raw CNF $G$: the raw CNF whose $i$-th
    clause is the block of the pairs $(p,b_p)$ for the occurrences $p$ of the $i$-th clause of
    $G$. On the erasure of a CNF $G$ it is the erasure of $G^{\mathrm{rl}}$. -/)]
def RawCNF.relabelN (G : RawCNF) : RawCNF :=
  (List.range G.length).map fun i =>
    (G.litsN.drop (G.take i).flatten.length).take (G.getD i []).length

/-- The two clauses of the equality of two numbered variables. -/
@[blueprint "uni:ts-raw-eq-clauses"
  (statement := /-- For a pair $(p,q)$ of numbers: the two raw clauses $(\neg x_p\vee x_q)$ and
    $(\neg x_q\vee x_p)$. -/)]
def RawCNF.eqClausesN (pq : ℕ × ℕ) : RawCNF :=
  [[(pq.1, false), (pq.2, true)], [(pq.2, false), (pq.1, true)]]

/-- **The raw twin of the copy reduction of a CNF**: the raw relabelling followed by the
equality clauses of the links of the occurrences. -/
@[blueprint "uni:ts-raw-copy"
  (statement := /-- The \emph{raw copy reduction} of a raw CNF $G$ with $m$ literal
    occurrences: the raw relabelling of $G$, followed by the two clauses
    $(\neg x_p\vee x_q)$, $(\neg x_q\vee x_p)$ for every link $(p,q)$ below $m$ of the map
    $p\mapsto$ (variable of the $p$-th occurrence of $G$). -/)]
def RawCNF.copyN (G : RawCNF) : RawCNF :=
  G.relabelN ++ (pathLinksN G.numLits G.occVar).flatMap RawCNF.eqClausesN

section CopyTwin

variable {n : ℕ}

/-- The erasure of the literals of `G.relabel`, in the order of the occurrences. -/
@[blueprint "uni:ts-lits-erase"
  (statement := /-- The erasure of the list of the literals $(p,b_p)$ of $G^{\mathrm{rl}}$, in
    the order of the occurrences, is the list of the literals of the raw relabelling of the
    erasure of $G$. -/)]
theorem CNF.litsN_erase (G : CNF n) :
    ((List.finRange G.numLits).map fun p => (p, (G.litAt p).2)).map
      (fun l : Fin G.numLits × Bool => (l.1.val, l.2)) = G.erase.litsN := by
  rw [RawCNF.litsN, CNF.numLits_erase, ← List.map_coe_finRange_eq_range, List.map_map,
    List.map_map]
  refine List.map_congr_left fun p _ => ?_
  have hp : p.val < (G.flatten.map fun l => (l.1.val, l.2)).length := by
    rw [List.length_map, List.length_flatten]
    exact p.2
  simp only [Function.comp_apply, CNF.flatten_erase, List.getD_eq_getElem _ _ hp,
    List.getElem_map]
  rfl

/-- **The raw relabelling is the twin of `CNF.relabel`.** -/
@[blueprint "uni:ts-relabel-erase"
  (statement := /-- For every CNF $G$, the erasure of $G^{\mathrm{rl}}$ is the raw relabelling
    of the erasure of $G$. -/)]
theorem CNF.relabel_erase (G : CNF n) : G.relabel.erase = G.erase.relabelN := by
  have hlen : G.map List.length = G.erase.map List.length := by
    simp [CNF.erase, List.map_map, Function.comp_def]
  rw [CNF.erase, CNF.relabel, map_map_splitLengths, CNF.litsN_erase, hlen,
    List.splitLengths_map_length_eq]
  rfl

/-- **The raw copy reduction is the twin of `CNF.copy`.** -/
@[blueprint "uni:ts-copy-erase"
  (statement := /-- For every CNF $G$, the erasure of $G^{\mathrm{cp}}$ is the raw copy
    reduction of the erasure of $G$. -/)]
theorem CNF.copy_erase (G : CNF n) : G.copy.erase = G.erase.copyN := by
  rw [CNF.copy, CNF.equate, CNF.erase, List.map_append, ← CNF.erase, CNF.relabel_erase,
    RawCNF.copyN, CNF.numLits_erase, pathLinksN_eq_map G.occVar G.erase.occVar
      (CNF.occVar_erase G), CNF.pathClauses, List.map_flatMap, List.flatMap_map]
  rfl

end CopyTwin

namespace Uniform

open PaddedDescent

/-! ### The candidates -/

/-- **The one-line candidate** `⟹`: the erasure of a refutation iff the empty clause is a clause
(the case of an unsatisfiable CNF without variables). -/
@[blueprint "uni:ts-trivial-gen"
  (statement := /-- The \emph{trivial candidate} writes the single line $\Rightarrow$, whatever
    its input. -/)]
def trivialGen (_p : (ℕ × RawCNF) × List Unit) : PTK.Derivation ℕ := [Sequent.empty]

/-- The trivial candidate on a CNF with the empty clause is the erasure of a refutation of
depth `0`. -/
@[blueprint "uni:ts-trivial-gen-spec"
  (statement := /-- If the CNF $F$ contains the empty clause, the trivial candidate is the
    erasure of the lines of a PTK refutation of $F$ of depth $0$. -/)]
theorem trivialGen_spec {n : ℕ} {F : CNF n} (h : [] ∈ F) (p : (ℕ × RawCNF) × List Unit) :
    ∃ ρ : PTK.Refutation F, ρ.depth = 0 ∧ trivialGen p = PTK.Derivation.erase ρ.lines := by
  have hmem : (Sequent.empty : Sequent (Fin n)) ∈ F.hyps := CNF.mem_hyps_iff.2 ⟨[], h, rfl⟩
  exact ⟨⟨[Sequent.empty], PTK.isDerivation_nil.concat_hyp hmem, rfl⟩, rfl, rfl⟩

/-- An unsatisfiable CNF without variables contains the empty clause. -/
@[blueprint "uni:ts-nil-mem-zero"
  (statement := /-- An unsatisfiable CNF on $0$ declared variables contains the empty
    clause. -/)]
theorem nil_mem_of_not_satisfiable_zero {F : CNF 0} (h : ¬ F.Satisfiable) : [] ∈ F := by
  cases F with
  | nil => exact absurd ⟨fun _ => false, rfl⟩ h
  | cons C F =>
    have hC : C = [] := by
      cases C with
      | nil => rfl
      | cons l _ => exact l.1.elim0
    simp [hC]

/-- **The size construction over `ℕ`.** On `((n, G), pad)` with `n > 0`: the bounded-occurrence
generator on the raw copy of the raw split of `G` and the pad, transferred back by the erased
copy reduction and the erased clause splitting, with the variables clamped to `n - 1`. On
`n = 0` the trivial candidate (an unsatisfiable CNF without variables contains the empty
clause; the clamp needs `n > 0`). -/
@[blueprint "uni:ts-size-gen"
  (statement := /-- The \emph{size construction} for a generator $\mathrm{boGen}$, on a parsed
    input $(n,G)$ and a pad $u$: if $n=0$, the trivial candidate; otherwise the erased generator
    of clause splitting on $G$, applied to the erased generator of the copy reduction on the raw
    split $G^{\mathrm{sp}}$ of $G$, applied to $\mathrm{boGen}$ on the number of occurrences of
    $G^{\mathrm{sp}}$, the raw copy of $G^{\mathrm{sp}}$ and $u$; every variable $x_v$ of the
    result replaced by $x_{\min(v,n-1)}$. -/)]
def sizeGen (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ)
    (p : (ℕ × RawCNF) × List Unit) : PTK.Derivation ℕ :=
  if p.1.1 = 0 then trivialGen p else
    PTK.Derivation.ren (PTK.clampNat p.1.1)
      (PTK.ofSplitN p.1.2 (PTK.ofCopyN p.1.2.splitN
        (boGen ((p.1.2.splitN.numLits, p.1.2.splitN.copyN), p.2))))

/-! ### The pad threshold -/

/-- **The pad threshold of the bounded-occurrence instance**, in terms of `F`: the copy of the
split of `F` has `m' ≤ 3m` variables (`m` the occurrences of `F`) and encoding length at most
`56 |F|`, so its threshold with the constant `c` is below the threshold of `F` with `7c`. The
library's lemmas of `exists_refutation_of_sparse_split` (`sparseExponent_le_mul`,
`CNF.numLits_split_le`, `CNF.encLength_split_le`, `CNF.size_copy_le`). -/
@[blueprint "uni:ts-size-threshold-le"
  (statement := /-- For every CNF $F$ with $m$ literal occurrences and every $c$:
    \[ 2^{c\,m'/\log_2\log_2(m'+4)}(|(F^{\mathrm{sp}})^{\mathrm{cp}}|+2)^c\le
      2^{7c\,m/\log_2\log_2(m+4)}(|F|+2)^{7c}, \]
    where $m'\le3m$ is the number of literal occurrences of $F^{\mathrm{sp}}$ (the number of
    variables of its copy). -/)]
theorem sizeThreshold_le {n : ℕ} (F : CNF n) (c : ℕ) :
    (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.split.numLits) *
        ((F.split.copy.encLength : ℝ) + 2) ^ c ≤
      (2 : ℝ) ^ (((7 * c : ℕ) : ℝ) * sparseExponent F.numLits) *
        ((F.encLength : ℝ) + 2) ^ (7 * c) := by
  /- Step 1: the exponent, `m' ≤ 3m`. -/
  have he : sparseExponent F.split.numLits ≤ ((3 : ℕ) : ℝ) * sparseExponent F.numLits :=
    sparseExponent_le_mul (CNF.numLits_split_le F)
  have hs0 := sparseExponent_nonneg F.numLits
  have hA : (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.split.numLits) ≤
      (2 : ℝ) ^ (((7 * c : ℕ) : ℝ) * sparseExponent F.numLits) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    push_cast at he ⊢
    nlinarith
  /- Step 2: the encoding length, `|H| ≤ 8 |F^sp| ≤ 56 |F|`, and `56 L + 2 ≤ (L + 2) ^ 7`. -/
  have h1 : (F.split.copy.encLength : ℝ) ≤ 56 * (F.encLength : ℝ) := by
    have := (CNF.size_copy_le F.split).2.2.2
    have := (CNF.encLength_split_le F).2
    exact_mod_cast (by omega : F.split.copy.encLength ≤ 56 * F.encLength)
  have hL : (0 : ℝ) ≤ (F.encLength : ℝ) := Nat.cast_nonneg _
  have hx : (2 : ℝ) ≤ (F.encLength : ℝ) + 2 := by linarith
  have h6 : (64 : ℝ) ≤ ((F.encLength : ℝ) + 2) ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 6
    norm_num at h
    exact h
  have h7 : (F.split.copy.encLength : ℝ) + 2 ≤ ((F.encLength : ℝ) + 2) ^ 7 := by
    have h : ((F.encLength : ℝ) + 2) ^ 7 = ((F.encLength : ℝ) + 2) * ((F.encLength : ℝ) + 2) ^ 6 :=
      by ring
    rw [h]
    nlinarith
  have hB : ((F.split.copy.encLength : ℝ) + 2) ^ c ≤ ((F.encLength : ℝ) + 2) ^ (7 * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h7 c
  exact mul_le_mul hA hB (by positivity) (by positivity)

/-! ### The specification of the size construction -/

/-- **The size construction writes refutations** (relative to `BOGenSpec`). From a generator for
the bounded-occurrence case with depth `4544`, there is `c` such that for every unsatisfiable
CNF `F` with `m` literal occurrences and every pad of length
`2 ^ e ≥ 2 ^ (c m / log₂ log₂ (m + 4)) (|F| + 2) ^ c`, the size construction writes the erased
lines of a refutation of `F` of depth at most `4546`. **Conditional**: `BOGenSpec 4544 boGen`
for a polynomial-time `boGen` is not yet established. -/
@[blueprint "uni:ts-size-gen-spec"
  (statement := /-- \emph{(Conditional on $\mathrm{BOGenSpec}(4544,\mathrm{boGen})$.)} There is
    $c$ such that for every unsatisfiable CNF $F$ on $n$ declared variables with $m$ literal
    occurrences and every $e$ with $2^{c\,m/\log_2\log_2(m+4)}(|F|+2)^c\le2^e$, the size
    construction on $n$, the erasure of $F$ and the pad $1^{2^e}$ is the erasure of the lines
    of a PTK refutation of $F$ of depth at most $4546$. ($c=7c_0$, $c_0$ the constant of the
    specification at width $3$.) -/)]
theorem sizeGen_spec {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (h : BOGenSpec 4544 boGen) :
    ∃ c : ℕ, ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable → ∀ e : ℕ,
      (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ c ≤
        ((2 ^ e : ℕ) : ℝ) →
      ∃ ρ : PTK.Refutation F, ρ.depth ≤ 4546 ∧
        sizeGen boGen ((n, F.erase), pad e) = PTK.Derivation.erase ρ.lines := by
  obtain ⟨c₀, hc₀⟩ := h 3
  refine ⟨7 * c₀, fun n F hF e he => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · /- Step 1: `n = 0`: the empty clause is a clause, the trivial candidate. -/
    obtain ⟨ρ, hd, hρ⟩ := trivialGen_spec (nil_mem_of_not_satisfiable_zero hF)
      ((0, F.erase), pad e)
    exact ⟨ρ, by omega, by simp only [sizeGen, ↓reduceIte]; exact hρ⟩
  /- Step 2: the copy of the split of `F` is an unsatisfiable CNF of width at most `3` with at
  most five occurrences per variable, and the pad is above its threshold. -/
  have hw : F.split.copy.width ≤ 3 :=
    (CNF.width_copy_le _).trans (max_le (CNF.width_split_le F) (by norm_num))
  have hu : ¬ F.split.copy.Satisfiable := fun hs =>
    hF (CNF.satisfiable_of_split ((CNF.copy_satisfiable_iff _).1 hs))
  obtain ⟨ρ₀, hd₀, hρ₀⟩ := hc₀ _ F.split.copy hw (CNF.maxOcc_copy_le _) hu e
    ((sizeThreshold_le F c₀).trans he)
  /- Step 3: back through the copy reduction and clause splitting. -/
  obtain ⟨ρ₁, e₁, hd₁, -⟩ := PTK.ofCopyN_spec ρ₀
  obtain ⟨ρ, e₂, hd, -⟩ := PTK.ofSplitN_spec hn ρ₁
  refine ⟨ρ, hd.trans (by omega), ?_⟩
  /- Step 4: the data of the instance are the raw twins of the split and of the copy. -/
  have hG : F.erase.splitN = F.split.erase := (RawCNF.splitN_erase F).symm
  rw [e₂, e₁, ← hρ₀]
  simp only [sizeGen, Nat.pos_iff_ne_zero.1 hn, ↓reduceIte, hG, CNF.numLits_erase,
    ← CNF.copy_erase]

/-! ### The first accepted candidate and the completeness for the size bound -/

/-- **The first accepted candidate**: the first list of lines of `cs` that the verifier accepts
(depth bound `4546`, `n` variables, the clauses `G`), and `[]` if there is none. The value `[]`
occurs in no statement: every statement about it assumes that some candidate is accepted. -/
@[blueprint "uni:ts-first-accepted"
  (statement := /-- For a parsed input $(n,G)$ and a list of candidates (lists of sequents over
    $\mathbb N$): the first candidate that the verifier accepts with the depth bound $4546$, and
    the empty list if there is none. -/)]
def firstAccepted (n : ℕ) (G : RawCNF) (cs : List (PTK.Derivation ℕ)) : PTK.Derivation ℕ :=
  cs.foldr (fun π r => if Verifier.accept 4546 n G π = true then π else r) []

/-- If some candidate is accepted, so is the first accepted candidate. -/
@[blueprint "uni:ts-first-accepted-accept"
  (statement := /-- If some candidate of the list is accepted by the verifier, the first
    accepted candidate is accepted. -/)]
theorem firstAccepted_accept {n : ℕ} {G : RawCNF} {cs : List (PTK.Derivation ℕ)}
    {π : PTK.Derivation ℕ} (hπ : π ∈ cs) (h : Verifier.accept 4546 n G π = true) :
    Verifier.accept 4546 n G (firstAccepted n G cs) = true := by
  induction cs with
  | nil => simp at hπ
  | cons a cs ih =>
    rw [firstAccepted, List.foldr_cons, ← firstAccepted]
    by_cases ha : Verifier.accept 4546 n G a = true
    · simp only [ha, ↓reduceIte]
    · simp only [ha]
      rcases List.mem_cons.1 hπ with rfl | hπ
      · exact absurd h ha
      · exact ih hπ

/-- **Completeness for the size bound** (relative to `BOGenSpec`). For every family of candidate
lists that contains the size construction, there is `C₀` such that for every unsatisfiable CNF
`F` some pad of length `2 ^ e ≤ sizeBound C₀ F` makes the first accepted candidate the erasure of
a refutation of `F` of depth at most `4546`. This is the first completeness hypothesis of
`uniformMainTheorem_of_verified` for `G p = firstAccepted (cands p)`. **Conditional** on
`BOGenSpec 4544 boGen`. -/
@[blueprint "uni:ts-size-complete"
  (statement := /-- \emph{(Conditional on $\mathrm{BOGenSpec}(4544,\mathrm{boGen})$.)} There is
    $C_0$ such that for every function $\mathrm{cands}$ from pairs (parsed input, pad) to lists
    of candidates that contain the value of the size construction, every unsatisfiable CNF $F$
    on $n$ declared variables with $m$ literal occurrences has an $e$ with
    $2^e\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ at which the first accepted candidate of
    $\mathrm{cands}(d_F,1^{2^e})$ is the erasure of the lines of a PTK refutation of $F$ of depth
    at most $4546$. -/)]
theorem sizeComplete {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (h : BOGenSpec 4544 boGen) :
    ∃ C₀ : ℕ, ∀ (cands : (ℕ × RawCNF) × List Unit → List (PTK.Derivation ℕ)),
      (∀ p, sizeGen boGen p ∈ cands p) →
      ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
        ∃ (e : ℕ) (ρ : PTK.Refutation F), ρ.depth ≤ 4546 ∧
          firstAccepted n F.erase (cands ((n, F.erase), pad e)) = PTK.Derivation.erase ρ.lines ∧
          ((2 ^ e : ℕ) : ℝ) ≤ sizeBound C₀ F := by
  obtain ⟨c, hc⟩ := sizeGen_spec h
  refine ⟨c + 1 + 1, fun cands hmem n F hF => ?_⟩
  /- Step 1: the threshold `B` of `F` with the constant `c`, rounded up to an integer `T`, is
  below the threshold with `c + 1`; `pad_le_sizeBound` gives `T ≤ 2 ^ e ≤ sizeBound (c + 2) F`. -/
  set B : ℝ := (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ c
    with hB
  have hs0 := sparseExponent_nonneg F.numLits
  have hx : (2 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  have hB1 : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (one_le_pow₀ (by linarith))
  have hT : ((⌈B⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((c + 1 : ℕ) : ℝ) * sparseExponent F.numLits) *
      ((F.encLength : ℝ) + 2) ^ (c + 1) := by
    have h1 : ((⌈B⌉₊ : ℕ) : ℝ) ≤ 2 * B := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ B)
      linarith
    have h2 : (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.numLits) ≤
        (2 : ℝ) ^ (((c + 1 : ℕ) : ℝ) * sparseExponent F.numLits) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) hs0)
    have h3 : 2 * ((F.encLength : ℝ) + 2) ^ c ≤ ((F.encLength : ℝ) + 2) ^ (c + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < (F.encLength : ℝ) + 2) c]
    have h4 : 0 ≤ (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.numLits) := by positivity
    calc ((⌈B⌉₊ : ℕ) : ℝ) ≤ 2 * B := h1
      _ = (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.numLits) *
          (2 * ((F.encLength : ℝ) + 2) ^ c) := by rw [hB]; ring
      _ ≤ _ := mul_le_mul h2 h3 (by positivity) (by positivity)
  obtain ⟨e, hTe, hbound⟩ := pad_le_sizeBound F (c + 1) ⌈B⌉₊ hT
  refine ⟨e, ?_⟩
  /- Step 2: at this pad the size construction writes a refutation; the verifier accepts it,
  so the first accepted candidate is accepted, and accepted lines are erased refutations. -/
  have hBe : B ≤ ((2 ^ e : ℕ) : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hTe)
  obtain ⟨ρ, hd, hρ⟩ := hc n F hF e hBe
  have hacc : Verifier.accept 4546 n F.erase (sizeGen boGen ((n, F.erase), pad e)) = true :=
    Verifier.accept_iff.2 ⟨ρ, hd, hρ.symm⟩
  obtain ⟨ρ', hd', hρ'⟩ := Verifier.accept_iff.1 (firstAccepted_accept (hmem _) hacc)
  exact ⟨ρ', hd', hρ'.symm, hbound⟩

/-- The top-level generator restricted to the candidates that exist now: the first accepted of
the trivial candidate and the size construction. -/
@[blueprint "uni:ts-size-top-gen"
  (statement := /-- The generator that returns the first accepted of the trivial candidate and
    the size construction. -/)]
def sizeTopGen (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ)
    (p : (ℕ × RawCNF) × List Unit) : PTK.Derivation ℕ :=
  firstAccepted p.1.1 p.1.2 [trivialGen p, sizeGen boGen p]

/-- **The first completeness hypothesis of `uniformMainTheorem_of_verified`** for the generator
of the candidates that exist now (trivial, size). **Conditional** on `BOGenSpec 4544 boGen`. -/
@[blueprint "uni:ts-size-top-gen-complete"
  (statement := /-- \emph{(Conditional on $\mathrm{BOGenSpec}(4544,\mathrm{boGen})$.)} There is
    $C_0$ such that every unsatisfiable CNF $F$ has an $e$ with
    $2^e\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ at which the first accepted of the trivial
    candidate and the size construction is the erasure of the lines of a PTK refutation of $F$
    of depth at most $4546$. -/)]
theorem sizeTopGen_complete {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (h : BOGenSpec 4544 boGen) :
    ∃ C₀ : ℕ, ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ (e : ℕ) (ρ : PTK.Refutation F), ρ.depth ≤ 4546 ∧
        sizeTopGen boGen ((n, F.erase), pad e) = PTK.Derivation.erase ρ.lines ∧
        ((2 ^ e : ℕ) : ℝ) ≤ sizeBound C₀ F := by
  obtain ⟨C₀, hC₀⟩ := sizeComplete h
  exact ⟨C₀, hC₀ (fun p => [trivialGen p, sizeGen boGen p]) (fun p => by simp)⟩

end Uniform

end TC0SubExp
