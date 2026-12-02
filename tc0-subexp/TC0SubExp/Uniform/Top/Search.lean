import TC0SubExp.Uniform.Pilot.TargetBridge
import TC0SubExp.Uniform.Pilot.BridgeFormulaInstance
import TC0SubExp.Uniform.Pilot.BridgeModPrims
import TC0SubExp.Uniform.Top.AcceptCert
import TC0SubExp.ToTuring.Parse.ParseUnary
import TC0SubExp.ToTuring.Machine.PadSearch

/-!
# The uniformity theorem from a search over the pad (stage P2, part SM)

The top level: the machine tries the pads of
length `1, 2, 4, …`, and at each pad runs a generator and a test on the parsed input; it stops
at the first pad that the test accepts. The exponent of the pad is therefore found by the
machine, never computed, and the constants of the library appear only in the proof that an
accepted pad exists below each bound.

* `uniformMainTheorem_of_search`: the frozen `UniformMainTheorem` from a generator `G` and a
  test `ok` of the parsed input and a pad, both polynomial-time in the bridge model, the
  soundness of the test (an accepted pad gives the erased lines of a refutation of depth at most
  `4546`) and its completeness (for every unsatisfiable `F` an accepted pad below the size bound
  and, for every width bound `k`, one below the width bound). The **least** accepted pad is below
  both, and the machine stops there: the time of all failed attempts is in the bound of
  `Groundwork.exists_tm_padded_search`.
* `uniformMainTheorem_of_verified`: the same with the verifier of `Top/Accept.lean` as the test,
  `ok p = accept 4546 n G' (G p)`. Its soundness is `Verifier.accept_iff`, its certificate
  `Verifier.accept_polyTime` at the machine model; the hypotheses left are the certificate of
  `G` and the existence of the two pads at which `G` writes a refutation.

**Satisfiable inputs and words that are not words of CNFs.** On them the machine halts only if
some pad is accepted; for a satisfiable CNF the verifier accepts no pad (it accepts only
refutations), so the machine does not halt. The frozen statement is the promise form and says
nothing about these inputs. A total form would run a clock of the size bound alongside the
search; that needs the integer value of `2 ^ (C₀ m / log₂ log₂ (m + 4)) (|F| + 2) ^ C₀`, which
the machine never computes here (Section 2.3 of the note); it is not built.
-/

namespace TC0SubExp

namespace Uniform

open Groundwork Turing PaddedDescent

/-! ### The output word of an erased list of lines -/

/-- The printer writes the output word of the lines of a derivation over `Fin n` from their
erasure (variables written as numbers). -/
@[blueprint "uni:search-print-erase"
  (statement := /-- For a list $\pi$ of sequents over the variables $x_0,\dots,x_{n-1}$, the
    printer applied to the erasure of $\pi$ (every $x_i$ written as the number $i$) returns the
    output word of $\pi$. -/)]
theorem printProof_erase {n : ℕ} (π : PTK.Derivation (Fin n)) :
    printProof id (PTK.Derivation.erase π) = encProof π := by
  rw [printProof_eq]
  change encProofW id (π.map (Sequent.subst fun v => Formula.var (Fin.val v))) = encProof π
  rw [encProofW_map_subst, encProofW_val]

/-! ### The parsed input in the bridge model -/

/-- The parser with clamped indices, followed by the identity on the pad, is polynomial-time in
the bridge model (numbers in unary). -/
@[blueprint "uni:search-parse-pad-poly-time"
  (statement := /-- In the bridge model (numbers in unary), the map from a pair (word of bits,
    pad) to the pair (parsed input with clamped indices, pad) is polynomial-time. -/)]
theorem parseN_pad_polyTime :
    PolyTime fun p : List Bool × List Unit => ((parseN p.1, p.2) : (ℕ × RawCNF) × List Unit) := by
  have hP : PolyTime (fun x : List Bool => (parseN x : ℕ × RawCNF)) :=
    polyT_parseN_of_unary Bridge.unaryEnc fun _ => rfl
  exact PolyTime.prodMk (PolyTime.comp hP (PolyTime.fst PolyTime.id'))
    (PolyTime.snd PolyTime.id')

/-! ### The search -/

/-- **From a search over the pad in the bridge model to the uniformity theorem.** Let `G` (the
generator) and `ok` (the test), from the parsed input `(n, clauses)` and a pad to lists of
sequents over `ℕ` and to bits, be polynomial-time in the bridge model. Assume that an accepted
pad gives the erased lines of a refutation of depth at most `4546` (`hsound`), and that for
every unsatisfiable `F` some accepted pad is below the size bound with the constant `C₀` and,
for every `k` that bounds the width of `F`, some accepted pad is below the width bound with the
constants `C` (`hcomp`). Then `UniformMainTheorem` holds, with the constants `q (C₀ + 6)` and
`q (C k + 6)` for the constant `q` of the machine. -/
@[blueprint "uni:main-of-search"
  (statement := /-- Let $G$ map pairs (parsed input $(n,\text{clauses})$, list of units) to
    lists of sequents over $\mathbb N$ and $\mathrm{ok}$ map such pairs to bits, both
    polynomial-time in the bridge model. Assume (soundness) that for every CNF $F$ on $n$
    declared variables and every $e$ with $\mathrm{ok}(d_F,1^{2^e})$, $G(d_F,1^{2^e})$ is the
    erasure of the lines of a PTK refutation of $F$ of depth at most $4546$, where $d_F$ is $n$
    with the clauses of $F$; and (completeness) that there are $C_0$ and $C$ such that for every
    unsatisfiable $F$ some $e$ with $\mathrm{ok}(d_F,1^{2^e})$ has
    $2^e\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$, and for every $k$ that bounds the width
    of $F$ some $e$ with $\mathrm{ok}(d_F,1^{2^e})$ has $2^e\le2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$.
    Then the uniformity theorem (machine form) holds. The machine parses its input and tries the
    pads of length $1,2,4,\dots$; it stops at the least accepted pad, which is below both
    bounds. -/)]
theorem uniformMainTheorem_of_search {G : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    {ok : (ℕ × RawCNF) × List Unit → Bool} (hG : PolyTime G) (hok : PolyTime ok)
    (hsound : ∀ (n : ℕ) (F : CNF n) (e : ℕ), ok ((n, F.erase), pad e) = true →
      ∃ ρ : PTK.Refutation F, ρ.depth ≤ 4546 ∧
        G ((n, F.erase), pad e) = PTK.Derivation.erase ρ.lines)
    (C₀ : ℕ) (C : ℕ → ℕ)
    (hcomp : ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      (∃ e, ok ((n, F.erase), pad e) = true ∧ ((2 ^ e : ℕ) : ℝ) ≤ sizeBound C₀ F) ∧
      ∀ k : ℕ, F.width ≤ k → ∃ e, ok ((n, F.erase), pad e) = true ∧
        ((2 ^ e : ℕ) : ℝ) ≤ widthBound C k F) :
    UniformMainTheorem := by
  /- Step 1: the test and the generator followed by the printer, as functions of the input
  word and the pad, are polynomial-time (`PolyT`). -/
  have hix : @PolyT ℕ ℕ Bridge.unaryEnc inferInstance (id : ℕ → ℕ) :=
    @polyT_of_unary ℕ Bridge.unaryEnc id (@PolyT.id' ℕ Bridge.unaryEnc)
  have hGp : PolyTime fun p : List Bool × List Unit => G (parseN p.1, p.2) :=
    PolyTime.comp hG parseN_pad_polyTime
  have hA : PolyT fun p : List Bool × List Unit => printProof id (G (parseN p.1, p.2)) :=
    @polyT_printProof (List Bool × List Unit) ℕ _ Bridge.unaryEnc id hix _ hGp
  have hok' : PolyT fun p : List Bool × List Unit => ok (parseN p.1, p.2) :=
    PolyTime.comp hok parseN_pad_polyTime
  /- Step 2: the search machine. -/
  obtain ⟨N, q, hfin, hN⟩ := exists_tm_padded_search hok' hA
  refine ⟨N, q * (C₀ + 6), fun k => q * (C k + 6), hfin, fun n F hF => ?_⟩
  have hx : parseN (encCNF F) = (n, F.erase) := parseN_encCNF F
  /- Step 3: the least accepted pad, below the pad of the size bound. -/
  obtain ⟨⟨eS, hokS, hS⟩, hW⟩ := hcomp n F hF
  obtain ⟨e₁, he₁, hok₁, hmin, hrun⟩ := hN (encCNF F) eS (by rw [hx]; exact hokS)
  rw [hx] at hok₁ hrun
  obtain ⟨ρ, hd, hρ⟩ := hsound n F e₁ hok₁
  have hpow : ∀ e, e₁ ≤ e → ((2 ^ e₁ : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := fun e he =>
    Nat.cast_le.2 (Nat.pow_le_pow_right (by norm_num) he)
  /- Step 4: the output, and the two bounds on the number of steps. -/
  refine ⟨ρ, q * ((encCNF F).length + 2 ^ e₁ + 1) ^ q, hd, ?_,
    steps_le_sizeBound F ((hpow eS he₁).trans hS), fun k hk => ?_⟩
  · rw [hρ, printProof_erase] at hrun
    exact hrun
  · obtain ⟨eW, hokW, hW'⟩ := hW k hk
    have hle : e₁ ≤ eW := by
      by_contra hlt
      have h := hmin eW (by omega)
      rw [hx, hokW] at h
      exact Bool.noConfusion h
    exact steps_le_widthBound F ((hpow eW hle).trans hW')

/-! ### The search with the verifier as test -/

/-- The test of the search with the verifier: the lines that `G` writes on the parsed input
and the pad are accepted by the verifier of `Top/Accept.lean` with the depth bound `4546`. -/
@[blueprint "uni:search-verified-ok"
  (statement := /-- The \emph{verified test} of a generator $G$ accepts a pair (parsed input
    $(n,\text{clauses})$, pad) if the verifier accepts the lines $G$ writes on it, with the depth
    bound $4546$, the $n$ variables and the clauses. -/)]
def verifiedOk (G : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ)
    (p : (ℕ × RawCNF) × List Unit) : Bool :=
  Verifier.accept 4546 p.1.1 p.1.2 (G p)

/-- The verified test is polynomial-time in the bridge model if the generator is (the
certificate of the verifier at the machine model). -/
@[blueprint "uni:search-verified-ok-poly-time"
  (statement := /-- If $G$ is polynomial-time in the bridge model, so is its verified test. -/)]
theorem verifiedOk_polyTime {G : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hG : PolyTime G) : PolyTime (verifiedOk G) := by
  let := Bridge.formulaModel
  have := Bridge.depthPrims
  exact Verifier.accept_polyTime (PolyTime.const 4546) (by fun_prop) (by fun_prop) hG

/-- **The uniformity theorem from a generator that some pad below each bound makes write a
refutation.** Let `G` be polynomial-time in the bridge model, and let there be constants `C₀`,
`C` such that for every unsatisfiable CNF `F` there are a pad below the size bound and, for
every width bound `k`, a pad below the width bound, at which `G` writes the erased lines of a
refutation of `F` of depth at most `4546`. Then `UniformMainTheorem` holds: the machine stops at
the least pad whose lines the verifier accepts. -/
@[blueprint "uni:main-of-verified"
  (statement := /-- Let $G$ map pairs (parsed input, list of units) to lists of sequents over
    $\mathbb N$, polynomial-time in the bridge model. Assume that there are $C_0$ and $C$ such
    that for every unsatisfiable CNF $F$ on $n$ declared variables, with $d_F$ the pair of $n$
    and the clauses of $F$: some $e$ with $2^e\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$
    and, for every $k$ that bounds the width of $F$, some $e$ with
    $2^e\le2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ make $G(d_F,1^{2^e})$ the erasure of the lines of a
    PTK refutation of $F$ of depth at most $4546$. Then the uniformity theorem (machine form)
    holds. -/)]
theorem uniformMainTheorem_of_verified {G : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hG : PolyTime G) (C₀ : ℕ) (C : ℕ → ℕ)
    (hcomp : ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      (∃ (e : ℕ) (ρ : PTK.Refutation F), ρ.depth ≤ 4546 ∧
        G ((n, F.erase), pad e) = PTK.Derivation.erase ρ.lines ∧
        ((2 ^ e : ℕ) : ℝ) ≤ sizeBound C₀ F) ∧
      ∀ k : ℕ, F.width ≤ k → ∃ (e : ℕ) (ρ : PTK.Refutation F), ρ.depth ≤ 4546 ∧
        G ((n, F.erase), pad e) = PTK.Derivation.erase ρ.lines ∧
        ((2 ^ e : ℕ) : ℝ) ≤ widthBound C k F) :
    UniformMainTheorem := by
  /- Soundness and completeness of the test are the two directions of `accept_iff`. -/
  have hacc : ∀ (n : ℕ) (F : CNF n) (e : ℕ), verifiedOk G ((n, F.erase), pad e) = true ↔
      ∃ ρ : PTK.Refutation F, ρ.depth ≤ 4546 ∧
        PTK.Derivation.erase ρ.lines = G ((n, F.erase), pad e) := fun _ _ _ =>
    Verifier.accept_iff
  refine uniformMainTheorem_of_search hG (verifiedOk_polyTime hG) (fun n F e h => ?_) C₀ C
    fun n F hF => ⟨?_, fun k hk => ?_⟩
  · obtain ⟨ρ, hd, hρ⟩ := (hacc n F e).1 h
    exact ⟨ρ, hd, hρ.symm⟩
  · obtain ⟨e, ρ, hd, hρ, hb⟩ := (hcomp n F hF).1
    exact ⟨e, (hacc n F e).2 ⟨ρ, hd, hρ.symm⟩, hb⟩
  · obtain ⟨e, ρ, hd, hρ, hb⟩ := (hcomp n F hF).2 k hk
    exact ⟨e, (hacc n F e).2 ⟨ρ, hd, hρ.symm⟩, hb⟩

end Uniform

end TC0SubExp
