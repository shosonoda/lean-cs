import TC0SubExp.Uniform.Pilot.CopyUniform
import TC0SubExp.ToTuring.PaddedDescent.Pad
import TC0SubExp.ArithImpl.MainStrong

/-!
# The specification of a generator for the bounded-occurrence case (stage P2, part TS)

The top level of the uniformity theorem is built from one
function `boGen` that writes refutations of CNFs of bounded width in which every variable occurs
in at most five clauses. This file states what is assumed of it, `BOGenSpec D boGen`, and checks
that the assumption is not contradictory.

* `BOGenSpec D boGen`: for every width bound `w` there is `c` such that, for every unsatisfiable
  CNF `H` on `m` declared variables of width at most `w` and occurrence number at most `5`, on
  every pad of length `2 ^ e ≥ 2 ^ (c m / log₂ log₂ (m + 4)) (|H| + 2) ^ c` the value of `boGen`
  on `((m, erasure of H), pad)` is the erasure of the lines of a refutation of `H` of depth at
  most `D`. The input type is the type of the top level (`Top/Search.lean`): the parsed input
  `(n, raw clauses)` and a pad. The threshold is the size bound of the library's
  bounded-occurrence theorem (`boundedOccRefutable_of_arithPackage`), with the same `m` (the
  declared variables) and the same `sparseExponent`; only `c` depends on `w`.
* `exists_boGenSpec`: some function satisfies `BOGenSpec 4544` (by choice, from the library's
  existence theorem with the constructed arithmetic package). **This shows consistency only.**
  The function is not computable and not polynomial-time, and for such a function the threshold
  says nothing (the pad is not needed to choose a refutation). Every statement that assumes
  `BOGenSpec` together with a certificate of polynomial time of `boGen` is conditional until a
  polynomial-time generator with this specification is constructed (stage M4).
-/

namespace TC0SubExp

/-- The erasure of CNFs on a fixed number of variables is injective. -/
@[blueprint "uni:ts-cnf-erase-injective"
  (statement := /-- For a fixed number $n$ of variables, two CNFs with the same erasure (raw
    CNF) are equal. -/)]
theorem CNF.erase_injective {n : ℕ} : Function.Injective (CNF.erase (n := n)) := by
  have hl : Function.Injective fun l : Fin n × Bool => (l.1.val, l.2) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Fin.ext h1, h2]
  exact List.map_injective_iff.2 (List.map_injective_iff.2 hl)

namespace Uniform

open PaddedDescent

/-- **The specification of a generator for the bounded-occurrence case.** For every width bound
`w` there is `c` such that for every unsatisfiable CNF `H` on `m` declared variables of width at
most `w` with at most five occurrences per variable, on every pad of length
`2 ^ e ≥ 2 ^ (c · m / log₂ log₂ (m + 4)) (|H| + 2) ^ c`, `boGen` writes the erased lines of a
refutation of `H` of depth at most `D`. It is a hypothesis of the size and width constructions,
which are statements relative to it; it is discharged by the polynomial-time generator `boGenT`
(`Final.boGenT_spec`, `Final.boGenT_polyTime` in `Top/Final.lean`). -/
@[blueprint "uni:bo-gen-spec"
  (statement := /-- For $D\in\mathbb N$ and a function $\mathrm{boGen}$ from pairs (parsed
    input $(m,\text{raw clauses})$, list of units) to lists of sequents over $\mathbb N$,
    $\mathrm{BOGenSpec}(D,\mathrm{boGen})$ is the statement: for every $w$ there is $c$ such
    that for every unsatisfiable CNF $H$ on $m$ declared variables of width at most $w$ in which
    every variable occurs in at most $5$ clauses, and every $e$ with
    $2^{c\,m/\log_2\log_2(m+4)}(|H|+2)^c\le2^e$, the value of $\mathrm{boGen}$ on $m$, the
    erasure of $H$ and the pad $1^{2^e}$ is the erasure of the lines of a PTK refutation of $H$
    of depth at most $D$. -/)]
def BOGenSpec (D : ℕ) (boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ) : Prop :=
  ∀ w : ℕ, ∃ c : ℕ, ∀ (m : ℕ) (H : CNF m), H.width ≤ w → H.maxOcc ≤ 5 → ¬ H.Satisfiable →
    ∀ e : ℕ, (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤
        ((2 ^ e : ℕ) : ℝ) →
      ∃ ρ : PTK.Refutation H, ρ.depth ≤ D ∧
        boGen ((m, H.erase), pad e) = PTK.Derivation.erase ρ.lines

/-- The specification is monotone in the depth. -/
@[blueprint "uni:bo-gen-spec-mono"
  (statement := /-- $\mathrm{BOGenSpec}(D,\mathrm{boGen})$ implies
    $\mathrm{BOGenSpec}(D',\mathrm{boGen})$ for $D\le D'$. -/)]
theorem BOGenSpec.mono {D D' : ℕ} {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (h : BOGenSpec D boGen) (hD : D ≤ D') : BOGenSpec D' boGen := fun w => by
  obtain ⟨c, hc⟩ := h w
  refine ⟨c, fun m H hw ho hu e he => ?_⟩
  obtain ⟨ρ, hd, hρ⟩ := hc m H hw ho hu e he
  exact ⟨ρ, hd.trans hD, hρ⟩

/-- **The specification is satisfiable** (consistency check only). Some function, chosen from
the library's theorem `boundedOccRefutable_of_arithPackage` for the constructed arithmetic
package (depth `4544`), satisfies `BOGenSpec 4544`. The function is neither computable nor
polynomial-time, so it discharges no statement that also assumes a certificate of polynomial
time; the generator that does is `boGenT` of `Top/Final.lean`. -/
@[blueprint "uni:exists-bo-gen-spec"
  (statement := /-- Some function satisfies $\mathrm{BOGenSpec}(4544,\cdot)$: on the erasure of
    an unsatisfiable CNF $H$ of bounded width with at most five occurrences per variable it
    returns the erasure of a refutation of $H$ of depth at most $4544$ chosen by the
    bounded-occurrence theorem, whatever the pad. (A consistency check of the hypothesis; the
    function is not claimed to be computable in polynomial time.) -/)]
theorem exists_boGenSpec :
    ∃ boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ, BOGenSpec 4544 boGen := by
  classical
  /- Step 1: the generator chooses, for a parsed input that is the erasure of some CNF with a
  refutation of depth at most `4544`, the erasure of such a refutation. -/
  let P : ℕ × RawCNF → PTK.Derivation ℕ → Prop := fun d π =>
    ∃ (m : ℕ) (H : CNF m) (ρ : PTK.Refutation H), d = (m, H.erase) ∧ ρ.depth ≤ 4544 ∧
      PTK.Derivation.erase ρ.lines = π
  refine ⟨fun p => if h : ∃ π, P p.1 π then h.choose else [], fun w => ?_⟩
  /- Step 2: the library's bounded-occurrence theorem at width `w`; the constant is not used. -/
  obtain ⟨c, hc⟩ := boundedOccRefutable_of_arithPackage ArithImpl.arithPackage w
  refine ⟨c, fun m H hw hocc hunsat e _ => ?_⟩
  obtain ⟨π₀, hd₀, -⟩ := hc m H hw hocc hunsat
  have hex : ∃ π, P (m, H.erase) π :=
    ⟨_, m, H, π₀, rfl, hd₀.trans_eq compileDepth_arithPackage, rfl⟩
  /- Step 3: the chosen lines are the erasure of a refutation of a CNF with the same erasure,
  which is `H` (the erasure is injective). -/
  obtain ⟨m', H', ρ, hd, hdep, he⟩ := hex.choose_spec
  obtain ⟨rfl, hH⟩ := Prod.mk.inj hd
  cases CNF.erase_injective hH
  refine ⟨ρ, hdep, ?_⟩
  simp only [hex, ↓reduceDIte]
  exact he.symm

end Uniform

end TC0SubExp
