import TC0SubExp.ToTuring.Parse.Parse
import TC0SubExp.ToTuring.Lib.Nat1b
import TC0SubExp.ToTuring.Machine.PadWord

/-!
# The parser of the input word is polynomial-time

New file of this project (stage U1b, part P; not part of the port). The certificate
`Uniform.polyT_parse : PolyT Uniform.parse` for the parser of `Parse.lean`, at the level of the
port (`Groundwork.PolyT`: one fragment of a four-stack machine, a polynomial bound on its
steps and on the length of the result), and its consequence for Mathlib's machines
(`Uniform.parse_machine`).

**Encodings.** The argument of `parse` is a list of bits with the port's encoding of lists of
Booleans. The result has type `ℕ × List (List (ℕ × Bool))` with the port's instances: pairs,
lists, Booleans, and **numbers in binary** (`Enc ℕ`: the list of the digits `Nat.bits`). The
number of declared variables, which is written in unary in the input word, is therefore
rewritten in binary by `PolyT.length`.

**The two folds.** Both loops are `PolyT.foldl_add` of the port (`Closure/Fold.lean`): a left
fold is polynomial-time if its step is and if every step adds at most a polynomially bounded
number of symbols to the word of the state. Here the bounds are the constants `7`
(`Parse.len_chunkStep`) and `12` (`Parse.len_step`), for **every** state and every input, so
the certificate needs no hypothesis on the word that is read.

Ported lemmas used: `PolyT.foldl_add`, `PolyT.comp`, `PolyT.snd`, `PolyT.const`, `PolyT.id'`,
`PolyT.decide_eq`, `PolyT.tail`, `PolyT.length`, `PolyT.map`, `PolyT.bval'` and the closure
lemmas that `fun_prop` finds (`cond'`, `append`, `cons'`, `headD`, `isEmpty`, pairs and
projections); `len_pair`, `len_cons`, `len_nil`, `len_bool`, `len_append`;
`Groundwork.exists_tm_padded_word`.
-/

namespace TC0SubExp

namespace Uniform

open Groundwork Turing

namespace Parse

variable {α β : Type} [Enc α] [Enc β]

/-- The word of a list with one more element at its end. -/
theorem len_snoc (l : List β) (a : β) : len (l ++ [a]) = len l + len a + 2 := by
  have h := len_append l [a]
  rw [len_cons, len_nil] at h
  omega

/-! ### The grouping -/

/-- One step of the grouping adds at most seven symbols to the state. -/
theorem len_chunkStep (s : List Bool × List (List Bool)) (b : Bool) :
    len (chunkStep s b) ≤ len s + 7 := by
  obtain ⟨cur, acc⟩ := s
  unfold chunkStep
  cases cur.tail.tail.isEmpty <;>
    simp only [Bool.cond_true, Bool.cond_false, len_pair, len_snoc, len_nil, len_bool] <;> omega

/-- The grouping by four bits is polynomial-time. -/
theorem polyT_chunk : PolyT chunk := by
  have h : PolyT fun x : List Bool => x.foldl chunkStep ([], []) :=
    PolyT.foldl_add (g := fun _ => chunkStep) PolyT.id' (PolyT.const _)
      (by unfold chunkStep; fun_prop) ⟨fun _ => 7, PB.const 7, fun _ c e _ => len_chunkStep c e⟩
  exact PolyT.snd h

/-! ### The reading machine -/

@[fun_prop] theorem isDigit' {f : α → List Bool} (hf : PolyT f) :
    PolyT fun x => isDigit (f x) :=
  PolyT.decide_eq (PolyT.tail hf) (PolyT.const _)

@[fun_prop] theorem isStop' {f : α → List Bool} (hf : PolyT f) : PolyT fun x => isStop (f x) :=
  PolyT.decide_eq hf (PolyT.const _)

@[fun_prop] theorem isLine' {f : α → List Bool} (hf : PolyT f) : PolyT fun x => isLine (f x) :=
  PolyT.decide_eq hf (PolyT.const _)

/-- One step of the reading machine is polynomial-time. -/
theorem polyT_step : PolyT fun p : State × List Bool => step p.1 p.2 := by
  unfold step
  fun_prop

/-- One step of the reading machine adds at most twelve symbols to the state. -/
theorem len_step (s : State) (g : List Bool) : len (step s g) ≤ len s + 12 := by
  obtain ⟨⟨h, n⟩, ⟨a, ds⟩, ls, cs⟩ := s
  unfold step
  cases h <;> cases a <;> cases isDigit g <;> cases isStop g <;> cases isLine g <;>
    simp only [Bool.cond_true, Bool.cond_false, len_pair, len_snoc, len_cons, len_nil, len_bool,
      len_unit] <;> omega

/-- The run of the reading machine on the groups of a word is polynomial-time. -/
theorem polyT_run : PolyT fun x : List Bool => (chunk x).foldl step init :=
  PolyT.foldl_add (g := fun _ => step) polyT_chunk (PolyT.const init)
    (by unfold step; fun_prop) ⟨fun _ => 12, PB.const 12, fun _ c e _ => len_step c e⟩

/-! ### The result -/

@[fun_prop] theorem litOf' {f : α → List Bool × Bool} (hf : PolyT f) :
    PolyT fun x => litOf (f x) := by
  unfold litOf
  fun_prop

/-- Reading the result off the last state is polynomial-time. -/
theorem polyT_finish : PolyT finish := by
  unfold finish
  fun_prop

end Parse

/-- **The parser is polynomial-time**, at the level of the port: one fragment of a four-stack
machine turns the word of a list of bits `x` into the word of `parse x` (numbers in binary)
within `c (len x + 1) ^ c` steps. -/
@[blueprint "uni:parse-poly-time"
  (statement := /-- \emph{The parser is polynomial-time.} The function $\mathrm{parse}$ is
    computed in polynomial time in the sense of the certificates (`PolyT`), for the encodings
    of the port: the argument is a list of bits, and in the result all numbers (the number of
    declared variables and the indices of the variables) are written in binary. The proof is a
    composition of two left folds whose steps add a bounded number of symbols to the state
    (at most $7$ and at most $12$) and of one map. -/)]
theorem polyT_parse : PolyT parse := by
  have h := PolyT.comp Parse.polyT_finish Parse.polyT_run
  exact h

/-- A function of the parsed data is polynomial-time as a function of the input word. -/
theorem polyT_comp_parse {β : Type} [Enc β] {G : ℕ × List (List (ℕ × Bool)) → β}
    (hG : PolyT G) :
    PolyT fun x : List Bool => G (parse x) :=
  PolyT.comp hG polyT_parse

/-- **A machine that parses its input.** Let `e` (an exponent) and `G` (a generator with
values in words of bits) be polynomial-time functions of the parsed data, `G` also of a pad.
There are one machine of Mathlib with finite alphabets and one constant `q` such that on the
word of every CNF `F` on `n` declared variables the machine halts with
`G ((n, clauses of F), pad)`, the pad of length `2 ^ e (n, clauses of F)`, within
`q (|encCNF F| + 2 ^ e + 1) ^ q` steps. -/
@[blueprint "uni:parse-machine"
  (statement := /-- Let $e$ map parsed data (a number and a list of lists of pairs of a number
    and a bit, numbers in binary) to numbers, and let $G$ map pairs (parsed data, list of units)
    to words of bits, both polynomial-time in the sense of the certificates. Then there are a
    multi-stack Turing machine $M$ of Mathlib with finite alphabets and a constant $q$ such
    that for every $n$ and every CNF $F$ on $n$ declared variables, with $d_F$ the pair of $n$
    and the clauses of $F$ (each literal $(i,b)$ as the number $i$ and the bit $b$): $M$
    outputs $G(d_F,1^{2^{e(d_F)}})$ on the input word of $F$ within
    $q\,(|x|+2^{e(d_F)}+1)^q$ steps, $x$ the input word of $F$. -/)]
theorem parse_machine {e : ℕ × List (List (ℕ × Bool)) → ℕ}
    {G : (ℕ × List (List (ℕ × Bool))) × List Unit → List Bool} (he : PolyT e) (hG : PolyT G) :
    ∃ (M : TM2ComputableAux Bool Bool) (q : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (n : ℕ) (F : CNF n),
        OutputsWithin M (encCNF F)
          (G ((n, F.map (·.map fun l => (l.1.val, l.2))),
            PaddedDescent.pad (e (n, F.map (·.map fun l => (l.1.val, l.2))))))
          (q * ((encCNF F).length + 2 ^ e (n, F.map (·.map fun l => (l.1.val, l.2))) + 1) ^ q) := by
  have he' : PolyT fun x : List Bool => e (parse x) := polyT_comp_parse he
  have hA : PolyT fun p : List Bool × List Unit => G (parse p.1, p.2) :=
    PolyT.comp hG (PolyT.prodMk (PolyT.comp polyT_parse (PolyT.fst PolyT.id'))
      (PolyT.snd PolyT.id'))
  obtain ⟨M, q, hfin, hM⟩ := exists_tm_padded_word he' hA
  refine ⟨M, q, hfin, fun n F => ?_⟩
  have h := hM (encCNF F)
  simp only [parse_encCNF] at h
  exact h

end Uniform

end TC0SubExp
