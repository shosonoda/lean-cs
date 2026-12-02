import TC0SubExp.Uniform.Defs
import TC0SubExp.ToTuring.Lib.Nat1

/-!
# A parser of the input word of the uniformity theorem

New file of this project (stage U1b, part P; not part of the port). The machine of
`Uniform.UniformMainTheorem` receives the word `Uniform.encCNF F` of a CNF `F`: bits, four per
token; the number of declared variables in unary; the clauses as lists of literals with binary
indices. This file defines the function

`Uniform.parse : List Bool → ℕ × List (List (ℕ × Bool))`

on **every** word of bits and proves that on the word of a CNF it returns the number of
declared variables and the clauses with their indices as numbers (`Uniform.parse_encCNF`).
The certificate that `parse` is polynomial-time is in `ParseCert.lean`.

The parser is two left folds and one map, written so that every step of a fold changes its
state by a bounded amount (the hypothesis of the folds of the port,
`Groundwork.PolyT.foldl_add`):

1. `Parse.chunk`: the bits are grouped by four (a group is the word `Tok.bits t` of a token;
   up to three bits at the end of a word whose length is not a multiple of four are dropped);
2. `Parse.step`: a machine with a state reads the groups. Before the first `stop` it counts
   the groups (the header). Afterwards a digit is added to the number being read, `stop` ends
   the number, the next group is then the sign and ends the literal, `line` ends the clause;
   every other group is skipped;
3. `Parse.finish`: the lists of digits are replaced by their values.

From the port the file uses only the definition `Groundwork.PolyT.bval` (the value of a list
of binary digits) and the ported lemma `Groundwork.PolyT.bval_bits`.
-/

namespace TC0SubExp

namespace Uniform

open Groundwork

namespace Parse

/-! ### Groups of four bits -/

/-- One step of the grouping. The state is the group being read and the list of the finished
groups; a bit is added at the end of the group, and a group with four bits is finished. -/
def chunkStep (s : List Bool × List (List Bool)) (b : Bool) : List Bool × List (List Bool) :=
  bif s.1.tail.tail.isEmpty then (s.1 ++ [b], s.2) else ([], s.2 ++ [s.1 ++ [b]])

/-- The groups of four bits of a word, in order (the last one to three bits of a word whose
length is not a multiple of four are dropped). -/
@[blueprint "uni:parse-chunk"
  (statement := /-- \emph{Grouping.} A word of bits is cut into groups of four bits, from the
    left; if its length is not a multiple of four, the last one to three bits are dropped. The
    groups of the word of a list of tokens are the four-bit words of the tokens. -/)]
def chunk (x : List Bool) : List (List Bool) := (x.foldl chunkStep ([], [])).2

/-! ### The machine that reads the groups -/

/-- The group is a binary digit (the token `zero` or `one`). -/
def isDigit (g : List Bool) : Bool := decide (g.tail = [false, false, false])

/-- The group is the token `stop`. -/
def isStop (g : List Bool) : Bool := decide (g = [false, true, false, false])

/-- The group is the token `line`. -/
def isLine (g : List Bool) : Bool := decide (g = [true, false, false, true])

/-- The states of the parser: whether the header is finished and the tokens counted in the
header; whether a sign is expected and the digits of the number being read (lowest first); the
literals of the clause being read and the finished clauses. A literal is the list of the
digits of its index and its sign. -/
abbrev State : Type :=
  (Bool × List Unit) × (Bool × List Bool) ×
    (List (List Bool × Bool) × List (List (List Bool × Bool)))

/-- The initial state of the parser. -/
def init : State := ((false, []), (false, []), ([], []))

/-- One step of the parser, on a group of four bits. In the header (before the first `stop`)
every group is counted. Afterwards: if a sign is expected, the group is read as the sign and
the literal is finished; else a digit is added to the number, `stop` ends the number, `line`
ends the clause, and every other group is skipped. -/
@[blueprint "uni:parse-step"
  (statement := /-- \emph{The reading machine.} A state consists of: a flag ``the header is
    finished'' and a counter; a flag ``a sign is expected'' and the digits of the number being
    read; the literals of the clause being read; the finished clauses. On a token, before the
    first \texttt{stop}: \texttt{stop} sets the first flag, every other token increases the
    counter. Afterwards: if a sign is expected, the token is read as the sign, the literal
    (digits, sign) is added to the clause, and the flag and the digits are reset; otherwise a
    digit is added to the digits, \texttt{stop} sets the flag ``a sign is expected'',
    \texttt{line} adds the clause to the finished clauses and starts a new one, and every other
    token is skipped. Every step adds a bounded number of symbols to the state. -/)]
def step (s : State) (g : List Bool) : State :=
  bif s.1.1 then
    bif s.2.1.1 then (s.1, (false, []), (s.2.2.1 ++ [(s.2.1.2, g.headD false)], s.2.2.2))
    else bif isDigit g then (s.1, (false, s.2.1.2 ++ [g.headD false]), s.2.2)
    else bif isStop g then (s.1, (true, s.2.1.2), s.2.2)
    else bif isLine g then (s.1, (false, []), ([], s.2.2.2 ++ [s.2.2.1]))
    else s
  else
    bif isStop g then ((true, s.1.2), s.2) else ((false, () :: s.1.2), s.2)

/-- A literal read by the parser (digits of the index, sign) as a pair (index, sign). -/
def litOf (l : List Bool × Bool) : ℕ × Bool := (PolyT.bval l.1, l.2)

/-- The result read off the last state: the counter of the header and the finished clauses,
with the digits of each index replaced by their value. -/
def finish (s : State) : ℕ × List (List (ℕ × Bool)) :=
  (s.1.2.length, s.2.2.2.map fun c => c.map litOf)

end Parse

/-- **The parser of the input word.** The word of bits is cut into groups of four bits, the
groups are read by the machine `Parse.step` from the state `Parse.init`, and the result is read
off the last state: the number of tokens before the first `stop`, and the clauses as lists of
pairs (index, sign). It is defined on every word; `parse_encCNF` says what it returns on the
word of a CNF. -/
@[blueprint "uni:parse"
  (statement := /-- \emph{The parser.} $\mathrm{parse}$ maps a word of bits to a pair of a
    number and a list of lists of pairs (number, bit): the word is cut into groups of four
    bits, the groups are read by the reading machine from its initial state, and the result is
    the counter of the header together with the finished clauses, in which the digits of every
    index are replaced by the number they write (lowest digit first). It is a total function;
    nothing is checked. -/)]
def parse (x : List Bool) : ℕ × List (List (ℕ × Bool)) :=
  Parse.finish ((Parse.chunk x).foldl Parse.step Parse.init)

namespace Parse

/-! ### Correctness of the grouping -/

theorem foldl_chunkStep_bits (t : Tok) (acc : List (List Bool)) :
    t.bits.foldl chunkStep ([], acc) = ([], acc ++ [t.bits]) := by
  cases t <;> rfl

theorem foldl_chunkStep_bitsOf (w : List Tok) (acc : List (List Bool)) :
    (bitsOf w).foldl chunkStep ([], acc) = ([], acc ++ w.map Tok.bits) := by
  induction w generalizing acc with
  | nil => simp [bitsOf]
  | cons t w ih =>
    have h : bitsOf (t :: w) = t.bits ++ bitsOf w := by simp [bitsOf]
    rw [h, List.foldl_append, foldl_chunkStep_bits, ih, List.map_cons, List.append_assoc,
      List.singleton_append]

/-- The groups of the word of a list of tokens are the four-bit words of the tokens. -/
theorem chunk_bitsOf (w : List Tok) : chunk (bitsOf w) = w.map Tok.bits := by
  simp [chunk, foldl_chunkStep_bitsOf]

/-! ### Correctness of the reading machine -/

section step

variable (n : List Unit) (ds : List Bool) (ls : List (List Bool × Bool))
  (cs : List (List (List Bool × Bool)))

theorem step_header (a : Bool) : step ((false, n), (a, ds), (ls, cs)) Tok.one.bits =
    ((false, () :: n), (a, ds), (ls, cs)) := rfl

theorem step_header_stop (a : Bool) : step ((false, n), (a, ds), (ls, cs)) Tok.stop.bits =
    ((true, n), (a, ds), (ls, cs)) := rfl

theorem step_digit (b : Bool) : step ((true, n), (false, ds), (ls, cs)) (Tok.digit b).bits =
    ((true, n), (false, ds ++ [b]), (ls, cs)) := by
  cases b <;> rfl

theorem step_stop : step ((true, n), (false, ds), (ls, cs)) Tok.stop.bits =
    ((true, n), (true, ds), (ls, cs)) := rfl

theorem step_sign (b : Bool) : step ((true, n), (true, ds), (ls, cs)) (Tok.digit b).bits =
    ((true, n), (false, []), (ls ++ [(ds, b)], cs)) := by
  cases b <;> rfl

theorem step_line : step ((true, n), (false, ds), (ls, cs)) Tok.line.bits =
    ((true, n), (false, []), ([], cs ++ [ls])) := rfl

end step

/-- The header: `k` tokens `one` increase the counter by `k`. -/
theorem foldl_step_ones (k : ℕ) (n : List Unit) (r : (Bool × List Bool) ×
    (List (List Bool × Bool) × List (List (List Bool × Bool)))) :
    ((List.replicate k Tok.one).map Tok.bits).foldl step ((false, n), r) =
      ((false, List.replicate k () ++ n), r) := by
  obtain ⟨⟨a, ds⟩, ls, cs⟩ := r
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.foldl_cons, step_header, ih,
      List.replicate_succ', List.append_assoc, List.singleton_append]

/-- A word of digits is added to the digits of the number being read. -/
theorem foldl_step_digits (w : List Bool) (n : List Unit) (ds : List Bool)
    (ls : List (List Bool × Bool)) (cs : List (List (List Bool × Bool))) :
    ((w.map Tok.digit).map Tok.bits).foldl step ((true, n), (false, ds), (ls, cs)) =
      ((true, n), (false, ds ++ w), (ls, cs)) := by
  induction w generalizing ds with
  | nil => simp
  | cons b w ih =>
    rw [List.map_cons, List.map_cons, List.foldl_cons, step_digit, ih, List.append_assoc,
      List.singleton_append]

/-- The word of a literal adds the literal (digits of the index, sign) to the clause. -/
theorem foldl_step_lit {m : ℕ} (l : Lit m) (n : List Unit) (ls : List (List Bool × Bool))
    (cs : List (List (List Bool × Bool))) :
    ((encLit l).map Tok.bits).foldl step ((true, n), (false, []), (ls, cs)) =
      ((true, n), (false, []), (ls ++ [(Nat.bits l.1.val, l.2)], cs)) := by
  simp only [encLit, encNat, List.map_append, List.foldl_append, foldl_step_digits,
    List.nil_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, step_stop,
    step_sign]

/-- The literals of a clause, one after the other. -/
theorem foldl_step_lits {m : ℕ} (C : Clause m) (n : List Unit) (ls : List (List Bool × Bool))
    (cs : List (List (List Bool × Bool))) :
    ((C.flatMap encLit).map Tok.bits).foldl step ((true, n), (false, []), (ls, cs)) =
      ((true, n), (false, []), (ls ++ C.map fun l => (Nat.bits l.1.val, l.2), cs)) := by
  induction C generalizing ls with
  | nil => simp
  | cons l C ih =>
    rw [List.flatMap_cons, List.map_append, List.foldl_append, foldl_step_lit, ih,
      List.map_cons, List.append_assoc, List.singleton_append]

/-- The word of a clause adds the clause to the finished clauses. -/
theorem foldl_step_clause {m : ℕ} (C : Clause m) (n : List Unit)
    (cs : List (List (List Bool × Bool))) :
    ((encClause C).map Tok.bits).foldl step ((true, n), (false, []), ([], cs)) =
      ((true, n), (false, []), ([], cs ++ [C.map fun l => (Nat.bits l.1.val, l.2)])) := by
  simp only [encClause, List.map_append, List.foldl_append, foldl_step_lits, List.nil_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, step_line]

/-- The words of the clauses of a CNF, one after the other. -/
theorem foldl_step_clauses {m : ℕ} (F : CNF m) (n : List Unit)
    (cs : List (List (List Bool × Bool))) :
    ((F.flatMap encClause).map Tok.bits).foldl step ((true, n), (false, []), ([], cs)) =
      ((true, n), (false, []),
        ([], cs ++ F.map fun C => C.map fun l => (Nat.bits l.1.val, l.2))) := by
  induction F generalizing cs with
  | nil => simp
  | cons C F ih =>
    rw [List.flatMap_cons, List.map_append, List.foldl_append, foldl_step_clause, ih,
      List.map_cons, List.append_assoc, List.singleton_append]

/-- The last state of the reading machine on the word of a CNF on `n` declared variables. -/
theorem foldl_step_encCNF {n : ℕ} (F : CNF n) :
    (chunk (encCNF F)).foldl step init =
      ((true, List.replicate n ()), (false, []),
        ([], F.map fun C => C.map fun l => (Nat.bits l.1.val, l.2))) := by
  simp only [encCNF, chunk_bitsOf, init, List.map_append, List.foldl_append, foldl_step_ones,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, step_header_stop,
    foldl_step_clauses, List.append_nil, List.nil_append]

end Parse

/-- **Correctness of the parser.** On the word of a CNF `F` on `n` declared variables, `parse`
returns `n` and the clauses of `F`, each literal as the pair of the number of its variable and
its sign. -/
@[blueprint "uni:parse-enc-cnf"
  (statement := /-- \emph{Correctness of the parser.} For every $n$ and every CNF $F$ on $n$
    declared variables, $\mathrm{parse}$ of the input word of $F$ is the pair of $n$ and the
    list of the clauses of $F$, in which every literal $(i,b)$ is written as the pair of the
    number $i$ and the bit $b$. -/)]
theorem parse_encCNF {n : ℕ} (F : CNF n) :
    parse (encCNF F) = (n, F.map (·.map fun l => (l.1.val, l.2))) := by
  simp [parse, Parse.foldl_step_encCNF, Parse.finish, Parse.litOf, PolyT.bval_bits]

end Uniform

end TC0SubExp
