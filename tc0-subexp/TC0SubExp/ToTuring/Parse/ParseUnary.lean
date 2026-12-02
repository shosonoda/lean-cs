import TC0SubExp.ToTuring.Parse.ParseCert
import TC0SubExp.ToTuring.Lib.Nat2

/-!
# The parsed input with numbers in unary

New file of this project (stage U1b, part P; not part of the port). The generators of the
pilot take numbers **in unary** (the convention of its interface: a number `k` is written as a
list of `k` units), and the reductions of the main theorem take a CNF as a list of lists of
pairs (index, sign) with indices in `ℕ` (`RawCNF` of the pilot). The parser `Uniform.parse`
returns numbers in binary, and it cannot be polynomial-time with unary numbers: on a word that
is not the word of a CNF, an index written with `d` digits can be as large as `2 ^ d`. So the
unary form **clamps** every index at the number `n` of declared variables (which is given in
unary in the input word); on the word of a CNF nothing changes, because the indices of its
literals are below `n`.

* `Uniform.parseN : List Bool → ℕ × List (List (ℕ × Bool))`: `parse` with every index `i`
  replaced by `min i n`; `parseN_encCNF`: on the word of a CNF it is `parse`.
* `Uniform.parseU`: the same data with every number `k` written as the list of `k` units;
  `polyT_parseU`: it is polynomial-time for the port's encodings; `parseU_encCNF`.
* `Uniform.polyT_parseN_of_unary`: `parseN` is polynomial-time for **every** encoding of `ℕ`
  that writes `k` as the port writes the list of `k` units (the bridge model's encoding of
  numbers is of this form by definition), the other encodings being the port's.

Ported lemmas used: `PolyT.unary_min_length` (`Lib/Nat2.lean`), `PolyT.map`, `PolyT.prodMk`,
`PolyT.of_wd`, `PolyT.comp`, `PolyT.bval'`, `PolyT.bval_bits`.
-/

namespace TC0SubExp

namespace Uniform

open Groundwork TM

namespace Parse

/-- The result in unary, read off the last state: the counter of the header as it is (a list
of units), and the finished clauses, the index of every literal clamped at the counter and
written as a list of units. -/
def finishU (s : State) : List Unit × List (List (List Unit × Bool)) :=
  (s.1.2, s.2.2.2.map fun c => c.map fun l =>
    (List.replicate (min (PolyT.bval l.1) s.1.2.length) (), l.2))

/-- Reading the unary result off the last state is polynomial-time. -/
theorem polyT_finishU : PolyT finishU := by
  have h1 : PolyT fun q : (State × List (List Bool × Bool)) × (List Bool × Bool) =>
      (List.replicate (min (PolyT.bval q.2.1) q.1.1.1.2.length) (), q.2.2) :=
    PolyT.prodMk
      (PolyT.unary_min_length
        (q := fun q : (State × List (List Bool × Bool)) × (List Bool × Bool) => PolyT.bval q.2.1)
        (l := fun q => q.1.1.1.2) (by fun_prop) (by fun_prop))
      (by fun_prop)
  have h2 : PolyT fun p : State × List (List Bool × Bool) => p.2.map fun l =>
      (List.replicate (min (PolyT.bval l.1) p.1.1.2.length) (), l.2) :=
    PolyT.map (f := fun (p : State × List (List Bool × Bool)) (l : List Bool × Bool) =>
      (List.replicate (min (PolyT.bval l.1) p.1.1.2.length) (), l.2)) h1 (PolyT.snd PolyT.id')
  have h3 : PolyT fun s : State => s.2.2.2.map fun c => c.map fun l =>
      (List.replicate (min (PolyT.bval l.1) s.1.2.length) (), l.2) :=
    PolyT.map (f := fun (s : State) (c : List (List Bool × Bool)) => c.map fun l =>
      (List.replicate (min (PolyT.bval l.1) s.1.2.length) (), l.2)) h2 (by fun_prop)
  exact PolyT.prodMk (by fun_prop) h3

/-- A list of units is determined by its length. -/
theorem eq_replicate_length (l : List Unit) : l = List.replicate l.length () := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [List.length_cons, List.replicate_succ, ← ih]

end Parse

/-- The parser with clamped indices: `parse`, with every index `i` replaced by `min i n` for
the number `n` of declared variables that was read. -/
@[blueprint "uni:parse-n"
  (statement := /-- \emph{The parser with clamped indices.} $\mathrm{parse}_{\mathbb N}$ is
    $\mathrm{parse}$ with every index $i$ of a literal replaced by $\min(i,n)$, where $n$ is
    the first component of the result (the number of declared variables). On the input word of
    a CNF it agrees with $\mathrm{parse}$. With clamped indices all numbers of the result are
    at most the length of the input word, so they can be written in unary. -/)]
def parseN (x : List Bool) : ℕ × List (List (ℕ × Bool)) :=
  ((parse x).1, (parse x).2.map fun c => c.map fun l => (min l.1 (parse x).1, l.2))

/-- The parsed input with every number in unary (a number `k` as the list of `k` units) and
clamped indices. -/
def parseU (x : List Bool) : List Unit × List (List (List Unit × Bool)) :=
  Parse.finishU ((Parse.chunk x).foldl Parse.step Parse.init)

/-- `parseU` writes the numbers of `parseN` as lists of units. -/
theorem parseU_eq (x : List Bool) : parseU x = (List.replicate (parseN x).1 (),
    (parseN x).2.map fun c => c.map fun l => (List.replicate l.1 (), l.2)) := by
  simp only [parseU, parseN, parse, Parse.finishU, Parse.finish, Parse.litOf, List.map_map,
    Function.comp_def, ← Parse.eq_replicate_length]

/-- On the word of a CNF the clamp changes nothing: `parseN` returns the number of declared
variables and the clauses, each literal as the pair of the number of its variable and its
sign. -/
@[blueprint "uni:parse-n-enc-cnf"
  (statement := /-- For every $n$ and every CNF $F$ on $n$ declared variables,
    $\mathrm{parse}_{\mathbb N}$ of the input word of $F$ is the pair of $n$ and the list of the
    clauses of $F$, every literal $(i,b)$ written as the pair of the number $i$ and the bit
    $b$. -/)]
theorem parseN_encCNF {n : ℕ} (F : CNF n) :
    parseN (encCNF F) = (n, F.map (·.map fun l => (l.1.val, l.2))) := by
  simp only [parseN, parse_encCNF, List.map_map, Function.comp_def]
  refine Prod.ext rfl (List.map_congr_left fun C _ => List.map_congr_left fun l _ => ?_)
  exact Prod.ext (Nat.min_eq_left l.1.isLt.le) rfl

/-- `parseU` on the word of a CNF. -/
theorem parseU_encCNF {n : ℕ} (F : CNF n) :
    parseU (encCNF F) =
      (List.replicate n (), F.map (·.map fun l => (List.replicate l.1.val (), l.2))) := by
  simp only [parseU_eq, parseN_encCNF, List.map_map, Function.comp_def]

/-- **The parser with unary numbers is polynomial-time**, for the port's encodings. -/
@[blueprint "uni:parse-u-poly-time"
  (statement := /-- The parser with clamped indices and all numbers written in unary (a number
    $k$ as a list of $k$ units) is polynomial-time in the sense of the certificates
    (`PolyT`). -/)]
theorem polyT_parseU : PolyT parseU := by
  have h := PolyT.comp Parse.polyT_finishU Parse.polyT_run
  exact h

namespace Parse

/-- The tree of a clause with unary indices, for an encoding of `ℕ` that writes `k` as the
list of `k` units. -/
theorem toV_clause_of_unary (u : Enc ℕ)
    (hu : ∀ k : ℕ, @Enc.toV ℕ u k = Enc.toV (List.replicate k ())) (c : List (ℕ × Bool)) :
    @Enc.toV (List (ℕ × Bool)) (@instEncList _ (@instEncProd _ _ u _)) c =
      Enc.toV (c.map fun l => (List.replicate l.1 (), l.2)) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change V.cons (V.cons (@Enc.toV ℕ u l.1) (Enc.toV l.2)) _ = V.cons (V.cons _ _) _
    rw [hu]
    exact congrArg _ ih

/-- The tree of a list of clauses with unary indices. -/
theorem toV_clauses_of_unary (u : Enc ℕ)
    (hu : ∀ k : ℕ, @Enc.toV ℕ u k = Enc.toV (List.replicate k ()))
    (cs : List (List (ℕ × Bool))) :
    @Enc.toV (List (List (ℕ × Bool))) (@instEncList _ (@instEncList _ (@instEncProd _ _ u _)))
        cs =
      Enc.toV (cs.map fun c => c.map fun l => (List.replicate l.1 (), l.2)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change V.cons (@Enc.toV (List (ℕ × Bool)) (@instEncList _ (@instEncProd _ _ u _)) c) _ =
      V.cons _ _
    rw [toV_clause_of_unary u hu]
    exact congrArg _ ih

end Parse

/-- **The parser in the form of the generators: numbers in unary, the CNF as a list of lists
of pairs (index, sign).** For every encoding `u` of `ℕ` that writes a number `k` as the port
writes the list of `k` units (the encoding of numbers of the bridge model), `parseN` is
polynomial-time, with `u` for the number of declared variables and for the indices and the
port's encodings of pairs, lists and Booleans. -/
@[blueprint "uni:parse-n-poly-time"
  (statement := /-- \emph{The parser in the form of the generators.} Let the natural numbers
    be encoded in unary (the tree of $k$ is the tree of the list of $k$ units). Then
    $\mathrm{parse}_{\mathbb N}$, from words of bits to pairs of a number and a list of lists of
    pairs (number, bit), is polynomial-time in the sense of the certificates (`PolyT`). -/)]
theorem polyT_parseN_of_unary (u : Enc ℕ)
    (hu : ∀ k : ℕ, @Enc.toV ℕ u k = Enc.toV (List.replicate k ())) :
    @PolyT (List Bool) (ℕ × List (List (ℕ × Bool))) _
      (@instEncProd _ _ u (@instEncList _ (@instEncList _ (@instEncProd _ _ u _)))) parseN := by
  refine @PolyT.of_wd _ _ _ _ _ _ _
    (@instEncProd _ _ u (@instEncList _ (@instEncList _ (@instEncProd _ _ u _)))) _ polyT_parseU
    _ id (fun _ => rfl) fun x => ?_
  rw [parseU_eq]
  change code (V.cons (@Enc.toV ℕ u (parseN x).1) (@Enc.toV (List (List (ℕ × Bool)))
    (@instEncList _ (@instEncList _ (@instEncProd _ _ u _))) (parseN x).2)) = code (V.cons _ _)
  rw [hu, Parse.toV_clauses_of_unary u hu]
  rfl

end Uniform

end TC0SubExp
