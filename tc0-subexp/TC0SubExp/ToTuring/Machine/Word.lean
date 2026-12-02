import Architect
import TC0SubExp.ToTuring.Machine.Host

/-!
# Machines that output a word (pilot U0 of the uniformity theorem, part P5)

This file is new (it is not part of the port of `ToTuring`). The ported `exists_tm`
(`Machine/Host.lean`) runs a stepped computation and outputs one bit. Here a function with a
certificate `PolyT` is turned into one of Mathlib's machines (`Turing.FinTM2`, finite alphabets)
that outputs a **word**, within a polynomial number of steps:

* `exists_tm_of_polyT`: for `f : List Bool → List Bool`, the machine started on the bits `x`
  halts with the bits `f x` after at most `c (|x| + 1) ^ c` steps. Prologue of the port (the bits
  become the word of the list of bits), the fragment of `f`, and a new epilogue `wordOut` (the
  word of a list of bits becomes its bits);
* `exists_tm_of_polyT_wd`: for `f : α → β` between any two encoded types, the machine started on
  the word of `x`, written with two bits per symbol (`wdBits`), halts with the word of `f x`
  written in the same way, after at most `c (len x + 1) ^ c` steps. The machine does not parse
  anything: prologue and epilogue only change the alphabet (`symIn`, `symOut`).

Both statements name `PolyT` in their hypothesis only; their conclusions are statements about
`Turing.TM2OutputsInTime`. The second one speaks of the encoding `Enc` of the two types (through
`wd`): its content depends on these encodings being honest, which is for the reader of the
instances `Enc` to judge.
-/

namespace Groundwork

open TM Turing

/-! ### Symbols as pairs of bits -/

namespace TM

/-- The first bit of a symbol: `false` for a bit, `true` for a bracket. -/
def Sym.fstBit : Sym → Bool
  | .bit _ => false
  | _ => true

/-- The second bit of a symbol: the bit itself; `false` for `L`, `true` for `R`. -/
def Sym.sndBit : Sym → Bool
  | .bit b => b
  | .L => false
  | .R => true

/-- The two bits of a symbol. -/
def Sym.bits (s : Sym) : List Bool := [s.fstBit, s.sndBit]

/-- The symbol with the two given bits. -/
def Sym.ofBits (b₁ b₂ : Bool) : Sym := if b₁ then (if b₂ then .R else .L) else .bit b₂

@[simp] theorem Sym.ofBits_bits (s : Sym) : Sym.ofBits s.fstBit s.sndBit = s := by
  rcases s with b | _ | _ <;> rfl

/-- A word over the four symbols, written with two bits per symbol. -/
def bitsOf (w : List Sym) : List Bool := w.flatMap Sym.bits

@[simp] theorem bitsOf_nil : bitsOf [] = [] := rfl

@[simp] theorem bitsOf_cons (s : Sym) (w : List Sym) : bitsOf (s :: w) = s.bits ++ bitsOf w := by
  simp [bitsOf]

@[simp] theorem bitsOf_append (w w' : List Sym) : bitsOf (w ++ w') = bitsOf w ++ bitsOf w' := by
  simp [bitsOf]

@[simp] theorem length_bitsOf (w : List Sym) : (bitsOf w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [bitsOf_cons, List.length_append, ih, Sym.bits, List.length_cons,
      List.length_nil]; omega

end TM

/-- The word of a value in bits: two bits per symbol of its word. -/
@[blueprint "uni:wd-bits"
  (statement := /-- The \emph{word in bits} of a value $x$ of an encoded type: the word of its
    tree over the four symbols (two bits, two brackets), each symbol written with two bits. Its
    length is twice the length $\mathrm{len}(x)$ of the word. -/)]
def wdBits {α : Type} [Enc α] (x : α) : List Bool := bitsOf (wd x)

theorem length_wdBits {α : Type} [Enc α] (x : α) : (wdBits x).length = 2 * len x :=
  length_bitsOf _

namespace Host

/-! ### The epilogue for a list of bits -/

/-- Pop the opening bracket and the next symbol off the main stack. If that symbol is a bit, push
it on stack a and go on; if it is the closing bracket (the word of the empty list), leave the
loop. -/
def unbuildQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .main) (fun _ _ => none) <| .pop (some .main) (fun _ o => o) <|
    .branch (fun s => s == some .R)
      (.load (fun _ => none) .halt)
      (.push (some .a) (fun s => s.getD .L) <| .load (fun _ => none) <| .goto fun _ => ())

/-- The first loop of the epilogue: the bits of the list go to stack a, the closing brackets stay
on the main stack. -/
def unbuild : FrIO := Frag.loop unbuildQ skip

/-- Pop a symbol off stack a; push its bit on the stack of bits and pop a closing bracket off the
main stack. -/
def emitQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .a) (fun _ o => o) <|
    .branch (fun s => s.isSome)
      (.push none bitOf <| .pop (some .main) (fun _ _ => none) <| .goto fun _ => ())
      .halt

/-- The second loop of the epilogue: the bits come back from stack a to the stack of bits. -/
def emit : FrIO := Frag.loop emitQ skip

section
variable (W : List Bool) (M A B N : List Sym)

theorem unbuildQ_nil :
    TM2.stepAux unbuildQ none (withIO W (st (wd ([] : List Bool) ++ M) A B N)) =
      ⟨none, none, withIO W (st M A B N)⟩ := by
  simp [unbuildQ, TM2.stepAux, wd_nil]

theorem unbuildQ_cons (b : Bool) (l : List Bool) :
    TM2.stepAux unbuildQ none (withIO W (st (wd (b :: l) ++ M) A B N)) =
      ⟨some (), none, withIO W (st (wd l ++ .R :: M) (.bit b :: A) B N)⟩ := by
  simp [unbuildQ, TM2.stepAux, wd_cons, wd_bool]

theorem emitQ_nil : TM2.stepAux emitQ none (withIO W (st M [] B N)) =
    ⟨none, none, withIO W (st M [] B N)⟩ := by
  simp [emitQ, TM2.stepAux]

theorem emitQ_cons (b : Bool) :
    TM2.stepAux emitQ none (withIO W (st (.R :: M) (.bit b :: A) B N)) =
      ⟨some (), none, withIO (b :: W) (st M A B N)⟩ := by
  simp [emitQ, TM2.stepAux, bitOf]

end

theorem unbuild_runs (W : List Bool) (B N : List Sym) : ∀ (y : List Bool) (M A : List Sym),
    unbuild.Runs none (withIO W (st (wd y ++ M) A B N)) (2 * y.length + 1)
      (withIO W (st (List.replicate y.length .R ++ M) ((y.map Sym.bit).reverse ++ A) B N))
  | [], M, A => Frag.loop_runs_exit (unbuildQ_nil W M A B N)
  | b :: y, M, A => by
    have h := Frag.loop_runs_iter (unbuildQ_cons W M A B N b y) (skip_runs _)
      (unbuild_runs W B N y (.R :: M) (.bit b :: A))
    have e1 : List.replicate y.length Sym.R ++ Sym.R :: M =
        List.replicate (b :: y).length Sym.R ++ M := by
      simp [List.replicate_succ']
    have e2 : (y.map Sym.bit).reverse ++ Sym.bit b :: A =
        ((b :: y).map Sym.bit).reverse ++ A := by simp
    have e3 : 1 + 1 + (2 * y.length + 1) = 2 * (b :: y).length + 1 := by
      simp only [List.length_cons]; omega
    rw [e1, e2, e3] at h
    exact h

theorem emit_runs (B N : List Sym) : ∀ (l : List Bool) (W : List Bool) (M : List Sym),
    emit.Runs none (withIO W (st (List.replicate l.length .R ++ M) (l.map Sym.bit) B N))
      (2 * l.length + 1) (withIO (l.reverse ++ W) (st M [] B N))
  | [], W, M => Frag.loop_runs_exit (emitQ_nil W M B N)
  | b :: l, W, M => by
    have h := Frag.loop_runs_iter
      (emitQ_cons W (List.replicate l.length Sym.R ++ M) (l.map Sym.bit) B N b) (skip_runs _)
      (emit_runs B N l (b :: W) M)
    have e2 : l.reverse ++ b :: W = (b :: l).reverse ++ W := by simp
    have e3 : 1 + 1 + (2 * l.length + 1) = 2 * (b :: l).length + 1 := by
      simp only [List.length_cons]; omega
    rw [e2, e3] at h
    exact h

/-- The epilogue for a list of bits: from the word of the list on the main stack to its bits on
the stack of bits. -/
def wordOut : FrIO := unbuild.seq emit

theorem wordOut_within (y : List Bool) :
    Frag.Within wordOut (withIO [] (st (wd y) [] [] [])) (4 * y.length + 2)
      (withIO y (st [] [] [] [])) := by
  have h1 : Frag.Within unbuild _ _ _ := ⟨_, le_rfl, unbuild_runs [] [] [] y [] []⟩
  have h2 : Frag.Within emit _ _ _ := ⟨_, le_rfl, emit_runs [] [] y.reverse [] []⟩
  have e : st (List.replicate y.length Sym.R ++ []) ((y.map Sym.bit).reverse ++ []) [] [] =
      st (List.replicate y.reverse.length Sym.R ++ []) (y.reverse.map Sym.bit) [] [] := by
    simp
  rw [e] at h1
  have h := h1.seq h2
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  exact h.mono (by omega)

/-- The program for a function on lists of bits: the prologue, the fragment of the function, the
epilogue. -/
def progW (P : Fr) : FrIO := (prologue.seq P.io).seq wordOut

/-! ### Prologue and epilogue for words in bits -/

/-- Pop two bits off the stack of bits and push their symbol on stack a. -/
def readQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop none (fun _ o => o.map Sym.bit) <|
    .branch (fun s => s.isSome)
      (.pop none (fun s o => some (Sym.ofBits (bitOf s) (o.getD false))) <|
        .push (some .a) (fun s => s.getD .L) <| .load (fun _ => none) <| .goto fun _ => ())
      .halt

/-- The first loop of the prologue for words in bits: the symbols go to stack a, in reverse
order. -/
def read : FrIO := Frag.loop readQ skip

/-- Pop a symbol off stack a and push it on the main stack. -/
def backQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .a) (fun _ o => o) <|
    .branch (fun s => s.isSome)
      (.push (some .main) (fun s => s.getD .L) <| .load (fun _ => none) <| .goto fun _ => ())
      .halt

/-- Stack a is poured on the main stack. -/
def back : FrIO := Frag.loop backQ skip

/-- Pop a symbol off the main stack and push it on stack a. -/
def forthQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .main) (fun _ o => o) <|
    .branch (fun s => s.isSome)
      (.push (some .a) (fun s => s.getD .L) <| .load (fun _ => none) <| .goto fun _ => ())
      .halt

/-- The main stack is poured on stack a. -/
def forth : FrIO := Frag.loop forthQ skip

/-- Pop a symbol off stack a and push its two bits on the stack of bits, the second bit first. -/
def writeQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .a) (fun _ o => o) <|
    .branch (fun s => s.isSome)
      (.push none (fun s => (s.getD .L).sndBit) <| .push none (fun s => (s.getD .L).fstBit) <|
        .load (fun _ => none) <| .goto fun _ => ())
      .halt

/-- The last loop of the epilogue for words in bits: the symbols of stack a are written in bits. -/
def write : FrIO := Frag.loop writeQ skip

section
variable (W : List Bool) (M A B N : List Sym)

theorem readQ_nil : TM2.stepAux readQ none (withIO [] (st M A B N)) =
    ⟨none, none, withIO [] (st M A B N)⟩ := by
  simp [readQ, TM2.stepAux]

theorem readQ_cons (s : Sym) : TM2.stepAux readQ none (withIO (s.bits ++ W) (st M A B N)) =
    ⟨some (), none, withIO W (st M (s :: A) B N)⟩ := by
  rcases s with b | _ | _ <;>
    simp [readQ, TM2.stepAux, Sym.bits, Sym.fstBit, Sym.sndBit, Sym.ofBits, bitOf]

theorem backQ_nil : TM2.stepAux backQ none (withIO W (st M [] B N)) =
    ⟨none, none, withIO W (st M [] B N)⟩ := by
  simp [backQ, TM2.stepAux]

theorem backQ_cons (s : Sym) : TM2.stepAux backQ none (withIO W (st M (s :: A) B N)) =
    ⟨some (), none, withIO W (st (s :: M) A B N)⟩ := by
  simp [backQ, TM2.stepAux]

theorem forthQ_nil : TM2.stepAux forthQ none (withIO W (st [] A B N)) =
    ⟨none, none, withIO W (st [] A B N)⟩ := by
  simp [forthQ, TM2.stepAux]

theorem forthQ_cons (s : Sym) : TM2.stepAux forthQ none (withIO W (st (s :: M) A B N)) =
    ⟨some (), none, withIO W (st M (s :: A) B N)⟩ := by
  simp [forthQ, TM2.stepAux]

theorem writeQ_nil : TM2.stepAux writeQ none (withIO W (st M [] B N)) =
    ⟨none, none, withIO W (st M [] B N)⟩ := by
  simp [writeQ, TM2.stepAux]

theorem writeQ_cons (s : Sym) : TM2.stepAux writeQ none (withIO W (st M (s :: A) B N)) =
    ⟨some (), none, withIO (s.bits ++ W) (st M A B N)⟩ := by
  simp [writeQ, TM2.stepAux, Sym.bits]

end

theorem read_runs (M B N : List Sym) : ∀ (w A : List Sym),
    read.Runs none (withIO (bitsOf w) (st M A B N)) (2 * w.length + 1)
      (withIO [] (st M (w.reverse ++ A) B N))
  | [], A => Frag.loop_runs_exit (readQ_nil M A B N)
  | s :: w, A => by
    have h := Frag.loop_runs_iter (readQ_cons (bitsOf w) M A B N s) (skip_runs _)
      (read_runs M B N w (s :: A))
    have e1 : s.bits ++ bitsOf w = bitsOf (s :: w) := (bitsOf_cons s w).symm
    have e2 : w.reverse ++ s :: A = (s :: w).reverse ++ A := by simp
    have e3 : 1 + 1 + (2 * w.length + 1) = 2 * (s :: w).length + 1 := by
      simp only [List.length_cons]; omega
    rw [e1, e2, e3] at h
    exact h

theorem back_runs (W : List Bool) (B N : List Sym) : ∀ (w M : List Sym),
    back.Runs none (withIO W (st M w B N)) (2 * w.length + 1)
      (withIO W (st (w.reverse ++ M) [] B N))
  | [], M => Frag.loop_runs_exit (backQ_nil W M B N)
  | s :: w, M => by
    have h := Frag.loop_runs_iter (backQ_cons W M w B N s) (skip_runs _)
      (back_runs W B N w (s :: M))
    have e2 : w.reverse ++ s :: M = (s :: w).reverse ++ M := by simp
    have e3 : 1 + 1 + (2 * w.length + 1) = 2 * (s :: w).length + 1 := by
      simp only [List.length_cons]; omega
    rw [e2, e3] at h
    exact h

theorem forth_runs (W : List Bool) (B N : List Sym) : ∀ (w A : List Sym),
    forth.Runs none (withIO W (st w A B N)) (2 * w.length + 1)
      (withIO W (st [] (w.reverse ++ A) B N))
  | [], A => Frag.loop_runs_exit (forthQ_nil W A B N)
  | s :: w, A => by
    have h := Frag.loop_runs_iter (forthQ_cons W w A B N s) (skip_runs _)
      (forth_runs W B N w (s :: A))
    have e2 : w.reverse ++ s :: A = (s :: w).reverse ++ A := by simp
    have e3 : 1 + 1 + (2 * w.length + 1) = 2 * (s :: w).length + 1 := by
      simp only [List.length_cons]; omega
    rw [e2, e3] at h
    exact h

theorem write_runs (M B N : List Sym) : ∀ (w : List Sym) (W : List Bool),
    write.Runs none (withIO W (st M w B N)) (2 * w.length + 1)
      (withIO (bitsOf w.reverse ++ W) (st M [] B N))
  | [], W => Frag.loop_runs_exit (writeQ_nil W M B N)
  | s :: w, W => by
    have h := Frag.loop_runs_iter (writeQ_cons W M w B N s) (skip_runs _)
      (write_runs M B N w (s.bits ++ W))
    have e2 : bitsOf w.reverse ++ (s.bits ++ W) = bitsOf (s :: w).reverse ++ W := by simp
    have e3 : 1 + 1 + (2 * w.length + 1) = 2 * (s :: w).length + 1 := by
      simp only [List.length_cons]; omega
    rw [e2, e3] at h
    exact h

/-- The prologue for words in bits: the bits of a word become the word on the main stack. -/
def symIn : FrIO := read.seq back

/-- The epilogue for words in bits: the word on the main stack becomes its bits. -/
def symOut : FrIO := forth.seq write

theorem symIn_within (w : List Sym) :
    Frag.Within symIn (withIO (bitsOf w) (st [] [] [] [])) (4 * w.length + 2)
      (withIO [] (st w [] [] [])) := by
  have h1 : Frag.Within read _ _ _ := ⟨_, le_rfl, read_runs [] [] [] w []⟩
  have h2 : Frag.Within back _ _ _ := ⟨_, le_rfl, back_runs [] [] [] (w.reverse ++ []) []⟩
  have h := h1.seq h2
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  exact h.mono (by omega)

theorem symOut_within (w : List Sym) :
    Frag.Within symOut (withIO [] (st w [] [] [])) (4 * w.length + 2)
      (withIO (bitsOf w) (st [] [] [] [])) := by
  have h1 : Frag.Within forth _ _ _ := ⟨_, le_rfl, forth_runs [] [] [] w []⟩
  have h2 : Frag.Within write _ _ _ := ⟨_, le_rfl, write_runs [] [] [] (w.reverse ++ []) []⟩
  have h := h1.seq h2
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  exact h.mono (by omega)

/-- The program for a function between encoded types: the word of the input is read in bits, the
fragment of the function runs, the word of the result is written in bits. -/
def progS (P : Fr) : FrIO := (symIn.seq P.io).seq symOut

end Host

open Host in
/-- **A polynomial-time function on words of bits is computed by a Turing machine in polynomial
time.** If `f : List Bool → List Bool` has a certificate `PolyT f`, one of Mathlib's multi-stack
machines with finite alphabets, started on the bits `x`, halts with the bits `f x` on its output
stack after at most `c (|x| + 1) ^ c` steps, for a constant `c` of the machine. -/
@[blueprint "uni:exists-tm-of-polyt"
  (statement := /-- Let $f$ map words of bits to words of bits and let $f$ be computed in
    polynomial time in the sense of the certificates (`PolyT`: a fragment of a four-stack
    machine turns the word of $x$ into the word of $f(x)$ within $c(\mathrm{len}(x)+1)^c$ steps
    and leaves the rest of the stacks alone). Then there are a multi-stack Turing machine $N$ of
    Mathlib (`Turing.FinTM2`) with finite alphabets and a constant $c$ such that for every word
    $x$ the machine $N$, started on $x$, halts with $f(x)$ on its output stack after at most
    $c\,(|x|+1)^c$ steps. -/)]
theorem exists_tm_of_polyT {f : List Bool → List Bool} (hf : PolyT f) :
    ∃ (N : TM2ComputableAux Bool Bool) (c : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ x : List Bool,
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some ((f x).map N.outputAlphabet.invFun)) (c * (x.length + 1) ^ c)) := by
  /- Step 1: the fragment of `f` and its monotone polynomial bound. -/
  obtain ⟨P, t, pT, mT, hP, hlen⟩ := hf.elim
  /- Step 2: the bound on the whole run is polynomial in the number of bits. -/
  have pL : PB fun n => t (3 * n + 2) := pT.comp (((PB.const 3).mul PB.id').add (PB.const 2))
  have pQ : PB fun n => 4 * n + 3 + t (3 * n + 2) + (4 * t (3 * n + 2) + 2) :=
    ((((PB.const 4).mul PB.id').add (PB.const 3)).add pL).add
      (((PB.const 4).mul pL).add (PB.const 2))
  obtain ⟨c, hc⟩ := pQ
  refine ⟨⟨tmOf (progW P), Equiv.refl _, Equiv.refl _⟩, c, fun k => ?_, fun x => ?_⟩
  · rcases k with _ | k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Sym)
  · /- Step 3: prologue, fragment, epilogue. -/
    have h1 := prologue_within x
    have h2 := within_io (hP x [] [] [] []) []
    rw [List.append_nil, List.append_nil] at h2
    have h3 := wordOut_within (f x)
    have h := (h1.seq h2).seq h3
    refine outputs_of_within (h.mono ?_) (List.map_id x) (List.map_id (f x))
    /- Step 4: the number of steps. -/
    have g1 : len x = 3 * x.length + 2 := len_bools x
    have g2 : len (f x) = 3 * (f x).length + 2 := len_bools (f x)
    have g3 := hlen x
    have hc' := hc x.length
    dsimp only at hc'
    rw [g1] at g3 ⊢
    omega

open Host in
/-- **A polynomial-time function between encoded types is computed by a Turing machine in
polynomial time, on words in bits.** If `f : α → β` has a certificate `PolyT f`, one of Mathlib's
multi-stack machines with finite alphabets, started on the word of `x` in bits (`wdBits x`, of
length `2 * len x`), halts with the word of `f x` in bits on its output stack after at most
`c (len x + 1) ^ c` steps, for a constant `c` of the machine. -/
@[blueprint "uni:exists-tm-of-polyt-wd"
  (statement := /-- Let $f\colon\alpha\to\beta$ be a function between encoded types that is
    computed in polynomial time in the sense of the certificates (`PolyT`). Then there are a
    multi-stack Turing machine $N$ of Mathlib (`Turing.FinTM2`) with finite alphabets and a
    constant $c$ such that for every $x$ the machine $N$, started on the word of $x$ in bits,
    halts with the word of $f(x)$ in bits on its output stack after at most
    $c\,(\mathrm{len}(x)+1)^c$ steps. -/)]
theorem exists_tm_of_polyT_wd {α β : Type} [Enc α] [Enc β] {f : α → β} (hf : PolyT f) :
    ∃ (N : TM2ComputableAux Bool Bool) (c : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ x : α,
        Nonempty (TM2OutputsInTime N.tm ((wdBits x).map N.inputAlphabet.invFun)
          (some ((wdBits (f x)).map N.outputAlphabet.invFun)) (c * (len x + 1) ^ c)) := by
  /- Step 1: the fragment of `f` and its monotone polynomial bound. -/
  obtain ⟨P, t, pT, mT, hP, hlen⟩ := hf.elim
  /- Step 2: the bound on the whole run is polynomial in the length of the word. -/
  have pQ : PB fun n => 4 * n + 2 + t n + (4 * t n + 2) :=
    ((((PB.const 4).mul PB.id').add (PB.const 2)).add pT).add
      (((PB.const 4).mul pT).add (PB.const 2))
  obtain ⟨c, hc⟩ := pQ
  refine ⟨⟨tmOf (progS P), Equiv.refl _, Equiv.refl _⟩, c, fun k => ?_, fun x => ?_⟩
  · rcases k with _ | k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Sym)
  · /- Step 3: the word is read, the fragment runs, the word of the result is written. -/
    have h1 := symIn_within (wd x)
    have h2 := within_io (hP x [] [] [] []) []
    rw [List.append_nil, List.append_nil] at h2
    have h3 := symOut_within (wd (f x))
    have h := (h1.seq h2).seq h3
    refine outputs_of_within (h.mono ?_) (List.map_id _) (List.map_id _)
    /- Step 4: the number of steps. -/
    have g3 : (wd (f x)).length ≤ t (len x) := hlen x
    have hc' := hc (len x)
    dsimp only at hc'
    change 4 * len x + 2 + t (len x) + (4 * (wd (f x)).length + 2) ≤ _
    omega

end Groundwork
