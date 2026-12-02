import TC0SubExp.Uniform.Tactic.BitSeqLemmas

/-!
# Test of `bitseq_cert`: the four certificates of pilot part P2, one line each (stage U1a, part A)

The four generators with a family or a bit sequence for which the standard tactic of the pilot
failed, with the statements of
`LawToolsCert.lean` and `AddLawCert.lean` unchanged:

| certificate | pilot | here |
| --- | ---: | --- |
| `invariantGen_polyTime` | 7 lines | `bitseq_cert [invariantGen]` |
| `carryTerm_polyTime` | 20 lines | `bitseq_cert [carryTerm]` |
| `carry_polyTime` | 7 lines | `bitseq_cert [carry]` |
| `uaddCongrLaw.gen_polyTime` | 56 lines | `bitseq_cert [uaddCongrLaw.gen_eq]` |

and the law without the lemma `gen_eq` (the generator is unfolded from its pack), and
`uaddCongr.gen` (not certified in the pilot; two lines).
-/

namespace TC0SubExp

open Formula PTK ArithImpl

variable [PolyTimeLawModel] {α W : Type} [HasCode α] [HasCode W]

/-- `PTK.invariantGen_polyTime`. -/
example {π₀ πQ : α → List (Derivation W)} {σ : α → ℕ → List (Derivation W)} {n : α → ℕ}
    (hπ₀ : PolyTime π₀) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) (hn : PolyTime n)
    (hπQ : PolyTime πQ) : PolyTime (fun x => invariantGen (π₀ x) (σ x) (n x) (πQ x)) := by
  bitseq_cert [invariantGen]

/-- `ArithImpl.carryTerm_polyTime`. -/
example {X Y : α → BitSeq W} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime (fun q : (α × ℕ) × ℕ => carryTerm (X q.1.1) (Y q.1.1) q.1.2 q.2) := by
  bitseq_cert [carryTerm]

/-- `ArithImpl.carry_polyTime`. -/
example {X Y : α → BitSeq W} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime (fun p : α × ℕ => carry (X p.1) (Y p.1) p.2) := by
  bitseq_cert [carry]

/-- `ArithImpl.uaddCongrLaw.gen_polyTime`. -/
example (τ : TautFam) (κ : CarryFam.{0})
    {X X' Y Y' : α → BitSeq W} {n : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2) (hn : PolyTime n)
    (hκ : PolyTime fun p : α × ℕ => κ W (X p.1) (Y p.1) p.2)
    (hκ' : PolyTime fun p : α × ℕ => κ W (X' p.1) (Y' p.1) p.2) :
    PolyTime (fun x => uaddCongrLaw.gen τ κ W (X x) (X' x) (Y x) (Y' x) (n x)) := by
  bitseq_cert [uaddCongrLaw.gen_eq]

/-- The same without the lemma `uaddCongrLaw.gen_eq`: the generator is unfolded from its
pack. -/
example (τ : TautFam) (κ : CarryFam.{0})
    {X X' Y Y' : α → BitSeq W} {n : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2) (hn : PolyTime n)
    (hκ : PolyTime fun p : α × ℕ => κ W (X p.1) (Y p.1) p.2)
    (hκ' : PolyTime fun p : α × ℕ => κ W (X' p.1) (Y' p.1) p.2) :
    PolyTime (fun x => uaddCongrLaw.gen τ κ W (X x) (X' x) (Y x) (Y' x) (n x)) := by
  bitseq_cert [uaddCongrLaw.gen, uaddCongrLaw.pack]

/-- `uaddCongr.gen` (not certified in the pilot). The certificate of the law is relative to the
parameter `κ`, so it is not a `fun_prop` lemma; it is stated as a local hypothesis, which
`cert_params` turns into an opaque function. -/
example (τ : TautFam) (κ : CarryFam.{0})
    {X X' Y Y' : α → BitSeq W} {n : α → ℕ} {π₁ π₂ : α → List (Derivation W)}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2)
    (hn : PolyTime n) (hκ : PolyTime fun p : α × ℕ => κ W (X p.1) (Y p.1) p.2)
    (hκ' : PolyTime fun p : α × ℕ => κ W (X' p.1) (Y' p.1) p.2) (h₁ : PolyTime π₁)
    (h₂ : PolyTime π₂) :
    PolyTime (fun x => uaddCongr.gen τ κ W (X x) (X' x) (Y x) (Y' x) (n x) (π₁ x) (π₂ x)) := by
  have h := uaddCongrLaw.gen_polyTime τ κ hX hX' hY hY' hn hκ hκ'
  bitseq_cert [uaddCongr.gen_eq]

end TC0SubExp
