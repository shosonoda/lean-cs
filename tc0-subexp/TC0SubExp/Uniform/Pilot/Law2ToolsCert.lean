import TC0SubExp.Uniform.Pilot.Law2Tools
import TC0SubExp.Uniform.Tactic.BitSeqLemmas

/-!
# Certificates of the generators of `Law2Tools.lean` (stage U1a, part A)

The two packs of `Law2Tools.lean` (`iffSeqsTrans`, `ultNonzeroCut`) and one list of sequents of
the library (`uaddAssocInv`, the invariant of associativity) as `fun_prop` lemmas in
compositional form, each by `bitseq_cert`. The family of formulas `F` of `ultNonzeroCut.gen` is
treated as a bit sequence: `(x, i) ↦ F x i` polynomial-time. The other generators of
`Law2Tools.lean` are list programs written in their statements; they need no certificate of
their own.
-/

namespace TC0SubExp

open Formula PTK

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

namespace PTK

@[fun_prop] theorem iffSeqsTrans.gen_polyTime {F G H : α → Formula U}
    {πs₁ πs₂ : α → List (Derivation U)} (hF : PolyTime F) (hG : PolyTime G) (hH : PolyTime H)
    (h₁ : PolyTime πs₁) (h₂ : PolyTime πs₂) :
    PolyTime (fun x => iffSeqsTrans.gen (F x) (G x) (H x) (πs₁ x) (πs₂ x)) := by
  bitseq_cert [iffSeqsTrans.gen, iffSeqsTrans.pack]

end PTK

namespace ArithImpl

@[fun_prop] theorem ultNonzeroCut.gen_polyTime {a b b₂ : α → Formula U} {F : α → ℕ → Formula U}
    {i : α → ℕ} {π π₁ π₂ : α → Derivation U} (ha : PolyTime a) (hb : PolyTime b)
    (hb₂ : PolyTime b₂) (hF : PolyTime fun p : α × ℕ => F p.1 p.2) (hi : PolyTime i)
    (hπ : PolyTime π) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => ultNonzeroCut.gen (a x) (b x) (b₂ x) (F x) (i x) (π x) (π₁ x) (π₂ x)) := by
  bitseq_cert [ultNonzeroCut.gen, ultNonzeroCut.pack]

@[fun_prop] theorem uaddAssocInv_polyTime {a b c d : α → Formula U} (ha : PolyTime a)
    (hb : PolyTime b) (hc : PolyTime c) (hd : PolyTime d) :
    PolyTime (fun x => uaddAssocInv (a x) (b x) (c x) (d x)) := by
  bitseq_cert [uaddAssocInv]

end ArithImpl

end TC0SubExp
