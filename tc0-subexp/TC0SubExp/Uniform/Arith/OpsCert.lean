import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.ArithImpl.ProdDefs
import TC0SubExp.ArithImpl.MulDefs
import TC0SubExp.ArithImpl.ModLawDefs

/-!
# Certificates of the operations of the arithmetic package (stage U3, part CS)

`fun_prop` lemmas, in the compositional form, for the operations of
`TC0SubExp/ArithImpl/*Defs.lean` and of the numbers that occur in the generators of the twins and
that the interface and the certificate files of the tool twins do not cover: the multiplexer
`mux`, the exclusive or `bxor`, the shifted copy `scaleSeq` of a bit sequence, the tests
`Nat.ble` and `Nat.beq`, and `%`, `max`, `min` on unary numbers (derived from `<`, `-`, `*`
and `/`; `Nat.clog` and `2 ^ n` have no lemma).
Every certificate file `Arith/<File>Cert.lean` of part CS imports this file.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

section

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-- The multiplexer `mux c a b`. -/
@[fun_prop] theorem mux_polyTime {c a b : α → Formula U} (hc : PolyTime c) (ha : PolyTime a)
    (hb : PolyTime b) : PolyTime fun ξ => mux (c ξ) (a ξ) (b ξ) := by
  unfold mux; fun_prop

/-- The exclusive or `bxor a b`. -/
@[fun_prop] theorem bxor_polyTime {a b : α → Formula U} (ha : PolyTime a)
    (hb : PolyTime b) : PolyTime fun ξ => bxor (a ξ) (b ξ) := by
  unfold bxor; fun_prop

/-- The test `Nat.ble` on unary numbers, from `<`. -/
@[fun_prop] theorem nat_ble_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun ξ => Nat.ble (m ξ) (n ξ) := by
  have h : PolyTime fun ξ => decide (¬ n ξ < m ξ) :=
    LawCalcIndCert.decide_not_polyTime (by fun_prop)
  exact h.congr fun ξ => Bool.eq_iff_iff.2 (by simp [Nat.ble_eq])

/-- The test `Nat.beq` on unary numbers. -/
@[fun_prop] theorem nat_beq_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun ξ => Nat.beq (m ξ) (n ξ) := by
  have h : PolyTime fun ξ => decide (m ξ = n ξ) := LawCalcIndCert.decide_natEq_polyTime hm hn
  exact h.congr fun ξ => Bool.eq_iff_iff.2 (by simp)

/-- The remainder of unary numbers, from the quotient and the product. -/
@[fun_prop] theorem nat_mod_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun ξ => m ξ % n ξ := by
  have h : PolyTime fun ξ => m ξ - n ξ * (m ξ / n ξ) := by fun_prop
  exact h.congr fun ξ => (Nat.mod_def _ _).symm

/-- The maximum of unary numbers. -/
@[fun_prop] theorem nat_max_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun ξ => max (m ξ) (n ξ) := by
  have h : PolyTime fun ξ => m ξ + (n ξ - m ξ) := by fun_prop
  exact h.congr fun ξ => by omega

/-- The minimum of unary numbers. -/
@[fun_prop] theorem nat_min_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun ξ => min (m ξ) (n ξ) := by
  have h : PolyTime fun ξ => m ξ - (m ξ - n ξ) := by fun_prop
  exact h.congr fun ξ => by omega

/-- The shifted copy `scaleSeq a j Y` of a bit sequence: `a ∧ Y (i - j)` from the position `j`. -/
@[fun_prop] theorem scaleSeq_polyTime {a : α → Formula U} {j : α → ℕ} {Y : α → BitSeq U}
    {i : α → ℕ} (ha : PolyTime a) (hj : PolyTime j) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hi : PolyTime i) : PolyTime fun ξ => scaleSeq (a ξ) (j ξ) (Y ξ) (i ξ) := by
  unfold scaleSeq
  bitseq_cert

end

end ArithImpl

end TC0SubExp
