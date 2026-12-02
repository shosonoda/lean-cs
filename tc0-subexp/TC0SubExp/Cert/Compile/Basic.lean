import TC0SubExp.Cert.Encoding
import TC0SubExp.Cert.Derived
import TC0SubExp.Arith.Sanity
import TC0SubExp.Proof.Branch
import TC0SubExp.Proof.Tautology
import TC0SubExp.Proof.Congruence

/-!
# Compile: the width of the encoding

`Cert.enc_width`: the encoding of an expression has the width of the expression.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

variable {V : Type u}

/-! ### The width of the encoding -/

@[blueprint "aux:cert-length-enclist"
  (statement := /-- The list of the encodings of $m$ expressions has $m$ entries. -/)]
theorem length_encList (T : ArithTemplates) (es : List (Expr V)) :
    (encList T es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [encList, ih]

@[blueprint "aux:cert-maxwidth-enclist"
  (statement := /-- If every entry of a list of expressions is encoded at its width, the
    largest width of the encodings is the common width of the list. -/)]
theorem maxWidth_encList (T : ArithTemplates) (es : List (Expr V))
    (h : ∀ e ∈ es, (enc T e).1 = e.width) : maxWidth (encList T es) = widthList es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [encList, maxWidth, widthList, h e (by simp), ih fun e' he' => h e' (by simp [he'])]

/-- The encoding of an expression is an interface of the width of the expression. -/
@[blueprint "lem:cert-enc-width"
  (statement := /-- The encoding $[\![e]\!]$ of an expression is a $w(e)$-interface: the widths
    of the calculus are exactly the output widths of the templates. Together with
    $|\mathrm{eval}_\sigma(e)|<2^{w(e)}$ this is the ``exact bounded integer interface'': no
    truncation occurs anywhere. -/)]
theorem enc_width (T : ArithTemplates) (e : Expr V) : (enc T e).1 = e.width := by
  induction e with
  | const c => rfl
  | tab xs f => rfl
  | neg a ih => simpa [enc, width] using ih
  | add a b iha ihb => simp [enc, width, iha, ihb]
  | mul a b iha ihb => simp [enc, width, iha, ihb]
  | sum es ih => simp [enc, width, length_encList, maxWidth_encList T es ih]
  | prod es ih => simp [enc, width, length_encList, maxWidth_encList T es ih]

end Cert

end TC0SubExp
