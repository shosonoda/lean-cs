import TC0SubExp.Uniform.Compile.CanB
import TC0SubExp.Uniform.Compile.EncCert
import TC0SubExp.Uniform.Compile.LawsNCert
import TC0SubExp.Uniform.Pilot.ProofRestCert
import TC0SubExp.Uniform.Pilot.TautFlatCert
import TC0SubExp.Uniform.Pilot.CopyUniformCert

/-!
# Certificates of the generators of the canonical encodings (stage U4, part Q2)

Every generator of `TC0SubExp/Uniform/Compile/CanA.lean` and `CanB.lean`, in their order, is
polynomial-time in every model for first-order certificates (`PolyTimeCertFOModel`, which has a
machine instance) as a function of its data, in the compositional form (one
hypothesis per argument; an interface operand by its sign bit and its list of magnitude bits;
a family over `Fin m` by the lists of its sign bits and of its magnitude bits; a realizer
family by its uncurried form).

The generators of a package with law generators `A : ArithPackageGen` are certified relative
to the certificates of the generator fields they use (hypotheses `hA`); the instance
`arithPackageGen` discharges them (`ArithImpl.arithPackageGen_xGen_polyTime`). The generator
of the canonicality of the encodings `Cert.Can.canGen A k` is certified for every constant `k`
by induction on `k` (`Cert.Can.canGen_polyTime`), relative to the certificates of the encodings
at bounded depth for the templates of `A`; at `arithPackageGen` this is `encN_polyTime`
(`Cert.Can.canGen_arithPackageGen_polyTime`).

Not certified: the generators over `ArithVar m B` of `CanA.lean`, Section 2 (their type
depends on the data; the certified forms are the erased ones of part P2a), and
`PTK.canSeqOfIsCan.gen` (the pilot's `tautGen`, which takes `List.dedup`; the leaves use
`canSeqOfIsCanFlat.gen` on `nubL`).
-/

namespace TC0SubExp

open Formula Cert ArithImpl

/-! ### Section 2: lemma chaining over `Fin m` -/

namespace PTK

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

@[fun_prop] theorem chainFin.gen_polyTime {m : α → ℕ} {σ : α → ℕ → Derivation W}
    {π : α → Derivation W} (hm : PolyTime m) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2)
    (hπ : PolyTime π) : PolyTime fun ξ => chainFin.gen (m ξ) (σ ξ) (π ξ) := by
  have h : PolyTime fun ξ => (List.range (m ξ)).flatMap (σ ξ) :=
    PolyTime.flatMap hσ (PolyTime.range hm)
  unfold chainFin.gen chainFin.pack
  fun_prop

/-! ### The canonicality laws of the package -/

variable {B B' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)} {y : (ξ : α) → Interface W (B' ξ)}

/-- Certificate of `canSeqPad.gen`: one weakening line. -/
@[fun_prop] theorem canSeqPad.gen_polyTime {U : α → ℕ} {π : α → Derivation W}
    (hs : PolyTime fun ξ => (x ξ).sign) (hm : PolyTime fun ξ => (x ξ).mags) (hU : PolyTime U)
    (hπ : PolyTime π) : PolyTime fun ξ => canSeqPad.gen (x ξ) (U ξ) (π ξ) := by
  have h1 : PolyTime fun ξ => [(resize (x ξ) (U ξ)).sign] :=
    PolyTime.cons (resize_sign_polyTime hs) (PolyTime.const _)
  have h2 : PolyTime fun ξ => (resize (x ξ) (U ξ)).mags := resize_mags_polyTime hm hU
  exact (weakenLe.gen_polyTime (Γ := fun ξ => [(x ξ).sign]) (Δ := fun ξ => (x ξ).mags) h1 h2
    hπ).congr fun _ => rfl

end PTK

theorem pairN_sign {V : Type} {B : ℕ} (a b : Interface V B) (n : ℕ) :
    (pairN a b n).sign = if n = 0 then a.sign else b.sign := by
  unfold pairN
  split_ifs <;> rfl

theorem pairN_mags {V : Type} {B : ℕ} (a b : Interface V B) (n : ℕ) :
    (pairN a b n).mags = if n = 0 then a.mags else b.mags := by
  unfold pairN
  split_ifs <;> rfl

section Pair

variable [PolyTimeCertFOModel] {α β : Type} [HasCode α] [HasCode β]

/-- The family `pairN a b` read at a number. -/
@[fun_prop] theorem pairN_polyTime {a b : α → β} {n : α → ℕ} (ha : PolyTime a) (hb : PolyTime b)
    (hn : PolyTime n) : PolyTime fun ξ => pairN (a ξ) (b ξ) (n ξ) := by
  have hc : PolyTime fun ξ => decide (n ξ = 0) := by fun_prop
  unfold pairN
  exact PolyTime.ite hc ha hb

end Pair

namespace ArithPackageGen

open PTK

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] {A : ArithPackageGen}

/-- Certificate of `sumOfCan.gen`, relative to the certificate of the field `A.sumCanGen`. -/
@[fun_prop] theorem sumOfCan.gen_polyTime (hA : PolyTime fun p : ℕ × ℕ => A.sumCanGen p.1 p.2)
    {m B : α → ℕ} {xs : (ξ : α) → Fin (m ξ) → Interface W (B ξ)} {σ : α → ℕ → Derivation W}
    (hm : PolyTime m) (hB : PolyTime B) (hs : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hmags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => sumOfCan.gen A (xs ξ) (σ ξ) := by
  have hs' : PolyTime fun p : α × ℕ =>
      (finExt (m p.1) (xs p.1) (ifaceBot (B p.1)) p.2).sign :=
    finExt_sign_polyTime (g := Prod.fst) hs (PolyTime.fst PolyTime.id') (PolyTime.snd PolyTime.id')
  have hm' : PolyTime fun p : α × ℕ =>
      (finExt (m p.1) (xs p.1) (ifaceBot (B p.1)) p.2).mags :=
    finExt_mags_polyTime (g := Prod.fst) hmags hB (PolyTime.fst PolyTime.id')
      (PolyTime.snd PolyTime.id')
  have hz : PolyTime fun ξ => (finExt (m ξ) (xs ξ) (ifaceBot (B ξ)) 0).sign :=
    finExt_sign_polyTime (g := id) hs PolyTime.id' (PolyTime.const 0)
  have hπ : PolyTime fun ξ => A.sumCanGen (m ξ) (B ξ) :=
    hA.comp (PolyTime.prodMk hm hB)
  have h := eraseChain.gen_polyTime (xs := fun ξ => finExt (m ξ) (xs ξ) (ifaceBot (B ξ))) hm hB
    hs' hm' hz hσ hπ
  unfold sumOfCan.gen sumOfCan.pack
  exact PolyTime.headD' h (PolyTime.const [])

/-- Certificate of `prodOfCan.gen`, relative to the certificate of the field `A.prodCanGen`. -/
@[fun_prop] theorem prodOfCan.gen_polyTime
    (hA : PolyTime fun p : ℕ × ℕ => A.prodCanGen p.1 p.2)
    {m B : α → ℕ} {xs : (ξ : α) → Fin (m ξ) → Interface W (B ξ)} {σ : α → ℕ → Derivation W}
    (hm : PolyTime m) (hB : PolyTime B) (hs : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hmags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => prodOfCan.gen A (xs ξ) (σ ξ) := by
  have hs' : PolyTime fun p : α × ℕ =>
      (finExt (m p.1) (xs p.1) (ifaceBot (B p.1)) p.2).sign :=
    finExt_sign_polyTime (g := Prod.fst) hs (PolyTime.fst PolyTime.id') (PolyTime.snd PolyTime.id')
  have hm' : PolyTime fun p : α × ℕ =>
      (finExt (m p.1) (xs p.1) (ifaceBot (B p.1)) p.2).mags :=
    finExt_mags_polyTime (g := Prod.fst) hmags hB (PolyTime.fst PolyTime.id')
      (PolyTime.snd PolyTime.id')
  have hz : PolyTime fun ξ => (finExt (m ξ) (xs ξ) (ifaceBot (B ξ)) 0).sign :=
    finExt_sign_polyTime (g := id) hs PolyTime.id' (PolyTime.const 0)
  have hπ : PolyTime fun ξ => A.prodCanGen (m ξ) (B ξ) :=
    hA.comp (PolyTime.prodMk hm hB)
  have h := eraseChain.gen_polyTime (xs := fun ξ => finExt (m ξ) (xs ξ) (ifaceBot (B ξ))) hm hB
    hs' hm' hz hσ hπ
  unfold prodOfCan.gen prodOfCan.pack
  exact PolyTime.headD' h (PolyTime.const [])

variable {B : α → ℕ} {x y : (ξ : α) → Interface W (B ξ)} {πx πy : α → Derivation W}

/-- Certificate of `addOfCan.gen`, relative to the certificate of the field `A.addCanGen`. -/
@[fun_prop] theorem addOfCan.gen_polyTime (hA : PolyTime fun B : ℕ => A.addCanGen B)
    (hB : PolyTime B) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => addOfCan.gen A (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have hs' : PolyTime fun p : α × ℕ => (pairN (x p.1) (y p.1) p.2).sign :=
    (show PolyTime fun p : α × ℕ => pairN (x p.1).sign (y p.1).sign p.2 by fun_prop).congr
      fun p => by rw [pairN_sign]; rfl
  have hm' : PolyTime fun p : α × ℕ => (pairN (x p.1) (y p.1) p.2).mags :=
    (show PolyTime fun p : α × ℕ => pairN (x p.1).mags (y p.1).mags p.2 by fun_prop).congr
      fun p => by rw [pairN_mags]; rfl
  have hσ : PolyTime fun p : α × ℕ => pairN (πx p.1) (πy p.1) p.2 := by fun_prop
  have hπ : PolyTime fun ξ => A.addCanGen (B ξ) := hA.comp hB
  have h := eraseChain.gen_polyTime (m := fun _ => 2) (xs := fun ξ => pairN (x ξ) (y ξ))
    (σ := fun ξ => pairN (πx ξ) (πy ξ)) (PolyTime.const 2) hB hs' hm' hxs hσ hπ
  unfold addOfCan.gen addOfCan.pack
  exact PolyTime.headD' h (PolyTime.const [])

/-- Certificate of `mulOfCan.gen`, relative to the certificate of the field `A.mulCanGen`. -/
@[fun_prop] theorem mulOfCan.gen_polyTime (hA : PolyTime fun B : ℕ => A.mulCanGen B)
    (hB : PolyTime B) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => mulOfCan.gen A (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have hs' : PolyTime fun p : α × ℕ => (pairN (x p.1) (y p.1) p.2).sign :=
    (show PolyTime fun p : α × ℕ => pairN (x p.1).sign (y p.1).sign p.2 by fun_prop).congr
      fun p => by rw [pairN_sign]; rfl
  have hm' : PolyTime fun p : α × ℕ => (pairN (x p.1) (y p.1) p.2).mags :=
    (show PolyTime fun p : α × ℕ => pairN (x p.1).mags (y p.1).mags p.2 by fun_prop).congr
      fun p => by rw [pairN_mags]; rfl
  have hσ : PolyTime fun p : α × ℕ => pairN (πx p.1) (πy p.1) p.2 := by fun_prop
  have hπ : PolyTime fun ξ => A.mulCanGen (B ξ) := hA.comp hB
  have h := eraseChain.gen_polyTime (m := fun _ => 2) (xs := fun ξ => pairN (x ξ) (y ξ))
    (σ := fun ξ => pairN (πx ξ) (πy ξ)) (PolyTime.const 2) hB hs' hm' hxs hσ hπ
  unfold mulOfCan.gen mulOfCan.pack
  exact PolyTime.headD' h (PolyTime.const [])

variable {B' : α → ℕ} {y' : (ξ : α) → Interface W (B' ξ)}

/-- Certificate of `addPadCan.gen`: the two paddings, then `addOfCan.gen`. -/
@[fun_prop] theorem addPadCan.gen_polyTime (hA : PolyTime fun B : ℕ => A.addCanGen B)
    (hB : PolyTime B) (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hys : PolyTime fun ξ => (y' ξ).sign)
    (hym : PolyTime fun ξ => (y' ξ).mags) (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => addPadCan.gen A (x ξ) (y' ξ) (πx ξ) (πy ξ) := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  exact (addOfCan.gen_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B ξ) (B' ξ)) hxs)
    (resize_mags_polyTime hxm hW) (resize_sign_polyTime (U := fun ξ => max (B ξ) (B' ξ)) hys)
    (resize_mags_polyTime hym hW) (canSeqPad.gen_polyTime hxs hxm hW hπx)
    (canSeqPad.gen_polyTime hys hym hW hπy)).congr fun _ => rfl

/-- Certificate of `mulPadCan.gen`: the two paddings, then `mulOfCan.gen`. -/
@[fun_prop] theorem mulPadCan.gen_polyTime (hA : PolyTime fun B : ℕ => A.mulCanGen B)
    (hB : PolyTime B) (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hys : PolyTime fun ξ => (y' ξ).sign)
    (hym : PolyTime fun ξ => (y' ξ).mags) (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => mulPadCan.gen A (x ξ) (y' ξ) (πx ξ) (πy ξ) := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  exact (mulOfCan.gen_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B ξ) (B' ξ)) hxs)
    (resize_mags_polyTime hxm hW) (resize_sign_polyTime (U := fun ξ => max (B ξ) (B' ξ)) hys)
    (resize_mags_polyTime hym hW) (canSeqPad.gen_polyTime hxs hxm hW hπx)
    (canSeqPad.gen_polyTime hys hym hW hπy)).congr fun _ => rfl

end ArithPackageGen

/-! ### Canonicality of the encodings: negation, evaluation, variables -/

namespace PTK

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]
  {B : α → ℕ} {x : (ξ : α) → Interface W (B ξ)}

/-- Certificate of `canSeqNeg.gen`. -/
@[fun_prop] theorem canSeqNeg.gen_polyTime (hs : PolyTime fun ξ => (x ξ).sign)
    (hm : PolyTime fun ξ => (x ξ).mags) : PolyTime fun ξ => canSeqNeg.gen (x ξ) := by
  have h0 : PolyTime fun ξ => orElim.gen (x ξ).mags := orElim.gen_polyTime hm
  have hor : PolyTime fun ξ => Formula.or (x ξ).mags := by unfold Formula.or; fun_prop
  have h1 : PolyTime fun ξ => weakenLe.gen [Formula.or (x ξ).mags] (x ξ).mags
      [Formula.neg (x ξ).sign, Formula.or (x ξ).mags] (x ξ).mags (orElim.gen (x ξ).mags) :=
    weakenLe.gen_polyTime (by fun_prop) hm h0
  have hS : PolyTime fun ξ =>
      ([Formula.and [Formula.neg (x ξ).sign, Formula.or (x ξ).mags]] ⟹ (x ξ).mags) := by
    unfold Formula.and
    fun_prop
  exact (rule₁Le.gen_polyTime hS h1).congr fun _ => rfl

/-- Certificate of `canSeqOfIsCanFlat.gen`, with the hypothesis of the flat small-tautology
generator: `2 ^ |ys|` (in unary) is polynomial-time. -/
@[fun_prop] theorem canSeqOfIsCanFlat.gen_polyTime {ys : α → List W} (hys : PolyTime ys)
    (hN : PolyTime fun ξ => 2 ^ (ys ξ).length) (hs : PolyTime fun ξ => (x ξ).sign)
    (hm : PolyTime fun ξ => (x ξ).mags) :
    PolyTime fun ξ => canSeqOfIsCanFlat.gen (ys ξ) (x ξ) :=
  (tautNodupGenFlat_polyTime hys (by fun_prop) hm hN).congr fun _ => rfl

/-- Certificate of `nubL`. -/
@[fun_prop] theorem nubL_polyTime {xs : α → List W} (hxs : PolyTime xs) :
    PolyTime fun ξ => nubL (xs ξ) := by
  unfold nubL
  fun_prop

end PTK

/-! ### The encodings at bounded depth for the templates `Tpl` -/

namespace Cert

open CertFO

/-- The encodings at depth `0` do not depend on the templates. -/
theorem encNT_zero_eq {V : Type} (T T' : ArithTemplates) (e : FExpr V) :
    encNT T 0 e = encNT T' 0 e := by
  cases e <;> rfl

section E

variable [PolyTimeCertFOModel] [PolyTimeCRTData] {W : Type} [HasCode W] [Inhabited W]

/-- `encNT Tpl k` is polynomial-time (it is `encN k`). -/
theorem encNT_tpl_polyTime (k : ℕ) :
    EncPolyTime (encNT Tpl k : FExpr W → Σ B : ℕ, Interface W B) :=
  ⟨(encN_polyTime k).1.congr fun e => by rw [encNT_tpl],
    (encN_polyTime k).2.1.congr fun e => by rw [encNT_tpl],
    (encN_polyTime k).2.2.congr fun e => by rw [encNT_tpl]⟩

/-- At depth `0` the encodings for any templates are polynomial-time. -/
theorem encNT_zero_polyTime (T : ArithTemplates) :
    EncPolyTime (encNT T 0 : FExpr W → Σ B : ℕ, Interface W B) :=
  ⟨(encNT_tpl_polyTime 0).1.congr fun e => by rw [encNT_zero_eq Tpl T],
    (encNT_tpl_polyTime 0).2.1.congr fun e => by rw [encNT_zero_eq Tpl T],
    (encNT_tpl_polyTime 0).2.2.congr fun e => by rw [encNT_zero_eq Tpl T]⟩

end E

/-! ### The leaves, the iterated operations, the step and the recursion -/

namespace Can

open PTK

/-- `2 ^ |leafVars e|`, in closed form: a capped power of two (`2 ^ |nubL xs| ≤ 2 ^ |xs|`, the
number of values of a full table). -/
theorem two_pow_leafVars {V : Type} [DecidableEq V] (e : FExpr V) :
    2 ^ (leafVars e).length = match e with
      | .tab xs vals => if vals.length = 2 ^ xs.length then
          minPow2 vals.length (nubL xs).length else 1
      | _ => 1 := by
  cases e with
  | tab xs vals =>
    simp only [leafVars]
    split_ifs with h
    · rw [minPow2, h, min_eq_right (Nat.pow_le_pow_right (by norm_num) (length_nubL_le xs))]
    · rfl
  | _ => rfl

section L

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-- Certificate of `leafVars`. -/
@[fun_prop] theorem leafVars_polyTime {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun ξ => leafVars (e ξ) := by
  refine PolyTime.fexprCases (F := fun _ e => leafVars e) (f1 := fun _ _ => [])
    (f2 := fun _ xs vals => if vals.length = 2 ^ xs.length then nubL xs else [])
    (f3 := fun _ _ => []) (f4 := fun _ _ _ => []) (f5 := fun _ _ _ => []) (f6 := fun _ _ => [])
    (f7 := fun _ _ => []) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) he
    (PolyTime.const _) ?_ (PolyTime.const _) (PolyTime.const _) (PolyTime.const _)
    (PolyTime.const _) (PolyTime.const _)
  have hc : PolyTime fun q : α × (List W × List ℤ) =>
      decide (q.2.2.length = 2 ^ q.2.1.length) :=
    (show PolyTime fun q : α × (List W × List ℤ) => isPow2 q.2.2.length q.2.1.length
      by fun_prop).congr fun _ => rfl
  exact PolyTime.ite hc (by fun_prop) (PolyTime.const _)

/-- `2 ^ |leafVars e|` (in unary) is polynomial-time. -/
@[fun_prop] theorem two_pow_leafVars_polyTime {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun ξ => 2 ^ (leafVars (e ξ)).length := by
  refine (PolyTime.fexprCases (F := fun _ e => match e with
      | .tab xs vals => if vals.length = 2 ^ xs.length then
          minPow2 vals.length (nubL xs).length else 1
      | _ => 1) (f1 := fun _ _ => 1)
    (f2 := fun _ xs vals => if vals.length = 2 ^ xs.length then
      minPow2 vals.length (nubL xs).length else 1)
    (f3 := fun _ _ => 1) (f4 := fun _ _ _ => 1) (f5 := fun _ _ _ => 1) (f6 := fun _ _ => 1)
    (f7 := fun _ _ => 1) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) he
    (PolyTime.const _) ?_ (PolyTime.const _) (PolyTime.const _) (PolyTime.const _)
    (PolyTime.const _) (PolyTime.const _)).congr fun ξ => (two_pow_leafVars (e ξ)).symm
  have hc : PolyTime fun q : α × (List W × List ℤ) =>
      decide (q.2.2.length = 2 ^ q.2.1.length) :=
    (show PolyTime fun q : α × (List W × List ℤ) => isPow2 q.2.2.length q.2.1.length
      by fun_prop).congr fun _ => rfl
  exact PolyTime.ite hc (by fun_prop) (PolyTime.const _)

variable {A : ArithPackageGen}

/-- Certificate of `encSumCan.gen`, for an encoding `E` and realizers `G` that are
polynomial-time, relative to the certificate of the field `A.sumCanGen`. -/
@[fun_prop] theorem encSumCan.gen_polyTime
    (hA : PolyTime fun p : ℕ × ℕ => A.sumCanGen p.1 p.2)
    {E : FExpr W → Σ B : ℕ, Interface W B} (hE : EncPolyTime E) {G : FExpr W → Derivation W}
    (hG : PolyTime G) {es : α → List (FExpr W)} (hes : PolyTime es) :
    PolyTime fun ξ => encSumCan.gen A E G (es ξ) := by
  have hB := hE.maxWidth hes
  obtain ⟨hS, hM⟩ := hE.operands hes
  have hm : PolyTime fun ξ => ((es ξ).map E).length :=
    (show PolyTime fun ξ => (es ξ).length by fun_prop).congr fun ξ => (List.length_map _).symm
  have hget : PolyTime fun p : α × ℕ => (es p.1).getD p.2 (.const 0) :=
    PolyTime.getD (hes.comp (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
      (PolyTime.const _)
  have hσ : PolyTime fun p : α × ℕ => canSeqPad.gen (E ((es p.1).getD p.2 (.const 0))).2
      (maxWidth ((es p.1).map E)) (G ((es p.1).getD p.2 (.const 0))) :=
    canSeqPad.gen_polyTime (hE.sign' hget) (hE.mags' hget)
      (hB.comp (PolyTime.fst PolyTime.id')) (hG.comp hget)
  exact ArithPackageGen.sumOfCan.gen_polyTime hA hm hB hS hM hσ

/-- Certificate of `encProdCan.gen` (as `encSumCan.gen_polyTime`). -/
@[fun_prop] theorem encProdCan.gen_polyTime
    (hA : PolyTime fun p : ℕ × ℕ => A.prodCanGen p.1 p.2)
    {E : FExpr W → Σ B : ℕ, Interface W B} (hE : EncPolyTime E) {G : FExpr W → Derivation W}
    (hG : PolyTime G) {es : α → List (FExpr W)} (hes : PolyTime es) :
    PolyTime fun ξ => encProdCan.gen A E G (es ξ) := by
  have hB := hE.maxWidth hes
  obtain ⟨hS, hM⟩ := hE.operands hes
  have hm : PolyTime fun ξ => ((es ξ).map E).length :=
    (show PolyTime fun ξ => (es ξ).length by fun_prop).congr fun ξ => (List.length_map _).symm
  have hget : PolyTime fun p : α × ℕ => (es p.1).getD p.2 (.const 0) :=
    PolyTime.getD (hes.comp (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
      (PolyTime.const _)
  have hσ : PolyTime fun p : α × ℕ => canSeqPad.gen (E ((es p.1).getD p.2 (.const 0))).2
      (maxWidth ((es p.1).map E)) (G ((es p.1).getD p.2 (.const 0))) :=
    canSeqPad.gen_polyTime (hE.sign' hget) (hE.mags' hget)
      (hB.comp (PolyTime.fst PolyTime.id')) (hG.comp hget)
  exact ArithPackageGen.prodOfCan.gen_polyTime hA hm hB hS hM hσ

/-- The certificates of the four generator fields used by the canonicality of the
encodings. -/
def FieldsPolyTime (A : ArithPackageGen) : Prop :=
  (PolyTime fun B : ℕ => A.addCanGen B) ∧ (PolyTime fun B : ℕ => A.mulCanGen B) ∧
    (PolyTime fun p : ℕ × ℕ => A.sumCanGen p.1 p.2) ∧
    PolyTime fun p : ℕ × ℕ => A.prodCanGen p.1 p.2

end L

section M

variable [PolyTimeCertFOModel] [PolyTimeCRTData] {α W : Type} [HasCode α] [HasCode W]
  [Inhabited W] [DecidableEq W] {A : ArithPackageGen}

/-- Certificate of `encLeaf.gen` (for every package: the leaves do not use the templates). -/
@[fun_prop] theorem encLeaf.gen_polyTime (A : ArithPackage) {e : α → FExpr W}
    (he : PolyTime e) : PolyTime fun ξ => encLeaf.gen A (e ξ) := by
  have h0 := encNT_zero_polyTime (W := W) A.toArithTemplates
  exact (canSeqOfIsCanFlat.gen_polyTime (x := fun ξ => (encNT A.toArithTemplates 0 (e ξ)).2)
    (leafVars_polyTime he) (two_pow_leafVars_polyTime he) (h0.sign' he) (h0.mags' he)).congr
    fun _ => rfl

/-- Certificate of the step generator `canStep.gen`, for an encoding `E` and realizers `G` of
the arguments that are polynomial-time. -/
theorem canStep.gen_polyTime (hA : FieldsPolyTime A) {E : FExpr W → Σ B : ℕ, Interface W B}
    (hE : EncPolyTime E) {G : FExpr W → Derivation W} (hG : PolyTime G) :
    PolyTime (canStep.gen A E G) := by
  obtain ⟨hadd, hmul, hsum, hprod⟩ := hA
  have hs := PolyTime.snd (PolyTime.id' (α := FExpr W × FExpr W))
  have hp1 := PolyTime.fst (PolyTime.snd (PolyTime.id' (α := FExpr W × (FExpr W × FExpr W))))
  have hp2 := PolyTime.snd (PolyTime.snd (PolyTime.id' (α := FExpr W × (FExpr W × FExpr W))))
  have hl := PolyTime.snd (PolyTime.id' (α := FExpr W × List (FExpr W)))
  exact PolyTime.fexprCases (F := fun _ e => canStep.gen A E G e)
    (f1 := fun _ c => encLeaf.gen A.toArithPackage (.const c))
    (f2 := fun _ xs vals => encLeaf.gen A.toArithPackage (.tab xs vals))
    (f3 := fun _ a => canSeqNeg.gen (E a).2)
    (f4 := fun _ a b => ArithPackageGen.addPadCan.gen A (E a).2 (E b).2 (G a) (G b))
    (f5 := fun _ a b => ArithPackageGen.mulPadCan.gen A (E a).2 (E b).2 (G a) (G b))
    (f6 := fun _ es => encSumCan.gen A E G es) (f7 := fun _ es => encProdCan.gen A E G es)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id'
    (encLeaf.gen_polyTime _ (by fun_prop)) (encLeaf.gen_polyTime _ (by fun_prop))
    (canSeqNeg.gen_polyTime (hE.sign' hs) (hE.mags' hs))
    (ArithPackageGen.addPadCan.gen_polyTime hadd (hE.fst' hp1) (hE.fst' hp2) (hE.sign' hp1)
      (hE.mags' hp1) (hE.sign' hp2) (hE.mags' hp2) (hG.comp hp1) (hG.comp hp2))
    (ArithPackageGen.mulPadCan.gen_polyTime hmul (hE.fst' hp1) (hE.fst' hp2) (hE.sign' hp1)
      (hE.mags' hp1) (hE.sign' hp2) (hE.mags' hp2) (hG.comp hp1) (hG.comp hp2))
    (encSumCan.gen_polyTime hsum hE hG hl) (encProdCan.gen_polyTime hprod hE hG hl)

/-- **The generator of the canonicality of the encodings is polynomial-time**, for every
constant depth bound `k`, relative to the certificates of the four generator fields and of
the encodings at bounded depth for the templates of `A`. Induction on `k`. -/
@[blueprint "uni:can-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the data of the Chinese
    remaindering: if the generator fields of the canonicality laws of $\mathsf{Add}$,
    $\mathsf{Mul}$, $\mathsf{Sum}$, $\mathsf{Prod}$ of a package with law generators and its
    encodings at every bounded depth are polynomial-time, then for every constant $k$ the
    generator of the canonicality of the encodings at depth $k$ is a polynomial-time function
    of the first-order expression. -/)]
theorem canGen_polyTime (hA : FieldsPolyTime A)
    (hE : ∀ k, EncPolyTime (encNT A.toArithTemplates k : FExpr W → Σ B : ℕ, Interface W B))
    (k : ℕ) : PolyTime (canGen A k : FExpr W → Derivation W) := by
  induction k with
  | zero => exact canStep.gen_polyTime hA (hE 0) (PolyTime.const _)
  | succ k ih => exact canStep.gen_polyTime hA (hE k) ih

/-- The generator with an expression operand. -/
@[fun_prop] theorem canGen_polyTime' (hA : FieldsPolyTime A)
    (hE : ∀ k, EncPolyTime (encNT A.toArithTemplates k : FExpr W → Σ B : ℕ, Interface W B))
    (k : ℕ) {e : α → FExpr W} (he : PolyTime e) : PolyTime fun ξ => canGen A k (e ξ) :=
  (canGen_polyTime hA hE k).comp he

end M

end Can

end Cert

/-! ### The instance `arithPackageGen` -/

namespace Cert.Can

open CertFO

variable [PolyTimeCertFOModel] [PolyTimeModPrims] [PolyTimeCRTData] {α W : Type} [HasCode α]
  [HasCode W] [Inhabited W] [DecidableEq W]

/-- The four generator fields of `arithPackageGen` used here are polynomial-time. -/
theorem fieldsPolyTime_arithPackageGen : FieldsPolyTime arithPackageGen :=
  ⟨arithPackageGen_addCanGen_polyTime PolyTime.id', arithPackageGen_mulCanGen_polyTime PolyTime.id',
    arithPackageGen_sumCanGen_polyTime (PolyTime.fst PolyTime.id') (PolyTime.snd PolyTime.id'),
    arithPackageGen_prodCanGen_polyTime (PolyTime.fst PolyTime.id') (PolyTime.snd PolyTime.id')⟩

/-- **The generator of the canonicality of the encodings of the constructed package is
polynomial-time**, for every constant depth bound `k`. -/
@[blueprint "uni:can-gen-arithpackagegen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and
    the data of the Chinese remaindering, for every constant $k$ the generator of the
    canonicality of the encodings at depth $k$ for the constructed package with law
    generators is a polynomial-time function of the first-order expression. -/)]
theorem canGen_arithPackageGen_polyTime (k : ℕ) :
    PolyTime (canGen arithPackageGen k : FExpr W → PTK.Derivation W) := by
  refine canGen_polyTime fieldsPolyTime_arithPackageGen (fun k => ?_) k
  rw [arithPackageGen_templates, ← tpl_eq]
  exact encNT_tpl_polyTime k

end Cert.Can

end TC0SubExp
