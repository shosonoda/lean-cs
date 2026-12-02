import TC0SubExp.Uniform.Side.RoundingCert
import TC0SubExp.Uniform.Side.AtlasList

/-!
# The certificate of the atlas

The atlas of a network on first-order data (`AtlasList.lean`) is polynomial-time, on every
input, in the classes of `LinAlgCert.lean` (`PolyTimeCertFOModel`, `PolyTimeIntDiv`,
`PolyTimeBoundedFold`; no new class).

The colourings with `Q = ℓ d` rounds list the `2^Q` bit lists of length `Q`; the input
carries a unary pad `P` and the certified function uses `padQ (ℓ * d) P` rounds (`padQ` of
`RoundingCert.lean`: `Q` if `2^Q ≤ P`, else `0`). With `2^(ℓ d) ≤ P` it is the atlas data
`atlasL` (`atlasQL_padQ`), which `atlasL_eq` identifies with `atlasOf`.

* `allVecsPadL_polyTime`: the bit lists with a pad.
* The tables `labUL`, `labVL` through `coloringPadL_polyTime`; the digits `wordL` (integer
  division by powers of two), the slots `slotsL` and the copies `copiesL` (filters, counts and
  `foldr max 0`).
* `atlasPadL_polyTime`: the certificate.
-/

namespace TC0SubExp

open Uniform.Side FoldTools

/-! ## The bit lists with a pad -/

@[blueprint "uni:ac-iterate-all-vecs"
  (statement := /-- The bit lists of length $i$ are the $i$-th iterate of the doubling step
    from the empty list. -/)]
theorem iterate_allVecs (i : ℕ) :
    (fun vecs : List (List Bool) => vecs.flatMap fun k => [false :: k, true :: k])^[i] [[]] =
      allVecsL i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl

@[blueprint "uni:ac-atlas-q-l-pad"
  (statement := /-- With $2^{\ell d}\le P$ the atlas data with $\mathrm{padQ}(\ell d,P)$
    rounds is the atlas data $\mathrm{atlasL}$. -/)]
theorem atlasQL_padQ (nU nV : ℕ) (EL : List (ℕ × ℕ)) (d ℓ P : ℕ) (h : 2 ^ (ℓ * d) ≤ P) :
    atlasQL nU nV EL d ℓ (padQ (ℓ * d) P) = atlasL nU nV EL d ℓ := by
  rw [padQ_eq h]
  rfl

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

omit [PolyTimeIntDiv] in
@[blueprint "uni:ac-all-vecs-pad-poly-time"
  (statement := /-- The bit lists of length $\mathrm{padQ}(Q,P)$ are polynomial-time in
    $(Q,P)$ (unary), on every input. -/)]
theorem allVecsPadL_polyTime : PolyTime fun y : ℕ × ℕ => allVecsL (padQ y.1 y.2) := by
  obtain ⟨cB, hcB⟩ := codeLen_boolList_le
  obtain ⟨cL, hcL⟩ := codeLen_list_le_of_length
  have h := PolyTime.iteratePoly
    (f := fun (_ : ℕ × ℕ) (vecs : List (List Bool)) =>
      vecs.flatMap fun k => [false :: k, true :: k])
    (s := fun _ => [[]]) (n := fun y => padQ y.1 y.2)
    (PolyTime.flatMap (f := fun _ k => [false :: k, true :: k]) (by fun_prop) (by fun_prop))
    (by fun_prop) (by fun_prop)
    ⟨2 * (cB + cL), 2, fun y i hi => by
      rw [iterate_allVecs]
      obtain ⟨Q, P⟩ := y
      simp only at hi
      set L := codeLen (Q, P)
      have hQL : Q ≤ L := (le_codeLen_nat Q).trans (codeLen_fst_le Q P)
      have hPL : P ≤ L := (le_codeLen_nat P).trans (codeLen_snd_le Q P)
      obtain ⟨hq1, hq2⟩ := padQ_le Q P
      have h2i : 2 ^ i ≤ L + 1 :=
        (Nat.pow_le_pow_right (by norm_num) hi).trans (hq2.trans (by omega))
      obtain ⟨a1, a2⟩ := allVecsL_length i
      refine (hcL (allVecsL i) (L + 1) (cB * (L + 1)) (by rw [a1]; exact h2i) fun c hc =>
        (hcB c).trans (Nat.mul_le_mul_left _ (by have := a2 c hc; omega))).trans ?_
      have h1 : cB * (L + 1) + cL ≤ (cB + cL) * (L + 1) := by nlinarith
      calc (L + 1 + 1) * (cB * (L + 1) + cL) ≤ (2 * (L + 1)) * ((cB + cL) * (L + 1)) :=
            Nat.mul_le_mul (by omega) h1
        _ = 2 * (cB + cL) * (L + 1) ^ 2 := by ring⟩
  exact h.congr fun y => iterate_allVecs _

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ac-poly-time-row-l"
  (statement := /-- A row of counts of a list of edges is polynomial-time. -/)]
theorem rowL' {n : α → ℕ} {pred : α → ℕ → ℕ × ℕ → Bool} {EL : α → List (ℕ × ℕ)}
    (hn : PolyTime n) (hp : PolyTime fun q : α × ℕ × (ℕ × ℕ) => pred q.1 q.2.1 q.2.2)
    (hE : PolyTime EL) : PolyTime fun x => rowL (n x) (pred x) (EL x) := by
  unfold rowL
  refine map (f := fun x c => (((EL x).filter (pred x c)).length : ℤ)) ?_ (range hn)
  have : PolyTime fun q : α × ℕ => (EL q.1).filter (pred q.1 q.2) :=
    filter (p := fun (q : α × ℕ) p => pred q.1 q.2 p)
      (comp (g := fun r : (α × ℕ) × (ℕ × ℕ) => (r.1.1, r.1.2, r.2)) hp (by fun_prop))
      (by fun_prop)
  fun_prop

@[fun_prop, blueprint "uni:ac-poly-time-int-pow-two"
  (statement := /-- The power $2^i$ (an integer in binary, $i$ in unary) is
    polynomial-time. -/)]
theorem intPow2 {i : α → ℕ} (hi : PolyTime i) : PolyTime fun x => (2 : ℤ) ^ i x :=
  (intProd (replicate' hi (const 2))).congr fun x => by rw [List.prod_replicate]

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ac-poly-time-int-mod"
  (statement := /-- The remainder of the Euclidean division of polynomial-time integers is
    polynomial-time. -/)]
theorem intMod {a b : α → ℤ} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => a x % b x :=
  (show PolyTime fun x => a x - b x * (a x / b x) by fun_prop).congr fun x =>
    (Int.emod_def _ _).symm

@[blueprint "uni:ac-poly-time-word-l"
  (statement := /-- The digits of a list of bits are polynomial-time. -/)]
theorem wordL' {d ℓ : α → ℕ} {l : α → List Bool} (hd : PolyTime d) (hℓ : PolyTime ℓ)
    (hl : PolyTime l) : PolyTime fun x => wordL (d x) (ℓ x) (l x) := by
  have hb : PolyTime fun x => bitsVal (l x) := by
    unfold bitsVal
    exact intSum (map (f := fun x i => if (l x).getD i false = true then (2 : ℤ) ^ i else 0)
      (iteBool (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop))
  unfold wordL
  exact map (f := fun x s => bitsVal (l x) / 2 ^ (ℓ x * s) % 2 ^ ℓ x)
    (intMod (intDiv (comp (g := fun p : α × ℕ => p.1) hb (by fun_prop))
      (intPow2 (by fun_prop))) (intPow2 (by fun_prop))) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ac-poly-time-int-min-max"
  (statement := /-- The smaller and the larger of two polynomial-time integers are
    polynomial-time. -/)]
theorem intMinMax {a b : α → ℤ} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => (min (a x) (b x), max (a x) (b x)) := by
  refine (show PolyTime fun x => (if a x < b x then a x else b x,
      if a x < b x then b x else a x) by fun_prop).congr fun x => ?_
  by_cases h : a x < b x
  · rw [ite_eq_left h, ite_eq_left h, min_eq_left h.le, max_eq_right h.le]
  · rw [ite_eq_right h, ite_eq_right h, min_eq_right (not_lt.mp h), max_eq_left (not_lt.mp h)]

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ac-poly-time-key-l"
  (statement := /-- The pair of labels of an edge is polynomial-time. -/)]
theorem keyL' {TU TV : α → List (List Bool)} {p : α → ℕ × ℕ} (hU : PolyTime TU)
    (hV : PolyTime TV) (hp : PolyTime p) : PolyTime fun x => keyL (TU x) (TV x) (p x) := by
  unfold keyL; fun_prop

@[blueprint "uni:ac-poly-time-sig-l"
  (statement := /-- The signature of an edge on first-order data is polynomial-time. -/)]
theorem sigL' {d ℓ : α → ℕ} {TU TV : α → List (List Bool)} {p : α → ℕ × ℕ}
    (hd : PolyTime d) (hℓ : PolyTime ℓ) (hU : PolyTime TU) (hV : PolyTime TV)
    (hp : PolyTime p) : PolyTime fun x => sigL (d x) (ℓ x) (TU x) (TV x) (p x) := by
  unfold sigL
  exact map (f := fun _ (q : ℤ × ℤ) => (min q.1 q.2, max q.1 q.2)) (by fun_prop)
    (zip' (wordL' hd hℓ (by fun_prop)) (wordL' hd hℓ (by fun_prop)))

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ac-poly-time-slots-l"
  (statement := /-- The slots of the edges are polynomial-time. -/)]
theorem slotsL' {TU TV : α → List (List Bool)} {EL : α → List (ℕ × ℕ)} (hU : PolyTime TU)
    (hV : PolyTime TV) (hE : PolyTime EL) : PolyTime fun x => slotsL (TU x) (TV x) (EL x) := by
  unfold slotsL
  refine map (f := fun x t => (((EL x).take t).filter fun p =>
    decide (keyL (TU x) (TV x) p = keyL (TU x) (TV x) ((EL x).getD t (0, 0)))).length) ?_
    (by fun_prop)
  have : PolyTime fun q : α × ℕ => ((EL q.1).take q.2).filter fun p =>
      decide (keyL (TU q.1) (TV q.1) p = keyL (TU q.1) (TV q.1) ((EL q.1).getD q.2 (0, 0))) :=
    filter (p := fun (q : α × ℕ) p =>
      decide (keyL (TU q.1) (TV q.1) p = keyL (TU q.1) (TV q.1) ((EL q.1).getD q.2 (0, 0))))
      (by fun_prop) (by fun_prop)
  fun_prop

@[blueprint "uni:ac-poly-time-copies-l"
  (statement := /-- The numbers of copies of the signatures of the edges are
    polynomial-time. -/)]
theorem copiesL' {d ℓ : α → ℕ} {TU TV : α → List (List Bool)} {EL : α → List (ℕ × ℕ)}
    (hd : PolyTime d) (hℓ : PolyTime ℓ) (hU : PolyTime TU) (hV : PolyTime TV)
    (hE : PolyTime EL) :
    PolyTime fun x => copiesL (d x) (ℓ x) (TU x) (TV x) (EL x) := by
  unfold copiesL
  have hs : PolyTime fun q : α × (ℕ × ℕ) => sigL (d q.1) (ℓ q.1) (TU q.1) (TV q.1) q.2 :=
    sigL' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hf : PolyTime fun q : α × (ℕ × ℕ) => (EL q.1).filter fun p' =>
      decide (sigL (d q.1) (ℓ q.1) (TU q.1) (TV q.1) p' =
        sigL (d q.1) (ℓ q.1) (TU q.1) (TV q.1) q.2) :=
    filter (p := fun (q : α × (ℕ × ℕ)) p' => decide (sigL (d q.1) (ℓ q.1) (TU q.1) (TV q.1) p' =
        sigL (d q.1) (ℓ q.1) (TU q.1) (TV q.1) q.2))
      (decideEq (comp (g := fun r : (α × (ℕ × ℕ)) × (ℕ × ℕ) => (r.1.1, r.2)) hs (by fun_prop))
        (comp (g := fun r : (α × (ℕ × ℕ)) × (ℕ × ℕ) => r.1) hs (by fun_prop))) (by fun_prop)
  have hload : PolyTime fun q : (α × (ℕ × ℕ)) × (ℕ × ℕ) => ((EL q.1.1).filter fun p'' =>
      decide (keyL (TU q.1.1) (TV q.1.1) p'' = keyL (TU q.1.1) (TV q.1.1) q.2)).length := by
    have : PolyTime fun q : (α × (ℕ × ℕ)) × (ℕ × ℕ) => (EL q.1.1).filter fun p'' =>
        decide (keyL (TU q.1.1) (TV q.1.1) p'' = keyL (TU q.1.1) (TV q.1.1) q.2) :=
      filter (p := fun (q : (α × (ℕ × ℕ)) × (ℕ × ℕ)) p'' =>
        decide (keyL (TU q.1.1) (TV q.1.1) p'' = keyL (TU q.1.1) (TV q.1.1) q.2))
        (by fun_prop) (by fun_prop)
    fun_prop
  have hm : PolyTime fun q : α × (ℕ × ℕ) => (((EL q.1).filter fun p' =>
      decide (sigL (d q.1) (ℓ q.1) (TU q.1) (TV q.1) p' =
        sigL (d q.1) (ℓ q.1) (TU q.1) (TV q.1) q.2)).map fun p' =>
          ((EL q.1).filter fun p'' => decide (keyL (TU q.1) (TV q.1) p'' =
            keyL (TU q.1) (TV q.1) p')).length) :=
    map (f := fun (q : α × (ℕ × ℕ)) p' => ((EL q.1).filter fun p'' =>
      decide (keyL (TU q.1) (TV q.1) p'' = keyL (TU q.1) (TV q.1) p')).length) hload hf
  exact map (f := fun x p => ((((EL x).filter fun p' =>
      decide (sigL (d x) (ℓ x) (TU x) (TV x) p' = sigL (d x) (ℓ x) (TU x) (TV x) p)).map
        fun p' => ((EL x).filter fun p'' =>
          decide (keyL (TU x) (TV x) p'' = keyL (TU x) (TV x) p')).length).foldr max 0))
    ((listMax hm).congr fun _ => rfl) hE

end PolyTime

end Cert

section AtlasCert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ac-poly-time-nat-mul"
  (statement := /-- The product of two polynomial-time numbers in unary is
    polynomial-time. -/)]
theorem PolyTime.natMul' {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => m x * n x :=
  (show PolyTime fun x => ((List.range (m x)).flatMap fun _ => List.range (n x)).length by
    fun_prop).congr fun x => by simp [List.length_flatMap, List.map_const', List.sum_replicate]

/-- The input of the certificate of the atlas: `(((nU, nV, EL), d, ℓ), P)`. -/
@[blueprint "uni:ac-atlas-in"
  (statement := /-- The input of the certificate of the atlas: the numbers of vertices, the
    list of the edges (pairs of indices), $d$, $\ell$ and a pad $P$. -/)]
abbrev AtlasIn := ((ℕ × ℕ × List (ℕ × ℕ)) × ℕ × ℕ) × ℕ

@[blueprint "uni:ac-atlas-pad-l-poly-time"
  (statement := /-- \textbf{The atlas is polynomial-time.} In a model for first-order
    certificates with integer division and bounded folds, the map from
    $(((n_U,n_V,E_L),d,\ell),P)$ (numbers and indices in unary) to the atlas data with
    $\mathrm{padQ}(\ell d,P)$ rounds is polynomial-time, on every input. If $2^{\ell d}\le P$
    it is the atlas data `atlasL` (`uni:ac-atlas-q-l-pad`), which is the computed atlas
    `atlasOf` read on lists (`uni:al-atlas-l-eq`). -/)]
theorem atlasPadL_polyTime : PolyTime fun y : AtlasIn =>
    atlasQL y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.1.2.1 y.1.2.2 (padQ (y.1.2.2 * y.1.2.1) y.2) := by
  have hrU : PolyTime fun y : AtlasIn =>
      rowL y.1.1.1 (fun c p => decide (p.1 = c) && true) y.1.1.2.2 :=
    PolyTime.rowL' (pred := fun _ c p => decide (p.1 = c) && true) (by fun_prop)
      (by fun_prop) (by fun_prop)
  have hTU : PolyTime fun y : AtlasIn =>
      labUL y.1.1.1 y.1.1.2.2 (padQ (y.1.2.2 * y.1.2.1) y.2) :=
    PolyTime.comp (f := fun z : (ℕ × List (List ℤ) × ℕ) × ℕ =>
        coloringL z.1.1 z.1.2.1 (padQ z.1.2.2 z.2))
      (g := fun y : AtlasIn => ((y.1.1.1, [rowL y.1.1.1 (fun c p => decide (p.1 = c) && true)
        y.1.1.2.2, rowL y.1.1.1 (fun c p => decide (p.1 = c) && true) y.1.1.2.2],
        y.1.2.2 * y.1.2.1), y.2))
      coloringPadL_polyTime (by fun_prop)
  have hvecs : PolyTime fun y : AtlasIn => allVecsL (padQ (y.1.2.2 * y.1.2.1) y.2) :=
    PolyTime.comp (f := fun z : ℕ × ℕ => allVecsL (padQ z.1 z.2))
      (g := fun y : AtlasIn => (y.1.2.2 * y.1.2.1, y.2)) allVecsPadL_polyTime (by fun_prop)
  have hrows : PolyTime fun y : AtlasIn => labVRows y.1.1.2.1 y.1.1.2.2
      (labUL y.1.1.1 y.1.1.2.2 (padQ (y.1.2.2 * y.1.2.1) y.2))
      (allVecsL (padQ (y.1.2.2 * y.1.2.1) y.2)) := by
    unfold labVRows
    refine PolyTime.cons (PolyTime.rowL' (pred := fun _ c p => decide (p.2 = c) && true)
      (by fun_prop) (by fun_prop) (by fun_prop)) ?_
    refine PolyTime.map (f := fun (y : AtlasIn) k => rowL y.1.1.2.1 (fun c p => decide (p.2 = c)
      && decide ((labUL y.1.1.1 y.1.1.2.2 (padQ (y.1.2.2 * y.1.2.1) y.2)).getD p.1 [] = k))
      y.1.1.2.2) ?_ hvecs
    exact PolyTime.rowL' (pred := fun (q : AtlasIn × List Bool) c p => decide (p.2 = c) &&
      decide ((labUL q.1.1.1.1 q.1.1.1.2.2 (padQ (q.1.1.2.2 * q.1.1.2.1) q.1.2)).getD p.1 [] =
        q.2)) (by fun_prop)
      (PolyTime.band (by fun_prop) (PolyTime.decideEq (PolyTime.getD
        (PolyTime.comp (g := fun r : (AtlasIn × List Bool) × ℕ × (ℕ × ℕ) => r.1.1) hTU
          (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop))) (by fun_prop)
  have hTV : PolyTime fun y : AtlasIn =>
      labVL y.1.1.1 y.1.1.2.1 y.1.1.2.2 (padQ (y.1.2.2 * y.1.2.1) y.2) :=
    PolyTime.comp (f := fun z : (ℕ × List (List ℤ) × ℕ) × ℕ =>
        coloringL z.1.1 z.1.2.1 (padQ z.1.2.2 z.2))
      (g := fun y : AtlasIn => ((y.1.1.2.1, labVRows y.1.1.2.1 y.1.1.2.2
        (labUL y.1.1.1 y.1.1.2.2 (padQ (y.1.2.2 * y.1.2.1) y.2))
        (allVecsL (padQ (y.1.2.2 * y.1.2.1) y.2)), y.1.2.2 * y.1.2.1), y.2))
      coloringPadL_polyTime (PolyTime.prodMk (PolyTime.prodMk (by fun_prop)
        (PolyTime.prodMk hrows (by fun_prop))) (by fun_prop))
  unfold atlasQL
  refine PolyTime.prodMk ?_ (PolyTime.prodMk ?_ (PolyTime.prodMk
    (PolyTime.slotsL' hTU hTV (by fun_prop))
    (PolyTime.copiesL' (by fun_prop) (by fun_prop) hTU hTV (by fun_prop))))
  · exact PolyTime.map (f := fun (y : AtlasIn) l => wordL y.1.2.1 y.1.2.2 l)
      (PolyTime.wordL' (by fun_prop) (by fun_prop) (by fun_prop)) hTU
  · exact PolyTime.map (f := fun (y : AtlasIn) l => wordL y.1.2.1 y.1.2.2 l)
      (PolyTime.wordL' (by fun_prop) (by fun_prop) (by fun_prop)) hTV

end AtlasCert

end TC0SubExp
