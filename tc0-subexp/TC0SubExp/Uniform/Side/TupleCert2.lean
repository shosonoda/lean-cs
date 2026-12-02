import TC0SubExp.Uniform.Side.TupleView3
import TC0SubExp.Uniform.Side.TupleCert

/-!
# Certificates of the orbits and the records of an atlas as first-order data

The first-order functions of `TupleView2.lean` and `TupleView3.lean` are polynomial-time in the
classes `[PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]` (machine instances:
`@X certFOModel Bridge.intDiv Bridge.boundedFold`), on every input and every pad:

* the views of the orbits from the atlas data: `ovsF_polyTime`;
* the capped product (`capProd_polyTime`, a fold with at most `S + 1` partial choices), the
  records on numbers (`orbRecsF'`, `recsF'`) and the image of the expression of a terminal
  representation: `terminalExprF_polyTime`;
* the squaring tree on numbers (`tvOrigF_polyTime`, `readAllF_polyTime`, folds capped by the
  pad), the tuple tables (`tupleValF'`), the views of the tuple terms (`tupleViewF_polyTime`) and
  the image of the expression of a tuple representation: `tupleExprF_polyTime`.
-/

namespace TC0SubExp

open Uniform.Side Uniform.Side.PermList CertFO

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-nat-of-int"
  (statement := /-- An integer read as a number below $L$ ($L$ in unary) is
    polynomial-time. -/)]
theorem natOfInt' {L : α → ℕ} {z : α → ℤ} (hL : PolyTime L) (hz : PolyTime z) :
    PolyTime fun x => natOfInt (L x) (z x) := by
  unfold natOfInt
  have := filter (p := fun x (k : ℕ) => decide ((k : ℤ) < z x)) (l := fun x => List.range (L x))
    (by fun_prop) (by fun_prop)
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-words-n"
  (statement := /-- The digits of the words as numbers below $L$ are polynomial-time. -/)]
theorem wordsN' {L : α → ℕ} {l : α → List (List ℤ)} (hL : PolyTime L) (hl : PolyTime l) :
    PolyTime fun x => wordsN (L x) (l x) := by
  unfold wordsN
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-word-at"
  (statement := /-- The word of an end of a wire is polynomial-time. -/)]
theorem wordAt' {lw : α → List (List ℕ)} {ends : α → List ℕ} {e : α → ℕ} (hlw : PolyTime lw)
    (hends : PolyTime ends) (he : PolyTime e) :
    PolyTime fun x => wordAt (lw x) (ends x) (e x) := by
  unfold wordAt
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-sig-f"
  (statement := /-- The signature of a wire on numbers is polynomial-time. -/)]
theorem sigF' {lu lv : α → List (List ℕ)} {w : α → NetView} {e : α → ℕ} (hlu : PolyTime lu)
    (hlv : PolyTime lv) (hw : PolyTime w) (he : PolyTime e) :
    PolyTime fun x => sigF (lu x) (lv x) (w x) (e x) := by
  unfold sigF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-act-f"
  (statement := /-- The active directions of the datum of a signature are polynomial-time. -/)]
theorem actF' {sg : α → List (ℕ × ℕ)} (hsg : PolyTime sg) : PolyTime fun x => actF (sg x) := by
  unfold actF
  have := filter (p := fun x k => ((sg x).getD k (0, 0)).1 != ((sg x).getD k (0, 0)).2)
    (l := fun x => List.range (sg x).length) (by fun_prop) (by fun_prop)
  exact this

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-dir-code-f"
  (statement := /-- The code of a direction on numbers is polynomial-time. -/)]
theorem dirCodeF' {sg : α → List (ℕ × ℕ)} {s : α → ℕ} (hsg : PolyTime sg) (hs : PolyTime s) :
    PolyTime fun x => dirCodeF (sg x) (s x) := by
  unfold dirCodeF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-cube-test"
  (statement := /-- The test of the position in the cube on numbers is polynomial-time. -/)]
theorem cubeTest' {act : α → List ℕ} {sg : α → List (ℕ × ℕ)} {wd : α → List ℕ} {a : α → ℕ}
    (hact : PolyTime act) (hsg : PolyTime sg) (hwd : PolyTime wd) (ha : PolyTime a) :
    PolyTime fun x => cubeTest (act x) (sg x) (wd x) (a x) := by
  unfold cubeTest
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-rep-f"
  (statement := /-- The representative wires on numbers are polynomial-time. -/)]
theorem repF' {lu lv : α → List (List ℕ)} {w : α → NetView} (hlu : PolyTime lu)
    (hlv : PolyTime lv) (hw : PolyTime w) : PolyTime fun x => repF (lu x) (lv x) (w x) := by
  unfold repF
  exact filter (p := fun x e => (List.range e).all fun e' =>
      !decide (sigF (lu x) (lv x) (w x) e' = sigF (lu x) (lv x) (w x) e))
    (l := fun x => List.range (w x).1.length) (by fun_prop) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-orb-f"
  (statement := /-- The orbits on numbers are polynomial-time. -/)]
theorem orbF' {lu lv : α → List (List ℕ)} {w : α → NetView} {cps : α → List ℕ}
    (hlu : PolyTime lu) (hlv : PolyTime lv) (hw : PolyTime w) (hc : PolyTime cps) :
    PolyTime fun x => orbF (lu x) (lv x) (w x) (cps x) := by
  unfold orbF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-cell-wires"
  (statement := /-- The wires of a cell on numbers are polynomial-time. -/)]
theorem cellWires' {lu lv : α → List (List ℕ)} {w : α → NetView} {sl : α → List ℕ}
    {col : α → Bool} {t : α → ℕ × ℕ} {a : α → ℕ} (hlu : PolyTime lu) (hlv : PolyTime lv)
    (hw : PolyTime w) (hsl : PolyTime sl) (hcol : PolyTime col) (ht : PolyTime t)
    (ha : PolyTime a) :
    PolyTime fun x => cellWires (lu x) (lv x) (w x) (sl x) (col x) (t x) (a x) := by
  unfold cellWires
  exact filter (p := fun x e =>
      decide (sigF (lu x) (lv x) (w x) e = sigF (lu x) (lv x) (w x) (t x).1) &&
        decide ((sl x).getD e 0 = (t x).2) &&
        cubeTest (actF (sigF (lu x) (lv x) (w x) (t x).1)) (sigF (lu x) (lv x) (w x) (t x).1)
          (if col x then wordAt (lv x) (w x).2.1 e else wordAt (lu x) (w x).1 e) (a x))
    (l := fun x => List.range (w x).1.length) (by fun_prop) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-oview-f"
  (statement := /-- The view of an orbit on numbers is polynomial-time (at most $\mathit{pad}$
    cells). -/)]
theorem oviewF' {pad s : α → ℕ} {lu lv : α → List (List ℕ)} {w : α → NetView}
    {sl : α → List ℕ} {t : α → ℕ × ℕ} (hpad : PolyTime pad) (hs : PolyTime s)
    (hlu : PolyTime lu) (hlv : PolyTime lv) (hw : PolyTime w) (hsl : PolyTime sl)
    (ht : PolyTime t) :
    PolyTime fun x => oviewF (pad x) (s x) (lu x) (lv x) (w x) (sl x) (t x) := by
  unfold oviewF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-cap-step"
  (statement := /-- One step of the capped product is polynomial-time. -/)]
theorem capStep' {β : Type} [HasCode β] {S : α → ℕ} {acc : α → List (List β)}
    {l : α → List β} (hS : PolyTime S) (hacc : PolyTime acc) (hl : PolyTime l) :
    PolyTime fun x => capStep (S x) (acc x) (l x) := by
  unfold capStep
  fun_prop

omit [PolyTimeIntDiv] in
@[blueprint "uni:ct2-cap-prod-poly-time"
  (statement := /-- \textbf{The capped product is polynomial-time} in the cap $S$ (unary) and
    the lists, on every input: the state of the fold holds at most $S+1$ lists, each of at most
    as many elements of the input as there are lists. -/)]
theorem capProd_polyTime {β : Type} [HasCode β] :
    PolyTime fun y : ℕ × List (List β) => capProd y.1 y.2 := by
  obtain ⟨cL, hcL⟩ := codeLen_list_le
  unfold capProd
  refine foldlPoly (l := fun y : ℕ × List (List β) => y.2.reverse)
    (s := fun y => [[]].take y.1) (g := fun y acc l => capStep y.1 acc l) (by fun_prop)
    (by fun_prop) (by fun_prop) ⟨3 * (1 + 3 * cL), 3, fun y j => ?_⟩
  set Q := codeLen y + 1
  have hS : y.1 ≤ codeLen y := (le_codeLen_nat _).trans (codeLen_fst_le _ _)
  have hn : y.2.length ≤ codeLen y := (length_le_codeLen _).trans (codeLen_snd_le _ _)
  have hinv := capFold_inv y.1 (fun b => codeLen b ≤ codeLen y) (y.2.reverse.take j)
    ([[]].take y.1) 0 (fun l hl b hb => (codeLen_le_of_mem hb).trans
      ((codeLen_le_of_mem (List.mem_reverse.1 (List.mem_of_mem_take hl))).trans
        (codeLen_snd_le _ _)))
    ((List.length_take_le _ _).trans (by simp)) fun r hr => by
      have := List.mem_of_mem_take hr
      simp only [List.mem_singleton] at this
      subst this
      simp
  have hlen : (y.2.reverse.take j).length ≤ codeLen y :=
    (List.length_take_le' _ _).trans (by simpa using hn)
  have hr : ∀ r ∈ (y.2.reverse.take j).foldl (capStep y.1) ([[]].take y.1),
      codeLen r ≤ (1 + 2 * cL) * Q ^ 2 := by
    intro r hr
    obtain ⟨h1, h2⟩ := hinv.2 r hr
    refine (hcL r (codeLen y) h2).trans ?_
    have : r.length + 1 ≤ Q := by omega
    have hQ : codeLen y ≤ Q := by omega
    calc (r.length + 1) * (codeLen y + cL) ≤ Q * (Q + cL * Q) :=
          Nat.mul_le_mul this (by nlinarith)
      _ ≤ (1 + 2 * cL) * Q ^ 2 := by nlinarith
  refine (hcL _ _ hr).trans ?_
  have h1 : ((y.2.reverse.take j).foldl (capStep y.1) ([[]].take y.1)).length + 1 ≤ 3 * Q := by
    have := hinv.1
    omega
  calc (((y.2.reverse.take j).foldl (capStep y.1) ([[]].take y.1)).length + 1) *
        ((1 + 2 * cL) * Q ^ 2 + cL) ≤ (3 * Q) * ((1 + 3 * cL) * Q ^ 2) := by
        refine Nat.mul_le_mul h1 ?_
        have : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
    _ = 3 * (1 + 3 * cL) * Q ^ 3 := by ring

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ct2-poly-time-cap-prod"
  (statement := /-- The capped product, as a function of polynomial-time arguments, is
    polynomial-time. -/)]
theorem capProd' {β : Type} [HasCode β] {S : α → ℕ} {ls : α → List (List β)}
    (hS : PolyTime S) (hls : PolyTime ls) : PolyTime fun x => capProd (S x) (ls x) :=
  PolyTime.comp capProd_polyTime (g := fun x => (S x, ls x)) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-bal-n"
  (statement := /-- The balance test on numbers is polynomial-time. -/)]
theorem balN' {N i k m : α → ℕ} (hN : PolyTime N) (hi : PolyTime i) (hk : PolyTime k)
    (hm : PolyTime m) : PolyTime fun x => balN (N x) (i x) (k x) (m x) := by
  unfold balN
  have h1 := filter (p := fun x a => (m x).testBit a && !a.testBit (i x))
    (l := fun x => List.range (N x)) (by fun_prop) (by fun_prop)
  have h2 := filter (p := fun x a => (m x).testBit a && a.testBit (i x))
    (l := fun x => List.range (N x)) (by fun_prop) (by fun_prop)
  have h3 := filter (p := fun x a => (m x).testBit a)
    (l := fun x => List.range (N x)) (by fun_prop) (by fun_prop)
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-sub-n"
  (statement := /-- The inclusion test of digits on numbers is polynomial-time. -/)]
theorem subN' {N m c : α → ℕ} (hN : PolyTime N) (hm : PolyTime m) (hc : PolyTime c) :
    PolyTime fun x => subN (N x) (m x) (c x) := by
  unfold subN
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ct2-poly-time-allocs-f"
  (statement := /-- The capped allocations are polynomial-time. -/)]
theorem allocsF' {S i D : α → ℕ} {β : α → ℕ × List ℕ} (hS : PolyTime S) (hi : PolyTime i)
    (hD : PolyTime D) (hβ : PolyTime β) : PolyTime fun x => allocsF (S x) (i x) (D x) (β x) := by
  unfold allocsF
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ct2-poly-time-orb-recs-f"
  (statement := /-- The records of one orbit on numbers are polynomial-time (at most
    $\mathit{pad}$ numbers $m$ and $c$, at most $S$ allocations). -/)]
theorem orbRecsF' {pad S : α → ℕ} {ov : α → OView} {β : α → ℕ × List ℕ} (hpad : PolyTime pad)
    (hS : PolyTime S) (hov : PolyTime ov) (hβ : PolyTime β) :
    PolyTime fun x => orbRecsF (pad x) (S x) (ov x) (β x) := by
  unfold orbRecsF
  have h1 := filter (p := fun x m => balN (min (pad x) (2 ^ (ov x).1)) ((ov x).2.1 - 1)
      ((β x).2.getD ((ov x).2.1 - 1) 0) m)
    (l := fun x => List.range (min (pad x) (2 ^ min (pad x) (2 ^ (ov x).1)))) (by fun_prop)
    (by fun_prop)
  have h2 := filter (p := fun (y : α × ℕ) c => subN (min (pad y.1) (2 ^ (ov y.1).1)) y.2 c)
    (l := fun y => List.range (min (pad y.1) (2 ^ min (pad y.1) (2 ^ (ov y.1).1))))
    (by fun_prop) (by fun_prop)
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ct2-poly-time-recs-f"
  (statement := /-- The records of an index on numbers are polynomial-time (at most $S$
    of them). -/)]
theorem recsF' {pad S : α → ℕ} {ovs : α → List OView} {lamF : α → List (ℕ × List ℕ)}
    (hpad : PolyTime pad) (hS : PolyTime S) (hovs : PolyTime ovs) (hlam : PolyTime lamF) :
    PolyTime fun x => recsF (pad x) (S x) (ovs x) (lamF x) := by
  unfold recsF
  fun_prop

@[fun_prop, blueprint "uni:ct2-poly-time-term-view-f"
  (statement := /-- The view of a term of the terminal representation, as a function of
    polynomial-time arguments, is polynomial-time. -/)]
theorem termViewF' {pad L s : α → ℕ} {w : α → NetView} {lu lv : α → List (List ℕ)}
    {ovs : α → List OView} {lamF : α → List (ℕ × List ℕ)} {rF : α → List RecF}
    (hpad : PolyTime pad) (hL : PolyTime L) (hs : PolyTime s) (hw : PolyTime w)
    (hlu : PolyTime lu) (hlv : PolyTime lv) (hovs : PolyTime ovs) (hlam : PolyTime lamF)
    (hr : PolyTime rF) :
    PolyTime fun x => termViewF (pad x) (L x) (s x) (w x) (lu x) (lv x) (ovs x) (lamF x) (rF x) :=
  PolyTime.comp termViewF_polyTime
    (g := fun x => (pad x, L x, s x, w x, lu x, lv x, ovs x, lamF x, rF x)) (by fun_prop)

end PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ct2-ovs-f-poly-time"
  (statement := /-- \textbf{The views of the orbits computed from the atlas are polynomial-time}
    in (the pad, the number $L$ of letters, the direction, the datum of the atlas, the view of
    the network), on every input and every pad. -/)]
theorem ovsF_polyTime :
    PolyTime fun y : ℕ × ℕ × ℕ × Uniform.Side.AtlasData × NetView =>
      ovsF y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 := by
  unfold ovsF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-ovs-f"
  (statement := /-- The views of the orbits, as a function of polynomial-time arguments, are
    polynomial-time. -/)]
theorem PolyTime.ovsF' {pad L s : α → ℕ} {ad : α → Uniform.Side.AtlasData} {w : α → NetView}
    (hpad : PolyTime pad) (hL : PolyTime L) (hs : PolyTime s) (had : PolyTime ad)
    (hw : PolyTime w) : PolyTime fun x => ovsF (pad x) (L x) (s x) (ad x) (w x) :=
  PolyTime.comp ovsF_polyTime (g := fun x => (pad x, L x, s x, ad x, w x)) (by fun_prop)

@[blueprint "uni:ct2-terminal-expr-f-poly-time"
  (statement := /-- \textbf{The image of the expression of a terminal representation is
    polynomial-time} in (the pad, the cap $S$, the number $L$ of letters, the direction, the
    view of the network, the datum of the atlas, the data of the index), on every input and
    every pad. -/)]
theorem terminalExprF_polyTime :
    PolyTime fun y : ℕ × ℕ × ℕ × ℕ × NetView × Uniform.Side.AtlasData × List (ℕ × List ℕ) =>
      terminalExprF y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2 := by
  unfold terminalExprF
  fun_prop

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-block-part"
  (statement := /-- The bits of a block below $m$ ($m$ in unary) are polynomial-time. -/)]
theorem blockPart' {m : α → ℕ} {l : α → List ℕ} (hm : PolyTime m) (hl : PolyTime l) :
    PolyTime fun x => blockPart (m x) (l x) := by
  unfold blockPart
  exact filter (p := fun x y => decide (y ∈ l x)) (l := fun x => List.range (m x)) (by fun_prop)
    (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-tv-orig-step"
  (statement := /-- One step of the original bits is polynomial-time. -/)]
theorem tvOrigStep' {P m : α → ℕ} {l : α → List ℕ} {tv : α → List ℕ} (hP : PolyTime P)
    (hm : PolyTime m) (hl : PolyTime l) (htv : PolyTime tv) :
    PolyTime fun x => tvOrigStep (P x) (m x) (l x) (tv x) := by
  unfold tvOrigStep
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-join-row"
  (statement := /-- A joined row of read codes is polynomial-time. -/)]
theorem joinRow' {P m off : α → ℕ} {l row : α → List ℕ} (hP : PolyTime P) (hm : PolyTime m)
    (hl : PolyTime l) (hoff : PolyTime off) (hrow : PolyTime row) :
    PolyTime fun x => joinRow (P x) (m x) (l x) (off x) (row x) := by
  unfold joinRow
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-read-step"
  (statement := /-- One step of the read codes is polynomial-time. -/)]
theorem readStep' {P m : α → ℕ} {l : α → List ℕ} {st : α → List (List ℕ) × ℕ}
    (hP : PolyTime P) (hm : PolyTime m) (hl : PolyTime l) (hst : PolyTime st) :
    PolyTime fun x => readStep (P x) (m x) (l x) (st x) := by
  unfold readStep
  fun_prop

end PolyTime

omit [PolyTimeIntDiv] in
@[blueprint "uni:ct2-tv-orig-f-poly-time"
  (statement := /-- \textbf{The original bits of the summed variables are polynomial-time} in
    $(P,m,\mathbf D)$ ($P$, $m$ in unary), on every input: at most $P$ numbers below $m$. -/)]
theorem tvOrigF_polyTime : PolyTime fun y : ℕ × ℕ × List (List ℕ) => tvOrigF y.1 y.2.1 y.2.2 := by
  obtain ⟨cN, hcN⟩ := codeLen_natList_le
  refine (PolyTime.foldlPoly (l := fun y : ℕ × ℕ × List (List ℕ) => y.2.2.reverse)
    (s := fun _ => ([] : List ℕ)) (g := fun y acc l => tvOrigStep y.1 y.2.1 l acc) (by fun_prop)
    (by fun_prop) (by fun_prop) ⟨cN, 2, fun y j => ?_⟩).congr fun y => by
      rw [tvOrigF, ← List.foldl_reverse]
  have hinv := tvOrig_inv y.1 y.2.1 (y.2.2.reverse.take j) [] (by simp) (by simp)
  have hP : y.1 ≤ codeLen y := (le_codeLen_nat _).trans (codeLen_fst_le _ _)
  have hm : y.2.1 ≤ codeLen y :=
    (le_codeLen_nat _).trans ((codeLen_fst_le _ _).trans (codeLen_snd_le _ _))
  refine (hcN _ y.1 y.2.1 hinv.1 fun e he => (hinv.2 e he).le).trans ?_
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

omit [PolyTimeIntDiv] in
@[blueprint "uni:ct2-read-all-f-poly-time"
  (statement := /-- \textbf{The read codes of the leaves are polynomial-time} in $(P,m,\mathbf D)$
    ($P$, $m$ in unary), on every input: at most $P+1$ rows of $m$ entries at most $P+m+1$. -/)]
theorem readAllF_polyTime :
    PolyTime fun y : ℕ × ℕ × List (List ℕ) => readAllF y.1 y.2.1 y.2.2 := by
  obtain ⟨cN, hcN⟩ := codeLen_natList_le
  obtain ⟨cL, hcL⟩ := codeLen_list_le
  obtain ⟨cn, hcn⟩ := codeLen_nat_le_of_le
  obtain ⟨cP, hcP⟩ := codeLen_prod_le
  refine (PolyTime.foldlPoly (l := fun y : ℕ × ℕ × List (List ℕ) => y.2.2.reverse)
    (s := fun y => ([List.replicate y.2.1 0], 0))
    (g := fun y st l => readStep y.1 y.2.1 l st) (by fun_prop)
    (by fun_prop) (by fun_prop) ⟨4 * cN + 2 * cL + cn + cP, 3, fun y j => ?_⟩).congr fun y => by
      rw [readAllF, ← List.foldl_reverse]
  set Q := codeLen y + 1
  have hP : y.1 ≤ codeLen y := (le_codeLen_nat _).trans (codeLen_fst_le _ _)
  have hm : y.2.1 ≤ codeLen y :=
    (le_codeLen_nat _).trans ((codeLen_fst_le _ _).trans (codeLen_snd_le _ _))
  have hinv := readAll_inv y.1 y.2.1 (y.2.2.reverse.take j) ([List.replicate y.2.1 0], 0)
    (by simp) (fun r hr => by
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨by simp, fun e he => ?_⟩
      rw [List.eq_of_mem_replicate he]
      omega) (by simp)
  set st := (y.2.2.reverse.take j).foldl (fun st l => readStep y.1 y.2.1 l st)
    ([List.replicate y.2.1 0], 0)
  have hQ : 1 ≤ Q := by omega
  have hQ2 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQ
  have hrow : ∀ r ∈ st.1, codeLen r ≤ 2 * cN * Q ^ 2 := fun r hr => by
    refine (hcN r y.2.1 (y.1 + y.2.1 + 1) (hinv.2.1 r hr).1.le (hinv.2.1 r hr).2).trans ?_
    calc cN * ((y.2.1 + 1) * (y.1 + y.2.1 + 1 + 1)) ≤ cN * (Q * (2 * Q)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 2 * cN * Q ^ 2 := by ring
  have h1 := hcL st.1 _ hrow
  have h2 := hcn st.2 y.1 hinv.2.2
  have h3 := hcP st.1 st.2
  have hlen : st.1.length + 1 ≤ 2 * Q := by have := hinv.1; omega
  have h4 : (st.1.length + 1) * (2 * cN * Q ^ 2 + cL) ≤ (4 * cN + 2 * cL) * Q ^ 3 := by
    calc (st.1.length + 1) * (2 * cN * Q ^ 2 + cL) ≤ (2 * Q) * (2 * cN * Q ^ 2 + cL * Q ^ 2) :=
          Nat.mul_le_mul hlen (by nlinarith)
      _ = (4 * cN + 2 * cL) * Q ^ 3 := by ring
  have h5 : cn * (y.1 + 1) ≤ cn * Q ^ 3 := Nat.mul_le_mul_left _ (by
    calc y.1 + 1 ≤ Q := by omega
      _ ≤ Q ^ 3 := Nat.le_self_pow (by norm_num) _)
  have h6 : cP ≤ cP * Q ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
  calc codeLen st ≤ codeLen st.1 + codeLen st.2 + cP := h3
    _ ≤ (4 * cN + 2 * cL) * Q ^ 3 + cn * Q ^ 3 + cP * Q ^ 3 := by omega
    _ = (4 * cN + 2 * cL + cn + cP) * Q ^ 3 := by ring

namespace PolyTime

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ct2-poly-time-tv-orig-f"
  (statement := /-- The original bits of the summed variables, as a function of polynomial-time
    arguments, are polynomial-time. -/)]
theorem tvOrigF' {P m : α → ℕ} {BsF : α → List (List ℕ)} (hP : PolyTime P) (hm : PolyTime m)
    (hB : PolyTime BsF) : PolyTime fun x => tvOrigF (P x) (m x) (BsF x) :=
  PolyTime.comp tvOrigF_polyTime (g := fun x => (P x, m x, BsF x)) (by fun_prop)

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ct2-poly-time-read-all-f"
  (statement := /-- The read codes of the leaves, as a function of polynomial-time arguments, are
    polynomial-time. -/)]
theorem readAllF' {P m : α → ℕ} {BsF : α → List (List ℕ)} (hP : PolyTime P) (hm : PolyTime m)
    (hB : PolyTime BsF) : PolyTime fun x => readAllF (P x) (m x) (BsF x) :=
  PolyTime.comp readAllF_polyTime (g := fun x => (P x, m x, BsF x)) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-copy-f"
  (statement := /-- The assignment seen by a leaf on numbers is polynomial-time. -/)]
theorem copyF' {m : α → ℕ} {row : α → List ℕ} {ξf yl : α → List Bool} (hm : PolyTime m)
    (hrow : PolyTime row) (hξ : PolyTime ξf) (hy : PolyTime yl) :
    PolyTime fun x => copyF (m x) (row x) (ξf x) (yl x) := by
  unfold copyF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-bool-list"
  (statement := /-- The values $[0,1]$ or $[0]$ of a variable are polynomial-time. -/)]
theorem boolList' {b : α → Bool} (hb : PolyTime b) : PolyTime fun x => boolList (b x) := by
  unfold boolList
  fun_prop

@[fun_prop, blueprint "uni:ct2-poly-time-tuple-val-f"
  (statement := /-- The block-local sum of a tuple at a full assignment is polynomial-time (at
    most $\mathit{pad}$ summed assignments, each with a product over the given leaves). -/)]
theorem tupleValF' {pad s g : α → ℕ} {w : α → NetView} {lu lv : α → List (List ℕ)}
    {ℓ : α → LView} {BsF : α → List (List ℕ)}
    {tss : α → List (List (OView × (ℕ × List ℕ) × RecF))} {ξf : α → List Bool}
    (hpad : PolyTime pad) (hw : PolyTime w) (hlu : PolyTime lu) (hlv : PolyTime lv)
    (hs : PolyTime s) (hg : PolyTime g) (hℓ : PolyTime ℓ) (hB : PolyTime BsF)
    (hts : PolyTime tss) (hξ : PolyTime ξf) :
    PolyTime fun x => tupleValF (pad x) (w x) (lu x) (lv x) (s x) (g x) (ℓ x) (BsF x) (tss x)
      (ξf x) := by
  unfold tupleValF
  exact intSum (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ct2-poly-time-tss-f"
  (statement := /-- The data of the orbits of the leaves are polynomial-time. -/)]
theorem tssF' {ovs : α → List OView} {lamFs : α → List (List (ℕ × List ℕ))}
    {rFs : α → List (List RecF)} (hovs : PolyTime ovs) (hlam : PolyTime lamFs)
    (hr : PolyTime rFs) : PolyTime fun x => tssF (ovs x) (lamFs x) (rFs x) := by
  unfold tssF
  fun_prop

end PolyTime

@[blueprint "uni:ct2-tuple-view-f-poly-time"
  (statement := /-- \textbf{The views of the terms of the tuple representations are
    polynomial-time} in (the pad, the number $L$ of blocks, the direction, the view of the
    network, the words, the descent blocks as lists, the views of the orbits, the data of the
    indices and of the records of the leaves), on every input and every pad. -/)]
theorem tupleViewF_polyTime :
    PolyTime fun y : ℕ × ℕ × ℕ × NetView × List (List ℕ) × List (List ℕ) × List (List ℕ) ×
        List OView × List (List (ℕ × List ℕ)) × List (List RecF) =>
      tupleViewF y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2.1
        y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2 := by
  unfold tupleViewF
  have h := PolyTime.intProd (l := fun y : ℕ × ℕ × ℕ × NetView × List (List ℕ) ×
      List (List ℕ) × List (List ℕ) × List OView × List (List (ℕ × List ℕ)) ×
      List (List RecF) => (tssF y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.1
        y.2.2.2.2.2.2.2.2.2).map (coefF y.1)) (by fun_prop)
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ct2-poly-time-tuple-recs-f"
  (statement := /-- The families of records of a tuple on numbers are polynomial-time (at most
    $S$ of them). -/)]
theorem PolyTime.tupleRecsF' {pad S : α → ℕ} {ovs : α → List OView}
    {lamFs : α → List (List (ℕ × List ℕ))} (hpad : PolyTime pad) (hS : PolyTime S)
    (hovs : PolyTime ovs) (hlam : PolyTime lamFs) :
    PolyTime fun x => tupleRecsF (pad x) (S x) (ovs x) (lamFs x) := by
  unfold tupleRecsF
  fun_prop

@[fun_prop, blueprint "uni:ct2-poly-time-tuple-view-f"
  (statement := /-- The view of a term of a tuple representation, as a function of
    polynomial-time arguments, is polynomial-time. -/)]
theorem PolyTime.tupleViewF' {pad L s : α → ℕ} {w : α → NetView} {lu lv BsF : α → List (List ℕ)}
    {ovs : α → List OView} {lamFs : α → List (List (ℕ × List ℕ))} {rFs : α → List (List RecF)}
    (hpad : PolyTime pad) (hL : PolyTime L) (hs : PolyTime s) (hw : PolyTime w)
    (hlu : PolyTime lu) (hlv : PolyTime lv) (hB : PolyTime BsF) (hovs : PolyTime ovs)
    (hlam : PolyTime lamFs) (hr : PolyTime rFs) :
    PolyTime fun x => tupleViewF (pad x) (L x) (s x) (w x) (lu x) (lv x) (BsF x) (ovs x)
      (lamFs x) (rFs x) :=
  PolyTime.comp tupleViewF_polyTime
    (g := fun x => (pad x, L x, s x, w x, lu x, lv x, BsF x, ovs x, lamFs x, rFs x))
    (by fun_prop)

@[blueprint "uni:ct2-tuple-expr-f-poly-time"
  (statement := /-- \textbf{The image of the expression of a tuple representation is
    polynomial-time} in (the pad, the cap $S$, the number $L$ of letters, the direction, the
    view of the network, the datum of the atlas, the descent blocks as lists, the data of the
    entries of the tuple), on every input and every pad. -/)]
theorem tupleExprF_polyTime :
    PolyTime fun y : ℕ × ℕ × ℕ × ℕ × NetView × Uniform.Side.AtlasData × List (List ℕ) ×
        List (List (ℕ × List ℕ)) =>
      tupleExprF y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2.1
        y.2.2.2.2.2.2.2 := by
  unfold tupleExprF
  fun_prop

end Cert

end TC0SubExp
