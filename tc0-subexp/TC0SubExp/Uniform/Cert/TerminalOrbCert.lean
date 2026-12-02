import TC0SubExp.Uniform.Cert.TerminalOrb
import TC0SubExp.Uniform.Cert.ProdSumCert
import TC0SubExp.Uniform.Side.FoldTools
import TC0SubExp.Uniform.Cert.ViewNet

/-!
# Certificates of the orbit-labelled decomposition (stage U5, part MT)

The generator of `Uniform/Cert/TerminalOrb.lean` is a polynomial-time function of first-order
data, in every `PolyTimeCertFOModel` with bounded folds (`PolyTimeBoundedFold`).

* **The list form** (`L.orbList.gen_polyTime`): from the images of its lists. The callee boxes
  (`prodPerm₀`, `prodFlatMap₀`, `prodMulProd₀`, `prodSumAux`, `sumPerm₀`) are applied with
  their certificates of `ProdSumCert.lean`, the tagged rules through theirs; the families are
  indexed by the positions of the orbits.
* **The data hypothesis of general distributivity is discharged** (`choices_drop_polyTime`):
  the certificate of `prodSumAux` needs the expansions of all suffixes of the factor lists. They
  are computed by a fold from the last factor, with every step capped at `N` terms
  (`choicesCap`, `choicesCap_drop_polyTime`); with nonempty factors no suffix has more terms
  than the whole expansion, so with `N` the number of terms of the right side (an input) the
  capped fold is the expansion (`choicesCap_eq`). The bound of the fold is a word bound of the
  capped states: at most `N + 1` sequences of entries of the input.
* **The atlas** (`L.orb.genR_polyTime`): the generator of an atlas renamed along a map `θ x` of
  its endpoint bits to a coded type. The typed data enter as first-order functions with
  equations; the tables of the tagged coefficients enter as lists of values whose table
  function is the coefficient (`img_orbLs_rename`, through `img_tabOf_map`).
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

/-! ### The expansions of the suffixes, by a capped fold -/

section Choices

variable {β : Type*}

/-- One step of the expansion of a product of sums, capped at `N` terms: the empty list when
the expansion would have more than `N` terms. -/
@[blueprint "uni:mt-choice-step-cap"
  (statement := /-- One step of the expansion of a product of sums capped at $N$ terms:
    $(b::r)_{r\in\mathrm{acc},\,b\in A}$ if this list has at most $N$ entries, and the empty
    list otherwise. -/)]
def choiceStepCap (N : ℕ) (acc : List (List β)) (A : List β) : List (List β) :=
  if (acc.flatMap fun r => A.map fun b => b :: r).length ≤ N then
    acc.flatMap fun r => A.map fun b => b :: r
  else []

/-- The expansion of a list of lists by the capped step, from the last list to the first. -/
@[blueprint "uni:mt-choices-cap"
  (statement := /-- The capped expansion of a list of lists: the left fold of the capped step
    over the reversed list, from $(())$. -/)]
def choicesCap (N : ℕ) (Ls : List (List β)) : List (List β) :=
  Ls.reverse.foldl (choiceStepCap N) [[]]

@[blueprint "uni:mt-choices-cap-cons"
  (statement := /-- The capped expansion of $A::\mathbf L$ is the capped step at the capped
    expansion of $\mathbf L$ and $A$. -/)]
theorem choicesCap_cons (N : ℕ) (A : List β) (Ls : List (List β)) :
    choicesCap N (A :: Ls) = choiceStepCap N (choicesCap N Ls) A := by
  simp [choicesCap, List.foldl_append]

@[blueprint "uni:mt-length-choices-cons"
  (statement := /-- $|\mathrm{ch}(A::\mathbf L)|=|\mathrm{ch}(\mathbf L)|\cdot|A|$. -/)]
theorem length_choices_cons (A : List β) (Ls : List (List β)) :
    (choices (A :: Ls)).length = (choices Ls).length * A.length := by
  simp [choices_cons, List.length_flatMap, List.map_const', List.sum_replicate]

@[blueprint "uni:mt-length-choices-drop-le"
  (statement := /-- If no list of $\mathbf L$ is empty, every suffix of $\mathbf L$ has at most
    as many choice sequences as $\mathbf L$. -/)]
theorem length_choices_drop_le {Ls : List (List β)} (hne : ∀ B ∈ Ls, B ≠ []) :
    ∀ k, (choices (Ls.drop k)).length ≤ (choices Ls).length := by
  induction Ls with
  | nil => intro k; simp
  | cons A Ls ih =>
    intro k
    have hA : 1 ≤ A.length := List.length_pos_iff.2 (hne A List.mem_cons_self)
    have h1 : (choices Ls).length ≤ (choices (A :: Ls)).length := by
      rw [length_choices_cons]
      exact Nat.le_mul_of_pos_right _ hA
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [List.drop_succ_cons]
      exact (ih (fun B hB => hne B (List.mem_cons_of_mem _ hB)) k).trans h1

/-- **The capped expansion is the expansion** when no suffix has more than `N` terms. -/
@[blueprint "uni:mt-choices-cap-eq"
  (statement := /-- If no suffix of $\mathbf L$ has more than $N$ choice sequences, the capped
    expansion of $\mathbf L$ is $\mathrm{ch}(\mathbf L)$. -/)]
theorem choicesCap_eq {N : ℕ} :
    ∀ {Ls : List (List β)}, (∀ k, (choices (Ls.drop k)).length ≤ N) →
      choicesCap N Ls = choices Ls
  | [], _ => rfl
  | A :: Ls, h => by
    have h0 : ((choices Ls).flatMap fun r => A.map fun b => b :: r).length ≤ N := by
      simpa [choices_cons] using h 0
    rw [choicesCap_cons, choicesCap_eq (Ls := Ls) fun k => by simpa using h (k + 1),
      choiceStepCap, choices_cons]
    split_ifs
    rfl

/-- The invariant of the capped fold: at most `N + 1` sequences, each of length at most the
number of steps plus the initial bound, with entries in the given lists. -/
@[blueprint "uni:mt-foldl-choice-step-cap-inv"
  (statement := /-- The invariant of the capped fold: at most $N+1$ sequences, each of length
    at most the initial bound plus the number of steps, with entries in a given list containing
    the entries of the folded lists. -/)]
theorem foldl_choiceStepCap_inv {N : ℕ} {S : List β} :
    ∀ (l : List (List β)) (acc : List (List β)) (m : ℕ), (∀ A ∈ l, ∀ b ∈ A, b ∈ S) →
      acc.length ≤ N + 1 → (∀ r ∈ acc, r.length ≤ m ∧ ∀ b ∈ r, b ∈ S) →
      (l.foldl (choiceStepCap N) acc).length ≤ N + 1 ∧
        ∀ r ∈ l.foldl (choiceStepCap N) acc, r.length ≤ m + l.length ∧ ∀ b ∈ r, b ∈ S
  | [], acc, m, _, h1, h2 => ⟨h1, fun r hr => by simpa using h2 r hr⟩
  | A :: l, acc, m, hS, h1, h2 => by
    have key := foldl_choiceStepCap_inv (N := N) l (choiceStepCap N acc A) (m + 1)
      (fun B hB => hS B (List.mem_cons_of_mem _ hB)) ?_ ?_
    · refine ⟨key.1, fun r hr => ?_⟩
      have := key.2 r hr
      simp only [List.length_cons]
      exact ⟨by omega, this.2⟩
    · unfold choiceStepCap
      split_ifs with h
      · omega
      · simp
    · intro r hr
      unfold choiceStepCap at hr
      split_ifs at hr with h
      · obtain ⟨r', hr', hr⟩ := List.mem_flatMap.1 hr
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
        obtain ⟨h3, h4⟩ := h2 r' hr'
        refine ⟨by simp only [List.length_cons]; omega, fun b' hb' => ?_⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hS A List.mem_cons_self _ hb
        · exact h4 b' hb'
      · simp at hr

end Choices

section ChoicesCert

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α β : Type} [HasCode α] [HasCode β]

open FoldTools in
/-- **The capped expansions of all suffixes are polynomial-time** in the lists and the cap. -/
@[blueprint "uni:mt-choices-cap-drop-poly-time"
  (statement := /-- In a model with bounded folds, the capped expansion of the suffix of a list
    of lists is polynomial-time in the list, the cap $N$ (unary) and the length of the dropped
    prefix. -/)]
theorem choicesCap_drop_polyTime :
    PolyTime fun y : (List (List β) × ℕ) × ℕ => choicesCap y.1.2 (y.1.1.drop y.2) := by
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  have hstep : PolyTime fun p : ((List (List β) × ℕ) × ℕ) × List (List β) × List β =>
      choiceStepCap p.1.1.2 p.2.1 p.2.2 := by
    unfold choiceStepCap
    fun_prop
  refine PolyTime.foldlPoly (l := fun y : (List (List β) × ℕ) × ℕ => (y.1.1.drop y.2).reverse)
    (s := fun _ => [[]]) (g := fun y => choiceStepCap y.1.2) (by fun_prop) (by fun_prop) hstep
    ⟨2 * (1 + 2 * cL), 3, fun y j => ?_⟩
  obtain ⟨⟨Ls, N⟩, k⟩ := y
  simp only
  have hLsQ : codeLen Ls ≤ codeLen ((Ls, N), k) :=
    (codeLen_fst_le Ls N).trans (codeLen_fst_le (Ls, N) k)
  have hNQ : N ≤ codeLen ((Ls, N), k) := (le_codeLen_nat N).trans
    ((codeLen_snd_le Ls N).trans (codeLen_fst_le (Ls, N) k))
  generalize codeLen ((Ls, N), k) = Q at hLsQ hNQ ⊢
  have hlen : Ls.length ≤ Q := (length_le_codeLen Ls).trans hLsQ
  have hinv := foldl_choiceStepCap_inv (N := N) (S := Ls.flatten)
    (((Ls.drop k).reverse).take j) [[]] 0
    (fun A hA b hb => List.mem_flatten.2
      ⟨A, List.mem_of_mem_drop (List.mem_reverse.1 (List.mem_of_mem_take hA)), hb⟩)
    (by simp) (by simp)
  have htl : (((Ls.drop k).reverse).take j).length ≤ Ls.length := by
    simp only [List.length_take, List.length_reverse, List.length_drop]
    omega
  have hr : ∀ r ∈ (((Ls.drop k).reverse).take j).foldl (choiceStepCap N) [[]],
      codeLen r ≤ (Q + 1) * (Q + cL) := fun r hr' => by
    obtain ⟨h1, h2⟩ := hinv.2 r hr'
    refine (hL r Q Q (by omega) fun b hb => ?_).trans le_rfl
    obtain ⟨A, hA, hbA⟩ := List.mem_flatten.1 (h2 b hb)
    exact ((codeLen_le_of_mem hbA).trans (codeLen_le_of_mem hA)).trans hLsQ
  refine (hL _ (N + 1) ((Q + 1) * (Q + cL)) hinv.1 hr).trans ?_
  have e1 : N + 1 + 1 ≤ 2 * (Q + 1) := by omega
  have e2 : Q + cL ≤ (1 + cL) * (Q + 1) := by nlinarith
  have e3 : (Q + 1) * (Q + cL) + cL ≤ (1 + 2 * cL) * (Q + 1) ^ 2 := by
    have e4 : cL ≤ cL * (Q + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc (Q + 1) * (Q + cL) + cL ≤ (Q + 1) * ((1 + cL) * (Q + 1)) + cL * (Q + 1) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ e2) e4
      _ = (1 + 2 * cL) * (Q + 1) ^ 2 := by ring
  calc (N + 1 + 1) * ((Q + 1) * (Q + cL) + cL)
      ≤ (2 * (Q + 1)) * ((1 + 2 * cL) * (Q + 1) ^ 2) := Nat.mul_le_mul e1 e3
    _ = 2 * (1 + 2 * cL) * (Q + 1) ^ 3 := by ring

end ChoicesCert

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

@[blueprint "uni:mt-orb-list-gen-poly-time-of-choices"
  (statement := /-- The generator of the orbit-labelled decomposition in list form is
    polynomial-time in the first-order images of its lists and of the choice sequences of all
    suffixes of the factor lists. -/)]
theorem L.orbList.gen_polyTime_of_choices {ws : α → List (Expr W)}
    {gs : α → List (List (Expr W))} {Xs : α → List (List W)} {sgs : α → List ℤ} {g : α → ℤ}
    {Ls : α → List (List (Expr W))} {ts : α → List (Expr W)}
    (hws : PolyTime fun x => (ws x).map ofExpr)
    (hgs : PolyTime fun x => (gs x).map (List.map ofExpr)) (hXs : PolyTime Xs)
    (hsgs : PolyTime sgs) (hg : PolyTime g)
    (hLs : PolyTime fun x => (Ls x).map (List.map ofExpr))
    (hts : PolyTime fun x => (ts x).map ofExpr)
    (hC : PolyTime fun p : α × ℕ => (choices ((Ls p.1).drop p.2)).map (List.map ofExpr)) :
    PolyTime fun x => L.orbList.gen (ws x) (gs x) (Xs x) (sgs x) (g x) (Ls x) (ts x) := by
  have hn : PolyTime fun x => (gs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((gs x).map (List.map ofExpr)).length)
  have hgs1 := polyTime_fst (β := ℕ) hgs
  have hLs1 := polyTime_fst (β := ℕ) hLs
  have hXs1 := polyTime_fst (β := ℕ) hXs
  have hsgs1 := polyTime_fst (β := ℕ) hsgs
  have hn1 := polyTime_fst (β := ℕ) hn
  have hgD : PolyTime fun p : α × ℕ => ((gs p.1).getD p.2 []).map ofExpr := by
    simp only [getD_map_ofExprs]
    fun_prop
  have hLD : PolyTime fun p : α × ℕ => ((Ls p.1).getD p.2 []).map ofExpr := by
    simp only [getD_map_ofExprs]
    fun_prop
  have hflat : PolyTime fun x =>
      ((List.range (gs x).length).flatMap fun j => (gs x).getD j []).map ofExpr := by
    simp only [List.map_flatMap]
    fun_prop
  have h1 := L.prodPerm₀.gen_polyTime hws hflat
  have h2 := L.prodFlatMap₀.gen_polyTime (l := fun x => List.range (gs x).length)
    (f := fun x j => (gs x).getD j []) (by fun_prop) hgD
  have h4 := L.prodMulProd₀.gen_polyTime (l := fun x => List.range (gs x).length)
    (a := fun x j => (const ((sgs x).getD j 1) : Expr W))
    (b := fun x j => sum ((Ls x).getD j [])) (by fun_prop)
    (by simp only [ofExpr]; fun_prop)
    (by simp only [ofExpr, ofExprList_eq_map]; fun_prop)
  have h6 := L.prodSumAux.gen_polyTime hLs hC
  have hC0 : PolyTime fun x => (choices (Ls x)).map (List.map ofExpr) := by
    simpa using PolyTime.comp (g := fun x => (x, 0)) hC (by fun_prop)
  have hP : PolyTime fun x => ((choices (Ls x)).map prod).map ofExpr := by
    simpa [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x => ((choices (Ls x)).map (List.map ofExpr)).map FExpr.prod)
  have h7 := L.sumPerm₀.gen_polyTime hP hts
  have hXD : PolyTime fun p : α × ℕ => (Xs p.1).getD p.2 [] := by fun_prop
  have hsD : PolyTime fun p : α × ℕ => (sgs p.1).getD p.2 1 := by fun_prop
  have ia : PolyTime fun p : α × ℕ => ofExpr (prod ((gs p.1).getD p.2 [])) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have ib : PolyTime fun p : α × ℕ =>
      ofExpr (mul (const ((sgs p.1).getD p.2 1)) (sum ((Ls p.1).getD p.2 []))) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have h3 := L.congrProd₀.gen_polyTime (l := fun x => List.range (gs x).length)
    (a := fun x j => prod ((gs x).getD j []))
    (b := fun x j => mul (const ((sgs x).getD j 1)) (sum ((Ls x).getD j [])))
    (π := fun x j => L.ttEq₀.gen ((Xs x).getD j []) (prod ((gs x).getD j []))
      (mul (const ((sgs x).getD j 1)) (sum ((Ls x).getD j [])))) (by fun_prop) ia ib
    (L.ttEq₀.gen_polyTime hXD ia ib)
  have iA : PolyTime fun x => ofExpr (prod (ws x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iFl : PolyTime fun x =>
      ofExpr (prod ((List.range (gs x).length).flatMap fun j => (gs x).getD j [])) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iB1 : PolyTime fun x =>
      ofExpr (prod ((List.range (gs x).length).map fun j => prod ((gs x).getD j []))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, getD_map_ofExprs]
    fun_prop
  have iB2 : PolyTime fun x => ofExpr (prod ((List.range (gs x).length).map fun j =>
      mul (const ((sgs x).getD j 1)) (sum ((Ls x).getD j [])))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, getD_map_ofExprs]
    fun_prop
  have iC : PolyTime fun x => ofExpr (prod ((List.range (gs x).length).map fun j =>
      (const ((sgs x).getD j 1) : Expr W))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def]
    fun_prop
  have iS : PolyTime fun x => ofExpr (prod ((List.range (gs x).length).map fun j =>
      sum ((Ls x).getD j []))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, getD_map_ofExprs]
    fun_prop
  have iM : PolyTime fun x => ofExpr (mul (prod ((List.range (gs x).length).map fun j =>
      (const ((sgs x).getD j 1) : Expr W))) (prod ((List.range (gs x).length).map fun j =>
      sum ((Ls x).getD j [])))) := by
    simp only [ofExpr] at iC iS ⊢
    fun_prop
  have iG : PolyTime fun x => ofExpr (const (g x) : Expr W) := by
    simp only [ofExpr]
    fun_prop
  have iT : PolyTime fun x => ofExpr (sum (ts x)) := by
    simp only [ofExpr, ofExprList_eq_map]
    fun_prop
  have iCh : PolyTime fun x => ofExpr (sum ((choices (Ls x)).map prod)) := by
    simp only [ofExpr, ofExprList_eq_map] at hP ⊢
    fun_prop
  have iD : PolyTime fun x => ofExpr (mul (const (g x)) (sum (ts x))) := by
    simp only [ofExpr] at iG iT ⊢
    fun_prop
  have h5 := L.closedEq₀.gen_polyTime iC iG
  simp only [L.orbList.gen, L.orbList.pack]
  exact L.eqTrans₀.gen_polyTime iA iM iD
    (L.eqTrans₀.gen_polyTime iA iB2 iM
      (L.eqTrans₀.gen_polyTime iA iB1 iB2
        (L.eqTrans₀.gen_polyTime iA iFl iB1 h1 (L.eqSymm₀.gen_polyTime iB1 iFl h2)) h3) h4)
    (L.congrMul₀.gen_polyTime iC iG iS iT h5 (L.eqTrans₀.gen_polyTime iS iCh iT h6 h7))

omit [DecidableEq W] in
/-- The expansions of the suffixes of the factor lists from the number of terms: if every
factor is nonempty and the expansion has at most `|ts x|` terms, the expansions of all suffixes
are polynomial-time in the images of the factors and of the terms. -/
@[blueprint "uni:mt-choices-drop-poly-time"
  (statement := /-- In a model with bounded folds: if the images of the factor lists and of a
    list of terms are polynomial-time, no factor list is empty and the expansion has at most as
    many terms as the list, then the images of the choice sequences of all suffixes of the
    factor lists are polynomial-time (the hypothesis \texttt{hC} of the certificate of general
    distributivity). -/)]
theorem choices_drop_polyTime [PolyTimeBoundedFold] {Ls : α → List (List (Expr W))}
    {ts : α → List (Expr W)} (hLs : PolyTime fun x => (Ls x).map (List.map ofExpr))
    (hts : PolyTime fun x => (ts x).map ofExpr) (hne : ∀ x, ∀ B ∈ Ls x, B ≠ [])
    (hlen : ∀ x, (choices (Ls x)).length ≤ (ts x).length) :
    PolyTime fun p : α × ℕ => (choices ((Ls p.1).drop p.2)).map (List.map ofExpr) := by
  have hN : PolyTime fun x => (ts x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((ts x).map ofExpr).length)
  have hLs1 := polyTime_fst (β := ℕ) hLs
  have hN1 := polyTime_fst (β := ℕ) hN
  have h := PolyTime.comp (g := fun p : α × ℕ => (((Ls p.1).map (List.map ofExpr),
    (ts p.1).length), p.2)) (choicesCap_drop_polyTime (β := FExpr W)) (by fun_prop)
  refine h.congr fun p => ?_
  simp only
  rw [← List.map_drop, choicesCap_eq fun k => ?_, choices_map]
  rw [← List.map_drop, List.drop_drop, choices_map, List.length_map]
  exact (length_choices_drop_le (fun B hB => hne p.1 B hB) _).trans (hlen p.1)

/-- **Certificate of the generator of the orbit-labelled decomposition** (list form): if the
first-order images of its lists are polynomial-time, every factor list is nonempty and the
expansion has at most as many terms as the right side, the generator is polynomial-time (the
expansions of the suffixes are computed by a capped fold, `choices_drop_polyTime`). -/
@[blueprint "uni:mt-orb-list-gen-poly-time"
  (statement := /-- \textbf{Certificate of the orbit-labelled decomposition, list form.} In a
    model with bounded folds: if the images of the lists of the generator are polynomial-time,
    no factor list is empty and the expansion has at most as many terms as the right side, the
    generator is polynomial-time. -/)]
theorem L.orbList.gen_polyTime [PolyTimeBoundedFold] {ws : α → List (Expr W)}
    {gs : α → List (List (Expr W))} {Xs : α → List (List W)} {sgs : α → List ℤ} {g : α → ℤ}
    {Ls : α → List (List (Expr W))} {ts : α → List (Expr W)}
    (hws : PolyTime fun x => (ws x).map ofExpr)
    (hgs : PolyTime fun x => (gs x).map (List.map ofExpr)) (hXs : PolyTime Xs)
    (hsgs : PolyTime sgs) (hg : PolyTime g)
    (hLs : PolyTime fun x => (Ls x).map (List.map ofExpr))
    (hts : PolyTime fun x => (ts x).map ofExpr) (hne : ∀ x, ∀ B ∈ Ls x, B ≠ [])
    (hlen : ∀ x, (choices (Ls x)).length ≤ (ts x).length) :
    PolyTime fun x => L.orbList.gen (ws x) (gs x) (Xs x) (sgs x) (g x) (Ls x) (ts x) :=
  L.orbList.gen_polyTime_of_choices hws hgs hXs hsgs hg hLs hts
    (choices_drop_polyTime hLs hts hne hlen)

end Certs

/-! ### The certificate on the data of an atlas -/

section Atlas

open Atlas Kernel

@[blueprint "uni:mt-nodup-orbit-vars"
  (statement := /-- The variables $X_\omega$ of an orbit have no repetition. -/)]
theorem nodup_orbitVars {U V E : Type*} {G : Bigraph U V E} {d ℓ : ℕ} [FinEnum E]
    (A : Atlas.Atlas G d ℓ) (ω : A.Orbit) : (A.orbitVars ω).Nodup := by
  have h := (nodup_enum E).filter fun e => decide ((A.place e).orbit = ω)
  refine List.Nodup.append (h.map Sum.inl_injective) (h.map Sum.inr_injective) ?_
  intro a ha hb
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨e', -, he⟩ := List.mem_map.1 hb
  exact Sum.inr_ne_inl he

/-- The first-order table of a wire with its two renamed endpoint bits. -/
@[blueprint "uni:mt-wire-f"
  (statement := /-- The first-order table of a wire on a pair $(x,y)$ of renamed endpoint bits:
    values $(1,0,0,1)$. -/)]
def wirePairF {W : Type} (p : W × W) : FExpr W := .tab [p.1, p.2] [1, 0, 0, 1]

section Images

variable {U V E : Type*} {G : Bigraph U V E} {d ℓ : ℕ} [Fintype E] [FinEnum E] [DecidableEq E]
  {W : Type}

omit [Fintype E] [FinEnum E] in
@[blueprint "uni:mt-img-wire-tab-rename"
  (statement := /-- The image of the wire table of $e$ renamed along $\theta$ is the
    first-order table on $(\theta(x_e),\theta(y_e))$. -/)]
theorem img_wireTab_rename (θ : E ⊕ E → W) (e : E) :
    ofExpr ((Network.wireTab e).rename θ) = wirePairF (θ (.inl e), θ (.inr e)) := by
  rw [ofExpr_rename, ofExpr_wireTab]
  rfl

omit [Fintype E] [FinEnum E] in
@[blueprint "uni:mt-img-wires-rename"
  (statement := /-- The images of the renamed wire tables of a list of wires are the
    first-order tables of their renamed endpoint pairs. -/)]
theorem img_wires_rename (θ : E ⊕ E → W) (l : List E) :
    ((l.map Network.wireTab).map (Expr.rename θ)).map ofExpr =
      (l.map fun e => (θ (.inl e), θ (.inr e))).map wirePairF := by
  simp only [List.map_map]
  exact List.map_congr_left fun e _ => img_wireTab_rename θ e

/-- **The images of the factor tables of the orbits**, from the lists of the values of the
tagged coefficients on the assignments of the variables of every orbit (the equation of the
producer of the tables). -/
@[blueprint "uni:mt-img-orb-ls-rename"
  (statement := /-- If the lists of values of the tagged coefficients of every orbit on the
    assignments of its variables are given (with $2^{|X_\omega|}$ entries and the table
    function equal to $A_{\omega,\beta}$), the images of the renamed factor lists are the
    first-order tables on the renamed variables with these lists. -/)]
theorem img_orbLs_rename (A : Atlas.Atlas G d ℓ) (w : A.Orbit → ℕ) (os : List A.Orbit)
    (θ : E ⊕ E → W) {XF : List (List W)} (hXF : os.map (fun ω => (A.orbitVars ω).map θ) = XF)
    {TF : List (List (List ℤ))}
    (hTF : ∀ j (hj : j < os.length), (TF.getD j []).length =
        (Uniform.Side.tagIndexList (A.orbitDim os[j]) (w os[j])).length ∧
      ∀ i (hi : i < (Uniform.Side.tagIndexList (A.orbitDim os[j]) (w os[j])).length),
        ((TF.getD j []).getD i []).length = 2 ^ (A.orbitVars os[j]).length ∧
        ∀ σ : E ⊕ E → Bool, tagCoeff (A.orbitDim os[j]) (A.rowLabel os[j] (endU σ))
          (A.colLabel os[j] (endV σ)) (Uniform.Side.tagIndexList (A.orbitDim os[j]) (w os[j]))[i]
          = tabFun (A.orbitVars os[j]).length ((TF.getD j []).getD i [])
            ((A.orbitVars os[j]).map σ)) :
    ((A.orbLs w os).map (List.map (Expr.rename θ))).map (List.map ofExpr) =
      (List.range XF.length).map fun j => (TF.getD j []).map (FExpr.tab (XF.getD j [])) := by
  have hlen : XF.length = os.length := by rw [← hXF, List.length_map]
  refine List.ext_getElem (by simp [Atlas.Atlas.orbLs, hlen]) fun j h1 h2 => ?_
  have hj : j < os.length := by simpa [Atlas.Atlas.orbLs] using h1
  obtain ⟨hT1, hT2⟩ := hTF j hj
  have hX : XF.getD j [] = (A.orbitVars os[j]).map θ := by
    rw [← hXF, getD_map_of_lt _ hj]
  simp only [Atlas.Atlas.orbLs, List.getElem_map, List.getElem_range, List.map_map, hX]
  refine List.ext_getElem (by simp only [Function.comp_apply, List.length_map]; exact hT1.symm)
    fun i h3 h4 => ?_
  have hi : i < (Uniform.Side.tagIndexList (A.orbitDim os[j]) (w os[j])).length := by
    simpa using h3
  obtain ⟨hv1, hv2⟩ := hT2 i hi
  have e : (TF.getD j []).getD i [] = (TF.getD j [])[i]'(by rw [hT1]; exact hi) :=
    List.getD_eq_getElem _ _ _
  rw [e] at hv1 hv2
  simp only [List.getElem_map, Function.comp_apply, ofExpr_rename]
  exact img_tabOf_map θ (nodup_orbitVars A _) hv1 fun σ => hv2 σ

end Images

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α W : Type} [HasCode α] [HasCode W]
  [DecidableEq W]

omit [PolyTimeBoundedFold] [DecidableEq W] in
@[fun_prop, blueprint "uni:mt-wire-f-poly-time"
  (statement := /-- The first-order table of a wire is polynomial-time in the pair of its bits. -/)]
theorem wirePairF_polyTime {p : α → W × W} (hp : PolyTime p) :
    PolyTime fun x => wirePairF (p x) := by
  unfold wirePairF
  fun_prop

/-- **Certificate of the generator of the orbit-labelled decomposition of an atlas**, renamed
along `θ x`. The typed data enter as first-order functions with equations: the renamed endpoint
bits of the wires (`eF`) and of the wires of every orbit (`GF`), the renamed variables of the
orbits (`XF`), their signs (`SF`), the global sign (`gF`), the tables of the tagged coefficients
of every orbit on the assignments of its variables (`TF`, the equation of the producer of the
tables), and the images of the terms of the right side (`tsF`). -/
@[blueprint "uni:mt-orb-gen-r-poly-time"
  (statement := /-- \textbf{Certificate of the generator of the orbit-labelled decomposition of
    an atlas.} In a model with bounded folds, for families of atlases, enumerations of their
    orbits, enumerating lists of the global index sets and maps $\theta_x$ of the endpoint bits
    to a coded type: if the renamed endpoint pairs of the wires and of the wires of every
    orbit, the renamed variables, the signs, the global sign, the tables of the tagged
    coefficients of the orbits and the images of the terms of the right side are given by
    polynomial-time first-order functions (with equations), the generator renamed along
    $\theta_x$ is polynomial-time. -/)]
theorem L.orb.genR_polyTime {U V E : α → Type} [∀ x, Fintype (E x)] [∀ x, FinEnum (E x)]
    [∀ x, DecidableEq (E x)] {G : ∀ x, Bigraph (U x) (V x) (E x)} {d ℓ : α → ℕ}
    (A : ∀ x, Atlas.Atlas (G x) (d x) (ℓ x)) (w : ∀ x, (A x).Orbit → ℕ)
    (os : ∀ x, List (A x).Orbit) (hos : ∀ x, Uniform.Side.IsEnum (os x))
    (lams : ∀ x, List (A x).Index)
    (hlams : ∀ x, Uniform.Side.IsEnumOf ((A x).globalIndex (w x)) (lams x))
    (θ : ∀ x, E x ⊕ E x → W)
    {eF : α → List (W × W)}
    (heF : ∀ x, (enum (E x)).map (fun e => (θ x (.inl e), θ x (.inr e))) = eF x)
    {GF : α → List (List (W × W))}
    (hGF : ∀ x, (os x).map (fun ω => ((A x).orbitWires ω).map
      fun e => (θ x (.inl e), θ x (.inr e))) = GF x)
    {XF : α → List (List W)} (hXF : ∀ x, (os x).map (fun ω => ((A x).orbitVars ω).map (θ x)) =
      XF x)
    {SF : α → List ℤ} (hSF : ∀ x, (os x).map (A x).orbitSign = SF x)
    {gF : α → ℤ} (hgF : ∀ x, (A x).globalSign = gF x)
    {TF : α → List (List (List ℤ))}
    (hTF : ∀ x j (hj : j < (os x).length), ((TF x).getD j []).length =
        (Uniform.Side.tagIndexList ((A x).orbitDim (os x)[j]) (w x (os x)[j])).length ∧
      ∀ i (hi : i < (Uniform.Side.tagIndexList ((A x).orbitDim (os x)[j])
          (w x (os x)[j])).length),
        (((TF x).getD j []).getD i []).length = 2 ^ ((A x).orbitVars (os x)[j]).length ∧
        ∀ σ : E x ⊕ E x → Bool, tagCoeff ((A x).orbitDim (os x)[j])
          ((A x).rowLabel (os x)[j] (endU σ)) ((A x).colLabel (os x)[j] (endV σ))
          (Uniform.Side.tagIndexList ((A x).orbitDim (os x)[j]) (w x (os x)[j]))[i]
          = tabFun ((A x).orbitVars (os x)[j]).length (((TF x).getD j []).getD i [])
            (((A x).orbitVars (os x)[j]).map σ))
    {tsF : α → List (FExpr W)}
    (htsF : ∀ x, (((A x).orbTs (os x) (lams x)).map (Expr.rename (θ x))).map ofExpr = tsF x)
    (heP : PolyTime eF) (hGP : PolyTime GF) (hXP : PolyTime XF) (hSP : PolyTime SF)
    (hgP : PolyTime gF) (hTP : PolyTime TF) (htsP : PolyTime tsF) :
    PolyTime fun x => L.orb.genR (θ x) (A x) (w x) (os x) (lams x) := by
  unfold L.orb.genR
  refine L.orbList.gen_polyTime ?ws ?gs ?Xs ?S ?g ?Ls (htsP.congr fun x => (htsF x).symm) ?ne ?len
  case ws =>
    refine (by fun_prop : PolyTime fun x => (eF x).map wirePairF).congr fun x => ?_
    rw [img_wires_rename, heF]
  case gs =>
    refine (by fun_prop : PolyTime fun x => (GF x).map (List.map wirePairF)).congr fun x => ?_
    rw [← hGF, Atlas.Atlas.orbGs]
    simp only [List.map_map]
    exact List.map_congr_left fun ω _ => (img_wires_rename (θ x) _).symm
  case Xs =>
    refine hXP.congr fun x => ?_
    rw [← hXF, List.map_map]
    rfl
  case S => exact hSP.congr fun x => (hSF x).symm
  case g => exact hgP.congr fun x => (hgF x).symm
  case Ls =>
    refine (by fun_prop : PolyTime fun x => (List.range (XF x).length).map
      fun j => ((TF x).getD j []).map (FExpr.tab ((XF x).getD j []))).congr fun x => ?_
    exact (img_orbLs_rename (A x) (w x) (os x) (θ x) (hXF x) (hTF x)).symm
  case ne =>
    intro x B hB
    obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hB'
    simpa using Atlas.Atlas.tagIndexList_ne_nil ((A x).orbitDim ω) (w x ω)
  case len =>
    intro x
    have h := (Atlas.Atlas.perm_choices_orbLs (A x) (hos x) (w x) (hlams x)).length_eq
    rw [choices_map, List.length_map, List.length_map]
    simpa using h.le

end Atlas

end Certified

end TC0SubExp
