import TC0SubExp.ArithImpl.AddLawDefs
import TC0SubExp.ArithImpl.AddSem
import TC0SubExp.Proof.Tautology
import TC0SubExp.Cert.Compile.Can
import TC0SubExp.Cert.Compile.Equality
import TC0SubExp.Cert.Compile.TT

/-!
# Tools for the PTK derivations of the arithmetic laws

Theorem module: the two generic devices with which every PTK lemma of the addition family is
proved, and bookkeeping lemmas about the conventions of `TC0SubExp.ArithImpl.AddLawDefs`.

## The two devices

* **Small semantic consequences** (`Law.derivable_of_valid`, proved): a *valid law*
  (hypothesis sequents `⊨` conclusion sequents) whose formulas mention `q` variables is
  derivable with depth `L.depth + 2` and size `2^q · 2866 (|L| + q + 1)^6`. It is the form of the
  small-tautology lemma `PTK.Derives.of_valid` with hypothesis sequents, and it is used as
  follows: the step of an induction over bit positions is a valid law over a **bounded** number
  of abstract atoms (`x_i`, `y_i`, the carries `C_i`, `C_{i+1}`, …); its validity is a finite
  Boolean fact (`decide`, or `Bool` case analysis); the atoms are then replaced by the actual
  formulas with `Law.Derivable.subst` (size `× M`, depth `+ e`), and the hypotheses of the
  instance are discharged with `Law.Derivable.chain`. The exponential factor `2^q` is a
  constant because `q` is bounded: a law on `n`-bit numbers has `≥ 2n` variables and is never
  given to this lemma as a whole.
* **Unrolled inductions** (`PTK.DerivesAll.iterate`, proved): the invariants
  `Inv 0, Inv 1, …, Inv n` of an induction over bit positions are derived in **one** dag-like
  derivation, each `Inv (i+1)` from the lines `Inv 0, …, Inv i`; the sizes add up. Chaining the
  steps with `PTK.Derives.chain` instead would copy the derivation of `Inv i` once for every
  sequent of `Inv (i+1)` and give an exponential size.

## Bookkeeping

`BitSeq.mem_eqSeqs`, `BitSeq.mem_zeroSeqs`; `Law.Derivable.of_derivesAll`;
`magSeq_eq_magAt` (the magnitude sequence is `Cert.magAt`, so that the generic equality lemmas
of `TC0SubExp.Cert.Compile.Equality` apply); bounds for the operations
(`BitSeq.Bounded.mono`, `bounded_uadd`, `bounded_usub`, `bounded_bnot`, `bounded_parts`).
-/

namespace TC0SubExp

universe u v

open Formula

/-! ### Small semantic consequences -/

namespace Formula

variable {V : Type u}

@[blueprint "aux:arithimpl-tools-sizelist-neg"
  (statement := /-- The list of the negations of a list of $k$ formulas, in reverse order, has
    the size of the list plus $k$. -/)]
theorem sizeList_reverse_map_neg (l : List (Formula V)) :
    sizeList (l.reverse.map neg) = sizeList l + l.length := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      sizeList_append, ih, sizeList_cons, sizeList_nil, size_neg, List.length_cons]
    omega

@[blueprint "aux:arithimpl-tools-depthlist-neg"
  (statement := /-- The list of the negations of a list of formulas has depth at most the
    depth of the list plus $1$. -/)]
theorem depthList_reverse_map_neg_le (l : List (Formula V)) :
    depthList (l.reverse.map neg) ≤ depthList l + 1 := by
  rw [depthList_le_iff]
  intro A hA
  simp only [List.mem_map, List.mem_reverse] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have := depth_le_depthList hB
  rw [depth_neg]
  omega

end Formula

namespace Sequent

variable {V : Type u}

@[blueprint "aux:arithimpl-tools-eval-toformula"
  (statement := /-- The formula of a sequent is true under an assignment iff the sequent
    is. -/)]
theorem eval_toFormula (σ : V → Bool) (S : Sequent V) : S.toFormula.eval σ = S.eval σ := by
  rw [Sequent.toFormula, Formula.eval_or, Sequent.eval, List.any_append, List.any_map,
    List.any_reverse, List.not_all_eq_any_not]
  rfl

@[blueprint "aux:arithimpl-tools-size-toformula"
  (statement := /-- The formula of a sequent has size at most twice the size of the sequent
    and depth at most its depth plus $2$. -/)]
theorem size_depth_toFormula_le (S : Sequent V) :
    S.toFormula.size ≤ 2 * S.size ∧ S.toFormula.depth ≤ S.depth + 2 := by
  have h1 := Formula.length_le_sizeList S.ante
  have h2 := Formula.depthList_reverse_map_neg_le S.ante
  constructor
  · simp only [Sequent.toFormula, Formula.size_thr, Formula.sizeList_append,
      Formula.sizeList_reverse_map_neg, Sequent.size]
    omega
  · simp only [Sequent.toFormula, Formula.depth_thr, Formula.depthList_append, Sequent.depth]
    omega

@[blueprint "aux:arithimpl-tools-vars-toformula"
  (statement := /-- If the variables of all formulas of a sequent lie in a list $X$, so do the
    variables of the formula of the sequent. -/)]
theorem vars_toFormula_subset {S : Sequent V} {xs : List V} (ha : ∀ A ∈ S.ante, A.vars ⊆ xs)
    (hs : ∀ A ∈ S.succ, A.vars ⊆ xs) : S.toFormula.vars ⊆ xs := by
  rw [Sequent.toFormula, Formula.vars_thr, Formula.varsList_subset_iff]
  intro A hA
  rcases List.mem_append.1 hA with hA | hA
  · simp only [List.mem_map, List.mem_reverse] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    rw [Formula.vars_neg]
    exact ha B hB
  · exact hs A hA

end Sequent

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)}

@[blueprint "aux:arithimpl-tools-negr-list"
  (statement := /-- \emph{Negation right for a list.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}A_1,\dots,A_k,\Gamma\Rightarrow\Delta$, $d\le D$, the
    $A_i$ have depth $<D$ and $K\ge|\mathbf A|+|\Gamma|+|\Delta|+k+1$, then
    $\mathsf{PTK}[D,\ s+kK]\vdash_{\mathcal H}\Gamma\Rightarrow\neg A_k,\dots,\neg A_1,\Delta$
    ($k$ negation rules). -/)]
theorem Derives.negR_list (As : List (Formula V)) {Γ Δ : List (Formula V)} {d s D K : ℕ}
    (h : Derives hyps d s (As ++ Γ ⟹ Δ)) (hd : d ≤ D) (hAs : depthList As + 1 ≤ D)
    (hK : sizeList As + sizeList Γ + sizeList Δ + As.length + 1 ≤ K) :
    Derives hyps D (s + As.length * K) (Γ ⟹ As.reverse.map neg ++ Δ) := by
  induction As generalizing Δ d s with
  | nil => simpa using h.mono_bounds hd le_rfl
  | cons A As ih =>
    simp only [depthList_cons, sizeList_cons, List.length_cons] at hAs hK
    have h1 := Derives.negR (A := A) (Γ := As ++ Γ) (Δ := Δ) h
    have h2 := ih (Δ := neg A :: Δ) h1 (by omega) (by omega)
      (by simp only [sizeList_cons, size_neg]; omega)
    have e : As.reverse.map neg ++ neg A :: Δ = (A :: As).reverse.map neg ++ Δ := by simp
    rw [e] at h2
    refine h2.mono_bounds le_rfl ?_
    have h3 : (As ++ Γ ⟹ neg A :: Δ).size ≤ K := by
      simp only [Sequent.size_mk, sizeList_append, sizeList_cons, size_neg]
      omega
    have h4 : (As.length + 1) * K = As.length * K + K := Nat.succ_mul _ _
    simp only [List.length_cons]
    omega

@[blueprint "aux:arithimpl-tools-toformula-of-hyp"
  (statement := /-- For a hypothesis sequent $H\in\mathcal H$ with $k$ antecedent formulas, the
    sequent $\Rightarrow F_H$ ($F_H$ the formula of $H$) has a PTK derivation from $\mathcal H$
    of depth $\mathrm{dp}(H)+2$ and size $|H|+2k|H|+2|H|+1$: $k$ negation rules and one
    disjunction rule. -/)]
theorem Derives.toFormula_of_hyp {H : Sequent V} (hH : H ∈ hyps) :
    Derives hyps (H.depth + 2) (H.size + H.ante.length * (2 * H.size) + (2 * H.size + 1))
      ([] ⟹ [H.toFormula]) := by
  have h0 : Derives hyps H.depth H.size (H.ante ++ [] ⟹ H.succ) := by
    rw [List.append_nil]
    exact Derives.of_hyp hH
  have hlen := Formula.length_le_sizeList H.ante
  have h1 := Derives.negR_list H.ante h0 (D := H.depth + 2) (K := 2 * H.size) (by omega)
    (by simp only [Sequent.depth]; omega) (by simp only [Sequent.size, sizeList_nil]; omega)
  have hsd := H.size_depth_toFormula_le
  refine Derives.rule₁_le (.orR (H.ante.reverse.map neg ++ H.succ) [] []) (by simp [Rule.premises])
    rfl h1 ?_ ?_
  · simpa [Sequent.depth, Sequent.toFormula] using hsd.2
  · have := hsd.1
    simp only [Sequent.toFormula] at this
    simp only [Sequent.size_mk, sizeList_nil, sizeList_cons]
    omega

end PTK

@[blueprint "aux:arithimpl-tools-sizelist-toformula"
  (statement := /-- The list of the formulas of a list of sequents has size at most twice the
    total size of the sequents, and a list of sequents is at most as long as its total
    size. -/)]
theorem Sequent.sizeList_map_toFormula_le {V : Type u} (l : List (Sequent V)) :
    sizeList (l.map Sequent.toFormula) ≤ 2 * (l.map Sequent.size).sum ∧
      l.length ≤ (l.map Sequent.size).sum := by
  induction l with
  | nil => simp
  | cons H l ih =>
    have h1 := H.size_depth_toFormula_le.1
    have h2 := H.size_pos
    simp only [List.map_cons, sizeList_cons, List.sum_cons, List.length_cons]
    omega

@[blueprint "aux:arithimpl-tools-consequence-arith"
  (statement := /-- The arithmetic of the small-consequence lemma: for $x\ge1$, $q+1\le x$,
    $N'\le2x$, $r\le x$, $t\le2x^2+9x+1$:
    $2^q\cdot89N'^5(q+1)+r\,(t+3N')\le2^q\cdot2866\,x^6$. -/)]
theorem consequence_arith {q x N r t : ℕ} (hq : q + 1 ≤ x) (hN : N ≤ 2 * x) (hr : r ≤ x)
    (ht : t ≤ 2 * x ^ 2 + 9 * x + 1) :
    2 ^ q * (89 * N ^ 5 * (q + 1)) + r * (t + 3 * N) ≤ 2 ^ q * (2866 * x ^ 6) := by
  have hx : 1 ≤ x := le_trans (Nat.le_add_left 1 q) hq
  have h1 : 89 * N ^ 5 * (q + 1) ≤ 2848 * x ^ 6 := by
    calc 89 * N ^ 5 * (q + 1) ≤ 89 * (2 * x) ^ 5 * x := by gcongr
      _ = 2848 * x ^ 6 := by ring
  have h2 : r * (t + 3 * N) ≤ 18 * x ^ 6 := by
    have h3 : t + 3 * N ≤ 18 * x ^ 2 := by nlinarith
    calc r * (t + 3 * N) ≤ x * (18 * x ^ 2) := by gcongr
      _ = 18 * x ^ 3 := by ring
      _ ≤ 18 * x ^ 6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))
  have h5 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc 2 ^ q * (89 * N ^ 5 * (q + 1)) + r * (t + 3 * N)
      ≤ 2 ^ q * (2848 * x ^ 6) + 2 ^ q * (18 * x ^ 6) := by
        refine Nat.add_le_add (Nat.mul_le_mul_left _ h1) (h2.trans ?_)
        exact Nat.le_mul_of_pos_left _ (by omega)
    _ = 2 ^ q * (2866 * x ^ 6) := by ring

@[blueprint "lem:arith-add-small-consequence"
  (statement := /-- \emph{Small semantic consequences.} Every \emph{valid} law
    $L=(H_1,\dots,H_r\vdash S_1,\dots,S_t)$ whose formulas have their variables in a list
    $x_1,\dots,x_q$ is derivable with depth $\mathrm{dp}(L)+2$ and size
    $2^q\cdot2866\,(|L|+q+1)^6$: each $S_j$ has a PTK derivation from $H_1,\dots,H_r$ within
    these bounds. (The small-tautology lemma is the case $r=0$; the two additional levels of
    depth are the disjunction and the negations of the formulas $F_H$ of the hypotheses.) -/)]
theorem Law.derivable_of_valid {V : Type u} (L : Law V) (xs : List V)
    (hvars : Formula.varsList L.formulas ⊆ xs) (hval : L.Valid) :
    L.Derivable (L.depth + 2) (2 ^ xs.length * (2866 * (L.size + xs.length + 1) ^ 6)) := by
  intro S hS
  obtain ⟨Γ, Δ⟩ := S
  /-- Notation: $F_H$ is the formula of the hypothesis $H$; the sizes and depths of the
  sequents of $L$ are bounded by those of $L$. -/
  have hF : ∀ A ∈ L.formulas, A.vars ⊆ xs := Formula.varsList_subset_iff.1 hvars
  have hmemF : ∀ T ∈ L.hyps ++ L.concl, ∀ A ∈ T.ante ++ T.succ, A ∈ L.formulas :=
    fun T hT A hA => List.mem_flatMap.2 ⟨T, hT, hA⟩
  have hSmem : (Γ ⟹ Δ) ∈ L.hyps ++ L.concl := List.mem_append_right _ hS
  have hSsize : (Γ ⟹ Δ).size ≤ (L.concl.map Sequent.size).sum :=
    List.single_le_sum (by simp) _ (List.mem_map_of_mem hS)
  have hLsize : L.size = (L.hyps.map Sequent.size).sum + (L.concl.map Sequent.size).sum := by
    simp [Law.size]
  have hdepth : ∀ T ∈ L.hyps ++ L.concl, T.depth ≤ L.depth := fun T hT =>
    PTK.Derivation.depth_le_of_mem (π := L.hyps ++ L.concl) hT
  have hHsize : ∀ H ∈ L.hyps, H.size ≤ (L.hyps.map Sequent.size).sum := fun H hH =>
    List.single_le_sum (by simp) _ (List.mem_map_of_mem hH)
  obtain ⟨hFs, hr⟩ := Sequent.sizeList_map_toFormula_le L.hyps
  have hSd := hdepth _ hSmem
  rw [Sequent.depth_le_iff] at hSd
  /-- Step 1: the sequent $F_{H_1},\dots,F_{H_r},\Gamma\Rightarrow\Delta$ is valid and its
  variables are among $x_1,\dots,x_q$: the small-tautology lemma. -/
  have hvalid : Sequent.Valid (L.hyps.map Sequent.toFormula ++ Γ ⟹ Δ) := by
    intro σ
    rw [Sequent.eval_eq_true_iff]
    intro hall
    have hH : ∀ H ∈ L.hyps, H.eval σ = true := fun H hH => by
      rw [← Sequent.eval_toFormula]
      exact hall _ (List.mem_append_left _ (List.mem_map_of_mem hH))
    have := hval σ hH _ hS
    rw [Sequent.eval_eq_true_iff] at this
    exact this fun A hA => hall A (List.mem_append_right _ hA)
  have hvΓ : Formula.varsList (L.hyps.map Sequent.toFormula ++ Γ) ⊆ xs := by
    rw [Formula.varsList_subset_iff]
    intro A hA
    rcases List.mem_append.1 hA with hA | hA
    · obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hA
      exact Sequent.vars_toFormula_subset
        (fun B hB => hF B (hmemF H (List.mem_append_left _ hH) B (List.mem_append_left _ hB)))
        (fun B hB => hF B (hmemF H (List.mem_append_left _ hH) B (List.mem_append_right _ hB)))
    · exact hF A (hmemF _ hSmem A (List.mem_append_left _ hA))
  have hvΔ : Formula.varsList Δ ⊆ xs := by
    rw [Formula.varsList_subset_iff]
    exact fun A hA => hF A (hmemF _ hSmem A (List.mem_append_right _ hA))
  have key := PTK.Derives.of_valid (hyps := {H | H ∈ L.hyps}) xs hvΓ hvΔ hvalid
  have hFdepth : ∀ A ∈ L.hyps.map Sequent.toFormula, A.depth ≤ L.depth + 2 := by
    intro A hA
    obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hA
    exact H.size_depth_toFormula_le.2.trans
      (Nat.add_le_add_right (hdepth H (List.mem_append_left _ hH)) 2)
  have hkd : (L.hyps.map Sequent.toFormula ++ Γ ⟹ Δ).depth ≤ L.depth + 2 := by
    rw [Sequent.depth_le_iff]
    refine ⟨fun A hA => ?_, fun A hA => (hSd.2 A hA).trans (Nat.le_add_right _ _)⟩
    rcases List.mem_append.1 hA with hA | hA
    · exact hFdepth A hA
    · exact (hSd.1 A hA).trans (Nat.le_add_right _ _)
  have hN : (L.hyps.map Sequent.toFormula ++ Γ ⟹ Δ).size ≤ 2 * L.size := by
    simp only [Sequent.size_mk, sizeList_append] at hSsize ⊢
    omega
  /-- Step 2: every $\Gamma\Rightarrow F_H,\Delta$ is derivable from the hypothesis $H$. -/
  have hcut : ∀ A ∈ L.hyps.map Sequent.toFormula,
      PTK.Derives {H | H ∈ L.hyps} (L.depth + 2) (2 * L.size ^ 2 + 9 * L.size + 1)
        (Γ ⟹ A :: Δ) := by
    intro A hA
    obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hA
    have h1 := PTK.Derives.toFormula_of_hyp (hyps := {H | H ∈ L.hyps}) hH
    have hHs := hHsize H hH
    have hHd := hdepth H (List.mem_append_left _ hH)
    have hlen : H.ante.length ≤ H.size := by
      have := Formula.length_le_sizeList H.ante
      simp only [Sequent.size]
      omega
    have h2 := (h1.mono_bounds (Nat.add_le_add_right hHd 2) le_rfl).weaken_le
      (Γ' := Γ) (Δ' := H.toFormula :: Δ) (L := 3 * L.size) (List.nil_subset _)
      (List.cons_subset_cons _ (List.nil_subset _))
      (by
        rw [Sequent.depth_le_iff]
        refine ⟨fun B hB => (hSd.1 B hB).trans (Nat.le_add_right _ _), fun B hB => ?_⟩
        rcases List.mem_cons.1 hB with rfl | hB
        · exact hFdepth _ hA
        · exact (hSd.2 B hB).trans (Nat.le_add_right _ _))
      (by
        have := H.size_depth_toFormula_le.1
        simp only [Sequent.size_mk, sizeList_cons] at hSsize ⊢
        omega)
    refine h2.mono_bounds le_rfl ?_
    have h3 : H.ante.length * (2 * H.size) ≤ L.size * (2 * L.size) :=
      Nat.mul_le_mul (hlen.trans (by omega)) (Nat.mul_le_mul_left _ (by omega))
    have h4 : L.size * (2 * L.size) = 2 * L.size ^ 2 := by ring
    omega
  /-- Step 3: cut the formulas $F_H$ one by one. -/
  have hfin := PTK.Derives.cut_list_uniform (L.hyps.map Sequent.toFormula) hcut
    (key.mono_bounds hkd le_rfl)
  refine hfin.mono_bounds le_rfl ?_
  rw [List.length_map]
  have hx1 : L.size ≤ L.size + xs.length + 1 := by omega
  refine le_trans ?_ (consequence_arith (q := xs.length) (x := L.size + xs.length + 1)
    (N := (L.hyps.map Sequent.toFormula ++ Γ ⟹ Δ).size) (r := L.hyps.length)
    (t := 2 * L.size ^ 2 + 9 * L.size + 1) (by omega) (by omega) (by omega) ?_)
  · exact le_rfl
  · have : L.size ^ 2 ≤ (L.size + xs.length + 1) ^ 2 := Nat.pow_le_pow_left hx1 2
    omega

/-! ### Unrolled inductions -/

namespace PTK

variable {V : Type u}

@[blueprint "lem:arith-add-iterate"
  (statement := /-- \emph{Unrolled induction (dag-like).} Let $\mathrm{Inv}_0,\mathrm{Inv}_1,
    \dots$ be lists of sequents. If $\mathsf{PTK}[d,s_0]\vdash_{\mathcal H}\mathrm{Inv}_0$ (one
    derivation containing all its sequents) and, for every $i<n$, the list
    $\mathrm{Inv}_{i+1}$ has at most $\ell$ sequents, each with
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H\cup\mathrm{Inv}_0\cup\dots\cup\mathrm{Inv}_i}Q$, then
    one derivation from $\mathcal H$ of depth $\le d$ and size $\le s_0+n\,\ell\,t$ contains
    all sequents of $\mathrm{Inv}_0,\dots,\mathrm{Inv}_n$. The size is additive in the number
    of steps. -/)]
theorem DerivesAll.iterate {hyps : Set (Sequent V)} {d s₀ t ℓ : ℕ} (Inv : ℕ → List (Sequent V))
    (n : ℕ) (h0 : DerivesAll hyps d s₀ (Inv 0)) (hlen : ∀ i < n, (Inv (i + 1)).length ≤ ℓ)
    (hstep : ∀ i < n, ∀ Q ∈ Inv (i + 1),
      Derives (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) d t Q) :
    DerivesAll hyps d (s₀ + n * (ℓ * t)) ((List.range (n + 1)).flatMap Inv) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    /-- Append to the derivation of $\mathrm{Inv}_0,\dots,\mathrm{Inv}_n$ derivations of the
    sequents of $\mathrm{Inv}_{n+1}$ from $\mathcal H$ and the lines already derived. -/
    obtain ⟨π, hπ, hmem, hd, hs⟩ := ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨π', hπ', hmem', hd', hs'⟩ :=
      exists_isDerivation_of_forall_derives (Inv (n + 1)) (s := fun _ => t)
        (hstep n (Nat.lt_succ_self n))
    refine ⟨π ++ π', hπ.append_of_forall_mem hπ' ?_, ?_, ?_, ?_⟩
    · rintro H (hH | ⟨j, hj, hH⟩)
      · exact Or.inl hH
      · exact Or.inr (hmem H (List.mem_flatMap.2
          ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), hH⟩))
    · intro P hP
      rw [List.range_succ, List.flatMap_append] at hP
      rcases List.mem_append.1 hP with hP | hP
      · exact List.mem_append_left _ (hmem P hP)
      · exact List.mem_append_right _ (hmem' P (by simpa using hP))
    · rw [Derivation.depth_append]
      exact max_le hd hd'
    · rw [Derivation.size_append]
      have h1 : ((Inv (n + 1)).map fun _ => t).sum ≤ ℓ * t := by
        rw [sum_map_const]
        exact Nat.mul_le_mul_right _ (hlen n (Nat.lt_succ_self n))
      have h2 : (n + 1) * (ℓ * t) = n * (ℓ * t) + ℓ * t := Nat.succ_mul _ _
      omega

end PTK

@[blueprint "aux:arithimpl-add-derivable-of-derivesall"
  (statement := /-- If one derivation from the hypotheses of a law, of depth $\le d$ and size
    $\le s$, contains all its conclusions, the law is derivable with depth $d$ and size
    $s$. -/)]
theorem Law.Derivable.of_derivesAll {V : Type u} {L : Law V} {d s : ℕ}
    (h : PTK.DerivesAll {H | H ∈ L.hyps} d s L.concl) : L.Derivable d s :=
  fun _ hS => h.derives hS

namespace ArithImpl

variable {V : Type u}

/-! ### Membership in the lists of sequents -/

@[blueprint "aux:arithimpl-add-mem-eqseqs"
  (statement := /-- A sequent belongs to $X\equiv_nY$ iff it is $X_i\Rightarrow Y_i$ or
    $Y_i\Rightarrow X_i$ for some $i<n$. -/)]
theorem BitSeq.mem_eqSeqs {X Y : BitSeq V} {n : ℕ} {S : Sequent V} :
    S ∈ BitSeq.eqSeqs X Y n ↔ ∃ i < n, S = ([X i] ⟹ [Y i]) ∨ S = ([Y i] ⟹ [X i]) := by
  simp [BitSeq.eqSeqs, Formula.iffSeqs, List.mem_flatMap]

@[blueprint "aux:arithimpl-add-mem-zeroseqs"
  (statement := /-- A sequent belongs to the list of the sequents $X_i\Rightarrow$, $a\le i<b$,
    iff it is $X_i\Rightarrow$ for some $a\le i<b$. -/)]
theorem BitSeq.mem_zeroSeqs {X : BitSeq V} {a b : ℕ} {S : Sequent V} :
    S ∈ BitSeq.zeroSeqs X a b ↔ ∃ i, a ≤ i ∧ i < b ∧ S = ([X i] ⟹ []) := by
  simp only [BitSeq.zeroSeqs, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i, h1, by omega, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i, ⟨h1, by omega⟩, rfl⟩

@[blueprint "aux:arithimpl-add-magseq-magat"
  (statement := /-- The magnitude sequence of an interface is its magnitude bit at a position
    $i\in\mathbb N$ in the sense of the compile lemmas. -/)]
theorem magSeq_eq_magAt {B : ℕ} (x : Interface V B) (i : ℕ) : magSeq x i = Cert.magAt x i :=
  rfl

/-! ### Bounds for the operations -/

@[blueprint "aux:arithimpl-add-bounded-mono"
  (statement := /-- Boundedness of a bit sequence is monotone: fewer bits, larger bounds. -/)]
theorem BitSeq.Bounded.mono {X : BitSeq V} {n n' M M' e e' : ℕ} (h : BitSeq.Bounded X n M e)
    (hn : n' ≤ n) (hM : M ≤ M') (he : e ≤ e') : BitSeq.Bounded X n' M' e' :=
  fun k hk => ⟨(h k (lt_of_lt_of_le hk hn)).1.trans hM, (h k (lt_of_lt_of_le hk hn)).2.trans he⟩

@[blueprint "aux:arithimpl-add-bounded-bnot"
  (statement := /-- If $X$ is $(n,M,e)$-bounded then $\overline X$ is
    $(n,M+1,e+1)$-bounded. -/)]
theorem bounded_bnot {X : BitSeq V} {n M e : ℕ} (h : BitSeq.Bounded X n M e) :
    BitSeq.Bounded (bnot X) n (M + 1) (e + 1) :=
  fun k hk => ⟨by simpa [bnot] using (h k hk).1, by simpa [bnot] using (h k hk).2⟩

@[blueprint "aux:arithimpl-add-bounded-uadd"
  (statement := /-- If $X,Y$ are $(n,M,e)$-bounded then $X+Y$ is
    $(n,\ 12(M+1)n^2,\ e+7)$-bounded. -/)]
theorem bounded_uadd {X Y : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) :
    BitSeq.Bounded (uadd X Y) n (12 * (M + 1) * n ^ 2) (e + 7) := by
  intro k hk
  refine ⟨?_, depth_uadd_le (fun j hj => (hX j (lt_of_le_of_lt hj hk)).2)
    (fun j hj => (hY j (lt_of_le_of_lt hj hk)).2)⟩
  exact (size_uadd_le (fun j hj => (hX j (lt_of_le_of_lt hj hk)).1)
    (fun j hj => (hY j (lt_of_le_of_lt hj hk)).1)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2))

@[blueprint "aux:arithimpl-add-bounded-usub"
  (statement := /-- If $X,Y$ are $(n,M,e)$-bounded then $X-Y$ is
    $(n,\ 12(M+1)n^2,\ e+8)$-bounded. -/)]
theorem bounded_usub {X Y : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) :
    BitSeq.Bounded (usub X Y) n (12 * (M + 1) * n ^ 2) (e + 8) := by
  intro k hk
  refine ⟨?_, depth_usub_le (fun j hj => (hX j (lt_of_le_of_lt hj hk)).2)
    (fun j hj => (hY j (lt_of_le_of_lt hj hk)).2)⟩
  exact (size_usub_le (fun j hj => (hX j (lt_of_le_of_lt hj hk)).1)
    (fun j hj => (hY j (lt_of_le_of_lt hj hk)).1)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2))

@[blueprint "aux:arithimpl-add-size-bit-le"
  (statement := /-- The sign bit and every magnitude bit of an interface are at most as large
    as the interface. -/)]
theorem size_bits_le {B : ℕ} (x : Interface V B) :
    x.sign.size ≤ x.size ∧ ∀ i : Fin B, (x.mag i).size ≤ x.size := by
  have hsz := Interface.size_eq x
  refine ⟨by omega, fun i => ?_⟩
  have := Finset.single_le_sum (f := fun i : Fin B => (x.mag i).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

@[blueprint "aux:arithimpl-add-bounded-parts"
  (statement := /-- For an interface $x$ of size $\le M$ and depth $\le e$ and every $n$: the
    positive and the negative part of $x$ are $(n,2M+2,e+2)$-bounded. -/)]
theorem bounded_parts {B : ℕ} {x : Interface V B} {M e : ℕ} (hM : x.size ≤ M)
    (he : x.depth ≤ e) (n : ℕ) :
    BitSeq.Bounded (posPart x) n (2 * M + 2) (e + 2) ∧
      BitSeq.Bounded (negPart x) n (2 * M + 2) (e + 2) := by
  have hs := (size_bits_le x).1.trans hM
  have hm : ∀ i : Fin B, (x.mag i).size ≤ M := fun i => ((size_bits_le x).2 i).trans hM
  exact ⟨fun k _ => ⟨(size_parts_le hs hm k).1, (depth_parts_le he k).1⟩,
    fun k _ => ⟨(size_parts_le hs hm k).2, (depth_parts_le he k).2⟩⟩

end ArithImpl

end TC0SubExp
