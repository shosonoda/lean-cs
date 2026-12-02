import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.ProdLawsMulAux
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.SumLaws
import TC0SubExp.Uniform.Arith.ModLaws
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsRing
import TC0SubExp.Uniform.Arith.MulLawsSigned
import TC0SubExp.Uniform.Arith.MulLaws

/-!
# The derivations of `ArithImpl/ProdLawsMulAux.lean` named

The twin of `TC0SubExp/ArithImpl/ProdLawsMulAux.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the
statement with the generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming
(completed by hand where needed).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `prodMagNilLaw_derivable` (`ArithImpl/ProdLawsMulAux.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def prodMagNilLaw.pack :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → ℕ → List (Derivation V) //
      ∃ c : ℕ, ∀ (V : Type u) [DecidableEq V] (qs : List ℕ) (W : ℕ),
        CRT.IsBasis qs → 2 ≤ qs.prod →
          (prodMagNilLaw V qs W).Realized (ρ V qs W) 36 (c * (reconParam qs + 1) ^ c)} :=
  ⟨_, by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun V _ qs W hqs hQ => ?main⟩
    case main =>
      /-- The horizon of the sizes is $m=N_{\mathbf q}$; the size is a function of $m$ alone (the
      second argument of the size function is a dummy variable $M=0$). -/
      obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs := ⟨_, rfl⟩
      obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 0 := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl
        ((hc m M).trans (le_of_eq (by rw [hM, Nat.zero_add, Nat.mul_one])))
      let H : Set (Sequent V) := {H | H ∈ (prodMagNilLaw V qs W).hyps}
      have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
      /-- The bits of the empty product are bounded (the product of the empty list does not
      depend on $W$: the bound is taken at $W=0$). -/
      have bF : ∀ j, (prodMagW qs W ([] : List (BitSeq V)) j).size ≤
            indReconSeqSize m (indProdResSize m (indResIsSize m 1)) ∧
          (prodMagW qs W ([] : List (BitSeq V)) j).depth ≤ 0 + 32 := fun j =>
        prodMagWidth_prodMagW_bdd (Zs := []) (W := 0) (M := 1) (e := 0) hpos
          (fun Y hY => absurd hY List.not_mem_nil) hm.ge (Nat.zero_le _) (Nat.zero_le _) j
      /-- The bit $i<n$ is a closed formula with the truth value of the digit $i$ of $1$:
      evaluation, then the equivalence with the constant bit. -/
      have fin : RealizesEach _ H 36 _
          (BitSeq.eqSeqs (prodMagW qs W ([] : List (BitSeq V))) (BitSeq.ofNat 1)
            (reconBits qs)) :=
        RealizesEach.eqSeqs fun i hi =>
          RealizesEach.count_iff_ofNat
            (M := indReconSeqSize m (indProdResSize m (indResIsSize m 1)) + 1)
            (Realizes.count_of_closed
              (M := indReconSeqSize m (indProdResSize m (indResIsSize m 1)) + 1)
              (prodMagNil_vars qs W i) (fun _ => false)
              (by rw [prodMagNil_eval _ hqs hQ W hi]) ((bF i).1.trans (Nat.le_succ _))
              ((bF i).2.trans (by omega)) (by omega))
            ⟨(bF i).1.trans (Nat.le_succ _), (bF i).2.trans (by omega)⟩ (by omega) (by omega)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagNilLaw.pack`. -/
def prodMagNilLaw.gen (V : Type u) [DecidableEq V] (qs : List ℕ) (W : ℕ) : List (Derivation V) :=
  (prodMagNilLaw.pack).1 V qs W

/-- `prodMagNilLaw_derivable` with the generator named. -/
@[blueprint "uni:prodmagnillaw-realized"
  (statement := /-- The statement `prodMagNilLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagNilLaw_realized :
    ∃ c : ℕ, ∀ (V : Type u) [DecidableEq V] (qs : List ℕ) (W : ℕ),
      CRT.IsBasis qs → 2 ≤ qs.prod →
        (prodMagNilLaw V qs W).Realized (prodMagNilLaw.gen V qs W) 36
          (c * (reconParam qs + 1) ^ c) :=
  (prodMagNilLaw.pack).2

/-- The statement of the library, `prodMagNilLaw_derivable`, from the pack. -/
theorem prodMagNilLaw' : type_of% @TC0SubExp.ArithImpl.prodMagNilLaw_derivable.{u} := by
  classical
  obtain ⟨c, hc⟩ := prodMagNilLaw_realized
  refine ⟨c, ?_⟩
  intro V qs W h1 h2
  exact (hc V qs W h1 h2).derivable

/-- `prodMagWidthLaw_derivable` (`ArithImpl/ProdLawsMulAux.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def prodMagWidthLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → ℕ → ℕ → List (BitSeq V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W W' : ℕ) (Zs : List (BitSeq V))
        (M e : ℕ),
        CRT.IsBasis qs → W ≤ W' → (∀ Y ∈ Zs, BitSeq.Bounded Y W' M e) →
          (prodMagWidthLaw qs W W' Zs).Realized (ρ V qs W W' Zs) (e + 36)
            (c * ((reconParam qs + W' + Zs.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := resHighLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs W W' Zs M e hqs hWW' hZ =>
      ?main⟩
    case main =>
      /-- The horizon of the sizes is $m=N_{\mathbf q}+W'+j$: it bounds the primes of the basis,
      the two widths and the number of factors. -/
      obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W' + Zs.length := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
      obtain ⟨-, -, hmem, -⟩ := reconParam_bounds hpos
      have hRm : reconParam qs ≤ m := by omega
      have hW'm : W' ≤ m := by omega
      have hWm : W ≤ m := by omega
      have hlm : Zs.length ≤ m := by omega
      have hqm : ∀ q ∈ qs, q ≤ m := fun q hq => (hmem q hq).trans hRm
      let H : Set (Sequent V) := {H | H ∈ (prodMagWidthLaw qs W W' Zs).hyps}
      have hZ₀ : ∀ Y ∈ Zs, BitSeq.Bounded Y W M e := fun Y hY =>
        (hZ Y hY).mono hWW' le_rfl le_rfl
      /-- The hypotheses of the law: no factor has a bit in $[W,W')$. -/
      have hz : ∀ Y ∈ Zs, RealizesEach _ H (e + 36) (M + 1) (BitSeq.zeroSeqs Y W W') := fun Y hY =>
        (RealizesEach.zeroSeqs_of_hyps (fun P hP => List.mem_flatMap.2 ⟨Y, hY, hP⟩)
          (fun i _ hi => hZ Y hY i hi)).mono_depth
      /-- For every factor $Y$ and every prime $q$ of the basis the residue indicators of the
      first $W'$ and of the first $W$ bits are equivalent (false high bits). -/
      have hres : ∀ q ∈ qs, ∀ Y ∈ Zs, ∀ a < q, RealizesEach _ H (e + 36) _
          (Formula.iffSeqs (resIs q Y W' a) (resIs q Y W a)) := fun q hq Y hY a ha =>
        RealizesEach.eqSeqs_bit (X := resIs q Y W') (Y := resIs q Y W)
          (((h₁ q Y W W' M e (hpos q hq) hWW' (hZ Y hY)).of_le le_rfl
            (polyBound_mono (n' := 2 * m) (by have := hqm q hq; omega) le_rfl)).apply (r := m)
            (by omega) ((prodMagWidth_length_resHighLaw_hyps q Y W W').trans hW'm) (hz Y hY)) ha
      /-- Congruence of the product of residues modulo $q$ (families of depth $e+4$). -/
      have hprod : ∀ q ∈ qs, ∀ r < q, RealizesEach _ H (e + 36) _
          (Formula.iffSeqs (prodRes q (Zs.map fun Y => resIs q Y W') r)
            (prodRes q (Zs.map fun Y => resIs q Y W) r)) := fun q hq r _ =>
        RealizesEach.prodRes_congr Zs (fun Y => resIs q Y W') (fun Y => resIs q Y W) (m := m)
          (hpos q hq) r (hres q hq)
          (fun Y hY a _ => size_depth_resIs_le (hpos q hq) (hZ Y hY) hW'm (hqm q hq) a)
          (fun Y hY a _ => size_depth_resIs_le (hpos q hq) (hZ₀ Y hY) hWm (hqm q hq) a) hlm
          (hqm q hq) (by omega)
      /-- Congruence of the reconstruction (families of depth $e+10$: depth $e+32$). -/
      have fin : RealizesEach _ H (e + 36) _
          (BitSeq.eqSeqs (prodMagW qs W' Zs) (prodMagW qs W Zs) (reconBits qs)) :=
        RealizesEach.reconSeq_congr qs (m := m) hprod
          (fun q hq r _ => prodMagWidth_prodRes_bdd (hpos q hq) hZ hlm hW'm (hqm q hq) r)
          (fun q hq r _ => prodMagWidth_prodRes_bdd (hpos q hq) hZ₀ hlm hWm (hqm q hq) r) hpos
          hRm (by omega)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagWidthLaw.pack`. -/
def prodMagWidthLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (qs : List ℕ) (W W' : ℕ)
    (Zs : List (BitSeq V)) :
    List (Derivation V) :=
  (prodMagWidthLaw.pack τ).1 V qs W W' Zs

/-- `prodMagWidthLaw_derivable` with the generator named. -/
@[blueprint "uni:prodmagwidthlaw-realized"
  (statement := /-- The statement `prodMagWidthLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagWidthLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W W' : ℕ) (Zs : List (BitSeq V))
      (M e : ℕ),
      CRT.IsBasis qs → W ≤ W' → (∀ Y ∈ Zs, BitSeq.Bounded Y W' M e) →
        (prodMagWidthLaw qs W W' Zs).Realized (prodMagWidthLaw.gen τ V qs W W' Zs) (e + 36)
          (c * ((reconParam qs + W' + Zs.length + 1) * (M + 1)) ^ c) :=
  (prodMagWidthLaw.pack τ).2 hτ

/-- The statement of the library, `prodMagWidthLaw_derivable`, from the pack. -/
theorem prodMagWidthLaw' : type_of% @TC0SubExp.ArithImpl.prodMagWidthLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := prodMagWidthLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V qs W W' Zs M e h1 h2 h3
  exact (hc qs W W' Zs M e h1 h2 h3).derivable

/-- `_root_.TC0SubExp.PTK.Derives.parityCons_decSeq_bxor` (`ArithImpl/ProdLawsMulAux.lean`) with the
derivations named: a pack without a constant. The generator also takes the `Decidable` instances of
`p` and `q`. -/
def _root_.TC0SubExp.PTK.parityCons_decSeq_bxor.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → (p q : Prop) → [Decidable p] →
         [Decidable q] → Derivation V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {a b : Formula V} {p q : Prop} {π₁ π₂ : Derivation V}
        [DecidableEq V] [Decidable p] [Decidable q] {M e d t₁ t₂ : ℕ}
        (_ha : Realizes π₁ hyps d t₁ (decSeq p a)) (_hb : Realizes π₂ hyps d t₂ (decSeq q b))
        (_ba : a.size ≤ M ∧ a.depth ≤ e) (_bb : b.size ≤ M ∧ b.depth ≤ e) (_hd : e + 3 ≤ d),
          Realizes (ρ V a b p q π₁ π₂) hyps d (9 * (t₁ + t₂) + 200 * 9 ^ 6 * (M + 1))
            (decSeq (¬(p ↔ q)) (bxor a b))} :=
  ⟨fun V _ a b p q _ _ π₁ π₂ =>
    decSeqSubst.gen (fun v : Fin 2 => (![decide p, decide q] v = true)) ![a, b]
      (bxor (var 0) (var 1)) ![π₁, π₂], by
    intro V hyps a b p q π₁ π₂ _ _ _ M e d t₁ t₂ ha hb ba bb hd
    have table : ∀ x y : Bool,
        (bxor (var 0) (var 1) : Formula (Fin 2)).eval ![x, y] = xor x y := by decide
    have atoms : ∀ v, (![a, b] v).size ≤ M ∧ (![a, b] v).depth ≤ e :=
      bdd_vecCons ba <| bdd_vecCons bb bdd_vecEmpty
    have key := Realizes.decSeq_subst_bool (ς := ![π₁, π₂]) ![decide p, decide q] ![a, b]
      (bxor (var 0) (var 1)) (t := t₁ + t₂) (N := 9) (k := 3)
      (fun v _ => by
        fin_cases v
        · exact (ha.mono_bounds le_rfl (by omega)).decSeq_congr (by simp)
        · exact (hb.mono_bounds le_rfl (by omega)).decSeq_congr (by simp))
      (fun v _ => atoms v) (by decide) (by omega)
    exact key.decSeq_congr (by
      rw [table]
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq])⟩

/-- The generator of `_root_.TC0SubExp.PTK.parityCons_decSeq_bxor.pack`. -/
def _root_.TC0SubExp.PTK.parityCons_decSeq_bxor.gen (V : Type u) [DecidableEq V] (a b : Formula V)
    (p q : Prop) [Decidable p] [Decidable q] (π₁ π₂ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.parityCons_decSeq_bxor.pack).1 V a b p q π₁ π₂

/-- `_root_.TC0SubExp.PTK.Derives.parityCons_decSeq_bxor` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-paritycons-decseq-bxor-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.parityCons\_decSeq\_bxor` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.parityCons_decSeq_bxor :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {a b : Formula V} {p q : Prop} {π₁ π₂ : Derivation V}
      [DecidableEq V] [Decidable p] [Decidable q] {M e d t₁ t₂ : ℕ}
      (_ha : Realizes π₁ hyps d t₁ (decSeq p a)) (_hb : Realizes π₂ hyps d t₂ (decSeq q b))
      (_ba : a.size ≤ M ∧ a.depth ≤ e) (_bb : b.size ≤ M ∧ b.depth ≤ e) (_hd : e + 3 ≤ d),
        Realizes (_root_.TC0SubExp.PTK.parityCons_decSeq_bxor.gen V a b p q π₁ π₂) hyps d
          (9 * (t₁ + t₂) + 200 * 9 ^ 6 * (M + 1)) (decSeq (¬(p ↔ q)) (bxor a b)) :=
  (_root_.TC0SubExp.PTK.parityCons_decSeq_bxor.pack).2

/-- The statement of the library, `PTK.Derives.parityCons_decSeq_bxor`, from the pack. -/
theorem _root_.TC0SubExp.PTK.parityCons_decSeq_bxor' :
    type_of% @TC0SubExp.PTK.Derives.parityCons_decSeq_bxor.{u} := by
  classical
  intro V hyps a b p q _ _ M e d t₁ t₂ ha hb ba bb hd
  obtain ⟨_, ha'⟩ := ha.exists_realizes
  obtain ⟨_, hb'⟩ := hb.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.parityCons_decSeq_bxor) ha' hb' ba bb hd).derives

/-- `parityCons_case_derivesEach` (`ArithImpl/ProdLawsMulAux.lean`) with the derivations named: a
pack with a constant in front. The generator takes the count `v` and the proposition `p`
(the realizers of the hypotheses depend on them). -/
def parityCons_case.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → List (Formula V) → ℕ → (p : Prop) →
         [Decidable p] → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (A : Formula V)
        (As : List (Formula V)) (v m M e : ℕ) (p : Prop) [Decidable p],
        As.length + 2 ≤ m → A.size ≤ M ∧ A.depth ≤ e → (∀ A' ∈ As, A'.size ≤ M ∧ A'.depth ≤ e) →
        ([] ⟹ [Formula.exact v As]) ∈ hyps → decSeq p A ∈ hyps →
          RealizesEach (ρ V A As v p) hyps (e + 12) (c * ((m + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs (tallyBit (A :: As) 0) (bxor A (tallyBit As 0)))} :=
  ⟨_, fun hτ => by
    obtain ⟨c₂, h₂⟩ := tallyValLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ H A As v m M e p _ hm hA hAs hE hP =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      /-- Both lists have at most $m$ formulas of size $\le M$ and depth $\le e$; their tally
      bits have depth $\le e+4$. -/
      have hℓ : As.length ≤ m := by omega
      have hℓ' : (A :: As).length ≤ m := by
        rw [List.length_cons]
        omega
      have hAA := parityCons_list_bdd hA hAs
      have bL := exactCover_list_bdd hAs hℓ
      have bL' := exactCover_list_bdd hAA hℓ'
      have bE := exactCover_exact_bdd hAs hℓ v
      have bT := tallyVal_tallyBit_bdd hAs hℓ 0
      have bT' := tallyVal_tallyBit_bdd hAA hℓ' 0
      /-- The state: the exact count of $\mathbf A$, hence its two thresholds, and the decided
      formula $A$. -/
      have hEx : Realizes _ H (e + 12) (2 * (m * M) + 4 + 1) ([] ⟹ [Formula.exact v As]) :=
        Realizes.hyp_le hE (by seq_arith) (by seq_arith)
      have hF : Realizes _ H (e + 12) (M + 1) (decSeq p A) :=
        Realizes.hyp_le hP
          (by
            rw [(size_depth_decSeq p A).2]
            omega)
          (by
            rw [(size_depth_decSeq p A).1]
            omega)
      have hcnt := Realizes.count_of_exact hEx bL.1
      /-- The count of $\mathbf A'$: the one copy of the decided formula $A$ adds $[p]$. -/
      have hcnt' := Realizes.count_thr_replicate_decSeq A 1 As hF hcnt.1 hcnt.2 (S := m * M)
        (le_trans (Nat.succ_le_succ bL'.2) (by omega)) bL'.1
      /-- The two tally bits are decided by the counts (the tally of a known count at the
      horizon $1$). -/
      have hT : Realizes _ H (e + 12) _ (decSeq (v.testBit 0 = true) (tallyBit As 0)) :=
        Realizes.count_of_iff_ofNat
          ((((h₂ As v 1 M e hAs).of_le le_rfl
            (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := 2) (by omega)
            (length_tallyValLaw_hyps As v 1)
            (RealizesEach.cons hcnt.1 (RealizesEach.single hcnt.2))).eqSeqs_bit
              (i := 0) (by omega)) (by omega)
      have hT' : Realizes _ H (e + 12) _
          (decSeq ((v + if p then 1 else 0).testBit 0 = true) (tallyBit (A :: As) 0)) :=
        Realizes.count_of_iff_ofNat
          ((((h₂ (A :: As) (v + if p then 1 else 0) 1 M e hAA).of_le le_rfl
            (polyBound_mono (n' := m) (by rw [List.length_cons]; omega) le_rfl)).apply (r := 2)
            (by omega) (length_tallyValLaw_hyps (A :: As) _ 1)
            (RealizesEach.cons hcnt'.1 (RealizesEach.single hcnt'.2))).eqSeqs_bit
              (i := 0) (by omega)) (by omega)
      /-- The exclusive or is decided by evaluation, and the truth values agree (the parity of
      $v+[p]$). -/
      have hX := Realizes.parityCons_decSeq_bxor hF hT (M := M + (m * (2 * (m * M) + 4) + 1))
        (e := e + 4) (bdd_mono hA) (bdd_mono bT) (by omega)
      have fin := RealizesEach.iffSeqs_of_decSeq hT' hX (parityCons_testBit_iff v p)
        (M := 2 * M + 2 * (m * (2 * (m * M) + 4) + 1) + 5) (bdd_mono bT')
        (bdd_mono (parityCons_bxor_bdd hA bT))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `parityCons_case.pack`. -/
def parityCons_case.gen (τ : TautFam) (V : Type u) [DecidableEq V] (A : Formula V)
    (As : List (Formula V)) (v : ℕ) (p : Prop) [Decidable p] :
    List (Derivation V) :=
  (parityCons_case.pack τ).1 V A As v p

/-- `parityCons_case_derivesEach` with the generator named. -/
@[blueprint "uni:paritycons-case-realized"
  (statement := /-- The statement `parityCons\_case\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem parityCons_case_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (A : Formula V)
      (As : List (Formula V)) (v m M e : ℕ) (p : Prop) [Decidable p],
      As.length + 2 ≤ m → A.size ≤ M ∧ A.depth ≤ e → (∀ A' ∈ As, A'.size ≤ M ∧ A'.depth ≤ e) →
      ([] ⟹ [Formula.exact v As]) ∈ hyps → decSeq p A ∈ hyps →
        RealizesEach (parityCons_case.gen τ V A As v p) hyps (e + 12) (c * ((m + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs (tallyBit (A :: As) 0) (bxor A (tallyBit As 0))) :=
  (parityCons_case.pack τ).2 hτ

/-- The statement of the library, `parityCons_case_derivesEach`, from the pack. -/
theorem parityCons_case' : type_of% @TC0SubExp.ArithImpl.parityCons_case_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := parityCons_case_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps A As v m M e p _ h1 h2 h3 h4 h5
  exact (hc hyps A As v m M e p h1 h2 h3 h4 h5).derivesEach

/-- `parityConsLaw_derivable` (`ArithImpl/ProdLawsMulAux.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def parityConsLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → List (Formula V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (A : Formula V) (As : List (Formula V)) (M e : ℕ),
        A.size ≤ M → A.depth ≤ e → (∀ A' ∈ As, A'.size ≤ M ∧ A'.depth ≤ e) →
          (parityConsLaw A As).Realized (ρ V A As) (e + 12) (c * ((As.length + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := exactCoverLaw_realized hτ
    obtain ⟨c₂, h₂⟩ := parityCons_case_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ A As M e hA hAd hAs => ?main⟩
    case main =>
      /-- The horizon of the sizes is the length $m=\ell$ of the list. -/
      obtain ⟨m, hm⟩ : ∃ m, m = As.length := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      let H : Set (Sequent V) := {H | H ∈ (parityConsLaw A As).hyps}
      have bE := fun j => exactCover_exact_bdd hAs hm.ge j
      /-- The cover: some count of $\mathbf A$ is exact. -/
      have cover : Realizes _ H (e + 12) (c₁ * ((m + 1) * (M + 1)) ^ c₁)
          ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As) :=
        ((h₁ As M e hAs).apply_nil rfl).head.mono_bounds (by omega)
          (polyBound_mono hm.ge le_rfl)
      /-- The flat case distinction over the exact count $v$ of $\mathbf A$, and the two cases
      of the formula $A$; each state is the lemma above. -/
      have fin : RealizesEach _ H (e + 12) _
          (Formula.iffSeqs (tallyBit (A :: As) 0) (bxor A (tallyBit As 0))) :=
        RealizesEach.by_cases_range (fun v => Formula.exact v As) cover
          (fun v _ => RealizesEach.by_cases_hyp_le A (M := M)
            (h₂ _ A As v (m + 2) M e True (by omega) ⟨hA, hAd⟩ hAs
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
            (h₂ _ A As v (m + 2) M e False (by omega) ⟨hA, hAd⟩ hAs
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
            ⟨hA, by omega⟩)
          (Nat.succ_pos _) (m := m + 1) (by omega) (fun j _ => (bE j).1)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `parityConsLaw.pack`. -/
def parityConsLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (A : Formula V)
    (As : List (Formula V)) :
    List (Derivation V) :=
  (parityConsLaw.pack τ).1 V A As

/-- `parityConsLaw_derivable` with the generator named. -/
@[blueprint "uni:parityconslaw-realized"
  (statement := /-- The statement `parityConsLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem parityConsLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (A : Formula V) (As : List (Formula V)) (M e : ℕ),
      A.size ≤ M → A.depth ≤ e → (∀ A' ∈ As, A'.size ≤ M ∧ A'.depth ≤ e) →
        (parityConsLaw A As).Realized (parityConsLaw.gen τ V A As) (e + 12)
          (c * ((As.length + 1) * (M + 1)) ^ c) :=
  (parityConsLaw.pack τ).2 hτ

/-- The statement of the library, `parityConsLaw_derivable`, from the pack. -/
theorem parityConsLaw' : type_of% @TC0SubExp.ArithImpl.parityConsLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := parityConsLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V A As M e h1 h2 h3
  exact (hc A As M e h1 h2 h3).derivable

/-- `mulNzLeftLaw_derivable` (`ArithImpl/ProdLawsMulAux.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def mulNzLeftLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x y : Interface V B) (M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          (mulNzLeftLaw x y).Realized (ρ V B x y) (e + 48) (c * ((B + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := umulZeroLeftLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ x y M e hx hy hxd hyd =>
      Law.Realized.of_le ?core le_rfl (hc B M)⟩
    case core =>
      /-- Notation: $N=\bigvee_ix_i$, $N'=\bigvee_i\mathsf{Mul}(x,y)_i$; the block length is
      $b=b(B)$ with $2^b\le2B+2$. -/
      let H : Set (Sequent V) := {H | H ∈ (mulNzLeftLaw x y).hyps}
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
      have hN := size_depth_or_mags x
      have hN' := size_depth_or_mags (mulI x y)
      have bN : (Formula.or x.mags).size ≤ M ∧ (Formula.or x.mags).depth ≤ e + 48 :=
        ⟨by omega, by omega⟩
      /-- Case $\Rightarrow N$: weakening. -/
      have caseT : RealizesEach _ (insert ([] ⟹ [Formula.or x.mags]) H) (e + 48) _
          [[Formula.or (mulI x y).mags] ⟹ [Formula.or x.mags]] :=
        RealizesEach.single ((Realizes.hyp_le (S := [] ⟹ [Formula.or x.mags]) (L := M + 1)
          (Set.mem_insert _ _) (by seq_arith) (by seq_arith)).weaken_le
          (L := mulPkgISize B M + M + 1)
          (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith))
      /-- Case $N\Rightarrow$: every bit of $|x|$ is false, so the unsigned product vanishes
      below $2B$ (zero on the left); these are the magnitude bits of $\mathsf{Mul}(x,y)$, hence
      $N'\Rightarrow$; weakening. -/
      have caseF : RealizesEach _ (insert ([Formula.or x.mags] ⟹ []) H) (e + 48) _
          [[Formula.or (mulI x y).mags] ⟹ [Formula.or x.mags]] :=
        have nu := realizes_zero_of_hyp (hyps := insert ([Formula.or x.mags] ⟹ []) H)
          (Set.mem_insert _ _) bN
        have xz := mulPkg_magSeq_zero_of_or_realizesEach hx hxd (D := e + 48) (by omega) nu 0 B
        have Pz := ((h₁ (sumBlock B) B (magSeq x) (magSeq y) (2 * B) (M + 1) (e + 1) hb1 hb2
            (magSeq_bounded hx hxd B) (magSeq_bounded hy hyd _)).of_le le_rfl
            (polyBound_mono (n' := 5 * B + 2) (by omega) le_rfl)).apply (D := e + 48) (r := B)
            (by omega) (mulAssoc_length_umulZeroLaw_hyps _ _ _ _ _).1 xz
        have N0 := mulPkg_or_mags_zero_realizes hu.1 hu.2 (n := 2 * B) le_rfl (D := e + 48)
          (by omega)
          (RealizesEach.zeroSeqs fun i _ hi =>
            (Pz.zeroSeqs_bit (Nat.zero_le i) hi).zero_congr
              (magSeq_of_lt (mulI x y) hi).symm)
        RealizesEach.single (N0.weaken_le (L := mulPkgISize B M + M + 1) (List.Subset.refl _)
          (List.nil_subset _) (by seq_arith) (by seq_arith))
      have fin := RealizesEach.by_cases_hyp_le (M := M) (Formula.or x.mags) caseT caseF bN
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulNzLeftLaw.pack`. -/
def mulNzLeftLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) :
    List (Derivation V) :=
  (mulNzLeftLaw.pack τ κ).1 V B x y

/-- `mulNzLeftLaw_derivable` with the generator named. -/
@[blueprint "uni:mulnzleftlaw-realized"
  (statement := /-- The statement `mulNzLeftLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulNzLeftLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x y : Interface V B) (M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        (mulNzLeftLaw x y).Realized (mulNzLeftLaw.gen τ κ V B x y) (e + 48)
          (c * ((B + 1) * (M + 1)) ^ c) :=
  (mulNzLeftLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulNzLeftLaw_derivable`, from the pack. -/
theorem mulNzLeftLaw' : type_of% @TC0SubExp.ArithImpl.mulNzLeftLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulNzLeftLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V B x y M e h1 h2 h3 h4
  exact (hc x y M e h1 h2 h3 h4).derivable

end ArithImpl

end TC0SubExp
