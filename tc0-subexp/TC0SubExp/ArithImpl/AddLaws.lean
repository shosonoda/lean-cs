import TC0SubExp.ArithImpl.AddLawsSigned

/-!
# The addition package (the eight laws and the assembly)

Theorem module: the eight derivability fields of `AddPackage` for the template `addTemplate`,
and the package `addPackage : AddPackage` assembled from them and from the proved fields I0, I1
(`TC0SubExp.ArithImpl.AddSem`).

* **Proved here**: the eight laws are *valid* (`addLaws_valid`: consequences of I1 alone, by
  the sanity module); the eight statements `addCanLaw_derivable`, `addPaddingLaw_derivable`,
  `addCommLaw_derivable`, `addAssocLaw_derivable`, `addZeroLaw_derivable`,
  `addNegLaw_derivable`, `addNonnegLaw_derivable`, `addEqZeroLaw_derivable`, as compositions of
  the laws of `AddLawsUnsigned`, `AddLawsOrder`, `AddLawsSigned` (no induction over bit
  positions occurs in this file); `addLaws_derivable` (one constant for the eight laws and the
  size bound); the assembly `addPackage`.
* **Auxiliary lemmas** of kind (ii): the numbers of hypotheses of the laws that are used
  (`length_normRepLaw_hyps`, `length_repUniqueLaw_hyps`, `length_pairAddLaw_hyps`,
  `length_ultZeroLaw_hyps`, `length_partsNonnegLaw_hyps`; those of the unsigned laws are in
  `AddLawsUnsigned`), sizes and depths of operands (`bounded_sumParts`,
  `size_depth_const_zero`, `size_depth_nnSeq`, `size_depth_of_mem_interface_eqSeqs`,
  `size_depth_or_mags`, `size_depth_neg_le`) and the bounds of the atoms of two schemas
  (`addNegParts_atoms`, `addMuxZero_atoms`).

The file has no `sorry`: `addPackage` depends on the standard axioms only.

## Method

Each law is first proved in a **general form**: for arbitrary `B`-interfaces `x`, `y`, `z` of
size `≤ M` and depth `≤ e` over any variables, from an arbitrary set `hyps` of hypotheses,
with depth `e + K` and size `c ((B + 1)(M + 1))^c` (`addI_can_derives`,
`addI_pad_derivesEach`, `addI_comm_derivesEach`, `addI_assoc_derivesEach`,
`addI_zero_derivesEach`, `addI_neg_derivesEach`, `addI_nonneg_derives`,
`addI_eqZero_derivesEach`; the hypotheses of a law, e.g. `Can(x)` or `x^± ⟹`, are derivations
from `hyps` whose sizes `t` enter the bound as `M + t`). The law of the package is the instance
at the formal inputs (size `B + 1`, depth `0`), with `T.addOf x y = addI x y`
(`addOf_eq_addI`). The offsets `K` are `27` (canonical output), `57` (padding,
commutativity), `76` (associativity), `58` (zero), `59` (negative), `32` (O2, O3): all
`≤ addD₀ = 80`.

`addI x y = normI (x⁺ + y⁺) (x⁻ + y⁻) (B + 1)`; padding does not change the parts
(`addI_pad_pad`). The equational laws are obtained from **the engine**
`normI_eq_derivesEach`: a normal form `normI P N W` is equal (`≐`) to every canonical
interface `w'` that represents a pair `(P', N')` (`w'⁺ + N' ≡ₘ w'⁻ + P'`) equivalent to
`(P, N)` (`P + N' ≡ₘ P' + N`), if `P`, `N` vanish from `W` on (`normCanLaw`, `normRepLaw`,
`repUniqueLaw`); `normI_eq_normI_derivesEach` is the case of two normal forms. The sums of the
parts vanish above the widths by `sumParts_high_derivesEach` (`partsHighLaw`, `uaddHighLaw`).
Then:

* padding: both sides are normal forms of the same pair;
* commutativity: unsigned commutativity and congruence;
* associativity: `pairAddLaw`, unsigned associativity, `pairAddLaw`, joined by `pairTransLaw`;
* zero: `x` represents `(x⁺, x⁻)`; the parts of `0` vanish; zero law and congruence;
* negative: `(Neg x)⁺ ≡ x⁻`, `(Neg x)⁻ ≡ x⁺` bit by bit (the schema `addNegPartsLaw`); `0`
  represents `(0⁺, 0⁻)`;
* O2: `x⁻ ≡ 0`, `y⁻ ≡ 0`, hence `x⁻ + y⁻ ≡ 0` and the sign bit is false (`ultZeroLaw`);
* O3: moreover the magnitude bits `mux L (N - P)ᵢ (P - N)ᵢ` are false, hence `P - N ≡ 0`
  (the schema `addMuxZeroLaw`), `P ≡ (P - N) + N ≡ P - N ≡ 0` (`usubAddLaw`, zero law), and
  `x⁺ ≡ 0` (`uaddEqZeroLaw`).

Sizes are never written: the proofs follow the recipe of `TC0SubExp.ArithImpl.LawCalc`. A
proof of a package law ends with `have fin := …; exact fin`: the type of the derivation is
elaborated first and then compared with the goal, which assigns the size function `?g`.

The two engines `normI_eq_derivesEach`, `normI_eq_normI_derivesEach` and
`sumParts_high_derivesEach` are stated for arbitrary widths and an arbitrary horizon: they are
the interface of this file for the next stages (iterated addition).
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula ArithVar PTK

/-! ### Validity of the eight laws (proved) -/

@[blueprint "lem:arith-add-correct-completion"
  (statement := /-- The addition template together with the truth-table templates for the
    other three operations is correct (it satisfies I1). The laws of $\mathsf{Add}$ for these
    templates are the laws for the completion by dummy templates. -/)]
theorem correct_addTemplate :
    (⟨addTemplate, ArithTemplates.table.mul, ArithTemplates.table.sum,
      ArithTemplates.table.prod⟩ : ArithTemplates).Correct where
  val_add B _ σ := val_addTemplate B σ
  isCan_add B _ σ := isCan_addTemplate B σ
  val_mul := ArithTemplates.table_correct.val_mul
  isCan_mul := ArithTemplates.table_correct.isCan_mul
  val_sum := ArithTemplates.table_correct.val_sum
  isCan_sum := ArithTemplates.table_correct.isCan_sum
  val_prod := ArithTemplates.table_correct.val_prod
  isCan_prod := ArithTemplates.table_correct.isCan_prod

@[blueprint "lem:arith-add-laws-valid"
  (statement := /-- \emph{The eight laws of the addition package are valid} for the addition
    template, for every $B\ge1$ (and $B'\ge B$): canonical output, padding, commutativity,
    associativity, zero, negative, O2 and O3. (Consequences of I1.) -/)]
theorem addLaws_valid {B : ℕ} (hB : 1 ≤ B) :
    ((ArithTemplates.ofAdd addTemplate).addCanLaw B).Valid ∧
    (∀ (B' : ℕ) (h : B ≤ B'), ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).Valid) ∧
    ((ArithTemplates.ofAdd addTemplate).addCommLaw B).Valid ∧
    ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).Valid ∧
    ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).Valid ∧
    ((ArithTemplates.ofAdd addTemplate).addNegLaw B).Valid ∧
    ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).Valid ∧
    ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).Valid :=
  ⟨correct_addTemplate.addCanLaw_valid hB,
    fun _ h => correct_addTemplate.addPaddingLaw_valid h hB,
    correct_addTemplate.addCommLaw_valid hB, correct_addTemplate.addAssocLaw_valid hB,
    correct_addTemplate.addZeroLaw_valid hB, correct_addTemplate.addNegLaw_valid hB,
    correct_addTemplate.addNonnegLaw_valid hB, correct_addTemplate.addEqZeroLaw_valid hB⟩

/-! ### (ii) The numbers of hypotheses of the laws that are used -/

section Lengths

variable {V : Type u}

@[blueprint "aux:arithimpl-alaw-length-normrep"
  (statement := /-- The law ``the normal form represents the difference'' at horizon $n$ has
    at most $2n$ hypotheses. -/)]
theorem length_normRepLaw_hyps (P N : BitSeq V) (W n : ℕ) :
    (normRepLaw P N W n).hyps.length ≤ 2 * n := by
  simp only [normRepLaw, List.length_append, BitSeq.length_zeroSeqs]
  omega

@[blueprint "aux:arithimpl-alaw-length-repunique"
  (statement := /-- The law of the uniqueness of representations for interfaces of widths
    $B,B'$ has at most $6(\max(B,B')+1)+2$ hypotheses. -/)]
theorem length_repUniqueLaw_hyps {B B' : ℕ} (w : Interface V B) (w' : Interface V B')
    (P N P' N' : BitSeq V) :
    (repUniqueLaw w w' P N P' N').hyps.length ≤ 6 * (max B B' + 1) + 2 := by
  simp only [repUniqueLaw, List.length_append, List.length_cons, List.length_nil,
    BitSeq.length_eqSeqs]
  generalize max B B' = k
  omega

@[blueprint "aux:arithimpl-alaw-length-pairadd"
  (statement := /-- The law of the addition of equivalent difference pairs at horizon $n$ has
    at most $4n$ hypotheses. -/)]
theorem length_pairAddLaw_hyps (P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' : BitSeq V) (n : ℕ) :
    (pairAddLaw P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n).hyps.length ≤ 4 * n := by
  simp only [pairAddLaw, List.length_append, BitSeq.length_eqSeqs]
  omega

@[blueprint "aux:arithimpl-alaw-length-ultzero"
  (statement := /-- The law ``nothing is below zero'' at horizon $n$ has at most $n$
    hypotheses. -/)]
theorem length_ultZeroLaw_hyps (X Y : BitSeq V) (n : ℕ) :
    (ultZeroLaw X Y n).hyps.length ≤ n := by
  simp only [ultZeroLaw, BitSeq.length_zeroSeqs]
  omega

@[blueprint "aux:arithimpl-alaw-length-partsnonneg"
  (statement := /-- The law of the parts of a nonnegative interface has one hypothesis. -/)]
theorem length_partsNonnegLaw_hyps {B : ℕ} (x : Interface V B) (n : ℕ) :
    (partsNonnegLaw x n).hyps.length ≤ 1 := by
  simp only [partsNonnegLaw, List.length_cons, List.length_nil]
  omega

end Lengths

/-! ### (ii) Bounds for the operands -/

section Bounds

variable {V : Type u}

@[blueprint "aux:arithimpl-alaw-bounded-sumparts"
  (statement := /-- For interfaces $x,y$ (of any widths) of size $\le M$ and depth $\le e$ and
    every $n$: the sums $x^++y^+$ and $x^-+y^-$ of their parts are
    $(n,\ 12\,(2M+3)\,n^2,\ e+9)$-bounded. -/)]
theorem bounded_sumParts {B₁ B₂ : ℕ} {x : Interface V B₁} {y : Interface V B₂} {M e : ℕ}
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) (n : ℕ) :
    BitSeq.Bounded (uadd (posPart x) (posPart y)) n (12 * (2 * M + 3) * n ^ 2) (e + 9) ∧
      BitSeq.Bounded (uadd (negPart x) (negPart y)) n (12 * (2 * M + 3) * n ^ 2) (e + 9) :=
  ⟨bounded_uadd (bounded_parts hx hxd n).1 (bounded_parts hy hyd n).1,
    bounded_uadd (bounded_parts hx hxd n).2 (bounded_parts hy hyd n).2⟩

@[blueprint "aux:arithimpl-alaw-size-depth-const-zero"
  (statement := /-- The constant interface $\underline0$ of width $B$ has size $\le B+1$ and
    depth $\le1$ (its $B+1$ bits are the formula $\bot$). -/)]
theorem size_depth_const_zero (B : ℕ) :
    (Interface.const B 0 : Interface V B).size ≤ B + 1 ∧
      (Interface.const B 0 : Interface V B).depth ≤ 1 := by
  obtain ⟨hs, hm⟩ := const_zero_bits (V := V) B
  refine ⟨?_, ?_⟩
  · rw [Interface.size_eq]
    rw [hs]
    simp only [hm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp only [Formula.size, sizeList_nil]
    omega
  · rw [Interface.depth_le_iff]
    refine ⟨?_, fun i => ?_⟩
    · rw [hs]
      simp only [Formula.depth, depthList_nil]
      omega
    · rw [hm i]
      simp only [Formula.depth, depthList_nil]
      omega

@[blueprint "aux:arithimpl-alaw-size-depth-nnseq"
  (statement := /-- The nonnegativity sequent $x^\pm\Rightarrow$ of an interface $x$ has size
    $\le|x|+1$ and depth $\le\mathrm{dp}(x)$. -/)]
theorem size_depth_nnSeq {B : ℕ} (x : Interface V B) :
    x.nnSeq.size ≤ x.size + 1 ∧ x.nnSeq.depth ≤ x.depth := by
  simp only [Interface.nnSeq, Interface.size, Interface.depth, Interface.bits, Sequent.size_mk,
    Sequent.depth_mk, sizeList_cons, sizeList_nil, depthList_cons, depthList_nil]
  omega

@[blueprint "aux:arithimpl-alaw-size-depth-interface-eqseqs"
  (statement := /-- For interfaces $w,w'$ of size $\le M$ and depth $\le e$: every sequent of
    the equality judgement $w\doteq w'$ has size $\le2M+3$ and depth $\le e+1$. -/)]
theorem size_depth_of_mem_interface_eqSeqs {B B' : ℕ} {w : Interface V B} {w' : Interface V B'}
    {M e : ℕ} (hw : w.size ≤ M) (hw' : w'.size ≤ M) (hwd : w.depth ≤ e) (hwd' : w'.depth ≤ e)
    {S : Sequent V} (hS : S ∈ (w ≐ w')) : S.size ≤ 2 * M + 3 ∧ S.depth ≤ e + 1 := by
  have hs := (size_bits_le w).1
  have hs' := (size_bits_le w').1
  have hd := ((Interface.depth_le_iff w e).1 hwd).1
  have hd' := ((Interface.depth_le_iff w' e).1 hwd').1
  rcases mem_interface_eqSeqs_iff.1 hS with h | h
  · have h' : S = ([w.sign] ⟹ [w'.sign]) ∨ S = ([w'.sign] ⟹ [w.sign]) := by
      simpa [Formula.iffSeqs] using h
    rcases h' with rfl | rfl <;> exact ⟨by seq_arith, by seq_arith⟩
  · obtain ⟨i, hi, h'⟩ := BitSeq.mem_eqSeqs.1 h
    have hm := magSeq_bounded hw hwd (i + 1) i (Nat.lt_succ_self i)
    have hm' := magSeq_bounded hw' hwd' (i + 1) i (Nat.lt_succ_self i)
    rcases h' with rfl | rfl <;> exact ⟨by seq_arith, by seq_arith⟩

@[blueprint "aux:arithimpl-alaw-size-depth-or-mags"
  (statement := /-- The disjunction $\bigvee_{i<B}x_i$ of the magnitude bits of an interface
    $x$ has size $\le|x|$ and depth $\le\mathrm{dp}(x)+1$. -/)]
theorem size_depth_or_mags {B : ℕ} (x : Interface V B) :
    (Formula.or x.mags).size ≤ x.size ∧ (Formula.or x.mags).depth ≤ x.depth + 1 := by
  have hpos := Formula.size_pos x.sign
  simp only [Interface.size, Interface.depth, Interface.bits, size_thr, depth_thr,
    sizeList_cons, depthList_cons]
  constructor
  · omega
  · omega

@[blueprint "aux:arithimpl-alaw-size-depth-neg"
  (statement := /-- The negative $\mathsf{Neg}(x)$ of an interface $x$ has size $\le2|x|+3$
    and depth $\le\mathrm{dp}(x)+2$. -/)]
theorem size_depth_neg_le {B : ℕ} (x : Interface V B) :
    x.neg.size ≤ 2 * x.size + 3 ∧ x.neg.depth ≤ x.depth + 2 := by
  have hs : 0 < x.sign.size := Formula.size_pos x.sign
  simp only [Interface.neg, Interface.size, Interface.depth, Interface.bits, Interface.mags,
    size_thr, size_neg, depth_thr, depth_neg, sizeList_cons, sizeList_nil, depthList_cons,
    depthList_nil]
  omega

end Bounds

/-! ### The engine: a normal form is equal to every canonical interface that represents an
equivalent pair -/

@[blueprint "aux:arithimpl-alaw-engine"
  (statement := /-- \emph{The engine of the equational laws.} There is $c$ such that the
    following holds. Let $P,N$ be $(m,M,e)$-bounded bit sequences, $w=\mathrm{norm}_W(P,N)$,
    $w'$ a $W'$-interface of size $\le M$ and depth $\le e+10$, $P',N'$
    $(m,M,e+10)$-bounded, and $\max(W,W')+1\le m$. If from $\mathcal H$ are derivable, with
    depth $e+48$ and sizes $t_1,\dots,t_4$: the sequents $P_i\Rightarrow$, $N_i\Rightarrow$
    ($W\le i<m$); $\mathrm{Can}(w')$; $w'^++N'\equiv_mw'^-+P'$; and
    $P+N'\equiv_mP'+N$; then each sequent of $w\doteq w'$ is derivable from $\mathcal H$ with
    depth $e+48$ and size $c\,((m+1)(M+t_1+t_2+t_3+t_4+1))^c$. (The normal form is canonical
    and represents $(P,N)$; uniqueness of representations.) -/)]
theorem normI_eq_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {W W' : ℕ} (hyps : Set (Sequent V))
    (P N : BitSeq V) (w' : Interface V W') (P' N' : BitSeq V) (m M e t₁ t₂ t₃ t₄ : ℕ),
    max W W' + 1 ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → w'.size ≤ M →
    w'.depth ≤ e + 10 → BitSeq.Bounded P' m M (e + 10) → BitSeq.Bounded N' m M (e + 10) →
    DerivesEach hyps (e + 48) t₁ (BitSeq.zeroSeqs P W m ++ BitSeq.zeroSeqs N W m) →
    Derives hyps (e + 48) t₂ w'.canSeq →
    DerivesEach hyps (e + 48) t₃
      (BitSeq.eqSeqs (uadd (posPart w') N') (uadd (negPart w') P') m) →
    DerivesEach hyps (e + 48) t₄ (BitSeq.eqSeqs (uadd P N') (uadd P' N) m) →
    DerivesEach hyps (e + 48) (c * ((m + 1) * (M + t₁ + t₂ + t₃ + t₄ + 1)) ^ c)
      (normI P N W ≐ w') := by
  obtain ⟨c₁, h₁⟩ := normCanLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := normRepLaw_derivable_of_le.{u}
  obtain ⟨c₃, h₃⟩ := repUniqueLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V W W'} hyps P N w' P' N' m M e t₁ t₂
    t₃ t₄ hm hP hN hw' hw'd hP' hN' hz hcan hrep heq => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $m$ and in $M_1=M+t_1+t_2+t_3+t_4$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + t₃ + t₄ := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hM : M ≤ M₁ := by omega
    have hW : W ≤ m := by omega
    have hP₁ : BitSeq.Bounded P m M₁ e := hP.mono_bdd
    have hN₁ : BitSeq.Bounded N m M₁ e := hN.mono_bdd
    have hw := size_depth_normI_of_le hW hP₁ hN₁
    /-- Step 1: $w=\mathrm{norm}_W(P,N)$ is canonical. -/
    have canw : Derives hyps (e + 48) _ (normI P N W).canSeq :=
      (((h₁ P N W M₁ e (hP₁.mono hW le_rfl le_rfl) (hN₁.mono hW le_rfl le_rfl)).apply_nil
        rfl).mono_bounds (by omega) (polyBound_mono (n' := m) hW le_rfl)).head
    /-- Step 2: $w$ represents $(P,N)$ modulo $2^m$. -/
    have repw : DerivesEach hyps (e + 48) _
        (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P) m) :=
      (h₂ P N W m m M₁ e hW le_rfl hP₁ hN₁).apply (r := 2 * m) (by omega)
        (length_normRepLaw_hyps P N W m) (hz.mono_bounds le_rfl (by omega : t₁ ≤ M₁))
    /-- Step 3: uniqueness of representations, at the common size bound
    $M_1+30\,(M_1+1)(m+1)^3$ and the depth $e+10$ of $w$. -/
    have key := (h₃ (normI P N W) w' P N P' N' (M₁ + 30 * (M₁ + 1) * (m + 1) ^ 3) (e + 10)
      (hw.1.trans (Nat.le_add_left _ _)) (hw'.trans (hM.trans (Nat.le_add_right _ _))) hw.2 hw'd
      (hP₁.mono hm (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (hN₁.mono hm (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (hP'.mono hm (hM.trans (Nat.le_add_right _ _)) le_rfl)
      (hN'.mono hm (hM.trans (Nat.le_add_right _ _)) le_rfl)).of_le le_rfl
        (polyBound_mono (n' := 2 * m) (by omega) le_rfl)
    exact key.apply (r := 6 * m + 2) (by omega)
      ((length_repUniqueLaw_hyps _ _ _ _ _ _).trans (by omega))
      ((((DerivesEach.cons canw
        (DerivesEach.single (hcan.mono_bounds le_rfl (by omega : t₂ ≤ M₁)))).append
        (repw.eqSeqs_mono hm)).append
        ((hrep.mono_bounds le_rfl (by omega : t₃ ≤ M₁)).eqSeqs_mono hm)).append
        ((heq.mono_bounds le_rfl (by omega : t₄ ≤ M₁)).eqSeqs_mono hm))
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-engine-normi"
  (statement := /-- \emph{The engine for two normal forms.} There is $c$ such that the
    following holds. Let $P,N,P',N'$ be $(m,M,e)$-bounded and $\max(W,W')+1\le m$. If from
    $\mathcal H$ are derivable, with depth $e+48$ and sizes $t_1,t_2,t_3$: the sequents
    $P_i\Rightarrow$, $N_i\Rightarrow$ ($W\le i<m$); $P'_i\Rightarrow$, $N'_i\Rightarrow$
    ($W'\le i<m$); and $P+N'\equiv_mP'+N$; then each sequent of
    $\mathrm{norm}_W(P,N)\doteq\mathrm{norm}_{W'}(P',N')$ is derivable from $\mathcal H$ with
    depth $e+48$ and size $c\,((m+1)(M+t_1+t_2+t_3+1))^c$. -/)]
theorem normI_eq_normI_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {W W' : ℕ}
    (hyps : Set (Sequent V)) (P N P' N' : BitSeq V) (m M e t₁ t₂ t₃ : ℕ), max W W' + 1 ≤ m →
    BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → BitSeq.Bounded P' m M e →
    BitSeq.Bounded N' m M e →
    DerivesEach hyps (e + 48) t₁ (BitSeq.zeroSeqs P W m ++ BitSeq.zeroSeqs N W m) →
    DerivesEach hyps (e + 48) t₂ (BitSeq.zeroSeqs P' W' m ++ BitSeq.zeroSeqs N' W' m) →
    DerivesEach hyps (e + 48) t₃ (BitSeq.eqSeqs (uadd P N') (uadd P' N) m) →
    DerivesEach hyps (e + 48) (c * ((m + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c)
      (normI P N W ≐ normI P' N' W') := by
  obtain ⟨c₁, h₁⟩ := normCanLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := normRepLaw_derivable_of_le.{u}
  obtain ⟨c₃, h₃⟩ := normI_eq_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V W W'} hyps P N P' N' m M e t₁ t₂ t₃
    hm hP hN hP' hN' hz hz' heq => ?main⟩
  case main =>
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + t₃ := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hW' : W' ≤ m := by omega
    have hP₁ : BitSeq.Bounded P m M₁ e := hP.mono_bdd
    have hN₁ : BitSeq.Bounded N m M₁ e := hN.mono_bdd
    have hP'₁ : BitSeq.Bounded P' m M₁ e := hP'.mono_bdd
    have hN'₁ : BitSeq.Bounded N' m M₁ e := hN'.mono_bdd
    have hw' := size_depth_normI_of_le hW' hP'₁ hN'₁
    /-- The second normal form $w'$ is canonical and represents $(P',N')$ modulo $2^m$. -/
    have canw' : Derives hyps (e + 48) _ (normI P' N' W').canSeq :=
      (((h₁ P' N' W' M₁ e (hP'₁.mono hW' le_rfl le_rfl) (hN'₁.mono hW' le_rfl le_rfl)).apply_nil
        rfl).mono_bounds (by omega) (polyBound_mono (n' := m) hW' le_rfl)).head
    have repw' : DerivesEach hyps (e + 48) _
        (BitSeq.eqSeqs (uadd (posPart (normI P' N' W')) N') (uadd (negPart (normI P' N' W')) P')
          m) :=
      (h₂ P' N' W' m m M₁ e hW' le_rfl hP'₁ hN'₁).apply (r := 2 * m) (by omega)
        (length_normRepLaw_hyps P' N' W' m) (hz'.mono_bounds le_rfl (by omega : t₂ ≤ M₁))
    exact h₃ hyps P N (normI P' N' W') P' N' m (M₁ + 30 * (M₁ + 1) * (m + 1) ^ 3) e _ _ _ _ hm
      hP₁.mono_bdd hN₁.mono_bdd (hw'.1.trans (Nat.le_add_left _ _)) hw'.2 hP'₁.mono_bdd
      hN'₁.mono_bdd (hz.mono_bounds le_rfl (by omega : t₁ ≤ M₁)) canw' repw'
      (heq.mono_bounds le_rfl (by omega : t₃ ≤ M₁))
  case hf => poly_bdd

/-! ### The sums of the parts vanish above the widths -/

@[blueprint "aux:arithimpl-alaw-sumparts-high"
  (statement := /-- There is $c$ such that for interfaces $x,y$ of widths $\le W$, size
    $\le M$ and depth $\le e$, every horizon $n$ and every $\mathcal H$: the sequents
    $(x^++y^+)_i\Rightarrow$ and $(x^-+y^-)_i\Rightarrow$, $W<i<n$, are derivable from
    $\mathcal H$ with depth $e+17$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem sumParts_high_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B₁ B₂ : ℕ}
    (hyps : Set (Sequent V)) (x : Interface V B₁) (y : Interface V B₂) (W n M e : ℕ), B₁ ≤ W →
    B₂ ≤ W → x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
    DerivesEach hyps (e + 17) (c * ((n + 1) * (M + 1)) ^ c)
      (BitSeq.zeroSeqs (uadd (posPart x) (posPart y)) (W + 1) n ++
        BitSeq.zeroSeqs (uadd (negPart x) (negPart y)) (W + 1) n) := by
  obtain ⟨c₁, h₁⟩ := partsHighLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := uaddHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B₁ B₂} hyps x y W n M e hB₁ hB₂ hx
    hy hxd hyd => DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    /-- The parts of $x$ and of $y$ vanish from $W$ on (they vanish above the widths). -/
    have px : DerivesEach hyps (e + 17) _
        (BitSeq.zeroSeqs (posPart x) B₁ n ++ BitSeq.zeroSeqs (negPart x) B₁ n) :=
      ((h₁ x n M e hx hxd).apply_nil rfl).mono_depth
    have py : DerivesEach hyps (e + 17) _
        (BitSeq.zeroSeqs (posPart y) B₂ n ++ BitSeq.zeroSeqs (negPart y) B₂ n) :=
      ((h₁ y n M e hy hyd).apply_nil rfl).mono_depth
    have hbx := bounded_parts hx hxd n
    have hby := bounded_parts hy hyd n
    /-- The high bits of the two sums. -/
    have pos : DerivesEach hyps (e + 17) _
        (BitSeq.zeroSeqs (uadd (posPart x) (posPart y)) (W + 1) n ++
          BitSeq.zeroSeqs (carry (posPart x) (posPart y)) (W + 1) (n + 1)) :=
      (h₂ (posPart x) (posPart y) W n (2 * M + 2) (e + 2) hbx.1 hby.1).apply (r := 2 * n)
        (by omega) (length_uaddHighLaw_hyps _ _ _ le_rfl)
        ((px.left.zeroSeqs_mono hB₁ le_rfl).append (py.left.zeroSeqs_mono hB₂ le_rfl))
    have neg : DerivesEach hyps (e + 17) _
        (BitSeq.zeroSeqs (uadd (negPart x) (negPart y)) (W + 1) n ++
          BitSeq.zeroSeqs (carry (negPart x) (negPart y)) (W + 1) (n + 1)) :=
      (h₂ (negPart x) (negPart y) W n (2 * M + 2) (e + 2) hbx.2 hby.2).apply (r := 2 * n)
        (by omega) (length_uaddHighLaw_hyps _ _ _ le_rfl)
        ((px.right.zeroSeqs_mono hB₁ le_rfl).append (py.right.zeroSeqs_mono hB₂ le_rfl))
    exact pos.left.append neg.left
  case hf => poly_bdd

/-! ### The eight laws -/

/-! #### Canonical output -/

@[blueprint "aux:arithimpl-alaw-addi-can"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$: $\mathrm{Can}(\mathsf{Add}(x,y))$ is derivable from
    $\mathcal H$ with depth $e+27$ and size $c\,((B+1)(M+1))^c$. -/)]
theorem addI_can_derives : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
    Derives hyps (e + 27) (c * ((B + 1) * (M + 1)) ^ c) (addI x y).canSeq := by
  obtain ⟨c₁, h₁⟩ := normCanLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y M e hx hy hxd hyd =>
    Derives.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    have hb := bounded_sumParts hx hy hxd hyd (B + 1)
    exact (((h₁ _ _ (B + 1) _ (e + 9) hb.1 hb.2).apply_nil rfl).mono_depth (d' := e + 27)).head
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-addcan-concl"
  (statement := /-- The conclusion of the law ``canonical output'' for the addition template
    is the sequent $\mathrm{Can}(\mathsf{Add}(x,y))$ for the formal inputs $x,y$. -/)]
theorem addCanLaw_concl (B : ℕ) : ((ArithTemplates.ofAdd addTemplate).addCanLaw B).concl =
    [(addI (input 0) (input 1)).canSeq] := by
  rw [← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-add-can-derivable"
  (statement := /-- \emph{I2 for addition (canonical output).} There is $c$ such that for every
    $B\ge1$ the law $\mathrm{Can}(x),\mathrm{Can}(y)\vdash\mathrm{Can}(\mathsf{Add}(x,y))$ for
    the addition template is derivable with depth $d_0=80$ and size $c\,B^c$. -/)]
theorem addCanLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd addTemplate).addCanLaw B).Derivable addD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := addI_can_derives.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The formal inputs have size $B+1$ and depth $0$: depth $27\le d_0$. -/
    have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addCanLaw B).hyps} (input 0)
      (input 1) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 1).2.le
      (depth_size_input 0).1.le (depth_size_input 1).1.le
    have fin := Law.Derivable.of_concl_eq
      ((DerivesEach.single key).mono_depth (d' := addD₀) (by decide)) (addCanLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! #### Padding -/

@[blueprint "aux:arithimpl-alaw-addi-pad-pad"
  (statement := /-- For interfaces $x,y$ of widths $\le W$:
    $\mathsf{Add}(\mathrm{pad}_Wx,\mathrm{pad}_Wy)=\mathrm{norm}_{W+1}(x^++y^+,x^-+y^-)$ as
    formulas (padding does not change the parts). -/)]
theorem addI_pad_pad {V : Type u} {B₁ B₂ W : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (h₁ : B₁ ≤ W) (h₂ : B₂ ≤ W) :
    addI (x.pad h₁) (y.pad h₂) =
      normI (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (W + 1) := by
  rw [addI, posPart_pad, posPart_pad, negPart_pad, negPart_pad]

@[blueprint "aux:arithimpl-alaw-addi-pad"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$, $B\le B'$ and every $\mathcal H$: each sequent of
    $\mathsf{Add}(\mathrm{pad}_{B'}x,\mathrm{pad}_{B'}y)\doteq\mathsf{Add}(x,y)$ is derivable
    from $\mathcal H$ with depth $e+57$ and size $c\,((B'+1)(M+1))^c$. -/)]
theorem addI_pad_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (h : B ≤ B') (M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e →
    y.depth ≤ e →
    DerivesEach hyps (e + 57) (c * ((B' + 1) * (M + 1)) ^ c)
      (addI (x.pad h) (y.pad h) ≐ addI x y) := by
  obtain ⟨c₁, h₁⟩ := sumParts_high_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := normI_eq_normI_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B B'} hyps x y h M e hx hy hxd hyd =>
    DerivesEach.mono_bounds ?core le_rfl (hc B' M)⟩
  case core =>
    /-- Both sides are normal forms of the same pair $(P,N)=(x^++y^+,x^-+y^-)$, at the widths
    $B'+1$ and $B+1$; the horizon is $m=B'+2$, and $P,N$ vanish from $B+1$ on. -/
    have hb := bounded_sumParts hx hy hxd hyd (B' + 2)
    have hz : DerivesEach hyps (e + 9 + 48) _
        (BitSeq.zeroSeqs (uadd (posPart x) (posPart y)) (B + 1) (B' + 2) ++
          BitSeq.zeroSeqs (uadd (negPart x) (negPart y)) (B + 1) (B' + 2)) :=
      (h₁ hyps x y B (B' + 2) M e le_rfl le_rfl hx hy hxd hyd).mono_depth
    have hrefl := (DerivesEach.eqSeqs_refl (hyps := hyps)
      (bounded_uadd hb.1 hb.2)).mono_depth (d' := e + 9 + 48)
    have key := h₂ hyps _ _ _ _ (B' + 2) _ (e + 9) _ _ _ (W := B' + 1) (W' := B + 1) (by omega)
      hb.1 hb.2 hb.1 hb.2 (hz.zeroSeqs_append_mono (by omega) le_rfl) hz hrefl
    have fin : DerivesEach hyps (e + 57) _ (addI (x.pad h) (y.pad h) ≐ addI x y) := (by
      rw [addI_pad_pad]
      exact key.mono_depth)
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-addpadding-concl"
  (statement := /-- The conclusions of the padding law for the addition template are the
    sequents of $\mathsf{Add}(\mathrm{pad}\,x,\mathrm{pad}\,y)\doteq\mathsf{Add}(x,y)$ for the
    formal inputs $x,y$. -/)]
theorem addPaddingLaw_concl (B B' : ℕ) (h : B ≤ B') :
    ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).concl =
      (addI ((input 0).pad h) ((input 1).pad h) ≐ addI (input 0) (input 1)) := by
  rw [← addOf_eq_addI, ← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-add-padding-derivable"
  (statement := /-- \emph{I2 for addition (padding).} There is $c$ such that for all
    $1\le B\le B'$ the law $\vdash\mathsf{Add}_{B'}(\mathrm{pad}\,x,\mathrm{pad}\,y)\doteq
    \mathsf{Add}_B(x,y)$ for the addition template is derivable with depth $d_0$ and size
    $c\,B'^c$. -/)]
theorem addPaddingLaw_derivable : ∃ c : ℕ, ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).Derivable addD₀ (c * B' ^ c) := by
  obtain ⟨c₁, h₁⟩ := addI_pad_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B B' h hB =>
    Law.Derivable.of_le ?core le_rfl (hc B' (hB.trans h))⟩
  case core =>
    /-- The formal inputs have size $B+1\le B'+1$ and depth $0$: depth $57\le d_0$. -/
    have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).hyps}
      (input 0) (input 1) h (B' + 1) 0 ((depth_size_input 0).2.le.trans (by omega))
      ((depth_size_input 1).2.le.trans (by omega)) (depth_size_input 0).1.le
      (depth_size_input 1).1.le
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := addD₀) (by decide))
      (addPaddingLaw_concl B B' h)
    exact fin
  case hg => poly_bdd

/-! #### Commutativity -/

@[blueprint "aux:arithimpl-alaw-addi-comm"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$: each sequent of $\mathsf{Add}(x,y)\doteq\mathsf{Add}(y,x)$
    is derivable from $\mathcal H$ with depth $e+57$ and size $c\,((B+1)(M+1))^c$. -/)]
theorem addI_comm_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
    DerivesEach hyps (e + 57) (c * ((B + 1) * (M + 1)) ^ c) (addI x y ≐ addI y x) := by
  obtain ⟨c₁, h₁⟩ := sumParts_high_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := normI_eq_normI_derivesEach.{u}
  obtain ⟨c₃, h₃⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := uaddCongrLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y M e hx hy hxd hyd =>
    DerivesEach.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- The two sides are the normal forms at width $B+1$ of $(P,N)=(x^++y^+,x^-+y^-)$ and of
    $(P',N')=(y^++x^+,y^-+x^-)$; horizon $m=B+2$. -/
    have hpx := bounded_parts hx hxd (B + 2)
    have hpy := bounded_parts hy hyd (B + 2)
    have hb := bounded_sumParts hx hy hxd hyd (B + 2)
    have hb' := bounded_sumParts hy hx hyd hxd (B + 2)
    have hz := (h₁ hyps x y B (B + 2) M e le_rfl le_rfl hx hy hxd hyd).mono_depth
      (d' := e + 9 + 48)
    have hz' := (h₁ hyps y x B (B + 2) M e le_rfl le_rfl hy hx hyd hxd).mono_depth
      (d' := e + 9 + 48)
    /-- The pairs are equivalent: $P\equiv_mP'$ and $N'\equiv_mN$ by unsigned commutativity,
    hence $P+N'\equiv_mP'+N$ by congruence. -/
    have cp := ((h₃ (posPart x) (posPart y) (B + 2) _ _ hpx.1 hpy.1).apply_nil
      (hyps := hyps) rfl).mono_depth (d' := e + 9 + 48)
    have cn := ((h₃ (negPart y) (negPart x) (B + 2) _ _ hpy.2 hpx.2).apply_nil
      (hyps := hyps) rfl).mono_depth (d' := e + 9 + 48)
    have heq := ((h₄ _ _ _ _ (B + 2) _ _ hb.1 hb'.1 hb'.2 hb.2).apply (r := 4 * (B + 2))
      (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (cp.append cn)).left
    have key := h₂ hyps _ _ _ _ (B + 2) _ (e + 9) _ _ _ (W := B + 1) (W' := B + 1) (by omega)
      hb.1 hb.2 hb'.1 hb'.2 hz hz' heq
    have fin : DerivesEach hyps (e + 57) _ (addI x y ≐ addI y x) := key.mono_depth
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-addcomm-concl"
  (statement := /-- The conclusions of the commutativity law for the addition template are
    the sequents of $\mathsf{Add}(x,y)\doteq\mathsf{Add}(y,x)$ for the formal inputs. -/)]
theorem addCommLaw_concl (B : ℕ) : ((ArithTemplates.ofAdd addTemplate).addCommLaw B).concl =
    (addI (input 0) (input 1) ≐ addI (input 1) (input 0)) := by
  rw [← addOf_eq_addI, ← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-add-comm-derivable"
  (statement := /-- \emph{I3 for addition (commutativity).} There is $c$ such that for every
    $B\ge1$ the law $\vdash\mathsf{Add}(x,y)\doteq\mathsf{Add}(y,x)$ for the addition template
    is derivable with depth $d_0$ and size $c\,B^c$. -/)]
theorem addCommLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd addTemplate).addCommLaw B).Derivable addD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := addI_comm_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addCommLaw B).hyps} (input 0)
      (input 1) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 1).2.le
      (depth_size_input 0).1.le (depth_size_input 1).1.le
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := addD₀) (by decide))
      (addCommLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! #### Associativity -/

@[blueprint "aux:arithimpl-alaw-addi-assoc"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y,z$ of size $\le M$ and
    depth $\le e$ and every $\mathcal H$: each sequent of
    $\mathsf{Add}(\mathsf{Add}(x,y),z)\doteq\mathsf{Add}(x,\mathsf{Add}(y,z))$ (the outer
    additions at width $B+1$, after padding) is derivable from $\mathcal H$ with depth $e+76$
    and size $c\,((B+1)(M+1))^c$. -/)]
theorem addI_assoc_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y z : Interface V B) (M e : ℕ), x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → z.depth ≤ e →
    DerivesEach hyps (e + 76) (c * ((B + 1) * (M + 1)) ^ c)
      (addI ((addI x y).pad (le_max_left (B + 1) B)) (z.pad (le_max_right (B + 1) B)) ≐
        addI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))) := by
  obtain ⟨c₁, h₁⟩ := sumParts_high_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := normI_eq_normI_derivesEach.{u}
  obtain ⟨c₃, h₃⟩ := normRepLaw_derivable_of_le.{u}
  obtain ⟨c₄, h₄⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₅, h₅⟩ := uaddAssocLaw_derivable.{u}
  obtain ⟨c₆, h₆⟩ := uaddCongrLaw_derivable.{u}
  obtain ⟨c₇, h₇⟩ := pairAddLaw_derivable.{u}
  obtain ⟨c₈, h₈⟩ := pairTransLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y z M e hx hy hz hxd hyd
    hzd => DerivesEach.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- Notation: $u=\mathsf{Add}(x,y)$, $v=\mathsf{Add}(y,z)$ (width $B+1$, depth
    $\le e+19$); $P_{xy}=x^++y^+$, $N_{xy}=x^-+y^-$, $P_{yz}=y^++z^+$, $N_{yz}=y^-+z^-$. The
    two sides are the normal forms of $(P,N)=(u^++z^+,u^-+z^-)$ and of
    $(P',N')=(x^++v^+,x^-+v^-)$, at widths equal to $B+2$; the horizon is $m=B+3$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = B + 3 := ⟨_, rfl⟩
    have hBm : B + 1 ≤ m := by omega
    have hpx := bounded_parts hx hxd m
    have hpy := bounded_parts hy hyd m
    have hpz := bounded_parts hz hzd m
    have hbxy := bounded_sumParts hx hy hxd hyd m
    have hbyz := bounded_sumParts hy hz hyd hzd m
    have hu : (addI x y).size ≤ 30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3 ∧
        (addI x y).depth ≤ e + 9 + 10 := size_depth_normI_of_le hBm hbxy.1 hbxy.2
    have hv : (addI y z).size ≤ 30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3 ∧
        (addI y z).depth ≤ e + 9 + 10 := size_depth_normI_of_le hBm hbyz.1 hbyz.2
    have hpu := bounded_parts hu.1 hu.2 m
    have hpv := bounded_parts hv.1 hv.2 m
    /-- Level A (size $\le K$, depth $\le e+21$): the parts of $x,y,z,u,v$ and the four sums
    $P_{xy},N_{xy},P_{yz},N_{yz}$. -/
    obtain ⟨K, hK⟩ : ∃ K, K = (2 * M + 2) + 12 * (2 * M + 3) * m ^ 2 +
        (2 * (30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3) + 2) := ⟨_, rfl⟩
    have axp : BitSeq.Bounded (posPart x) m K (e + 21) := hpx.1.mono_bdd
    have axn : BitSeq.Bounded (negPart x) m K (e + 21) := hpx.2.mono_bdd
    have ayp : BitSeq.Bounded (posPart y) m K (e + 21) := hpy.1.mono_bdd
    have ayn : BitSeq.Bounded (negPart y) m K (e + 21) := hpy.2.mono_bdd
    have azp : BitSeq.Bounded (posPart z) m K (e + 21) := hpz.1.mono_bdd
    have azn : BitSeq.Bounded (negPart z) m K (e + 21) := hpz.2.mono_bdd
    have aPxy : BitSeq.Bounded (uadd (posPart x) (posPart y)) m K (e + 21) := hbxy.1.mono_bdd
    have aNxy : BitSeq.Bounded (uadd (negPart x) (negPart y)) m K (e + 21) := hbxy.2.mono_bdd
    have aPyz : BitSeq.Bounded (uadd (posPart y) (posPart z)) m K (e + 21) := hbyz.1.mono_bdd
    have aNyz : BitSeq.Bounded (uadd (negPart y) (negPart z)) m K (e + 21) := hbyz.2.mono_bdd
    have aup : BitSeq.Bounded (posPart (addI x y)) m K (e + 21) := hpu.1.mono_bdd
    have aun : BitSeq.Bounded (negPart (addI x y)) m K (e + 21) := hpu.2.mono_bdd
    have avp : BitSeq.Bounded (posPart (addI y z)) m K (e + 21) := hpv.1.mono_bdd
    have avn : BitSeq.Bounded (negPart (addI y z)) m K (e + 21) := hpv.2.mono_bdd
    /-- Level B (depth $\le e+28$): the sums of two sequences of level A: $P,N,P',N'$ and
    the intermediate pairs $(P^a,N^a)=(P_{xy}+z^+,N_{xy}+z^-)$,
    $(P^b,N^b)=(x^++P_{yz},x^-+N_{yz})$. -/
    have bP := bounded_uadd aup azp
    have bN := bounded_uadd aun azn
    have bP' := bounded_uadd axp avp
    have bN' := bounded_uadd axn avn
    have bPa := bounded_uadd aPxy azp
    have bNa := bounded_uadd aNxy azn
    have bPb := bounded_uadd axp aPyz
    have bNb := bounded_uadd axn aNyz
    /-- $u$ represents $(P_{xy},N_{xy})$ and $v$ represents $(P_{yz},N_{yz})$ modulo $2^m$:
    $u^++N_{xy}\equiv_mu^-+P_{xy}$, $v^++N_{yz}\equiv_mv^-+P_{yz}$. -/
    have zxy := (h₁ hyps x y B m M e le_rfl le_rfl hx hy hxd hyd).mono_depth
      (d' := e + 21 + 7 + 48)
    have zyz := (h₁ hyps y z B m M e le_rfl le_rfl hy hz hyd hzd).mono_depth
      (d' := e + 21 + 7 + 48)
    have ru := (h₃ _ _ (B + 1) m m K (e + 21) hBm le_rfl aPxy aNxy).apply (r := 2 * m) (by omega)
      (length_normRepLaw_hyps _ _ _ _) zxy
    have rv := (h₃ _ _ (B + 1) m m K (e + 21) hBm le_rfl aPyz aNyz).apply (r := 2 * m) (by omega)
      (length_normRepLaw_hyps _ _ _ _) zyz
    /-- Step 1, $(P,N)\sim(P^a,N^a)$: add the trivial equivalence of $(z^+,z^-)$ with itself
    to $u^++N_{xy}\equiv_mP_{xy}+u^-$. -/
    have c1 := ((h₄ (negPart (addI x y)) (uadd (posPart x) (posPart y)) m K (e + 21) aun
      aPxy).apply_nil (hyps := hyps) rfl).mono_depth (d' := e + 21 + 7 + 48)
    have e1 := ru.eqSeqs_trans c1
    have rz := (DerivesEach.eqSeqs_refl (hyps := hyps) (bounded_uadd azp azn)).mono_depth
      (d' := e + 21 + 7 + 48)
    have st1 := (h₇ (posPart (addI x y)) (negPart (addI x y)) (uadd (posPart x) (posPart y))
      (uadd (negPart x) (negPart y)) (posPart z) (negPart z) (posPart z) (negPart z) m K
      (e + 21) aup aun aPxy aNxy azp azn azp azn).apply (r := 4 * m) (by omega)
      (length_pairAddLaw_hyps _ _ _ _ _ _ _ _ _) (e1.append rz)
    /-- Step 2, $(P^a,N^a)\sim(P^b,N^b)$: unsigned associativity (twice) and congruence. -/
    have asp := ((h₅ (posPart x) (posPart y) (posPart z) m K (e + 21) axp ayp azp).apply_nil
      (hyps := hyps) rfl).mono_depth (d' := e + 21 + 7 + 48)
    have asn := ((h₅ (negPart x) (negPart y) (negPart z) m K (e + 21) axn ayn azn).apply_nil
      (hyps := hyps) rfl).mono_depth (d' := e + 21 + 7 + 48)
    have st2 := ((h₆ _ _ _ _ m _ _ bPa bPb bNb bNa).apply (r := 4 * m) (by omega)
      (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (asp.append asn.eqSeqs_symm)).left
    /-- Step 3, $(P^b,N^b)\sim(P',N')$: add the trivial equivalence of $(x^+,x^-)$ with
    itself to $P_{yz}+v^-\equiv_mv^++N_{yz}$. -/
    have c3 := ((h₄ (uadd (posPart y) (posPart z)) (negPart (addI y z)) m K (e + 21) aPyz
      avn).apply_nil (hyps := hyps) rfl).mono_depth (d' := e + 21 + 7 + 48)
    have e3 := c3.eqSeqs_trans rv.eqSeqs_symm
    have rx := (DerivesEach.eqSeqs_refl (hyps := hyps) (bounded_uadd axp axn)).mono_depth
      (d' := e + 21 + 7 + 48)
    have st3 := (h₇ (posPart x) (negPart x) (posPart x) (negPart x)
      (uadd (posPart y) (posPart z)) (uadd (negPart y) (negPart z)) (posPart (addI y z))
      (negPart (addI y z)) m K (e + 21) axp axn axp axn aPyz aNyz avp avn).apply (r := 4 * m)
      (by omega) (length_pairAddLaw_hyps _ _ _ _ _ _ _ _ _) (rx.append e3)
    /-- Transitivity, twice: $(P,N)\sim(P',N')$, i.e. $P+N'\equiv_mP'+N$. -/
    have t1 := (h₈ _ _ _ _ _ _ m _ _ bP bN bPa bNa bPb bNb).apply (r := 4 * m) (by omega)
      (length_pairTransLaw_hyps _ _ _ _ _ _ _) (st1.append st2)
    have t2 := (h₈ _ _ _ _ _ _ m _ _ bP bN bPb bNb bP' bN').apply (r := 4 * m) (by omega)
      (length_pairTransLaw_hyps _ _ _ _ _ _ _) (t1.append st3)
    /-- $P,N$ and $P',N'$ vanish from $B+2$ on; conclusion by the engine at depth
    $(e+28)+48$. -/
    have zuz := (h₁ hyps (addI x y) z (B + 1) m
      (30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3 + M) (e + 9 + 10) le_rfl
      (Nat.le_succ B) (hu.1.trans (Nat.le_add_right _ _)) (hz.trans (Nat.le_add_left _ _)) hu.2
      (hzd.trans (by omega))).mono_depth (d' := e + 21 + 7 + 48)
    have zxv := (h₁ hyps x (addI y z) (B + 1) m
      (30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3 + M) (e + 9 + 10) (Nat.le_succ B)
      le_rfl (hx.trans (Nat.le_add_left _ _)) (hv.1.trans (Nat.le_add_right _ _))
      (hxd.trans (by omega)) hv.2).mono_depth (d' := e + 21 + 7 + 48)
    have key := h₂ hyps _ _ _ _ m _ (e + 21 + 7) _ _ _ (W := max (B + 1) B + 1)
      (W' := max B (B + 1) + 1) (by omega) bP bN bP' bN'
      (zuz.zeroSeqs_append_mono (by omega) le_rfl)
      (zxv.zeroSeqs_append_mono (by omega) le_rfl) t2
    have fin : DerivesEach hyps (e + 76) _
        (addI ((addI x y).pad (le_max_left (B + 1) B)) (z.pad (le_max_right (B + 1) B)) ≐
          addI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))) := (by
      rw [addI_pad_pad, addI_pad_pad]
      exact key.mono_depth)
    subst hK
    subst hm
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-addassoc-concl"
  (statement := /-- The conclusions of the associativity law for the addition template are
    the sequents of $\mathsf{Add}(\mathrm{pad}\,\mathsf{Add}(x,y),\mathrm{pad}\,z)\doteq
    \mathsf{Add}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Add}(y,z))$ for the formal inputs
    $x,y,z$. -/)]
theorem addAssocLaw_concl (B : ℕ) : ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).concl =
    (addI ((addI (input 0) (input 1)).pad (le_max_left (B + 1) B))
        ((input 2).pad (le_max_right (B + 1) B)) ≐
      addI ((input 0).pad (le_max_left B (B + 1)))
        ((addI (input 1) (input 2)).pad (le_max_right B (B + 1)))) := by
  simp only [ArithTemplates.addAssocLaw, ArithTemplates.addPad, addOf_eq_addI]

@[blueprint "lem:arith-add-assoc-derivable"
  (statement := /-- \emph{I3 for addition (associativity).} There is $c$ such that for every
    $B\ge1$ the law $\vdash\mathsf{Add}(\mathsf{Add}(x,y),z)\doteq
    \mathsf{Add}(x,\mathsf{Add}(y,z))$ for the addition template is derivable with depth $d_0$
    and size $c\,B^c$. -/)]
theorem addAssocLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).Derivable addD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := addI_assoc_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The formal inputs have size $B+1$ and depth $0$: depth $76\le d_0$. -/
    have hin₀ := depth_size_input (m := 3) (B := B) 0
    have hin₁ := depth_size_input (m := 3) (B := B) 1
    have hin₂ := depth_size_input (m := 3) (B := B) 2
    have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).hyps} (input 0)
      (input 1) (input 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le hin₁.1.le hin₂.1.le
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := addD₀) (by decide))
      (addAssocLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! #### Zero -/

section ConstZero

variable {V : Type u}

@[blueprint "aux:arithimpl-alaw-magseq-const-zero"
  (statement := /-- Every bit of the magnitude sequence of the constant interface
    $\underline0$ is the formula $\bot$. -/)]
theorem magSeq_const_zero (B i : ℕ) :
    magSeq (Interface.const B 0 : Interface V B) i = Formula.bot := by
  by_cases hi : i < B
  · rw [magSeq_of_lt _ hi]
    exact (const_zero_bits B).2 ⟨i, hi⟩
  · exact magSeq_of_le _ (not_lt.1 hi)

@[blueprint "aux:arithimpl-alaw-parts-const-zero"
  (statement := /-- The parts of the constant interface $\underline0$ do not depend on its
    width: they are the parts of $\underline0$ of width $0$ (every bit of $\underline0^+$ is
    $\neg\bot\wedge\bot$, every bit of $\underline0^-$ is $\bot\wedge\bot$). -/)]
theorem parts_const_zero (B : ℕ) :
    posPart (Interface.const B 0 : Interface V B) =
        posPart (Interface.const 0 0 : Interface V 0) ∧
      negPart (Interface.const B 0 : Interface V B) =
        negPart (Interface.const 0 0 : Interface V 0) := by
  have hp : ∀ W i : ℕ, posPart (Interface.const W 0 : Interface V W) i =
      Formula.and [neg Formula.bot, Formula.bot] := fun W i => by
    change Formula.and [neg (Interface.const W 0 : Interface V W).sign, magSeq _ i] = _
    rw [magSeq_const_zero, (const_zero_bits W).1]
  have hn : ∀ W i : ℕ, negPart (Interface.const W 0 : Interface V W) i =
      Formula.and [Formula.bot, Formula.bot] := fun W i => by
    change Formula.and [(Interface.const W 0 : Interface V W).sign, magSeq _ i] = _
    rw [magSeq_const_zero, (const_zero_bits W).1]
  exact ⟨funext fun i => (hp B i).trans (hp 0 i).symm,
    funext fun i => (hn B i).trans (hn 0 i).symm⟩

end ConstZero

@[blueprint "aux:arithimpl-alaw-const-zero-parts"
  (statement := /-- There is $c$ such that for every width $B$, every $n$ and every
    $\mathcal H$: the sequents $\underline0^+_i\Rightarrow$ and $\underline0^-_i\Rightarrow$,
    $i<n$, are derivable from $\mathcal H$ with depth $11$ and size $c\,(2(n+1))^c$. -/)]
theorem constZero_parts_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (B n : ℕ), DerivesEach hyps 11 (c * ((n + 1) * (1 + 1)) ^ c)
      (BitSeq.zeroSeqs (posPart (Interface.const B 0 : Interface V B)) 0 n ++
        BitSeq.zeroSeqs (negPart (Interface.const B 0 : Interface V B)) 0 n) := by
  obtain ⟨c, hc⟩ := partsHighLaw_derivable.{u}
  refine ⟨c, fun {V} hyps B n => ?_⟩
  have h0 := size_depth_const_zero (V := V) 0
  rw [(parts_const_zero B).1, (parts_const_zero B).2]
  exact (hc (Interface.const 0 0 : Interface V 0) n 1 1 h0.1 h0.2).apply_nil rfl

@[blueprint "aux:arithimpl-alaw-const-zero-can"
  (statement := /-- The canonicality sequent $\bot\Rightarrow\bot,\dots,\bot$ of the constant
    interface $\underline0$ of width $W$ is derivable with depth $1$ and size $W+4$ (the
    initial sequent $\bot\Rightarrow$, weakened). -/)]
theorem const_zero_can_derives {V : Type u} {hyps : Set (Sequent V)} (W : ℕ) :
    Derives hyps 1 (W + 4) (Interface.const W 0 : Interface V W).canSeq := by
  have h := size_depth_const_zero (V := V) W
  have h' := size_depth_canSeq_le (x := (Interface.const W 0 : Interface V W)) le_rfl le_rfl
  have e : (Interface.const W 0 : Interface V W).canSeq =
      ([Formula.bot] ⟹ (Interface.const W 0 : Interface V W).mags) := by
    rw [Interface.canSeq, (const_zero_bits W).1]
  rw [e] at h' ⊢
  exact (Derives.bot_nil.weaken_le (L := W + 2) (List.Subset.refl _) (List.nil_subset _)
    (by omega) (by omega)).mono_bounds le_rfl (by omega)

@[blueprint "aux:arithimpl-alaw-addi-zero"
  (statement := /-- There is $c$ such that for a $B$-interface $x$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$ from which $\mathrm{Can}(x)$ is derivable with depth $e+58$
    and size $t$: each sequent of $\mathsf{Add}(x,\underline0)\doteq x$ is derivable from
    $\mathcal H$ with depth $e+58$ and size $c\,((B+1)(M+t+1))^c$. -/)]
theorem addI_zero_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x : Interface V B) (M e t : ℕ), x.size ≤ M → x.depth ≤ e →
    Derives hyps (e + 58) t x.canSeq →
    DerivesEach hyps (e + 58) (c * ((B + 1) * (M + t + 1)) ^ c)
      (addI x (Interface.const B 0) ≐ x) := by
  obtain ⟨c₁, h₁⟩ := sumParts_high_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := normI_eq_derivesEach.{u}
  obtain ⟨c₃, h₃⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := uaddCongrLaw_derivable.{u}
  obtain ⟨c₅, h₅⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₆, h₆⟩ := constZero_parts_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x M e t hx hxd hcan => ?main⟩
  case main =>
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc B M₁)
    /-- Notation: $o=\underline0$ of width $B$; $x$ and $o$ have size $\le M_1+B+1$ and depth
    $\le e+1$. The left side is the normal form at width $B+1$ of
    $(P,N)=(x^++o^+,x^-+o^-)$, the right side $x$ represents $(x^+,x^-)$; horizon $m=B+2$;
    $K$ is a common size bound of all operands. -/
    have ho := size_depth_const_zero (V := V) B
    have hx₂ : x.size ≤ M₁ + B + 1 := by omega
    have ho₂ : (Interface.const B 0 : Interface V B).size ≤ M₁ + B + 1 := by omega
    have hxd₂ : x.depth ≤ e + 1 := by omega
    have hod₂ : (Interface.const B 0 : Interface V B).depth ≤ e + 1 := by omega
    have hpx := bounded_parts hx₂ hxd₂ (B + 2)
    have hpo := bounded_parts ho₂ hod₂ (B + 2)
    have hb := bounded_sumParts hx₂ ho₂ hxd₂ hod₂ (B + 2)
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (2 * (M₁ + B + 1) + 3) * (B + 2) ^ 2 +
        (2 * (M₁ + B + 1) + 2) := ⟨_, rfl⟩
    have bP : BitSeq.Bounded (uadd (posPart x) (posPart (Interface.const B 0))) (B + 2) K
        (e + 1 + 9) := hb.1.mono_bdd
    have bN : BitSeq.Bounded (uadd (negPart x) (negPart (Interface.const B 0))) (B + 2) K
        (e + 1 + 9) := hb.2.mono_bdd
    have bxp : BitSeq.Bounded (posPart x) (B + 2) K (e + 1 + 9) := hpx.1.mono_bdd
    have bxn : BitSeq.Bounded (negPart x) (B + 2) K (e + 1 + 9) := hpx.2.mono_bdd
    /-- $P,N$ vanish from $B+1$ on; the parts of $o$ vanish. -/
    have hz := (h₁ hyps x (Interface.const B 0) B (B + 2) (M₁ + B + 1) (e + 1) le_rfl le_rfl hx₂
      ho₂ hxd₂ hod₂).mono_depth (d' := e + 1 + 9 + 48)
    have hzo := (h₆ hyps B (B + 2)).mono_depth (d' := e + 1 + 9 + 48)
    /-- $x^++o^+\equiv_mx^+$ and $x^-+o^-\equiv_mx^-$ (zero law). -/
    have zp := ((h₅ (posPart x) (posPart (Interface.const B 0)) (B + 2) _ _ hpx.1 hpo.1).apply
      (r := B + 2) (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl) hzo.left).left
    have zn := ((h₅ (negPart x) (negPart (Interface.const B 0)) (B + 2) _ _ hpx.2 hpo.2).apply
      (r := B + 2) (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl) hzo.right).left
    /-- The pairs are equivalent: $(x^++o^+)+x^-\equiv_mx^++x^-\equiv_mx^++(x^-+o^-)$
    (congruence, twice). -/
    have rp := (DerivesEach.eqSeqs_refl (hyps := hyps) bxp).mono_depth (d' := e + 1 + 9 + 48)
    have rn := (DerivesEach.eqSeqs_refl (hyps := hyps) bxn).mono_depth (d' := e + 1 + 9 + 48)
    have sa := ((h₄ _ _ _ _ (B + 2) _ _ bP bxp bxn bxn).apply (r := 4 * (B + 2)) (by omega)
      (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (zp.append rn)).left
    have sb := ((h₄ _ _ _ _ (B + 2) _ _ bxp bxp bxn bN).apply (r := 4 * (B + 2)) (by omega)
      (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (rp.append zn.eqSeqs_symm)).left
    have heq := sa.eqSeqs_trans sb
    /-- $x$ represents $(x^+,x^-)$: commutativity. -/
    have hrep := ((h₃ (posPart x) (negPart x) (B + 2) _ _ bxp bxn).apply_nil
      (hyps := hyps) rfl).mono_depth (d' := e + 1 + 9 + 48)
    have key := h₂ hyps _ _ x (posPart x) (negPart x) (B + 2) K (e + 1 + 9) _ _ _ _
      (W := B + 1) (by omega) bP bN (by omega) (by omega) bxp.mono_bdd bxn.mono_bdd hz
      (hcan.mono_bounds (by omega) (by omega : t ≤ M₁)) hrep heq
    have fin : DerivesEach hyps (e + 58) _ (addI x (Interface.const B 0) ≐ x) :=
      key.mono_depth
    subst hK
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-mem-canseqs"
  (statement := /-- The canonicality sequent of the $t$-th formal input is one of the
    canonicality sequents of the $m$ formal inputs. -/)]
theorem mem_canSeqs {m B : ℕ} (t : Fin m) :
    (input t : Interface (ArithVar m B) B).canSeq ∈ canSeqs m B := by
  simp [canSeqs, List.mem_ofFn]

@[blueprint "aux:arithimpl-alaw-addzero-concl"
  (statement := /-- The conclusions of the zero law for the addition template are the
    sequents of $\mathsf{Add}(x,\underline0)\doteq x$ for the formal input $x$. -/)]
theorem addZeroLaw_concl (B : ℕ) : ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).concl =
    (addI (input 0) (Interface.const B 0) ≐ input 0) := by
  rw [← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-add-zero-derivable"
  (statement := /-- \emph{I3 for addition (zero).} There is $c$ such that for every $B\ge1$
    the law $\mathrm{Can}(x)\vdash\mathsf{Add}(x,\underline0)\doteq x$ for the addition
    template is derivable with depth $d_0$ and size $c\,B^c$. -/)]
theorem addZeroLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).Derivable addD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := addI_zero_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- $\mathrm{Can}(x)$ is a hypothesis of the law (size $B+2$); depth $58\le d_0$. -/
    have hsd := size_depth_canSeq_le (x := (input 0 : Interface (ArithVar 1 B) B)) le_rfl le_rfl
    have hin := depth_size_input (m := 1) (B := B) 0
    have hcan : Derives {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).hyps}
        (0 + 58) (B + 2) (input 0 : Interface (ArithVar 1 B) B).canSeq :=
      Derives.hyp_le (mem_canSeqs 0) (by omega) (by omega)
    have key := h₁ _ (input 0) (B + 1) 0 (B + 2) hin.2.le hin.1.le hcan
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := addD₀) (by decide))
      (addZeroLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! #### Negative -/

section NegParts

variable {V : Type u}

/-- The parts of the negative: with `t := ¬s ∧ o` for the sign bit of `Neg x` (`s` the sign bit
of `x`, `o` the disjunction of its magnitude bits) and a magnitude bit `m` with `m ⟹ o`:
`¬t ∧ m ⟺ s ∧ m` and `t ∧ m ⟺ ¬s ∧ m`. -/
@[blueprint "aux:arithimpl-alaw-negpartslaw"
  (statement := /-- The law $(m\Rightarrow o)\vdash
    \neg(\neg s\wedge o)\wedge m\Leftrightarrow s\wedge m,\
    (\neg s\wedge o)\wedge m\Leftrightarrow\neg s\wedge m$ over three formulas: the positive
    part of $\mathsf{Neg}(x)$ is the negative part of $x$, and conversely, bit by bit. -/)]
def addNegPartsLaw (s m o : Formula V) : Law V where
  hyps := [[m] ⟹ [o]]
  concl := Formula.iffSeqs (Formula.and [neg (Formula.and [neg s, o]), m]) (Formula.and [s, m]) ++
    Formula.iffSeqs (Formula.and [Formula.and [neg s, o], m]) (Formula.and [neg s, m])

@[blueprint "aux:arithimpl-alaw-negpartslaw-valid"
  (statement := /-- The law of the parts of the negative is valid over three atoms. -/)]
theorem addNegPartsLaw_valid : (addNegPartsLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-alaw-negpartslaw-subst"
  (statement := /-- The law of the parts of the negative at the formulas $s,m,o$ is the
    instance of the abstract law. -/)]
theorem addNegPartsLaw_subst (s m o : Formula V) :
    (addNegPartsLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![s, m, o] =
      addNegPartsLaw s m o := rfl

@[blueprint "aux:arithimpl-alaw-negparts-atoms"
  (statement := /-- For an interface $x$ of size $\le M$ and depth $\le e$ and every $i$: the
    three formulas $x^\pm$, $|x|_i$, $\bigvee_jx_j$ have size $\le M+1$ and depth
    $\le e+1$. -/)]
theorem addNegParts_atoms {B : ℕ} {x : Interface V B} {M e : ℕ} (hM : x.size ≤ M)
    (he : x.depth ≤ e) (i : ℕ) :
    ∀ v, (![x.sign, magSeq x i, Formula.or x.mags] v).size ≤ M + 1 ∧
      (![x.sign, magSeq x i, Formula.or x.mags] v).depth ≤ e + 1 :=
  bdd_vecCons (bdd_mono ⟨(size_bits_le x).1.trans hM,
      ((Interface.depth_le_iff x e).1 he).1⟩) <|
    bdd_vecCons (magSeq_bounded hM he (i + 1) i (Nat.lt_succ_self i)) <|
    bdd_vecCons (bdd_mono (size_depth_or_mags x)) bdd_vecEmpty

@[blueprint "aux:arithimpl-alaw-magseq-or"
  (statement := /-- For an interface $x$ of size $\le M$ and depth $\le e$ and every $i$:
    the sequent $|x|_i\Rightarrow\bigvee_jx_j$ is derivable with depth $e+1$ and size $6M+4$
    (disjunction introduction below the width, $\bot\Rightarrow$ above it). -/)]
theorem magSeq_or_derives {hyps : Set (Sequent V)} {B : ℕ} {x : Interface V B} {M e : ℕ}
    (hM : x.size ≤ M) (he : x.depth ≤ e) (i : ℕ) :
    Derives hyps (e + 1) (6 * M + 4) ([magSeq x i] ⟹ [Formula.or x.mags]) := by
  have ho := size_depth_or_mags x
  by_cases h : i < B
  · rw [magSeq_of_lt x h]
    exact (Derives.or_intro_le (As := x.mags) (N := M) (List.mem_ofFn.2 ⟨⟨i, h⟩, rfl⟩)
      (by omega) (by omega)).mono_bounds le_rfl (by omega)
  · rw [magSeq_of_le x (not_lt.1 h)]
    have h1 : (Formula.or x.mags).size ≤ M := ho.1.trans hM
    have h2 : (Formula.or x.mags).depth ≤ e + 1 := by omega
    clear ho
    generalize Formula.or x.mags = O at h1 h2 ⊢
    exact ((Derives.bot_nil.mono_depth (d' := e + 1)).weaken_le (L := M + 2)
      (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)).mono_bounds le_rfl
      (by omega)

end NegParts

@[blueprint "aux:arithimpl-alaw-addi-neg"
  (statement := /-- There is $c$ such that for a $B$-interface $x$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$: each sequent of
    $\mathsf{Add}(x,\mathsf{Neg}\,x)\doteq\underline0$ is derivable from $\mathcal H$ with
    depth $e+59$ and size $c\,((B+1)(M+1))^c$. -/)]
theorem addI_neg_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x : Interface V B) (M e : ℕ), x.size ≤ M → x.depth ≤ e →
    DerivesEach hyps (e + 59) (c * ((B + 1) * (M + 1)) ^ c)
      (addI x x.neg ≐ Interface.const (B + 1) 0) := by
  obtain ⟨c₁, h₁⟩ := sumParts_high_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := normI_eq_derivesEach.{u}
  obtain ⟨c₃, h₃⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := uaddCongrLaw_derivable.{u}
  obtain ⟨c₅, h₅⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₆, h₆⟩ := constZero_parts_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x M e hx hxd =>
    DerivesEach.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- Notation: $y=\mathsf{Neg}\,x$ (size $\le2M+3$, depth $\le e+2$), $o=\underline0$ of
    width $B+1$. The left side is the normal form at width $B+1$ of
    $(P,N)=(x^++y^+,x^-+y^-)$ (depth $\le e+11$), the right side $o$ represents
    $(o^+,o^-)$; horizon $m=B+2$; $K$ is a common size bound of all operands. -/
    have hny := size_depth_neg_le x
    have ho := size_depth_const_zero (V := V) (B + 1)
    have hx₂ : x.size ≤ 2 * M + 3 := by omega
    have hy₂ : x.neg.size ≤ 2 * M + 3 := by omega
    have hxd₂ : x.depth ≤ e + 2 := by omega
    have hyd₂ : x.neg.depth ≤ e + 2 := by omega
    have hod₂ : (Interface.const (B + 1) 0 : Interface V (B + 1)).depth ≤ e + 2 := by omega
    have hpx := bounded_parts hx₂ hxd₂ (B + 2)
    have hpy := bounded_parts hy₂ hyd₂ (B + 2)
    have hpo := bounded_parts ho.1 hod₂ (B + 2)
    have hb := bounded_sumParts hx₂ hy₂ hxd₂ hyd₂ (B + 2)
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (2 * (2 * M + 3) + 3) * (B + 2) ^ 2 +
        (2 * (2 * M + 3) + 2) + (2 * (B + 1 + 1) + 2) := ⟨_, rfl⟩
    have bP : BitSeq.Bounded (uadd (posPart x) (posPart x.neg)) (B + 2) K (e + 2 + 9) :=
      hb.1.mono_bdd
    have bN : BitSeq.Bounded (uadd (negPart x) (negPart x.neg)) (B + 2) K (e + 2 + 9) :=
      hb.2.mono_bdd
    have bop : BitSeq.Bounded (posPart (Interface.const (B + 1) 0 : Interface V (B + 1)))
        (B + 2) K (e + 2 + 9) := hpo.1.mono_bdd
    have bon : BitSeq.Bounded (negPart (Interface.const (B + 1) 0 : Interface V (B + 1)))
        (B + 2) K (e + 2 + 9) := hpo.2.mono_bdd
    /-- $P,N$ vanish from $B+1$ on; the parts of $o$ vanish. -/
    have hz := (h₁ hyps x x.neg B (B + 2) (2 * M + 3) (e + 2) le_rfl le_rfl hx₂ hy₂ hxd₂
      hyd₂).mono_depth (d' := e + 2 + 9 + 48)
    have hzo := (h₆ hyps (B + 1) (B + 2)).mono_depth (d' := e + 2 + 9 + 48)
    /-- Bit by bit: $y^+_i\Leftrightarrow x^-_i$ and $y^-_i\Leftrightarrow x^+_i$, from
    $|x|_i\Rightarrow\bigvee_jx_j$. -/
    have hbit : ∀ i, DerivesEach hyps (e + 2 + 9 + 48) _
        (Formula.iffSeqs (posPart x.neg i) (negPart x i) ++
          Formula.iffSeqs (negPart x.neg i) (posPart x i)) := fun i =>
      Law.step_of_abstract _ addNegPartsLaw_valid (k := 6) (by decide) _
        (addNegPartsLaw_subst x.sign (magSeq x i) (Formula.or x.mags)) (addNegParts_atoms hx hxd i)
        (by omega) (DerivesEach.single (magSeq_or_derives hx hxd i).mono_depth)
    have yp : DerivesEach hyps (e + 2 + 9 + 48) _
        (BitSeq.eqSeqs (posPart x.neg) (negPart x) (B + 2)) :=
      DerivesEach.eqSeqs fun i _ => (hbit i).left
    have yn : DerivesEach hyps (e + 2 + 9 + 48) _
        (BitSeq.eqSeqs (negPart x.neg) (posPart x) (B + 2)) :=
      DerivesEach.eqSeqs fun i _ => (hbit i).right
    /-- $P=x^++y^+\equiv_mx^++x^-\equiv_mx^-+x^+\equiv_mx^-+y^-=N$ (congruence,
    commutativity, congruence). -/
    have rp := (DerivesEach.eqSeqs_refl (hyps := hyps) hpx.1).mono_depth
      (d' := e + 2 + 9 + 48)
    have rn := (DerivesEach.eqSeqs_refl (hyps := hyps) hpx.2).mono_depth
      (d' := e + 2 + 9 + 48)
    have s1 := ((h₄ _ _ _ _ (B + 2) _ _ hpx.1 hpx.1 hpy.1 hpx.2).apply (r := 4 * (B + 2))
      (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (rp.append yp)).left
    have s2 := ((h₃ (posPart x) (negPart x) (B + 2) _ _ hpx.1 hpx.2).apply_nil
      (hyps := hyps) rfl).mono_depth (d' := e + 2 + 9 + 48)
    have s3 := ((h₄ _ _ _ _ (B + 2) _ _ hpx.2 hpx.2 hpx.1 hpy.2).apply (r := 4 * (B + 2))
      (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (rn.append yn.eqSeqs_symm)).left
    have hPN := (s1.eqSeqs_trans s2).eqSeqs_trans s3
    /-- The pairs are equivalent: $P+o^-\equiv_mP\equiv_mN\equiv_mN+o^+\equiv_mo^++N$ (zero
    law twice, commutativity). -/
    have a1 := ((h₅ _ _ (B + 2) K (e + 2 + 9) bP bon).apply (r := B + 2) (by omega)
      (length_uaddZeroLaw_hyps _ _ le_rfl) hzo.right).left
    have a2 := ((h₅ _ _ (B + 2) K (e + 2 + 9) bN bop).apply (r := B + 2) (by omega)
      (length_uaddZeroLaw_hyps _ _ le_rfl) hzo.left).left
    have a3 := ((h₃ _ _ (B + 2) K (e + 2 + 9) bop bN).apply_nil (hyps := hyps) rfl).mono_depth
      (d' := e + 2 + 9 + 48)
    have heq := (a1.eqSeqs_trans hPN).eqSeqs_trans
      (a2.eqSeqs_symm.eqSeqs_trans a3.eqSeqs_symm)
    /-- $o$ is canonical and represents $(o^+,o^-)$ (commutativity). -/
    have hrep := ((h₃ _ _ (B + 2) K (e + 2 + 9) bop bon).apply_nil (hyps := hyps)
      rfl).mono_depth (d' := e + 2 + 9 + 48)
    have hcan := (const_zero_can_derives (V := V) (hyps := hyps) (B + 1)).mono_depth
      (d' := e + 2 + 9 + 48)
    have key := h₂ hyps _ _ (Interface.const (B + 1) 0 : Interface V (B + 1)) _ _ (B + 2) K
      (e + 2 + 9) _ _ _ _ (W := B + 1) (by omega) bP bN (by omega) (by omega) bop.mono_bdd
      bon.mono_bdd hz hcan hrep heq
    have fin : DerivesEach hyps (e + 59) _ (addI x x.neg ≐ Interface.const (B + 1) 0) :=
      key.mono_depth
    subst hK
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-addneg-concl"
  (statement := /-- The conclusions of the law of the negative for the addition template are
    the sequents of $\mathsf{Add}(x,\mathsf{Neg}\,x)\doteq\underline0$ for the formal input
    $x$. -/)]
theorem addNegLaw_concl (B : ℕ) : ((ArithTemplates.ofAdd addTemplate).addNegLaw B).concl =
    (addI (input 0) (input 0).neg ≐ Interface.const (B + 1) 0) := by
  rw [← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-add-neg-derivable"
  (statement := /-- \emph{I3 for addition (negative).} There is $c$ such that for every
    $B\ge1$ the law $\mathrm{Can}(x)\vdash\mathsf{Add}(x,\mathsf{Neg}\,x)\doteq\underline0$ for
    the addition template is derivable with depth $d_0$ and size $c\,B^c$. -/)]
theorem addNegLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd addTemplate).addNegLaw B).Derivable addD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := addI_neg_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    have hin := depth_size_input (m := 1) (B := B) 0
    have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addNegLaw B).hyps} (input 0)
      (B + 1) 0 hin.2.le hin.1.le
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := addD₀) (by decide))
      (addNegLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! #### The order laws O2 and O3 -/

@[blueprint "aux:arithimpl-alaw-addi-nonneg-aux"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$ from which $x^\pm\Rightarrow$ and $y^\pm\Rightarrow$ are
    derivable (depth $e+32$, sizes $t_1,t_2$): the sequents $(x^-+y^-)_i\Rightarrow$,
    $i<B+1$, and $\mathsf{Add}(x,y)^\pm\Rightarrow$ are derivable from $\mathcal H$ with depth
    $e+32$ and size $c\,((B+1)(M+t_1+t_2+1))^c$. -/)]
theorem addI_nonneg_aux : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (M e t₁ t₂ : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → Derives hyps (e + 32) t₁ x.nnSeq → Derives hyps (e + 32) t₂ y.nnSeq →
    DerivesEach hyps (e + 32) (c * ((B + 1) * (M + t₁ + t₂ + 1)) ^ c)
      (BitSeq.zeroSeqs (uadd (negPart x) (negPart y)) 0 (B + 1) ++ [(addI x y).nnSeq]) := by
  obtain ⟨c₁, h₁⟩ := partsNonnegLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := ultZeroLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y M e t₁ t₂ hx hy hxd hyd
    hnx hny => ?main⟩
  case main =>
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc B M₁)
    have hx₁ : x.size ≤ M₁ := by omega
    have hy₁ : y.size ≤ M₁ := by omega
    have hpx := bounded_parts hx₁ hxd (B + 1)
    have hpy := bounded_parts hy₁ hyd (B + 1)
    have hb := bounded_sumParts hx₁ hy₁ hxd hyd (B + 1)
    /-- $x^-\equiv_{B+1}\underline0$ and $y^-\equiv_{B+1}\underline0$ (the parts of a
    nonnegative interface). -/
    have zx := ((h₁ x (B + 1) M₁ e hx₁ hxd).apply (r := 1) (by omega)
      (length_partsNonnegLaw_hyps x (B + 1))
      (DerivesEach.single (hnx.mono_bounds le_rfl (by omega : t₁ ≤ M₁)))).right
    have zy := ((h₁ y (B + 1) M₁ e hy₁ hyd).apply (r := 1) (by omega)
      (length_partsNonnegLaw_hyps y (B + 1))
      (DerivesEach.single (hny.mono_bounds le_rfl (by omega : t₂ ≤ M₁)))).right
    /-- $N=x^-+y^-\equiv_{B+1}x^-$ (zero law), hence $N\equiv_{B+1}\underline0$. -/
    have zN := (((h₂ (negPart x) (negPart y) (B + 1) _ _ hpx.2 hpy.2).apply (r := B + 1)
      (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl) zy).left).zeroSeqs_of_eqSeqs_zeroSeqs zx
    /-- Nothing is below zero: the sign bit $P<_{B+1}N$ of $\mathsf{Add}(x,y)$ is false. -/
    have hL := (h₃ (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (B + 1) _ _
      hb.1 hb.2).apply (r := B + 1) (by omega) (length_ultZeroLaw_hyps _ _ _) zN
    have fin := zN.append hL
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-addi-nonneg"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$ from which $x^\pm\Rightarrow$ and $y^\pm\Rightarrow$ are
    derivable (depth $e+32$, sizes $t_1,t_2$): $\mathsf{Add}(x,y)^\pm\Rightarrow$ is derivable
    from $\mathcal H$ with depth $e+32$ and size $c\,((B+1)(M+t_1+t_2+1))^c$. -/)]
theorem addI_nonneg_derives : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (M e t₁ t₂ : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → Derives hyps (e + 32) t₁ x.nnSeq → Derives hyps (e + 32) t₂ y.nnSeq →
    Derives hyps (e + 32) (c * ((B + 1) * (M + t₁ + t₂ + 1)) ^ c) (addI x y).nnSeq := by
  obtain ⟨c, hc⟩ := addI_nonneg_aux.{u}
  exact ⟨c, fun hyps x y M e t₁ t₂ hx hy hxd hyd h₁ h₂ =>
    (hc hyps x y M e t₁ t₂ hx hy hxd hyd h₁ h₂).right.head⟩

@[blueprint "aux:arithimpl-alaw-addnonneg-concl"
  (statement := /-- The conclusion of the law O2 for the addition template is the sequent
    $\mathsf{Add}(x,y)^\pm\Rightarrow$ for the formal inputs $x,y$. -/)]
theorem addNonnegLaw_concl (B : ℕ) :
    ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).concl =
      [(addI (input 0) (input 1)).nnSeq] := by
  rw [← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-add-nonneg-derivable"
  (statement := /-- \emph{I3 for addition (O2).} There is $c$ such that for every $B\ge1$ the
    law $\mathrm{nn}(x),\mathrm{nn}(y)\vdash\mathrm{nn}(\mathsf{Add}(x,y))$ for the addition
    template is derivable with depth $d_0$ and size $c\,B^c$. -/)]
theorem addNonnegLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).Derivable addD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := addI_nonneg_derives.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The sequents $x^\pm\Rightarrow$, $y^\pm\Rightarrow$ are hypotheses of the law (size
    $\le B+2$); depth $32\le d_0$. -/
    have hin₀ := depth_size_input (m := 2) (B := B) 0
    have hin₁ := depth_size_input (m := 2) (B := B) 1
    have hs₀ := size_depth_nnSeq (input 0 : Interface (ArithVar 2 B) B)
    have hs₁ := size_depth_nnSeq (input 1 : Interface (ArithVar 2 B) B)
    have hn₀ : Derives {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).hyps}
        (0 + 32) (B + 2) (input 0 : Interface (ArithVar 2 B) B).nnSeq :=
      Derives.hyp_le (by simp [ArithTemplates.addNonnegLaw]) (by omega) (by omega)
    have hn₁ : Derives {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).hyps}
        (0 + 32) (B + 2) (input 1 : Interface (ArithVar 2 B) B).nnSeq :=
      Derives.hyp_le (by simp [ArithTemplates.addNonnegLaw]) (by omega) (by omega)
    have key := h₁ _ (input 0) (input 1) (B + 1) 0 _ _ hin₀.2.le hin₁.2.le hin₀.1.le hin₁.1.le
      hn₀ hn₁
    have fin := Law.Derivable.of_concl_eq
      ((DerivesEach.single key).mono_depth (d' := addD₀) (by decide)) (addNonnegLaw_concl B)
    exact fin
  case hg => poly_bdd

section MuxZero

variable {V : Type u}

/-- If the selector is false and the selection is false, the second alternative is false:
`(l ⟹), (mux l d e' ⟹) ⊢ (e' ⟹)`. -/
@[blueprint "aux:arithimpl-alaw-muxzerolaw"
  (statement := /-- The law $(l\Rightarrow),\ (\mathrm{mux}(l;d,e')\Rightarrow)\vdash
    (e'\Rightarrow)$ over three formulas. -/)]
def addMuxZeroLaw (l d e' : Formula V) : Law V where
  hyps := [[l] ⟹ [], [mux l d e'] ⟹ []]
  concl := [[e'] ⟹ []]

@[blueprint "aux:arithimpl-alaw-muxzerolaw-valid"
  (statement := /-- The law of the false selection is valid over three atoms. -/)]
theorem addMuxZeroLaw_valid : (addMuxZeroLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-alaw-muxzerolaw-subst"
  (statement := /-- The law of the false selection at the formulas $l,d,e'$ is the instance
    of the abstract law. -/)]
theorem addMuxZeroLaw_subst (l d e' : Formula V) :
    (addMuxZeroLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![l, d, e'] =
      addMuxZeroLaw l d e' := rfl

@[blueprint "aux:arithimpl-alaw-muxzero-atoms"
  (statement := /-- For $(n,M,e)$-bounded $P,N$ and $i<n$: the three formulas $P<_nN$,
    $(N-P)_i$, $(P-N)_i$ have size $\le\mathrm{carrySize}(n,M+1)+12\,(M+1)\,n^2$ and depth
    $\le e+8$. -/)]
theorem addMuxZero_atoms {P N : BitSeq V} {n M e i : ℕ} (hP : BitSeq.Bounded P n M e)
    (hN : BitSeq.Bounded N n M e) (hi : i < n) :
    ∀ v, (![ult P N n, usub N P i, usub P N i] v).size ≤
        carrySize n (M + 1) + 12 * (M + 1) * n ^ 2 ∧
      (![ult P N n, usub N P i, usub P N i] v).depth ≤ e + 8 := by
  have hb := size_depth_borrow_le hP hN (le_refl n)
  have hNP := bounded_usub hN hP i hi
  have hPN := bounded_usub hP hN i hi
  change ∀ v, (![borrow P N n, usub N P i, usub P N i] v).size ≤
        carrySize n (M + 1) + 12 * (M + 1) * n ^ 2 ∧
      (![borrow P N n, usub N P i, usub P N i] v).depth ≤ e + 8
  exact bdd_vecCons (bdd_mono hb) <| bdd_vecCons (bdd_mono hNP) <|
    bdd_vecCons (bdd_mono hPN) bdd_vecEmpty

end MuxZero

@[blueprint "aux:arithimpl-alaw-addi-eqzero"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$ from which $x^\pm\Rightarrow$, $y^\pm\Rightarrow$ and the
    sequents of $\mathsf{Add}(x,y)\doteq\underline0$ are derivable (depth $e+32$, sizes
    $t_1,t_2,t_3$): each sequent of $x\doteq\underline0$ is derivable from $\mathcal H$ with
    depth $e+32$ and size $c\,((B+1)(M+t_1+t_2+t_3+1))^c$. -/)]
theorem addI_eqZero_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (M e t₁ t₂ t₃ : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → Derives hyps (e + 32) t₁ x.nnSeq → Derives hyps (e + 32) t₂ y.nnSeq →
    DerivesEach hyps (e + 32) t₃ (addI x y ≐ Interface.const (B + 1) 0) →
    DerivesEach hyps (e + 32) (c * ((B + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c)
      (x ≐ Interface.const B 0) := by
  obtain ⟨c₁, h₁⟩ := addI_nonneg_aux.{u}
  obtain ⟨c₂, h₂⟩ := usubAddLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := uaddEqZeroLaw_derivable.{u}
  obtain ⟨c₅, h₅⟩ := partsHighLaw_derivable.{u}
  obtain ⟨c₆, h₆⟩ := partsNonnegLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y M e t₁ t₂ t₃ hx hy hxd
    hyd hnx hny hw => ?main⟩
  case main =>
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + t₃ := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc B M₁)
    /-- Notation: $P=x^++y^+$, $N=x^-+y^-$, $L=(P<_{B+1}N)$; $\mathsf{Add}(x,y)$ has the sign
    bit $L$ and the magnitude bits $\mathrm{mux}(L;(N-P)_i,(P-N)_i)$. -/
    have hx₁ : x.size ≤ M₁ := by omega
    have hy₁ : y.size ≤ M₁ := by omega
    have hnx₁ := hnx.mono_bounds le_rfl (by omega : t₁ ≤ M₁)
    have hny₁ := hny.mono_bounds le_rfl (by omega : t₂ ≤ M₁)
    have hw₁ := (hw.mono_bounds le_rfl (by omega : t₃ ≤ M₁)).of_interface_eqSeqs.2
    have hpx := bounded_parts hx₁ hxd (B + 1)
    have hpy := bounded_parts hy₁ hyd (B + 1)
    have hb := bounded_sumParts hx₁ hy₁ hxd hyd (B + 1)
    /-- Step 1: $N\equiv_{B+1}\underline0$ and $L\Rightarrow$ (as for O2). -/
    have ha := h₁ hyps x y M₁ e _ _ hx₁ hy₁ hxd hyd hnx₁ hny₁
    have zN := ha.left
    have hL := ha.right.head
    /-- Step 2: the magnitude bits of $\mathsf{Add}(x,y)$ are false (hypothesis, and
    $\bot\Rightarrow$); with $L\Rightarrow$: $(P-N)_i\Rightarrow$ for $i<B+1$. -/
    have mwz : ∀ i (hi : i < B + 1), Derives hyps (e + 32) _
        ([mux (ult (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (B + 1))
          (usub (uadd (negPart x) (negPart y)) (uadd (posPart x) (posPart y)) i)
          (usub (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) i)] ⟹ []) :=
      fun i hi => by
        have h := (hw₁.eqSeqs_bit (i := i) (by omega)).iff_mp
        rw [magSeq_const_zero, magSeq_of_lt _ hi] at h
        exact h.cut_append_le (Γ₁ := [_]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
          Derives.bot_nil.mono_depth
    have hE : DerivesEach hyps (e + 32) _
        (BitSeq.zeroSeqs (usub (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y))) 0
          (B + 1)) :=
      DerivesEach.zeroSeqs fun i _ hi =>
        (Law.step_of_abstract _ addMuxZeroLaw_valid (k := 5) (by decide) _
          (addMuxZeroLaw_subst _ _ _) (addMuxZero_atoms hb.1 hb.2 hi) (by omega)
          (DerivesEach.cons hL (DerivesEach.single (mwz i hi)))).head
    /-- Step 3: $P\equiv_{B+1}(P-N)+N\equiv_{B+1}P-N$ (subtraction and the zero law), hence
    $P\equiv_{B+1}\underline0$. -/
    have ua := ((h₂ (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (B + 1) _ _
      hb.1 hb.2).apply_nil (hyps := hyps) rfl).left.mono_depth (d' := e + 32)
    have hbs := bounded_usub hb.1 hb.2
    have uz := ((h₃ (usub (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)))
      (uadd (negPart x) (negPart y)) (B + 1)
      (12 * (2 * M₁ + 3) * (B + 1) ^ 2 +
        12 * (12 * (2 * M₁ + 3) * (B + 1) ^ 2 + 1) * (B + 1) ^ 2)
      (e + 9 + 8) hbs.mono_bdd hb.2.mono_bdd).apply (r := B + 1) (by omega)
      (length_uaddZeroLaw_hyps _ _ le_rfl) zN).left
    have zP := (ua.eqSeqs_symm.eqSeqs_trans uz).zeroSeqs_of_eqSeqs_zeroSeqs hE
    /-- Step 4: a zero sum of two numbers below $2^B$: $x^+\equiv_B\underline0$; with
    $x^+\equiv_B|x|$: the magnitude bits of $x$ are false. -/
    have hxB := (((h₅ x (B + 1) M₁ e hx₁ hxd).apply_nil (hyps := hyps) rfl).left.zeroSeqs_bit
      le_rfl (Nat.lt_succ_self B)).mono_depth (d' := e + 32)
    have hyB := (((h₅ y (B + 1) M₁ e hy₁ hyd).apply_nil (hyps := hyps) rfl).left.zeroSeqs_bit
      le_rfl (Nat.lt_succ_self B)).mono_depth (d' := e + 32)
    have zxp := (h₄ (posPart x) (posPart y) B _ _ hpx.1 hpy.1).apply (r := B + 3) (by omega)
      (length_uaddEqZeroLaw_hyps _ _ _)
      (zP.append (DerivesEach.cons hxB (DerivesEach.single hyB)))
    have zm := (((h₆ x B M₁ e hx₁ hxd).apply (r := 1) (by omega)
      (length_partsNonnegLaw_hyps x B) (DerivesEach.single hnx₁)).left.eqSeqs_symm
      ).zeroSeqs_of_eqSeqs_zeroSeqs zxp
    /-- Step 5: the sequents of $x\doteq\underline0$: both sides of every equivalence are
    false. -/
    have hbm := magSeq_bounded hx₁ hxd B
    have hsx := (size_bits_le x).1
    have hdx := ((Interface.depth_le_iff x e).1 hxd).1
    have hsign : DerivesEach hyps (e + 32) _
        (Formula.iffSeqs x.sign (Interface.const B 0 : Interface V B).sign) := (by
      rw [(const_zero_bits B).1]
      exact DerivesEach.iffSeqs_of_false (M := M₁ + 1) hnx₁ Derives.bot_nil.mono_depth
        ⟨by omega, by omega⟩ ⟨by simp, by simp⟩)
    have hmag : DerivesEach hyps (e + 32) _
        (BitSeq.eqSeqs (magSeq x) (magSeq (Interface.const B 0 : Interface V B)) (max B B)) :=
      DerivesEach.eqSeqs fun i hi => by
        have hi' : i < B := by omega
        have hbi := hbm i hi'
        rw [magSeq_const_zero]
        exact DerivesEach.iffSeqs_of_false (M := M₁ + 1) (zm.zeroSeqs_bit (Nat.zero_le i) hi')
          Derives.bot_nil.mono_depth ⟨hbi.1, by omega⟩ ⟨by simp, by simp⟩
    have fin := hsign.interface_eqSeqs hmag
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-alaw-addeqzero-hyps"
  (statement := /-- The hypotheses of the law O3 for the addition template are the
    canonicality sequents, $x^\pm\Rightarrow$, $y^\pm\Rightarrow$ and the sequents of
    $\mathsf{Add}(x,y)\doteq\underline0$ for the formal inputs $x,y$. -/)]
theorem addEqZeroLaw_hyps (B : ℕ) : ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).hyps =
    canSeqs 2 B ++ [(input 0).nnSeq, (input 1).nnSeq] ++
      (addI (input 0) (input 1) ≐ Interface.const (B + 1) 0) := by
  rw [← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-add-eqzero-derivable"
  (statement := /-- \emph{I3 for addition (O3).} There is $c$ such that for every $B\ge1$ the
    law $\mathrm{nn}(x),\mathrm{nn}(y),\mathsf{Add}(x,y)\doteq\underline0\vdash
    x\doteq\underline0$ for the addition template is derivable with depth $d_0$ and size
    $c\,B^c$. -/)]
theorem addEqZeroLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).Derivable addD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := addI_eqZero_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The hypotheses of the law: $x^\pm\Rightarrow$, $y^\pm\Rightarrow$ (size $\le B+2$)
    and the sequents of $\mathsf{Add}(x,y)\doteq\underline0$ (size $\le2K+3$ and depth
    $\le20$, where $K$ bounds the sizes of $\mathsf{Add}(x,y)$ and of $\underline0$); depth
    $32\le d_0$. -/
    have hH : ∀ P, P ∈ canSeqs 2 B ++ [(input 0).nnSeq, (input 1).nnSeq] ++
        (addI (input 0) (input 1) ≐ Interface.const (B + 1) 0) →
        P ∈ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).hyps} := fun P hP => by
      rw [addEqZeroLaw_hyps]
      exact hP
    have hin₀ := depth_size_input (m := 2) (B := B) 0
    have hin₁ := depth_size_input (m := 2) (B := B) 1
    have hs₀ := size_depth_nnSeq (input 0 : Interface (ArithVar 2 B) B)
    have hs₁ := size_depth_nnSeq (input 1 : Interface (ArithVar 2 B) B)
    have hn₀ : Derives {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).hyps}
        (0 + 32) (B + 2) (input 0 : Interface (ArithVar 2 B) B).nnSeq :=
      Derives.hyp_le (hH _ (by simp)) (by omega) (by omega)
    have hn₁ : Derives {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).hyps}
        (0 + 32) (B + 2) (input 1 : Interface (ArithVar 2 B) B).nnSeq :=
      Derives.hyp_le (hH _ (by simp)) (by omega) (by omega)
    have hb := bounded_sumParts hin₀.2.le hin₁.2.le hin₀.1.le hin₁.1.le (B + 1)
    have hw := size_depth_normI_of_le (le_refl (B + 1)) hb.1 hb.2
    have ho := size_depth_const_zero (V := ArithVar 2 B) (B + 1)
    have hsd := fun S hS => size_depth_of_mem_interface_eqSeqs
      (w := addI (input 0 : Interface (ArithVar 2 B) B) (input 1))
      (w' := (Interface.const (B + 1) 0 : Interface (ArithVar 2 B) (B + 1)))
      (M := 30 * (12 * (2 * (B + 1) + 3) * (B + 1) ^ 2 + 1) * (B + 1 + 1) ^ 3 + (B + 1 + 1))
      (e := 0 + 9 + 10) (S := S) (hw.1.trans (Nat.le_add_right _ _))
      (ho.1.trans (Nat.le_add_left _ _)) hw.2 (ho.2.trans (by omega)) hS
    have hweq := DerivesEach.of_hyps (d := 0 + 32)
      (fun S hS => hH S (List.mem_append_right _ hS)) (fun S hS => (hsd S hS).2.trans (by omega))
      (fun S hS => (hsd S hS).1)
    have key := h₁ _ (input 0) (input 1) (B + 1) 0 _ _ _ hin₀.2.le hin₁.2.le hin₀.1.le hin₁.1.le
      hn₀ hn₁ hweq
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := addD₀) (by decide)) rfl
    exact fin
  case hg => poly_bdd

/-! ### The assembly -/

@[blueprint "lem:arith-add-laws-derivable"
  (statement := /-- \emph{One constant for the addition package.} There is $c\ge444690$ such
    that for all $1\le B\le B'$ the eight laws of the addition template are derivable with
    depth $d_0=80$ and size $c\,B^c$ ($c\,B'^c$ for the padding law). (From the eight
    statements above, by the monotonicity $c\,B^c\le c'\,B^{c'}$ for $c\le c'$.) -/)]
theorem addLaws_derivable : ∃ c : ℕ, 444690 ≤ c ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addCanLaw B).Derivable addD₀ (c * B ^ c)) ∧
    (∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).Derivable addD₀
        (c * B' ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addCommLaw B).Derivable addD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).Derivable addD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).Derivable addD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addNegLaw B).Derivable addD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).Derivable addD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).Derivable addD₀ (c * B ^ c)) := by
  obtain ⟨c₁, h₁⟩ := addCanLaw_derivable
  obtain ⟨c₂, h₂⟩ := addPaddingLaw_derivable
  obtain ⟨c₃, h₃⟩ := addCommLaw_derivable
  obtain ⟨c₄, h₄⟩ := addAssocLaw_derivable
  obtain ⟨c₅, h₅⟩ := addZeroLaw_derivable
  obtain ⟨c₆, h₆⟩ := addNegLaw_derivable
  obtain ⟨c₇, h₇⟩ := addNonnegLaw_derivable
  obtain ⟨c₈, h₈⟩ := addEqZeroLaw_derivable
  refine ⟨444690 + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact fun B hB => (h₁ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B B' h hB =>
      (h₂ B B' h hB).of_le le_rfl (ArithParts.bound_mono (by omega) (hB.trans h))
  · exact fun B hB => (h₃ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₄ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₅ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₆ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₇ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₈ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)

/-- The addition package of the carry-lookahead template `addTemplate`, with the depth constant
`addD₀ = 80`. Its fields I0 and I1 are proved in `AddSem`; its eight derivability fields are
the statements of this file. -/
@[blueprint "def:arith-add-package"
  (statement := /-- The \emph{addition package} of the carry-lookahead template
    $\mathsf{Add}_B=\mathrm{norm}_{B+1}(x^++y^+,x^-+y^-)$: depth constant $d_0=80$, a size
    constant $c_0\ge444690$, I0 ($\mathrm{dp}\le19$, size $\le444690\,B^5$) and I1 proved, and
    the eight laws of I2--I3 from the statements of this module. -/)]
noncomputable def addPackage : AddPackage where
  add := addTemplate
  d₀ := addD₀
  c₀ := Classical.choose addLaws_derivable
  depth_add_le := fun B _ => (depth_addTemplate_le B).trans (by decide)
  size_add_le := fun B hB =>
    (size_addTemplate_le_of_pos hB).trans
      (Nat.mul_le_mul (Classical.choose_spec addLaws_derivable).1
        (Nat.pow_le_pow_right hB
          ((by decide : 5 ≤ 444690).trans (Classical.choose_spec addLaws_derivable).1)))
  val_add := fun B _ σ => val_addTemplate B σ
  isCan_add := fun B _ σ => isCan_addTemplate B σ
  addCanLaw_derivable := (Classical.choose_spec addLaws_derivable).2.1
  addPaddingLaw_derivable := (Classical.choose_spec addLaws_derivable).2.2.1
  addCommLaw_derivable := (Classical.choose_spec addLaws_derivable).2.2.2.1
  addAssocLaw_derivable := (Classical.choose_spec addLaws_derivable).2.2.2.2.1
  addZeroLaw_derivable := (Classical.choose_spec addLaws_derivable).2.2.2.2.2.1
  addNegLaw_derivable := (Classical.choose_spec addLaws_derivable).2.2.2.2.2.2.1
  addNonnegLaw_derivable := (Classical.choose_spec addLaws_derivable).2.2.2.2.2.2.2.1
  addEqZeroLaw_derivable := (Classical.choose_spec addLaws_derivable).2.2.2.2.2.2.2.2

@[blueprint "lem:arith-add-package-add"
  (statement := /-- The template of the constructed addition package is the computable
    family $\mathsf{Add}_B$ of the definition module (by definition). -/)]
theorem addPackage_add : addPackage.add = addTemplate := rfl

end ArithImpl

end TC0SubExp
