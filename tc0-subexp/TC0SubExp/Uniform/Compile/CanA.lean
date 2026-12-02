import TC0SubExp.Uniform.Compile.Laws
import TC0SubExp.Uniform.Compile.Enc
import TC0SubExp.Uniform.Pilot.FinFamily
import TC0SubExp.Uniform.Pilot.FlatTools
import TC0SubExp.Uniform.Pilot.ProofRest
import TC0SubExp.Uniform.CertFO.Back

/-!
# The canonical encodings of the compile layer as packs, part A (stage U4, part Q2)

The twin of `TC0SubExp/Cert/Compile/Can.lean`: every statement of that file that produces a PTK
derivation, in the order of the file, as a pack (`X.pack`), its generator (`X.gen`), the realized
statement (`Realizes.x`) and the library statement recovered (an `example` of the type
`type_of% @lib`). The conventions are those of `Uniform/Compile/Equality.lean`. The
certificates are in `CanCert.lean`.

Forms:
* Section 2 (laws): the instance of a law and its chained forms over `ArithVar m B` are
  `Law.Realized.assign`, `assign_chain_append`, `assign_chain` (generators over a type that
  depends on the data, not certified); the certified forms are the erased ones of part P2a
  (`Law.Realized.assign_chain_erase`, generator `eraseChain.gen`);
* the canonicality laws of the package are stated over `A : ArithPackageGen` and use the erased
  generator fields (`A.sumCanGen`, …) through `assign_chain_erase`; the family of operands is
  read through `finExt`, the default formula of the decoding is the sign bit of the operand
  `0` (`⊥` for `m = 0`, which needs `1 ≤ e`: the hypothesis `m = 0 → 1 ≤ e`);
* the recursion over expressions is a generator on first-order expressions `FExpr V` defined by
  recursion on a depth bound `k` (`Can.canGen A k`), with the encodings at depth `k` for the
  templates of `A` (`encNT`); the leaves use the flat tautology generator on the variables of
  the table without repetitions (`nubL`), for full tables.
-/

namespace TC0SubExp

universe u v

open Formula Cert ArithImpl

/-! ## 2. The instance of a law at given interfaces -/

namespace PTK

variable {V : Type u}

/-- Pack of `PTK.Derives.chain_fin`. -/
@[blueprint "uni:can-chain-fin-pack"
  (statement := /-- \emph{Lemma chaining for a family indexed by $\mathrm{Fin}\,m$, as a
    generator.} If $\sigma_i$ realizes $\mathsf{PTK}[d,t_i]\vdash_{\mathcal H}P_i$ for
    $i<m$ and $\pi$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H\cup\{P_0,\dots,P_{m-1}\}}S$,
    then $\sigma_0\cdots\sigma_{m-1}\pi$ realizes
    $\mathsf{PTK}[d,\ \sum_it_i+s]\vdash_{\mathcal H}S$. -/)]
def chainFin.pack (m : ℕ) (σ : ℕ → Derivation V) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ} {S : Sequent V}
      (P : Fin m → Sequent V) {t : Fin m → ℕ}, (∀ i : Fin m, Realizes (σ i) hyps d (t i) (P i)) →
      Realizes π (hyps ∪ Set.range P) d s S → Realizes ρ hyps d (∑ i, t i + s) S} :=
  ⟨(List.range m).flatMap σ ++ π, fun {hyps d s S} P t hP h => by
    have hfl : (List.range m).flatMap σ = (List.finRange m).flatMap fun i : Fin m => σ i.val := by
      rw [← List.map_coe_finRange_eq_range]
      exact List.flatMap_map ..
    have hsum : ∑ i, t i = ((List.finRange m).map t).sum := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
    rw [hfl, hsum]
    refine Realizes.chain_list (List.finRange m) (f := P) (fun i _ => hP i) (h.mono_hyps ?_)
    rintro H (hH | ⟨i, rfl⟩)
    · exact Or.inl hH
    · exact Or.inr (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)⟩

/-- The generator of `chainFin.pack`. -/
def chainFin.gen (m : ℕ) (σ : ℕ → Derivation V) (π : Derivation V) : Derivation V :=
  (chainFin.pack m σ π).1

theorem Realizes.chain_fin {hyps : Set (Sequent V)} {d s : ℕ} {S : Sequent V} {m : ℕ}
    (P : Fin m → Sequent V) {t : Fin m → ℕ} {σ : ℕ → Derivation V} {π : Derivation V}
    (hP : ∀ i : Fin m, Realizes (σ i) hyps d (t i) (P i))
    (h : Realizes π (hyps ∪ Set.range P) d s S) :
    Realizes (chainFin.gen m σ π) hyps d (∑ i, t i + s) S :=
  (chainFin.pack m σ π).2 P hP h

/-- A realizer family on numbers from a family of derivable judgements indexed by `Fin m`
(for the recovery of library statements; the choice is in a proof). -/
theorem exists_fam_of_derives {m : ℕ} {Q : Fin m → Derivation V → Prop}
    (h : ∀ i, ∃ π, Q i π) : ∃ σ : ℕ → Derivation V, ∀ i : Fin m, Q i (σ i) := by
  classical
  choose σ hσ using h
  exact ⟨fun n => if hn : n < m then σ ⟨n, hn⟩ else [], fun i => by simpa using hσ i⟩

example : type_of% @Derives.chain_fin.{u} := by
  intro V hyps d s S m P t hP h
  obtain ⟨π, hπ⟩ := h.exists_realizes
  obtain ⟨σ, hσ⟩ := exists_fam_of_derives fun i => (hP i).exists_realizes
  exact (Realizes.chain_fin P hσ hπ).derives

end PTK

namespace Law

open PTK

variable {V : Type u} {W : Type v}

/-- `Law.Derivable.chain` with the generator named: the realizers of the hypotheses, in the
order of the hypotheses, in front of every member. -/
@[blueprint "uni:can-law-realized-chain"
  (statement := /-- \emph{Discharging the hypotheses of a law, with realizers.} If
    $(\pi_1,\dots,\pi_t)$ realizes the law $H_1,\dots,H_r\vdash S_1,\dots,S_t$ with depth $d$
    and size $s$ and $\sigma(H)$ realizes $\mathsf{PTK}[d,t_H]\vdash_{\mathcal H}H$ for each
    hypothesis, then $\sigma(H_1)\cdots\sigma(H_r)\pi_j$ realizes
    $\mathsf{PTK}[d,\ \sum_Ht_H+s]\vdash_{\mathcal H}S_j$ for every $j$. -/)]
theorem Realized.chain {L : Law V} {πs : List (Derivation V)} {d s : ℕ}
    (h : L.Realized πs d s) {hyps : Set (Sequent V)} {t : Sequent V → ℕ}
    {σ : Sequent V → Derivation V} (hH : ∀ H ∈ L.hyps, Realizes (σ H) hyps d (t H) H) :
    RealizesEach (πs.map (L.hyps.flatMap σ ++ ·)) hyps d ((L.hyps.map t).sum + s) L.concl := by
  change List.Forall₂ _ _ _
  rw [List.forall₂_map_left_iff]
  refine List.Forall₂.imp (fun π S hπ => ?_) h
  refine Realizes.chain_list L.hyps (f := fun H => H) hH (hπ.mono_hyps ?_)
  intro H hH
  exact Or.inr (by simpa using hH)

example : type_of% @Law.Derivable.chain.{u} := by
  intro V L d s h hyps t hH S hS
  classical
  obtain ⟨πs, hπs⟩ := h.exists_realized
  have hex : ∀ H, ∃ π, H ∈ L.hyps → Realizes π hyps d (t H) H := fun H => by
    by_cases hm : H ∈ L.hyps
    · obtain ⟨π, hπ⟩ := (hH H hm).exists_realizes
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨[], fun h => absurd h hm⟩
  choose σ hσ using hex
  exact (hπs.chain fun H hm => hσ H hm).derivesEach S hS

variable {m B : ℕ}

/-- `Law.Derivable.assign` with the generator named: the substitution `assign xs` applied to
every line of every member (over `ArithVar m B`; the certified form is
`Law.Realized.assign_erase`). -/
@[blueprint "uni:can-law-realized-assign"
  (statement := /-- \emph{Instance of a law of the package, with realizers.} If
    $(\pi_1,\dots,\pi_t)$ realizes a law $L$ on $m$ formal inputs of width $B$ with depth $d$
    and size $s$, and $X_0,\dots,X_{m-1}$ are $B$-interfaces of size $\le M$ and depth $\le e$
    ($M\ge1$), then $(\pi_1[\vec X],\dots,\pi_t[\vec X])$ realizes $L[\vec X]$ with depth
    $d+e$ and size $sM$. -/)]
theorem Realized.assign {L : Law (ArithVar m B)} {πs : List (Derivation (ArithVar m B))}
    {d s : ℕ} (h : L.Realized πs d s) (xs : Fin m → Interface V B) {M e : ℕ}
    (hM : ∀ t, (xs t).size ≤ M) (h1 : 1 ≤ M) (he : ∀ t, (xs t).depth ≤ e) :
    (L.subst (ArithVar.assign xs)).Realized
      (πs.map (List.map (Sequent.subst (ArithVar.assign xs)))) (d + e) (s * M) :=
  h.subst (ArithVar.size_assign_le hM) h1 (ArithVar.depth_assign_le he)

example : type_of% @Law.Derivable.assign.{u} := by
  intro V m B L d s h xs M e hM h1 he
  obtain ⟨πs, hπs⟩ := h.exists_realized
  exact (hπs.assign xs hM h1 he).derivable

/-- `Law.Derivable.assign_chain_append` with the generator named (over `ArithVar m B`; the
certified form is `Law.Realized.assign_chain_append_erase`). -/
@[blueprint "uni:can-law-realized-assign-chain-append"
  (statement := /-- \emph{Instance of a law with provably canonical operands and further
    hypotheses, with realizers.} Under the hypotheses of the library statement, with
    $\sigma_i$ realizing $\mathsf{PTK}[D,t_i]\vdash_{\mathcal H}\mathrm{Can}(X_i)$: the
    members of the realizer of the instance, each after $\sigma_0\cdots\sigma_{m-1}$, realize
    the conclusions of $L[\vec X]$ with depth $D$ and size $\sum_it_i+sM$ from
    $\mathcal H\cup\{H_1[\vec X],\dots,H_r[\vec X]\}$. -/)]
theorem Realized.assign_chain_append {L : Law (ArithVar m B)}
    {πs : List (Derivation (ArithVar m B))} {d s : ℕ} (h : L.Realized πs d s)
    (Hs : List (Sequent (ArithVar m B))) (hL : L.hyps = ArithVar.canSeqs m B ++ Hs)
    {hyps : Set (Sequent V)} (xs : Fin m → Interface V B) {M e D : ℕ} {t : Fin m → ℕ}
    {σ : ℕ → Derivation V} (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ i, (xs i).depth ≤ e) (hD : d + e ≤ D)
    (hcan : ∀ i : Fin m, Realizes (σ i) hyps D (t i) (xs i).canSeq) :
    RealizesEach ((πs.map (List.map (Sequent.subst (ArithVar.assign xs)))).map
        ((List.range m).flatMap σ ++ ·))
      (hyps ∪ {H | H ∈ Hs.map (Sequent.subst (ArithVar.assign xs))}) D (∑ i, t i + s * M)
      (L.subst (ArithVar.assign xs)).concl := by
  have key := h.assign xs hM h1 he
  refine List.forall₂_map_left_iff.2 (List.Forall₂.imp (fun π S hπ => ?_) key)
  refine Realizes.chain_fin (fun i => (xs i).canSeq)
    (fun i => (hcan i).mono_hyps Set.subset_union_left) ((hπ.mono hD le_rfl ?_))
  intro H hH
  have hH' : H ∈ (ArithVar.canSeqs m B ++ Hs).map (Sequent.subst (ArithVar.assign xs)) := by
    rw [← hL]
    exact hH
  rw [List.map_append, ArithVar.canSeqs_subst_assign, List.mem_append, List.mem_ofFn] at hH'
  rcases hH' with ⟨i, rfl⟩ | hH'
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl (Or.inr hH')

example : type_of% @Law.Derivable.assign_chain_append.{u} := by
  intro V m B L d s h Hs hL hyps xs M e D t hM h1 he hD hcan S hS
  obtain ⟨πs, hπs⟩ := h.exists_realized
  obtain ⟨σ, hσ⟩ := exists_fam_of_derives fun i => (hcan i).exists_realizes
  exact (hπs.assign_chain_append Hs hL xs hM h1 he hD hσ).derivesEach S hS

/-- `Law.Derivable.assign_chain` with the generator named (over `ArithVar m B`; the certified
form is `Law.Realized.assign_chain_erase`). -/
@[blueprint "uni:can-law-realized-assign-chain"
  (statement := /-- \emph{Instance of a law with provably canonical operands, with
    realizers.} As the previous statement, for a law whose hypotheses are exactly
    $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})$: the conclusions of $L[\vec X]$ are
    realized from $\mathcal H$ with depth $D$ and size $\sum_it_i+sM$. -/)]
theorem Realized.assign_chain {L : Law (ArithVar m B)}
    {πs : List (Derivation (ArithVar m B))} {d s : ℕ} (h : L.Realized πs d s)
    (hL : L.hyps = ArithVar.canSeqs m B) {hyps : Set (Sequent V)}
    (xs : Fin m → Interface V B) {M e D : ℕ} {t : Fin m → ℕ} {σ : ℕ → Derivation V}
    (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e) (hD : d + e ≤ D)
    (hcan : ∀ i : Fin m, Realizes (σ i) hyps D (t i) (xs i).canSeq) :
    RealizesEach ((πs.map (List.map (Sequent.subst (ArithVar.assign xs)))).map
        ((List.range m).flatMap σ ++ ·)) hyps D (∑ i, t i + s * M)
      (L.subst (ArithVar.assign xs)).concl := by
  refine (h.assign_chain_append [] (by simpa using hL) xs hM h1 he hD hcan).mono_hyps ?_
  rintro H (hH | hH)
  · exact hH
  · simp at hH

example : type_of% @Law.Derivable.assign_chain.{u} := by
  intro V m B L d s h hL hyps xs M e D t hM h1 he hD hcan S hS
  obtain ⟨πs, hπs⟩ := h.exists_realized
  obtain ⟨σ, hσ⟩ := exists_fam_of_derives fun i => (hcan i).exists_realizes
  exact (hπs.assign_chain hL xs hM h1 he hD hσ).derivesEach S hS

end Law

/-! ### The canonicality laws of the package -/

namespace PTK

variable {V : Type u}

/-- Pack of `PTK.Derives.canSeq_pad`: one weakening step; the padded interface is written
`resize x B'` in the generator (it is `x.pad h` by definition), so that the generator does not
take the proof `h`. -/
@[blueprint "uni:can-canseq-pad-pack"
  (statement := /-- \emph{Canonicality of a padding, as a generator.} If $\pi$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\mathrm{Can}(x)$ with $d\ge1$, then $\pi$ followed by
    the weakened sequent realizes $\mathsf{PTK}[d,\ s+|x|+(B'-B)+1]\vdash_{\mathcal H}
    \mathrm{Can}(\mathrm{pad}_{B'}(x))$. -/)]
def canSeqPad.pack {B : ℕ} (x : Interface V B) (B' : ℕ) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ} (h : B ≤ B'), 1 ≤ d →
      Realizes π hyps d s x.canSeq →
      Realizes ρ hyps d (s + (x.size + (B' - B) + 1)) (x.pad h).canSeq} :=
  ⟨weakenLe.gen [x.sign] x.mags [(resize x B').sign] (resize x B').mags π,
    fun {hyps d s} h hd hx => by
    have hdx : x.depth ≤ d := by
      have := hx.depth_le
      rwa [x.size_depth_canSeq.2] at this
    refine Realizes.weaken_le (Γ := [x.sign]) (Δ := x.mags) (Γ' := [(x.pad h).sign])
      (Δ' := (x.pad h).mags) hx (List.Subset.refl _) ?_ ?_ ?_
    · rw [Interface.mags_pad]
      exact List.subset_append_left _ _
    · have h1 := (x.pad h).size_depth_canSeq.2
      have h2 := x.depth_pad_le h
      rw [Interface.canSeq] at h1
      omega
    · have h1 := (x.pad h).size_depth_canSeq.1
      rw [Interface.canSeq, x.size_pad h] at h1
      exact h1.le⟩

/-- The generator of `canSeqPad.pack`. -/
def canSeqPad.gen {B : ℕ} (x : Interface V B) (B' : ℕ) (π : Derivation V) : Derivation V :=
  (canSeqPad.pack x B' π).1

theorem Realizes.canSeq_pad {hyps : Set (Sequent V)} {d s B B' : ℕ} {x : Interface V B}
    {π : Derivation V} (h : B ≤ B') (hd : 1 ≤ d) (hx : Realizes π hyps d s x.canSeq) :
    Realizes (canSeqPad.gen x B' π) hyps d (s + (x.size + (B' - B) + 1)) (x.pad h).canSeq :=
  (canSeqPad.pack x B' π).2 h hd hx

example : type_of% @Derives.canSeq_pad.{u} := by
  intro V hyps d s B B' x h hd hx
  obtain ⟨π, hπ⟩ := hx.exists_realizes
  exact (hπ.canSeq_pad h hd).derives

end PTK

/-- The pair `(a, b)` as a family on numbers: `a` at `0`, `b` elsewhere (the operands of the
binary laws; only the indices `0` and `1` are read). -/
@[blueprint "uni:can-pair-n"
  (statement := /-- The family on $\mathbb N$ with the value $a$ at $0$ and $b$ elsewhere. -/)]
def pairN {β : Type u} (a b : β) (n : ℕ) : β := if n = 0 then a else b

theorem pairN_fin2 {β : Type u} (a b : β) (t : Fin 2) : pairN a b t = ![a, b] t := by
  fin_cases t <;> rfl

theorem flatMap_range_two_pairN {β : Type u} (a b : List β) :
    (List.range 2).flatMap (pairN a b) = a ++ b := by
  simp [pairN, List.range_succ]

namespace ArithPackageGen

open PTK

variable {V : Type u} (A : ArithPackageGen)

/-- The default formula of the decoding for a family of `m` operands read through `finExt`:
the sign bit of the operand `0` (and `⊥` if `m = 0`). -/
theorem default_bounds {m B : ℕ} (xs : Fin m → Interface V B) {M e : ℕ}
    (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e)
    (hme : m = 0 → 1 ≤ e) :
    (finExt m xs (ifaceBot B) 0).sign.size ≤ M ∧ (finExt m xs (ifaceBot B) 0).sign.depth ≤ e := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [finExt, ifaceBot] using ⟨h1, hme rfl⟩
  · rw [finExt_of_lt _ _ hm]
    exact ⟨(xs _).size_bit_le.1.trans (hM _), (((xs _).depth_le_iff e).1 (he _)).1⟩

/-- Pack of `ArithPackage.derives_canSeq_sumOf`, over a package with law generators: the erased
generator of `sumCanLaw`, decoded at the operands, after the realizers of their canonicality. -/
@[blueprint "uni:can-sumof-pack"
  (statement := /-- \emph{Canonicality of a sum, as a generator.} Let $B\ge1$ and let
    $X_0,\dots,X_{m-1}$ be $B$-interfaces of size $\le M$ and depth $\le e$ ($M\ge1$, and
    $e\ge1$ if $m=0$), and let $\sigma_i$ realize
    $\mathsf{PTK}[D,t_i]\vdash_{\mathcal H}\mathrm{Can}(X_i)$, $D\ge d_0+e$. Then the erased
    generator of the canonicality law of $\mathsf{Sum}_m$, decoded at the $X_i$, after
    $\sigma_0\cdots\sigma_{m-1}$, realizes
    $\mathsf{PTK}[D,\ \sum_it_i+c_0(m+B)^{c_0}M]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Sum}_m(X_0,\dots,X_{m-1}))$. -/)]
def sumOfCan.pack {m B : ℕ} (xs : Fin m → Interface V B) (σ : ℕ → Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {M e D : ℕ} {t : Fin m → ℕ}, 1 ≤ B →
      (∀ i, (xs i).size ≤ M) → 1 ≤ M → (∀ i, (xs i).depth ≤ e) → (m = 0 → 1 ≤ e) →
      A.d₀ + e ≤ D → (∀ i : Fin m, Realizes (σ i) hyps D (t i) (xs i).canSeq) →
      Realizes ρ hyps D (∑ i, t i + A.c₀ * (m + B) ^ A.c₀ * M)
        (A.toArithTemplates.sumOf xs).canSeq} :=
  ⟨(eraseChain.gen m B (finExt m xs (ifaceBot B)) (finExt m xs (ifaceBot B) 0).sign σ
      (A.sumCanGen m B)).headD [],
    fun {hyps M e D t} hB hM h1 he hme hD hcan => by
    have hz := default_bounds xs hM h1 he hme
    have key := (A.sumCanLaw_realized m B hB).assign_chain_erase rfl xs (finExt m xs (ifaceBot B))
      (finExt_val _ _) _ hM h1 he hz.1 hz.2 hD hcan
    have hc : ((A.sumCanLaw m B).subst (ArithVar.assign xs)).concl =
        [(A.toArithTemplates.sumOf xs).canSeq] := by
      simp [Law.subst, ArithTemplates.sumCanLaw, ArithVar.input_subst_assign]
    rw [hc] at key
    exact key.head⟩

/-- The generator of `sumOfCan.pack`. -/
def sumOfCan.gen {m B : ℕ} (xs : Fin m → Interface V B) (σ : ℕ → Derivation V) :
    Derivation V :=
  (sumOfCan.pack A xs σ).1

theorem Realizes.canSeq_sumOf {hyps : Set (Sequent V)} {m B : ℕ} (hB : 1 ≤ B)
    (xs : Fin m → Interface V B) {M e D : ℕ} {t : Fin m → ℕ} {σ : ℕ → Derivation V}
    (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e)
    (hme : m = 0 → 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (hcan : ∀ i : Fin m, Realizes (σ i) hyps D (t i) (xs i).canSeq) :
    Realizes (sumOfCan.gen A xs σ) hyps D (∑ i, t i + A.c₀ * (m + B) ^ A.c₀ * M)
      (A.toArithTemplates.sumOf xs).canSeq :=
  (sumOfCan.pack A xs σ).2 hB hM h1 he hme hD hcan

/-- `ArithPackage.derives_canSeq_sumOf` recovered for a package with law generators, under the
extra hypothesis `m = 0 → 1 ≤ e` (the default formula of the decoding). -/
example {hyps : Set (Sequent V)} {m B : ℕ} (hB : 1 ≤ B) (xs : Fin m → Interface V B)
    {M e D : ℕ} {t : Fin m → ℕ} (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ i, (xs i).depth ≤ e) (hme : m = 0 → 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (hcan : ∀ i, PTK.Derives hyps D (t i) (xs i).canSeq) :
    PTK.Derives hyps D (∑ i, t i + A.c₀ * (m + B) ^ A.c₀ * M)
      (A.toArithTemplates.sumOf xs).canSeq := by
  obtain ⟨σ, hσ⟩ := exists_fam_of_derives fun i => (hcan i).exists_realizes
  exact (Realizes.canSeq_sumOf A hB xs hM h1 he hme hD hσ).derives

/-- Pack of `ArithPackage.derives_canSeq_prodOf` (as `sumOfCan.pack`). -/
@[blueprint "uni:can-prodof-pack"
  (statement := /-- \emph{Canonicality of a product, as a generator.} Under the hypotheses of
    the statement on sums: the erased generator of the canonicality law of $\mathsf{Prod}_m$,
    decoded at the $X_i$, after $\sigma_0\cdots\sigma_{m-1}$, realizes
    $\mathsf{PTK}[D,\ \sum_it_i+c_0(m+B)^{c_0}M]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Prod}_m(X_0,\dots,X_{m-1}))$. -/)]
def prodOfCan.pack {m B : ℕ} (xs : Fin m → Interface V B) (σ : ℕ → Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {M e D : ℕ} {t : Fin m → ℕ}, 1 ≤ B →
      (∀ i, (xs i).size ≤ M) → 1 ≤ M → (∀ i, (xs i).depth ≤ e) → (m = 0 → 1 ≤ e) →
      A.d₀ + e ≤ D → (∀ i : Fin m, Realizes (σ i) hyps D (t i) (xs i).canSeq) →
      Realizes ρ hyps D (∑ i, t i + A.c₀ * (m + B) ^ A.c₀ * M)
        (A.toArithTemplates.prodOf xs).canSeq} :=
  ⟨(eraseChain.gen m B (finExt m xs (ifaceBot B)) (finExt m xs (ifaceBot B) 0).sign σ
      (A.prodCanGen m B)).headD [],
    fun {hyps M e D t} hB hM h1 he hme hD hcan => by
    have hz := default_bounds xs hM h1 he hme
    have key := (A.prodCanLaw_realized m B hB).assign_chain_erase rfl xs
      (finExt m xs (ifaceBot B)) (finExt_val _ _) _ hM h1 he hz.1 hz.2 hD hcan
    have hc : ((A.prodCanLaw m B).subst (ArithVar.assign xs)).concl =
        [(A.toArithTemplates.prodOf xs).canSeq] := by
      simp [Law.subst, ArithTemplates.prodCanLaw, ArithVar.input_subst_assign]
    rw [hc] at key
    exact key.head⟩

/-- The generator of `prodOfCan.pack`. -/
def prodOfCan.gen {m B : ℕ} (xs : Fin m → Interface V B) (σ : ℕ → Derivation V) :
    Derivation V :=
  (prodOfCan.pack A xs σ).1

theorem Realizes.canSeq_prodOf {hyps : Set (Sequent V)} {m B : ℕ} (hB : 1 ≤ B)
    (xs : Fin m → Interface V B) {M e D : ℕ} {t : Fin m → ℕ} {σ : ℕ → Derivation V}
    (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e)
    (hme : m = 0 → 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (hcan : ∀ i : Fin m, Realizes (σ i) hyps D (t i) (xs i).canSeq) :
    Realizes (prodOfCan.gen A xs σ) hyps D (∑ i, t i + A.c₀ * (m + B) ^ A.c₀ * M)
      (A.toArithTemplates.prodOf xs).canSeq :=
  (prodOfCan.pack A xs σ).2 hB hM h1 he hme hD hcan

/-- `ArithPackage.derives_canSeq_prodOf` recovered, under the hypothesis `m = 0 → 1 ≤ e`. -/
example {hyps : Set (Sequent V)} {m B : ℕ} (hB : 1 ≤ B) (xs : Fin m → Interface V B)
    {M e D : ℕ} {t : Fin m → ℕ} (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ i, (xs i).depth ≤ e) (hme : m = 0 → 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (hcan : ∀ i, PTK.Derives hyps D (t i) (xs i).canSeq) :
    PTK.Derives hyps D (∑ i, t i + A.c₀ * (m + B) ^ A.c₀ * M)
      (A.toArithTemplates.prodOf xs).canSeq := by
  obtain ⟨σ, hσ⟩ := exists_fam_of_derives fun i => (hcan i).exists_realizes
  exact (Realizes.canSeq_prodOf A hB xs hM h1 he hme hD hσ).derives

/-- Pack of `ArithPackage.derives_canSeq_addOf`: the operands as the family `pairN x y`, the
default formula of the decoding `x.sign`. -/
@[blueprint "uni:can-addof-pack"
  (statement := /-- \emph{Canonicality of a binary sum, one width, as a generator.} Let
    $B\ge1$ and let $x,y$ be $B$-interfaces of size $\le M$ and depth $\le e$, and let
    $\pi_x,\pi_y$ realize $\mathsf{PTK}[D,s_x]\vdash_{\mathcal H}\mathrm{Can}(x)$ and
    $\mathsf{PTK}[D,s_y]\vdash_{\mathcal H}\mathrm{Can}(y)$, $D\ge d_0+e$. Then the erased
    generator of the canonicality law of $\mathsf{Add}$, decoded at $(x,y)$, after
    $\pi_x\pi_y$, realizes $\mathsf{PTK}[D,\ s_x+s_y+c_0B^{c_0}M]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Add}(x,y))$. -/)]
def addOfCan.pack {B : ℕ} (x y : Interface V B) (πx πy : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {M e D sx sy : ℕ}, 1 ≤ B →
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → A.d₀ + e ≤ D →
      Realizes πx hyps D sx x.canSeq → Realizes πy hyps D sy y.canSeq →
      Realizes ρ hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M) (A.toArithTemplates.addOf x y).canSeq} :=
  ⟨(eraseChain.gen 2 B (pairN x y) x.sign (pairN πx πy) (A.addCanGen B)).headD [],
    fun {hyps M e D sx sy} hB hMx hMy hex hey hD hx hy => by
    have h1 : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le B)).trans (x.width_lt_size.trans hMx)
    have key := (A.addCanLaw_realized B hB).assign_chain_erase rfl ![x, y] (pairN x y)
      (pairN_fin2 x y) x.sign (t := ![sx, sy]) (σ := pairN πx πy)
      (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1
      (Fin.forall_fin_two.2 ⟨hex, hey⟩) (x.size_bit_le.1.trans hMx)
      (((x.depth_le_iff e).1 hex).1) hD (Fin.forall_fin_two.2 ⟨hx, hy⟩)
    have hc : ((A.addCanLaw B).subst (ArithVar.assign ![x, y])).concl =
        [(A.toArithTemplates.addOf x y).canSeq] := by
      simp [Law.subst, ArithTemplates.addCanLaw, ArithVar.input_subst_assign]
    rw [hc, Fin.sum_univ_two] at key
    exact key.head⟩

/-- The generator of `addOfCan.pack`. -/
def addOfCan.gen {B : ℕ} (x y : Interface V B) (πx πy : Derivation V) : Derivation V :=
  (addOfCan.pack A x y πx πy).1

theorem Realizes.canSeq_addOf {hyps : Set (Sequent V)} {B : ℕ} (hB : 1 ≤ B)
    (x y : Interface V B) {M e D sx sy : ℕ} {πx πy : Derivation V}
    (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e)
    (hD : A.d₀ + e ≤ D) (hx : Realizes πx hyps D sx x.canSeq)
    (hy : Realizes πy hyps D sy y.canSeq) :
    Realizes (addOfCan.gen A x y πx πy) hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M)
      (A.toArithTemplates.addOf x y).canSeq :=
  (addOfCan.pack A x y πx πy).2 hB hMx hMy hex hey hD hx hy

example : ∀ {hyps : Set (Sequent V)} {B : ℕ} (_ : 1 ≤ B) (x y : Interface V B)
    {M e D sx sy : ℕ}, x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → A.d₀ + e ≤ D →
    PTK.Derives hyps D sx x.canSeq → PTK.Derives hyps D sy y.canSeq →
    PTK.Derives hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M) (A.toArithTemplates.addOf x y).canSeq :=
  fun hB x y _ _ _ _ _ hMx hMy hex hey hD hx hy => by
    obtain ⟨πx, hπx⟩ := hx.exists_realizes
    obtain ⟨πy, hπy⟩ := hy.exists_realizes
    exact (Realizes.canSeq_addOf A hB x y hMx hMy hex hey hD hπx hπy).derives

/-- Pack of `ArithPackage.derives_canSeq_mulOf` (as `addOfCan.pack`). -/
@[blueprint "uni:can-mulof-pack"
  (statement := /-- \emph{Canonicality of a binary product, one width, as a generator.} Under
    the hypotheses of the statement on binary sums: the erased generator of the canonicality
    law of $\mathsf{Mul}$, decoded at $(x,y)$, after $\pi_x\pi_y$, realizes
    $\mathsf{PTK}[D,\ s_x+s_y+c_0B^{c_0}M]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Mul}(x,y))$. -/)]
def mulOfCan.pack {B : ℕ} (x y : Interface V B) (πx πy : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {M e D sx sy : ℕ}, 1 ≤ B →
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → A.d₀ + e ≤ D →
      Realizes πx hyps D sx x.canSeq → Realizes πy hyps D sy y.canSeq →
      Realizes ρ hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M) (A.toArithTemplates.mulOf x y).canSeq} :=
  ⟨(eraseChain.gen 2 B (pairN x y) x.sign (pairN πx πy) (A.mulCanGen B)).headD [],
    fun {hyps M e D sx sy} hB hMx hMy hex hey hD hx hy => by
    have h1 : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le B)).trans (x.width_lt_size.trans hMx)
    have key := (A.mulCanLaw_realized B hB).assign_chain_erase rfl ![x, y] (pairN x y)
      (pairN_fin2 x y) x.sign (t := ![sx, sy]) (σ := pairN πx πy)
      (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1
      (Fin.forall_fin_two.2 ⟨hex, hey⟩) (x.size_bit_le.1.trans hMx)
      (((x.depth_le_iff e).1 hex).1) hD (Fin.forall_fin_two.2 ⟨hx, hy⟩)
    have hc : ((A.mulCanLaw B).subst (ArithVar.assign ![x, y])).concl =
        [(A.toArithTemplates.mulOf x y).canSeq] := by
      simp [Law.subst, ArithTemplates.mulCanLaw, ArithVar.input_subst_assign]
    rw [hc, Fin.sum_univ_two] at key
    exact key.head⟩

/-- The generator of `mulOfCan.pack`. -/
def mulOfCan.gen {B : ℕ} (x y : Interface V B) (πx πy : Derivation V) : Derivation V :=
  (mulOfCan.pack A x y πx πy).1

theorem Realizes.canSeq_mulOf {hyps : Set (Sequent V)} {B : ℕ} (hB : 1 ≤ B)
    (x y : Interface V B) {M e D sx sy : ℕ} {πx πy : Derivation V}
    (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e)
    (hD : A.d₀ + e ≤ D) (hx : Realizes πx hyps D sx x.canSeq)
    (hy : Realizes πy hyps D sy y.canSeq) :
    Realizes (mulOfCan.gen A x y πx πy) hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M)
      (A.toArithTemplates.mulOf x y).canSeq :=
  (mulOfCan.pack A x y πx πy).2 hB hMx hMy hex hey hD hx hy

example : ∀ {hyps : Set (Sequent V)} {B : ℕ} (_ : 1 ≤ B) (x y : Interface V B)
    {M e D sx sy : ℕ}, x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → A.d₀ + e ≤ D →
    PTK.Derives hyps D sx x.canSeq → PTK.Derives hyps D sy y.canSeq →
    PTK.Derives hyps D (sx + sy + A.c₀ * B ^ A.c₀ * M) (A.toArithTemplates.mulOf x y).canSeq :=
  fun hB x y _ _ _ _ _ hMx hMy hex hey hD hx hy => by
    obtain ⟨πx, hπx⟩ := hx.exists_realizes
    obtain ⟨πy, hπy⟩ := hy.exists_realizes
    exact (Realizes.canSeq_mulOf A hB x y hMx hMy hex hey hD hπx hπy).derives

/-- Pack of `ArithPackage.derives_canSeq_addPad`: the two operands padded (`canSeqPad`), then
the binary sum of one width. -/
@[blueprint "uni:can-addpad-pack"
  (statement := /-- \emph{Canonicality of a binary sum, two widths, as a generator.} Under the
    hypotheses of the library statement ($W=\max(B,B')\ge1$, $e\ge1$, $D\ge d_0+e$), with
    $\pi_x,\pi_y$ realizing the canonicality of $x$ and $y$: the two paddings, then the
    generator of the binary sum of width $W$, realize
    $\mathsf{PTK}[D,\ s_x+s_y+2(M+W+1)+c_0W^{c_0}(M+W)]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Add}(x,y))$. -/)]
def addPadCan.pack {B B' : ℕ} (x : Interface V B) (y : Interface V B') (πx πy : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {M e D sx sy : ℕ}, 1 ≤ max B B' →
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → 1 ≤ e → A.d₀ + e ≤ D →
      Realizes πx hyps D sx x.canSeq → Realizes πy hyps D sy y.canSeq →
      Realizes ρ hyps D
        (sx + sy + 2 * (M + max B B' + 1) + A.c₀ * max B B' ^ A.c₀ * (M + max B B'))
        (A.toArithTemplates.addPad x y).canSeq} :=
  ⟨addOfCan.gen A (resize x (max B B')) (resize y (max B B')) (canSeqPad.gen x (max B B') πx)
      (canSeqPad.gen y (max B B') πy),
    fun {hyps M e D sx sy} hB hMx hMy hex hey he hD hx hy => by
    have h1 := x.size_pad (le_max_left B B')
    have h2 := y.size_pad (le_max_right B B')
    have h3 := x.depth_pad_le (le_max_left B B')
    have h4 := y.depth_pad_le (le_max_right B B')
    exact (Realizes.canSeq_addOf A hB (x.pad (le_max_left B B')) (y.pad (le_max_right B B'))
      (M := M + max B B') (e := e) (by omega) (by omega) (by omega) (by omega) hD
      (hx.canSeq_pad _ (by omega)) (hy.canSeq_pad _ (by omega))).mono_bounds le_rfl
      (by omega)⟩

/-- The generator of `addPadCan.pack`. -/
def addPadCan.gen {B B' : ℕ} (x : Interface V B) (y : Interface V B') (πx πy : Derivation V) :
    Derivation V :=
  (addPadCan.pack A x y πx πy).1

theorem Realizes.canSeq_addPad {hyps : Set (Sequent V)} {B B' : ℕ} (hB : 1 ≤ max B B')
    (x : Interface V B) (y : Interface V B') {M e D sx sy : ℕ} {πx πy : Derivation V}
    (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e) (he : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) (hx : Realizes πx hyps D sx x.canSeq)
    (hy : Realizes πy hyps D sy y.canSeq) :
    Realizes (addPadCan.gen A x y πx πy) hyps D
      (sx + sy + 2 * (M + max B B' + 1) + A.c₀ * max B B' ^ A.c₀ * (M + max B B'))
      (A.toArithTemplates.addPad x y).canSeq :=
  (addPadCan.pack A x y πx πy).2 hB hMx hMy hex hey he hD hx hy

example : ∀ {hyps : Set (Sequent V)} {B B' : ℕ} (_ : 1 ≤ max B B') (x : Interface V B)
    (y : Interface V B') {M e D sx sy : ℕ}, x.size ≤ M → y.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → 1 ≤ e → A.d₀ + e ≤ D → PTK.Derives hyps D sx x.canSeq →
    PTK.Derives hyps D sy y.canSeq →
    PTK.Derives hyps D
      (sx + sy + 2 * (M + max B B' + 1) + A.c₀ * max B B' ^ A.c₀ * (M + max B B'))
      (A.toArithTemplates.addPad x y).canSeq :=
  fun hB x y _ _ _ _ _ hMx hMy hex hey he hD hx hy => by
    obtain ⟨πx, hπx⟩ := hx.exists_realizes
    obtain ⟨πy, hπy⟩ := hy.exists_realizes
    exact (Realizes.canSeq_addPad A hB x y hMx hMy hex hey he hD hπx hπy).derives

/-- Pack of `ArithPackage.derives_canSeq_mulPad` (as `addPadCan.pack`). -/
@[blueprint "uni:can-mulpad-pack"
  (statement := /-- \emph{Canonicality of a binary product, two widths, as a generator.} As
    for binary sums: the two paddings, then the generator of the binary product of width $W$,
    realize $\mathsf{PTK}[D,\ s_x+s_y+2(M+W+1)+c_0W^{c_0}(M+W)]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Mul}(x,y))$. -/)]
def mulPadCan.pack {B B' : ℕ} (x : Interface V B) (y : Interface V B') (πx πy : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {M e D sx sy : ℕ}, 1 ≤ max B B' →
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → 1 ≤ e → A.d₀ + e ≤ D →
      Realizes πx hyps D sx x.canSeq → Realizes πy hyps D sy y.canSeq →
      Realizes ρ hyps D
        (sx + sy + 2 * (M + max B B' + 1) + A.c₀ * max B B' ^ A.c₀ * (M + max B B'))
        (A.toArithTemplates.mulPad x y).canSeq} :=
  ⟨mulOfCan.gen A (resize x (max B B')) (resize y (max B B')) (canSeqPad.gen x (max B B') πx)
      (canSeqPad.gen y (max B B') πy),
    fun {hyps M e D sx sy} hB hMx hMy hex hey he hD hx hy => by
    have h1 := x.size_pad (le_max_left B B')
    have h2 := y.size_pad (le_max_right B B')
    have h3 := x.depth_pad_le (le_max_left B B')
    have h4 := y.depth_pad_le (le_max_right B B')
    exact (Realizes.canSeq_mulOf A hB (x.pad (le_max_left B B')) (y.pad (le_max_right B B'))
      (M := M + max B B') (e := e) (by omega) (by omega) (by omega) (by omega) hD
      (hx.canSeq_pad _ (by omega)) (hy.canSeq_pad _ (by omega))).mono_bounds le_rfl
      (by omega)⟩

/-- The generator of `mulPadCan.pack`. -/
def mulPadCan.gen {B B' : ℕ} (x : Interface V B) (y : Interface V B') (πx πy : Derivation V) :
    Derivation V :=
  (mulPadCan.pack A x y πx πy).1

theorem Realizes.canSeq_mulPad {hyps : Set (Sequent V)} {B B' : ℕ} (hB : 1 ≤ max B B')
    (x : Interface V B) (y : Interface V B') {M e D sx sy : ℕ} {πx πy : Derivation V}
    (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e) (he : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) (hx : Realizes πx hyps D sx x.canSeq)
    (hy : Realizes πy hyps D sy y.canSeq) :
    Realizes (mulPadCan.gen A x y πx πy) hyps D
      (sx + sy + 2 * (M + max B B' + 1) + A.c₀ * max B B' ^ A.c₀ * (M + max B B'))
      (A.toArithTemplates.mulPad x y).canSeq :=
  (mulPadCan.pack A x y πx πy).2 hB hMx hMy hex hey he hD hx hy

example : ∀ {hyps : Set (Sequent V)} {B B' : ℕ} (_ : 1 ≤ max B B') (x : Interface V B)
    (y : Interface V B') {M e D sx sy : ℕ}, x.size ≤ M → y.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → 1 ≤ e → A.d₀ + e ≤ D → PTK.Derives hyps D sx x.canSeq →
    PTK.Derives hyps D sy y.canSeq →
    PTK.Derives hyps D
      (sx + sy + 2 * (M + max B B' + 1) + A.c₀ * max B B' ^ A.c₀ * (M + max B B'))
      (A.toArithTemplates.mulPad x y).canSeq :=
  fun hB x y _ _ _ _ _ hMx hMy hex hey he hD hx hy => by
    obtain ⟨πx, hπx⟩ := hx.exists_realizes
    obtain ⟨πy, hπy⟩ := hy.exists_realizes
    exact (Realizes.canSeq_mulPad A hB x y hMx hMy hex hey he hD hπx hπy).derives

end ArithPackageGen

/-! ## 3. Canonicality of the encodings -/

namespace PTK

variable {V : Type u} [DecidableEq V]

/-- Pack of `PTK.Derives.canSeq_neg`: disjunction elimination, weakening, conjunction left. -/
@[blueprint "uni:can-canseq-neg-pack"
  (statement := /-- \emph{$\mathsf{Neg}(x)$ is provably canonical, as a generator.} The
    elimination of $\bigvee_ix_i$, weakened by $\neg x^\pm$, then conjunction left, realizes
    $\mathsf{PTK}[\mathrm{dp}(x)+2,\ 4(|x|+2)^2]\vdash_{\mathcal H}
    \mathrm{Can}(\mathsf{Neg}(x))$, for every interface $x$. -/)]
def canSeqNeg.pack {B : ℕ} (x : Interface V B) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (x.depth + 2) (4 * (x.size + 2) ^ 2) x.neg.canSeq} :=
  ⟨rule₁Le.gen ([Formula.and [Formula.neg x.sign, Formula.or x.mags]] ⟹ x.mags)
      (weakenLe.gen [Formula.or x.mags] x.mags [Formula.neg x.sign, Formula.or x.mags] x.mags
        (orElim.gen x.mags)),
    fun {hyps} => by
    have hdep : x.depth = max x.sign.depth (Formula.depthList x.mags) := by
      simp [Interface.depth, Interface.bits]
    have hsz : x.size = x.sign.size + Formula.sizeList x.mags := by
      simp [Interface.size, Interface.bits]
    have hlen := Formula.length_le_sizeList x.mags
    have h0 := Realizes.or_elim (hyps := hyps) x.mags
    have h1 := (h0.mono_bounds (d' := x.depth + 2) (by omega) le_rfl).weaken_le
      (Γ' := [Formula.neg x.sign, Formula.or x.mags]) (Δ' := x.mags)
      (L := x.sign.size + 2 * Formula.sizeList x.mags + 3) (by simp) (List.Subset.refl _)
      (by seq_arith) (by seq_arith)
    have h2 := Realizes.rule₁_le (.andL [Formula.neg x.sign, Formula.or x.mags] [] x.mags) rfl rfl
      h1 (S := [Formula.and [Formula.neg x.sign, Formula.or x.mags]] ⟹ x.mags)
      (L := x.sign.size + 2 * Formula.sizeList x.mags + 4) (by seq_arith) (by seq_arith)
    refine Realizes.mono_bounds (d := x.depth + 2) h2 le_rfl ?_
    have h3 := Nat.mul_le_mul_right (4 * Formula.sizeList x.mags + 2) hlen
    rw [hsz]
    nlinarith [h3, Nat.zero_le (x.sign.size * Formula.sizeList x.mags),
      Nat.zero_le (x.sign.size * x.sign.size)]⟩

/-- The generator of `canSeqNeg.pack`. -/
def canSeqNeg.gen {B : ℕ} (x : Interface V B) : Derivation V := (canSeqNeg.pack x).1

theorem Realizes.canSeq_neg {hyps : Set (Sequent V)} {B : ℕ} (x : Interface V B) :
    Realizes (canSeqNeg.gen x) hyps (x.depth + 2) (4 * (x.size + 2) ^ 2) x.neg.canSeq :=
  (canSeqNeg.pack x).2

example : type_of% @Derives.canSeq_neg.{u} := by
  intro V hyps B x
  classical
  exact (Realizes.canSeq_neg x).derives

/-- Pack of `PTK.Derives.canSeq_of_isCan`: the small-tautology generator `tautGen` of the
pilot (not certified: it takes `List.dedup`; the certified form for the leaves is
`canSeqOfIsCanFlat`). -/
@[blueprint "uni:can-canseq-of-iscan-pack"
  (statement := /-- \emph{Canonicality by evaluation, as a generator.} For an interface $x$
    that is canonical under every assignment, with its variables in $y_1,\dots,y_q$, the
    small-tautology generator realizes
    $\mathsf{PTK}[\mathrm{dp}(x),\ 2^q\cdot89\,(|x|+1)^5(q+1)]\vdash_{\mathcal H}
    \mathrm{Can}(x)$. -/)]
def canSeqOfIsCan.pack (ys : List V) {B : ℕ} (x : Interface V B) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, x.sign.vars ⊆ ys →
      (∀ i : Fin B, (x.mag i).vars ⊆ ys) → (∀ σ : V → Bool, x.IsCan σ) →
      Realizes ρ hyps x.depth (2 ^ ys.length * (89 * (x.size + 1) ^ 5 * (ys.length + 1)))
        x.canSeq} :=
  ⟨tautGen ys [x.sign] x.mags, fun {hyps} hs hm hcan => by
    have key := Realizes.of_valid (hyps := hyps) ys (Γ := [x.sign]) (Δ := x.mags)
      (Can.varsList_subset (by simpa using hs))
      (Can.varsList_subset (by simpa [Interface.mags, List.mem_ofFn] using hm))
      (fun σ => (x.eval_canSeq σ).2 (hcan σ))
    have h1 := x.size_depth_canSeq
    rw [Interface.canSeq] at h1
    rwa [h1.1, h1.2] at key⟩

/-- The generator of `canSeqOfIsCan.pack`. -/
def canSeqOfIsCan.gen (ys : List V) {B : ℕ} (x : Interface V B) : Derivation V :=
  (canSeqOfIsCan.pack ys x).1

theorem Realizes.canSeq_of_isCan {hyps : Set (Sequent V)} (ys : List V) {B : ℕ}
    (x : Interface V B) (hs : x.sign.vars ⊆ ys) (hm : ∀ i : Fin B, (x.mag i).vars ⊆ ys)
    (hcan : ∀ σ : V → Bool, x.IsCan σ) :
    Realizes (canSeqOfIsCan.gen ys x) hyps x.depth
      (2 ^ ys.length * (89 * (x.size + 1) ^ 5 * (ys.length + 1))) x.canSeq :=
  (canSeqOfIsCan.pack ys x).2 hs hm hcan

example : type_of% @Derives.canSeq_of_isCan.{u} := by
  intro V hyps B ys x hs hm hcan
  classical
  exact (Realizes.canSeq_of_isCan ys x hs hm hcan).derives

/-- The size bound of the flat small-tautology generator is at most the library's. -/
theorem flat_taut_bound_le (q N : ℕ) (hN : 1 ≤ N) :
    2 ^ q * (78 * N ^ 5 * (q + 1) + (2 * q + N) + 4 * (q + N)) ≤
      2 ^ q * (89 * N ^ 5 * (q + 1)) := by
  refine Nat.mul_le_mul_left _ ?_
  have h1 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN
  have h2 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
  nlinarith [Nat.zero_le q]

/-- Canonicality by evaluation with the flat small-tautology generator (certified in
`Pilot/TautFlatCert.lean`), on a list of variables without repetitions: the library's size
bound, the depth at least `1`. -/
@[blueprint "uni:can-canseq-of-iscan-flat-pack"
  (statement := /-- \emph{Canonicality by evaluation, flat generator.} For an interface $x$
    that is canonical under every assignment, with its variables in a list
    $y_1,\dots,y_q$ without repetitions, the flat small-tautology generator realizes
    $\mathsf{PTK}[\max(\mathrm{dp}(x),1),\ 2^q\cdot89\,(|x|+1)^5(q+1)]\vdash_{\mathcal H}
    \mathrm{Can}(x)$. -/)]
def canSeqOfIsCanFlat.pack (ys : List V) {B : ℕ} (x : Interface V B) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, ys.Nodup → x.sign.vars ⊆ ys →
      (∀ i : Fin B, (x.mag i).vars ⊆ ys) → (∀ σ : V → Bool, x.IsCan σ) →
      Realizes ρ hyps (max x.depth 1) (2 ^ ys.length * (89 * (x.size + 1) ^ 5 * (ys.length + 1)))
        x.canSeq} :=
  ⟨tautNodupGenFlat ys [x.sign] x.mags, fun {hyps} hnd hs hm hcan => by
    have key := Realizes.of_valid_nodup_flat (hyps := hyps) hnd (Γ := [x.sign]) (Δ := x.mags)
      (Can.varsList_subset (by simpa using hs))
      (Can.varsList_subset (by simpa [Interface.mags, List.mem_ofFn] using hm))
      (fun σ => (x.eval_canSeq σ).2 (hcan σ))
    have h1 := x.size_depth_canSeq
    rw [Interface.canSeq] at h1
    rw [h1.1, h1.2] at key
    exact key.mono_bounds le_rfl (flat_taut_bound_le _ _ (Nat.succ_pos _))⟩

/-- The generator of `canSeqOfIsCanFlat.pack`. -/
def canSeqOfIsCanFlat.gen (ys : List V) {B : ℕ} (x : Interface V B) : Derivation V :=
  (canSeqOfIsCanFlat.pack ys x).1

theorem Realizes.canSeq_of_isCan_flat {hyps : Set (Sequent V)} {ys : List V} {B : ℕ}
    (x : Interface V B) (hnd : ys.Nodup) (hs : x.sign.vars ⊆ ys)
    (hm : ∀ i : Fin B, (x.mag i).vars ⊆ ys) (hcan : ∀ σ : V → Bool, x.IsCan σ) :
    Realizes (canSeqOfIsCanFlat.gen ys x) hyps (max x.depth 1)
      (2 ^ ys.length * (89 * (x.size + 1) ^ 5 * (ys.length + 1))) x.canSeq :=
  (canSeqOfIsCanFlat.pack ys x).2 hnd hs hm hcan

end PTK

/-! ### A list of variables without repetitions -/

namespace PTK

theorem take_one_drop {V : Type u} (xs : List V) (i : ℕ) : (xs.drop i).take 1 = xs[i]?.toList := by
  rcases lt_or_ge i xs.length with h | h
  · rw [List.getElem?_eq_getElem h, List.drop_eq_getElem_cons h, List.take_succ_cons,
      List.take_zero]
    rfl
  · rw [List.drop_eq_nil_of_le h, List.getElem?_eq_none h]
    simp

variable {V : Type u} [DecidableEq V]

/-- The list `xs` without repetitions: the entry at `i` is kept if it does not occur before
`i` (a closed form, certified by the list operations of the model). -/
@[blueprint "uni:can-nubl"
  (statement := /-- The list $x_1,\dots,x_q$ without repetitions: $x_i$ is kept if it does not
    occur among $x_1,\dots,x_{i-1}$. -/)]
def nubL (xs : List V) : List V :=
  (List.range xs.length).flatMap fun i =>
    ((xs.drop i).take 1).filter fun x => !decide (x ∈ xs.take i)

theorem mem_nubL_step {xs : List V} {i : ℕ} {y : V} :
    y ∈ ((xs.drop i).take 1).filter (fun x => !decide (x ∈ xs.take i)) ↔
      xs[i]? = some y ∧ y ∉ xs.take i := by
  rw [take_one_drop, List.mem_filter]
  cases xs[i]? with
  | none => simp
  | some a =>
    simp only [Option.toList_some, List.mem_singleton, Option.some.injEq, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not]
    exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

/-- The list without repetitions has no repetitions. -/
theorem nodup_nubL (xs : List V) : (nubL xs).Nodup := by
  rw [nubL, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [take_one_drop]
    exact List.Nodup.filter _ (by cases xs[i]? <;> simp)
  · refine (List.pairwise_lt_range).imp fun {i j} hij => ?_
    intro y hy hy'
    obtain ⟨hi, -⟩ := mem_nubL_step.1 hy
    obtain ⟨-, hj⟩ := mem_nubL_step.1 hy'
    obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    exact hj (List.mem_iff_getElem.2 ⟨i, by rw [List.length_take]; omega,
      by rw [List.getElem_take]⟩)

/-- Every entry of the list is an entry of the list without repetitions. -/
theorem subset_nubL (xs : List V) : xs ⊆ nubL xs := by
  intro y hy
  classical
  have hex : ∃ i : ℕ, xs[i]? = some y := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    exact ⟨i, List.getElem?_eq_getElem hi⟩
  rw [nubL, List.mem_flatMap]
  refine ⟨Nat.find hex, ?_, mem_nubL_step.2 ⟨Nat.find_spec hex, fun hmem => ?_⟩⟩
  · rw [List.mem_range]
    exact (List.getElem?_eq_some_iff.1 (Nat.find_spec hex)).1
  · obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.1 hmem
    rw [List.length_take] at hj
    have hj' : j < Nat.find hex := lt_of_lt_of_le hj (min_le_left _ _)
    refine Nat.find_min hex hj' ?_
    rw [List.getElem_take] at hjy
    rw [List.getElem?_eq_getElem (by omega), hjy]

/-- The list without repetitions is not longer than the list. -/
theorem length_nubL_le (xs : List V) : (nubL xs).length ≤ xs.length := by
  have key : ∀ l : List ℕ, (l.flatMap fun i =>
      ((xs.drop i).take 1).filter fun x => !decide (x ∈ xs.take i)).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have : (((xs.drop i).take 1).filter fun x => !decide (x ∈ xs.take i)).length ≤ 1 :=
        (List.length_filter_le _ _).trans (by simp)
      omega
  simpa [nubL] using key (List.range xs.length)

end PTK

/-! ### The encodings at bounded depth for the templates of a package -/

namespace Cert

open CertFO

variable {V : Type u}

/-- `Cert.encN` for any templates (`encN` is the instance at `Tpl`, `encNT_tpl`). -/
@[blueprint "uni:can-encnt"
  (statement := /-- The encoding at depth $k$ of a first-order expression for arithmetic
    templates $T$: as $[\![e]\!]_k$, with the templates $T$. -/)]
def encNT (T : ArithTemplates) : ℕ → FExpr V → Σ B : ℕ, Interface V B
  | _, .const c => enc T (.const c)
  | _, .tab xs vals => enc T (.tab xs (tabFun xs.length vals))
  | 0, .neg _ => enc T (.const 0)
  | 0, .add _ _ => enc T (.const 0)
  | 0, .mul _ _ => enc T (.const 0)
  | 0, .sum _ => enc T (.const 0)
  | 0, .prod _ => enc T (.const 0)
  | k + 1, .neg a => ⟨(encNT T k a).1, (encNT T k a).2.neg⟩
  | k + 1, .add a b =>
    ⟨max (encNT T k a).1 (encNT T k b).1 + 1, T.addPad (encNT T k a).2 (encNT T k b).2⟩
  | k + 1, .mul a b =>
    ⟨2 * max (encNT T k a).1 (encNT T k b).1, T.mulPad (encNT T k a).2 (encNT T k b).2⟩
  | k + 1, .sum es => sumEnc T (es.map (encNT T k))
  | k + 1, .prod es => prodEnc T (es.map (encNT T k))

/-- At operation depth at most `k`, `encNT T k` is the library's encoding. -/
theorem encNT_eq (T : ArithTemplates) :
    ∀ (k : ℕ) (e : FExpr V), e.opDepth ≤ k → encNT T k e = enc T e.toExpr
  | 0, e, h => by
    cases e with
    | const c => rfl
    | tab xs vals => rfl
    | neg a => simp [FExpr.opDepth] at h
    | add a b => simp [FExpr.opDepth] at h
    | mul a b => simp [FExpr.opDepth] at h
    | sum es => simp [FExpr.opDepth] at h
    | prod es => simp [FExpr.opDepth] at h
  | k + 1, e, h => by
    have hl : ∀ es : List (FExpr V), FExpr.opDepthList es ≤ k →
        es.map (encNT T k) = (FExpr.toExprList es).map (enc T) := by
      intro es hes
      rw [FExpr.toExprList_eq_map, List.map_map]
      refine List.map_congr_left fun e he => ?_
      exact encNT_eq T k e ((FExpr.opDepth_le_of_mem he).trans hes)
    cases e with
    | const c => rfl
    | tab xs vals => rfl
    | neg a =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right] at h
      simp only [encNT, FExpr.toExpr, enc]
      rw [encNT_eq T k a h]
    | add a b =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right, max_le_iff] at h
      simp only [encNT, FExpr.toExpr, enc]
      rw [encNT_eq T k a h.1, encNT_eq T k b h.2]
    | mul a b =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right, max_le_iff] at h
      simp only [encNT, FExpr.toExpr, enc]
      rw [encNT_eq T k a h.1, encNT_eq T k b h.2]
    | sum es =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right] at h
      simp only [encNT, FExpr.toExpr, enc_sum_eq, hl es h]
    | prod es =>
      simp only [FExpr.opDepth, Nat.add_le_add_iff_right] at h
      simp only [encNT, FExpr.toExpr, enc_prod_eq, hl es h]

/-- At the templates `Tpl`, `encNT` is `encN`. -/
theorem encNT_tpl : ∀ (k : ℕ) (e : FExpr V), encNT Tpl k e = encN k e
  | 0, e => by cases e <;> rfl
  | k + 1, e => by
    have hl : ∀ es : List (FExpr V), es.map (encNT Tpl k) = es.map (encN k) := fun es =>
      List.map_congr_left fun a _ => encNT_tpl k a
    cases e with
    | const c => rfl
    | tab xs vals => rfl
    | neg a => rw [encNT, encN, encNT_tpl k a]
    | add a b => rw [encNT, encN, encNT_tpl k a, encNT_tpl k b]
    | mul a b => rw [encNT, encN, encNT_tpl k a, encNT_tpl k b]
    | sum es => simp only [encNT, encN, hl es]
    | prod es => simp only [encNT, encN, hl es]

end Cert

end TC0SubExp
