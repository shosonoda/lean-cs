import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.MulLawsList
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.SumLawsUnsigned

/-!
# The derivations of `ArithImpl/MulLawsList.lean` named

The twin of `TC0SubExp/ArithImpl/MulLawsList.lean`: for every statement that produces a derivation,
in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py` and completed by hand.

Forms that the library proofs take here:
* the suffix chain `exists_suffix_chain` of the unrolled inductions over a list is explicit
  (`usumList_suffix`, the member of each step `usumList_pick`, `usumList_suffix_spec`), so the
  realizer of a step is a function of the step and not of a member chosen in a proof;
* families over the members of a list (the hypotheses of an inner law, the conclusions of
  `usumEqZeroLaw`) are realized over an index list (`realizesEach_flatMap`,
  `usumSwap_zip_revList`, `usumList_pick_rev`);
* a case distinction on indices is an `if` in the generator (`Realizes.count_dichotomy`); the
  generator of `RealizesEach.of_lt_or_le` takes the two indices `i j` (not the list `Ps`).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `usumList_cons_derivesEach` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def usumList_cons.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (b : ℕ) (X : BitSeq V)
        (Xs : List (BitSeq V)) (n M e : ℕ),
        1 ≤ b → Xs.length + 1 ≤ 2 ^ b → n + Xs.length + 2 ^ b ≤ M →
        (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
          RealizesEach (ρ V b X Xs n) hyps (e + 38) (c * ((M + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (usumB b (X :: Xs)) (uadd (usumB b Xs) X) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c, hc⟩ := usumConsLaw_realized hτ hκ
    exact ⟨c, fun hyps b X Xs n M e hb hlen hM hbd =>
      ((hc b X Xs n M e hb hlen hbd).of_le le_rfl (polyBound_mono hM le_rfl)).apply_nil rfl⟩⟩

/-- The generator of `usumList_cons.pack`. -/
def usumList_cons.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (X : BitSeq V) (Xs : List (BitSeq V)) (n : ℕ) :
    List (Derivation V) :=
  (usumList_cons.pack τ κ).1 V b X Xs n

/-- `usumList_cons_derivesEach` with the generator named. -/
@[blueprint "uni:usumlist-cons-realized"
  (statement := /-- The statement `usumList\_cons\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumList_cons_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (b : ℕ) (X : BitSeq V)
      (Xs : List (BitSeq V)) (n M e : ℕ),
      1 ≤ b → Xs.length + 1 ≤ 2 ^ b → n + Xs.length + 2 ^ b ≤ M →
      (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
        RealizesEach (usumList_cons.gen τ κ V b X Xs n) hyps (e + 38) (c * ((M + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (usumB b (X :: Xs)) (uadd (usumB b Xs) X) n) :=
  (usumList_cons.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumList_cons_derivesEach`, from the pack. -/
theorem usumList_cons' : type_of% @TC0SubExp.ArithImpl.usumList_cons_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumList_cons_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b X Xs n M e h1 h2 h3 h4
  exact (hc hyps b X Xs n M e h1 h2 h3 h4).derivesEach

/-! ### The suffix chain of a list, explicit -/

/-- The suffix chain of a list, explicitly: its last `t` members. -/
@[blueprint "uni:usumlist-suffix"
  (statement := /-- The suffix chain of a list $L$ of length $m$: $L_t$ is the list of the last
    $\min(t,m)$ members of $L$; $L_0=()$, $L_m=L$, and $L_{t+1}=(x_t,L_t)$ for $t<m$, with the
    member $x_t$ at the position $m-(t+1)$ of $L$. -/)]
def usumList_suffix {α : Type*} (L : List α) (t : ℕ) : List α := L.drop (L.length - t)

/-- The member that the suffix chain of a list adds at the step `t`. -/
def usumList_pick {α : Type*} [Inhabited α] (L : List α) (t : ℕ) : α :=
  (L.drop (L.length - (t + 1))).headD default

/-- `exists_suffix_chain` with the chain and its members named. -/
theorem usumList_suffix_spec {α : Type*} [Inhabited α] (L : List α) :
    usumList_suffix L 0 = [] ∧ usumList_suffix L L.length = L ∧
      (∀ t < L.length, usumList_pick L t ∈ L ∧
        usumList_suffix L (t + 1) = usumList_pick L t :: usumList_suffix L t) ∧
      (∀ t, ∀ Z ∈ usumList_suffix L t, Z ∈ L) ∧
      (∀ t, (usumList_suffix L t).length ≤ t ∧ (usumList_suffix L t).length ≤ L.length) := by
  refine ⟨by simp [usumList_suffix], by simp [usumList_suffix], ?_, ?_, ?_⟩
  · intro t ht
    have h : L.length - (t + 1) < L.length := by omega
    have e : L.length - t = L.length - (t + 1) + 1 := by omega
    have hd : L.drop (L.length - (t + 1)) = L[L.length - (t + 1)] :: usumList_suffix L t := by
      rw [usumList_suffix, e]
      exact List.drop_eq_getElem_cons h
    refine ⟨?_, ?_⟩
    · rw [usumList_pick, hd]
      exact List.getElem_mem h
    · rw [usumList_suffix, usumList_pick, hd]
      rfl
  · intro t Z hZ
    exact List.mem_of_mem_drop hZ
  · intro t
    simp only [usumList_suffix, List.length_drop]
    omega

/-- The suffix chain read from its last step down to its first: the list itself. -/
theorem usumList_pick_rev {α : Type*} [Inhabited α] (L : List α) :
    (List.range L.length).map (fun i => usumList_pick L (L.length - 1 - i)) = L := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range, usumList_pick,
    show L.length - (L.length - 1 - i + 1) = i by omega, List.drop_eq_getElem_cons h₂]
  rfl

/-- `usumCongrLaw_derivable` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with
a constant in front. The proof of the library after renaming, with the suffix chain
`usumList_suffix` and the member `usumList_pick` of each step in place of `exists_suffix_chain`. -/
def usumCongrLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → List (BitSeq V) → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs Ys : List (BitSeq V)) (n M e : ℕ),
        1 ≤ b → Xs.length = Ys.length → Xs.length ≤ 2 ^ b →
        (∀ Y ∈ Xs ++ Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
          (usumCongrLaw b Xs Ys n).Realized (ρ V b Xs Ys n) (e + 40)
            (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumList_cons_realizesEach hτ hκ
    obtain ⟨c₂, hG⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b Xs Ys n M e hb hXY hmb hbd =>
      ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hlenP : (List.zip Xs Ys).length = Xs.length := by
        rw [List.length_zip, ← hXY, Nat.min_self]
      let Qs := usumList_suffix (List.zip Xs Ys)
      obtain ⟨hQ0, hQm, hQs, hsub, hlen⟩ := usumList_suffix_spec (List.zip Xs Ys)
      rw [hlenP] at hQm hQs
      have hlenQ : ∀ t, (Qs t).length ≤ t ∧ (Qs t).length ≤ Xs.length := fun t =>
        ⟨(hlen t).1, hlenP ▸ (hlen t).2⟩
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hmM : Xs.length ≤ M₁ := by omega
      have hp1 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.1 (n + 2 * b) M₁ e := fun p hp =>
        (hbd p.1 (List.mem_append_left _ (List.of_mem_zip (a := p.1) (b := p.2) hp).1)).mono_bdd
      have hp2 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.2 (n + 2 * b) M₁ e := fun p hp =>
        (hbd p.2 (List.mem_append_right _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2)).mono_bdd
      have hfst : ∀ t, ∀ Z ∈ (Qs t).map Prod.fst, BitSeq.Bounded Z (n + 2 * b) M₁ e :=
        fun t Z hZ => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
          exact hp1 p (hsub t p hp)
      have hsnd : ∀ t, ∀ Z ∈ (Qs t).map Prod.snd, BitSeq.Bounded Z (n + 2 * b) M₁ e :=
        fun t Z hZ => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
          exact hp2 p (hsub t p hp)
      have hS : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map Prod.fst)) n (usumListSize n M₁)
          (e + 11) := fun t =>
        usumList_bounded (hfst t) (by rw [List.length_map]; exact (hlenQ t).2.trans hmM) (by omega)
      have hS' : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map Prod.snd)) n (usumListSize n M₁)
          (e + 11) := fun t =>
        usumList_bounded (hsnd t) (by rw [List.length_map]; exact (hlenQ t).2.trans hmM) (by omega)
      let H : Set (Sequent V) := {H | H ∈ (usumCongrLaw b Xs Ys n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.eqSeqs (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) n
      have hline : ∀ t k, t ≤ k → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
          (BitSeq.eqSeqs (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) n) :=
        fun t k htk =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨t, htk, hS⟩) (hS t) (hS' t)).mono_depth
      have hpair : ∀ k, ∀ p ∈ List.zip Xs Ys,
          RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
          (BitSeq.eqSeqs p.1 p.2 n) := fun k p hp =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inl (List.mem_flatMap.2 ⟨p, hp, hS⟩))
          (usumList_entry_bounded (hp1 p hp)) (usumList_entry_bounded (hp2 p hp))).mono_depth
      have h0 : RealizesEach _ H (e + 40) _ (Inv 0) :=
        ((RealizesEach.eqSeqs_refl (hS 0)).mono_depth (d' := e + 40)).of_eq (by
          change _ = BitSeq.eqSeqs (usumB b ((Qs 0).map Prod.fst))
            (usumB b ((Qs 0).map Prod.snd)) n
          simp only [Qs, hQ0, List.map_nil])
      have hstep' : ∀ t, ∀ p ∈ List.zip Xs Ys, t < Xs.length →
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
            (BitSeq.eqSeqs (usumB b (p.1 :: (Qs t).map Prod.fst))
              (usumB b (p.2 :: (Qs t).map Prod.snd)) n) :=
        fun t p hp ht =>
        (((hUc _ b p.1 ((Qs t).map Prod.fst) n M₁ e hb
            (by rw [List.length_map]; have := (hlenQ t).1; omega)
            (by rw [List.length_map]; have := (hlenQ t).2; omega)
            (List.forall_mem_cons.2 ⟨hp1 p hp, hfst t⟩)).mono_depth (d' := e + 40)).eqSeqs_trans
          (hG _ (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) p.1 p.2 n
            (usumListSize n M₁) (e + 11) (e + 40) _ _ (hS t) (hS' t)
            (usumList_entry_bounded (hp1 p hp)) (usumList_entry_bounded (hp2 p hp)) (by omega)
            (hline t t le_rfl) (hpair t p hp))).eqSeqs_trans
          ((hUc _ b p.2 ((Qs t).map Prod.snd) n M₁ e hb
            (by rw [List.length_map]; have := (hlenQ t).1; omega)
            (by rw [List.length_map]; have := (hlenQ t).2; omega)
            (List.forall_mem_cons.2 ⟨hp2 p hp, hsnd t⟩)).mono_depth (d' := e + 40)).eqSeqs_symm
      have hstep : ∀ t < Xs.length,
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _ (Inv (t + 1)) :=
        fun t ht =>
        (hstep' t (usumList_pick (List.zip Xs Ys) t) (hQs t ht).1 ht).of_eq (by
          change _ = BitSeq.eqSeqs (usumB b ((Qs (t + 1)).map Prod.fst))
            (usumB b ((Qs (t + 1)).map Prod.snd)) n
          simp only [Qs, (hQs t ht).2, List.map_cons])
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 40) _
          (BitSeq.eqSeqs (usumB b Xs) (usumB b Ys) n) :=
        (hline Xs.length Xs.length le_rfl).of_eq (by
          simp only [Qs, hQm, List.map_fst_zip hXY.le, List.map_snd_zip hXY.ge])
      have fin := RealizesEach.of_invariant Inv Xs.length (ℓ := 2 * n)
        (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hmM) _) _)
      exact fin'
    case hf => poly_bdd⟩


/-- The generator of `usumCongrLaw.pack`. -/
def usumCongrLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (Xs Ys : List (BitSeq V)) (n : ℕ) :
    List (Derivation V) :=
  (usumCongrLaw.pack τ κ).1 V b Xs Ys n

/-- `usumCongrLaw_derivable` with the generator named. -/
@[blueprint "uni:usumcongrlaw-realized"
  (statement := /-- The statement `usumCongrLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumCongrLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs Ys : List (BitSeq V)) (n M e : ℕ),
      1 ≤ b → Xs.length = Ys.length → Xs.length ≤ 2 ^ b →
      (∀ Y ∈ Xs ++ Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
        (usumCongrLaw b Xs Ys n).Realized (usumCongrLaw.gen τ κ V b Xs Ys n) (e + 40)
          (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (usumCongrLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumCongrLaw_derivable`, from the pack. -/
theorem usumCongrLaw' : type_of% @TC0SubExp.ArithImpl.usumCongrLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumCongrLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b Xs Ys n M e h1 h2 h3 h4
  exact (hc b Xs Ys n M e h1 h2 h3 h4).derivable

/-- `usumZeroLaw_derivable` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with a
constant in front. The proof of the library after renaming, with the explicit suffix chain
`usumList_suffix`. -/
def usumZeroLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → List (BitSeq V) → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs : List (BitSeq V)) (n M e : ℕ),
        1 ≤ b → Xs.length ≤ 2 ^ b → (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
          (usumZeroLaw b Xs n).Realized (ρ V b Xs n) (e + 40)
            (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumList_cons_realizesEach hτ hκ
    obtain ⟨c₂, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨c₃, hZe⟩ := uaddZeroLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b Xs n M e hb hmb hbd =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The lists
      $L_t$ of the last $t$ numbers ($t\le m$): $L_0=()$, $L_{t+1}=(X,L_t)$, $L_m$ is the whole
      list (`usumList_suffix`). The sums $\mathrm{usum}_b(L_t)$ and the numbers are
      $(n,\mathrm{usumListSize}(n,M_1),e+11)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      let Ys := usumList_suffix Xs
      obtain ⟨hY0, hYm, hYs, hsub, hlen⟩ := usumList_suffix_spec Xs
      have hlenY : ∀ t, (Ys t).length ≤ t ∧ (Ys t).length ≤ Xs.length := hlen
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hmM : Xs.length ≤ M₁ := by omega
      have hbd₁ : ∀ Z ∈ Xs, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ =>
        (hbd Z hZ).mono_bdd
      have hS : ∀ t, BitSeq.Bounded (usumB b (Ys t)) n (usumListSize n M₁) (e + 11) := fun t =>
        usumList_bounded (fun Z hZ => hbd₁ Z (hsub t Z hZ)) ((hlenY t).2.trans hmM) (by omega)
      /-- The invariant at $t\le m$ is
      $\mathrm{Inv}_t=(\mathrm{usum}_b(L_t)_i\Rightarrow)_{i<n}$ ($n$ sequents). -/
      let H : Set (Sequent V) := {H | H ∈ (usumZeroLaw b Xs n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t => BitSeq.zeroSeqs (usumB b (Ys t)) 0 n
      have hline : ∀ t k, t ≤ k → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
          (BitSeq.zeroSeqs (usumB b (Ys t)) 0 n) := fun t k htk =>
        (RealizesEach.zeroSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩)
          (fun i _ hi => hS t i hi)).mono_depth
      /-- The hypotheses of the law for a number $X$ of the list: $X_i\Rightarrow$, $i<n$. -/
      have hXz : ∀ k, ∀ Xt ∈ Xs, RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) (M₁ + 1)
          (BitSeq.zeroSeqs Xt 0 n) := fun k Xt hXt =>
        (RealizesEach.zeroSeqs_of_hyps (fun S hS' => Or.inl (List.mem_flatMap.2 ⟨Xt, hXt, hS'⟩))
          (fun i _ hi => hbd₁ Xt hXt i (by omega))).mono_depth
      /-- Base ($L_0=()$): the empty sum is zero. -/
      have h0 : RealizesEach _ H (e + 40) _ (Inv 0) :=
        (((hNil V b n).apply_nil rfl).mono_depth (d' := e + 40)).of_eq
          (congrArg (fun L => BitSeq.zeroSeqs (usumB b L) 0 n) hY0.symm)
      /-- Step ($t<m$, $L_{t+1}=(X,L_t)$): the recurrence, the zero law of addition with the
      hypotheses $X\equiv_n\underline0$ of the law, and the lines of $\mathrm{Inv}_t$:
      $\mathrm{usum}_b(X,L_t)\equiv\mathrm{usum}_b(L_t)+X\equiv\mathrm{usum}_b(L_t)
      \equiv\underline0$. -/
      have hstep' : ∀ t, ∀ Xt ∈ Xs, t < Xs.length →
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
            (BitSeq.zeroSeqs (usumB b (Xt :: Ys t)) 0 n) :=
        fun t Xt hXt ht =>
        (((hUc _ b Xt (Ys t) n M₁ e hb (by have := (hlenY t).1; omega)
            (by have := (hlenY t).2; omega)
            (List.forall_mem_cons.2 ⟨hbd₁ Xt hXt, fun Z hZ => hbd₁ Z (hsub t Z hZ)⟩)).mono_depth
            (d' := e + 40)).eqSeqs_trans
          ((hZe (usumB b (Ys t)) Xt n (usumListSize n M₁) (e + 11) (hS t)
            (usumList_entry_bounded (hbd₁ Xt hXt))).apply (r := n) (by omega)
            (length_uaddZeroLaw_hyps _ _ le_rfl) (hXz t Xt hXt)).left).zeroSeqs_of_eqSeqs_zeroSeqs
          (hline t t le_rfl)
      have hstep : ∀ t < Xs.length,
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _ (Inv (t + 1)) := fun t ht =>
        (hstep' t (usumList_pick Xs t) (hYs t ht).1 ht).of_eq (by
          change _ = BitSeq.zeroSeqs (usumB b (Ys (t + 1))) 0 n
          rw [show Ys (t + 1) = _ from (hYs t ht).2])
      /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $n$ sequents per invariant;
      the conclusion is the last invariant. -/
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 40) _
          (BitSeq.zeroSeqs (usumB b Xs) 0 n) :=
        (hline Xs.length Xs.length le_rfl).of_eq (by rw [show Ys Xs.length = Xs from hYm])
      have fin := RealizesEach.of_invariant Inv Xs.length (ℓ := n)
        (fun t _ => (BitSeq.length_zeroSeqs _ _ _).le) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hmM) _) _)
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `usumZeroLaw.pack`. -/
def usumZeroLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (Xs : List (BitSeq V)) (n : ℕ) :
    List (Derivation V) :=
  (usumZeroLaw.pack τ κ).1 V b Xs n

/-- `usumZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:usumzerolaw-realized"
  (statement := /-- The statement `usumZeroLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumZeroLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs : List (BitSeq V)) (n M e : ℕ),
      1 ≤ b → Xs.length ≤ 2 ^ b → (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
        (usumZeroLaw b Xs n).Realized (usumZeroLaw.gen τ κ V b Xs n) (e + 40)
          (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (usumZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumZeroLaw_derivable`, from the pack. -/
theorem usumZeroLaw' : type_of% @TC0SubExp.ArithImpl.usumZeroLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumZeroLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b Xs n M e h1 h2 h3
  exact (hc b Xs n M e h1 h2 h3).derivable

/-- `usumAddLaw_derivable` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with a
constant in front. The proof of the library after renaming, with the explicit suffix chain
`usumList_suffix`. -/
def usumAddLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → List (BitSeq V) → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs Ys : List (BitSeq V)) (n M e : ℕ),
        1 ≤ b → Xs.length = Ys.length → Xs.length ≤ 2 ^ b →
        (∀ Y ∈ Xs ++ Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
          (usumAddLaw b Xs Ys n).Realized (ρ V b Xs Ys n) (e + 48)
            (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumList_cons_realizesEach hτ hκ
    obtain ⟨c₂, hG⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨c₃, hIc⟩ := uaddInterchangeLaw_realized hτ hκ
    obtain ⟨c₄, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨c₅, hZe⟩ := uaddZeroLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b Xs Ys n M e hb hXY hmb hbd =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The sums $X+Y$
      of the entries are $(n+2b,M_2,e+7)$-bounded with
      $M_2=M_1+\mathrm{uaddSize}(n+2M_1,M_1)$. The lists $Q_t$ of the last $t$ pairs
      $(X^{(s)},Y^{(s)})$; $\vec X_t$, $\vec Y_t$, $\vec Z_t$ the lists of the first components,
      of the second components and of the sums $X+Y$ of the pairs of $Q_t$. With
      $K=\mathrm{usumListSize}(n,M_2)$: the sums $\mathrm{usum}_b(\vec X_t)$,
      $\mathrm{usum}_b(\vec Y_t)$ and the numbers are $(n,K,e+11)$-bounded, and
      $\mathrm{usum}_b(\vec Z_t)$ and the sums of two of the former are
      $(n,\mathrm{uaddSize}(n,K),e+18)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = M₁ + uaddSize (n + 2 * M₁) M₁ := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K, K = usumListSize n M₂ := ⟨_, rfl⟩
      have hlenP : (List.zip Xs Ys).length = Xs.length := by
        rw [List.length_zip, ← hXY, Nat.min_self]
      let Qs := usumList_suffix (List.zip Xs Ys)
      obtain ⟨hQ0, hQm, hQs, hsub, hlen'⟩ := usumList_suffix_spec (List.zip Xs Ys)
      rw [hlenP] at hQm hQs
      have hlen : ∀ t, (Qs t).length ≤ t ∧ (Qs t).length ≤ Xs.length := fun t =>
        ⟨(hlen' t).1, hlenP ▸ (hlen' t).2⟩
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hbM : b ≤ M₁ := by
        have := (Nat.lt_two_pow_self (n := b)).le
        omega
      have hmM : Xs.length ≤ M₂ := by omega
      have hp1 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.1 (n + 2 * b) M₁ e := fun p hp =>
        (hbd p.1 (List.mem_append_left _ (List.of_mem_zip (a := p.1) (b := p.2) hp).1)).mono_bdd
      have hp2 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.2 (n + 2 * b) M₁ e := fun p hp =>
        (hbd p.2 (List.mem_append_right _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2)).mono_bdd
      have hp3 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded (uadd p.1 p.2) (n + 2 * b) M₂ (e + 7) :=
        fun p hp => (bounded_uadd_common (hp1 p hp) (hp2 p hp)).mono le_rfl
          ((usumAdd_uaddSize_mono (n := n + 2 * b) (n' := n + 2 * M₁) (by omega) M₁).trans
            (by omega)) le_rfl
      have hfst : ∀ t, ∀ Z ∈ (Qs t).map Prod.fst, BitSeq.Bounded Z (n + 2 * b) M₂ e :=
        fun t Z hZ => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
          exact (hp1 p (hsub t p hp)).mono_bdd
      have hsnd : ∀ t, ∀ Z ∈ (Qs t).map Prod.snd, BitSeq.Bounded Z (n + 2 * b) M₂ e :=
        fun t Z hZ => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
          exact (hp2 p (hsub t p hp)).mono_bdd
      have hadd : ∀ t, ∀ Z ∈ (Qs t).map (fun p => uadd p.1 p.2),
          BitSeq.Bounded Z (n + 2 * b) M₂ (e + 7) := fun t Z hZ => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
        exact hp3 p (hsub t p hp)
      have hS : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map Prod.fst)) n K (e + 11) := fun t =>
        hK ▸ usumList_bounded (hfst t) (by rw [List.length_map]; exact (hlen t).2.trans hmM)
          (by omega)
      have hT : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map Prod.snd)) n K (e + 11) := fun t =>
        hK ▸ usumList_bounded (hsnd t) (by rw [List.length_map]; exact (hlen t).2.trans hmM)
          (by omega)
      have hZ : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map fun p => uadd p.1 p.2)) n
          (uaddSize n K) (e + 18) := fun t =>
        (hK ▸ usumList_bounded (hadd t) (by rw [List.length_map]; exact (hlen t).2.trans hmM)
          (by omega) : BitSeq.Bounded _ n K (e + 7 + 11)).mono le_rfl (Nat.le_add_right _ _)
          (by omega)
      have hST : ∀ t, BitSeq.Bounded (uadd (usumB b ((Qs t).map Prod.fst))
          (usumB b ((Qs t).map Prod.snd))) n (uaddSize n K) (e + 18) := fun t =>
        bounded_uadd_common (hS t) (hT t)
      have hX1 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.1 n K (e + 11) := fun p hp =>
        hK ▸ usumList_entry_bounded (hp1 p hp).mono_bdd
      have hX2 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.2 n K (e + 11) := fun p hp =>
        hK ▸ usumList_entry_bounded (hp2 p hp).mono_bdd
      have hS1 : ∀ t, ∀ p ∈ List.zip Xs Ys, t < Xs.length →
          BitSeq.Bounded (usumB b (p.1 :: (Qs t).map Prod.fst)) n K (e + 11) := fun t p hp ht =>
        hK ▸ usumList_bounded (List.forall_mem_cons.2 ⟨(hp1 p hp).mono_bdd, hfst t⟩)
          (by rw [List.length_cons, List.length_map]; have := (hlen t).1; omega) (by omega)
      have hT1 : ∀ t, ∀ p ∈ List.zip Xs Ys, t < Xs.length →
          BitSeq.Bounded (usumB b (p.2 :: (Qs t).map Prod.snd)) n K (e + 11) := fun t p hp ht =>
        hK ▸ usumList_bounded (List.forall_mem_cons.2 ⟨(hp2 p hp).mono_bdd, hsnd t⟩)
          (by rw [List.length_cons, List.length_map]; have := (hlen t).1; omega) (by omega)
      /-- The invariant at $t\le m$ is $\mathrm{Inv}_t=(\mathrm{usum}_b(\vec Z_t)\equiv_n
      \mathrm{usum}_b(\vec X_t)+\mathrm{usum}_b(\vec Y_t))$ ($2n$ sequents). -/
      let H : Set (Sequent V) := {H | H ∈ (usumAddLaw b Xs Ys n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.eqSeqs (usumB b ((Qs t).map fun p => uadd p.1 p.2))
          (uadd (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd))) n
      have hline : ∀ t k, t ≤ k → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 48) _
          (BitSeq.eqSeqs (usumB b ((Qs t).map fun p => uadd p.1 p.2))
            (uadd (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd))) n) :=
        fun t k htk =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨t, htk, hS⟩) (hZ t) (hST t)).mono_depth
      /-- Base: with $N=\mathrm{usum}_b()$, which is zero, the zero law of addition gives
      $N+N\equiv_nN$. -/
      have hN : BitSeq.Bounded (usumB b ([] : List (BitSeq V))) n K (e + 11) :=
        hK ▸ usumList_bounded (fun Z hZ => absurd hZ List.not_mem_nil) (Nat.zero_le _) (by omega)
      have hNz : RealizesEach _ H (e + 48) _
          (BitSeq.zeroSeqs (usumB b ([] : List (BitSeq V))) 0 n) :=
        ((hNil V b n).apply_nil rfl).mono_depth
      have h0 : RealizesEach _ H (e + 48) _ (Inv 0) :=
        (((hZe (usumB b ([] : List (BitSeq V))) (usumB b ([] : List (BitSeq V))) n K (e + 11) hN
          hN).apply (r := n) (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl) hNz).left.eqSeqs_symm
          ).of_eq (by
          change _ = BitSeq.eqSeqs (usumB b ((Qs 0).map fun p => uadd p.1 p.2))
            (uadd (usumB b ((Qs 0).map Prod.fst)) (usumB b ((Qs 0).map Prod.snd))) n
          simp only [Qs, hQ0, List.map_nil])
      /-- Step ($t<m$, $Q_{t+1}=((X,Y),Q_t)$), with $S=\mathrm{usum}_b(\vec X_t)$,
      $T=\mathrm{usum}_b(\vec Y_t)$: the recurrence for $(X+Y,\vec Z_t)$, the congruence of
      addition with the lines of $\mathrm{Inv}_t$, the interchange law, and the congruence of
      addition with the recurrences for $(X,\vec X_t)$ and $(Y,\vec Y_t)$, reversed:
      $\mathrm{usum}_b(X+Y,\vec Z_t)\equiv\mathrm{usum}_b(\vec Z_t)+(X+Y)\equiv(S+T)+(X+Y)
      \equiv(S+X)+(T+Y)\equiv\mathrm{usum}_b(X,\vec X_t)+\mathrm{usum}_b(Y,\vec Y_t)$. -/
      have hstep' : ∀ t, ∀ p ∈ List.zip Xs Ys, t < Xs.length →
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 48) _
            (BitSeq.eqSeqs (usumB b (uadd p.1 p.2 :: (Qs t).map fun p => uadd p.1 p.2))
              (uadd (usumB b (p.1 :: (Qs t).map Prod.fst))
                (usumB b (p.2 :: (Qs t).map Prod.snd))) n) :=
        fun t p hp ht =>
        ((((hUc _ b (uadd p.1 p.2) ((Qs t).map fun p => uadd p.1 p.2) n M₂ (e + 7) hb
            (by rw [List.length_map]; have := (hlen t).1; omega)
            (by rw [List.length_map]; have := (hlen t).2; omega)
            (List.forall_mem_cons.2 ⟨hp3 p hp, hadd t⟩)).mono_depth (d' := e + 48)).eqSeqs_trans
          (hG _ (usumB b ((Qs t).map fun p => uadd p.1 p.2))
            (uadd (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)))
            (uadd p.1 p.2) (uadd p.1 p.2) n (uaddSize n K) (e + 18) (e + 48) _ _ (hZ t) (hST t)
            (bounded_uadd_common (hX1 p hp) (hX2 p hp)) (bounded_uadd_common (hX1 p hp) (hX2 p hp))
            (by omega) (hline t t le_rfl)
            (RealizesEach.eqSeqs_refl (bounded_uadd_common (hX1 p hp) (hX2 p hp))).mono_depth
            )).eqSeqs_trans
          ((hIc (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) p.1 p.2 n K
            (e + 11) (hS t) (hT t) (hX1 p hp) (hX2 p hp)).apply_nil rfl).mono_depth).eqSeqs_trans
          (hG _ (uadd (usumB b ((Qs t).map Prod.fst)) p.1) (usumB b (p.1 :: (Qs t).map Prod.fst))
            (uadd (usumB b ((Qs t).map Prod.snd)) p.2) (usumB b (p.2 :: (Qs t).map Prod.snd)) n
            (uaddSize n K) (e + 11 + 7) (e + 48) _ _ (bounded_uadd_common (hS t) (hX1 p hp))
            (hS1 t p hp ht).lift_uadd (bounded_uadd_common (hT t) (hX2 p hp))
            (hT1 t p hp ht).lift_uadd (by omega)
            ((hUc _ b p.1 ((Qs t).map Prod.fst) n M₂ e hb
              (by rw [List.length_map]; have := (hlen t).1; omega)
              (by rw [List.length_map]; have := (hlen t).2; omega)
              (List.forall_mem_cons.2 ⟨(hp1 p hp).mono_bdd, hfst t⟩)).mono_depth
              (d' := e + 48)).eqSeqs_symm
            ((hUc _ b p.2 ((Qs t).map Prod.snd) n M₂ e hb
              (by rw [List.length_map]; have := (hlen t).1; omega)
              (by rw [List.length_map]; have := (hlen t).2; omega)
              (List.forall_mem_cons.2 ⟨(hp2 p hp).mono_bdd, hsnd t⟩)).mono_depth
              (d' := e + 48)).eqSeqs_symm)
      have hstep : ∀ t < Xs.length,
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 48) _ (Inv (t + 1)) := fun t ht =>
        (hstep' t (usumList_pick (List.zip Xs Ys) t) (hQs t ht).1 ht).of_eq (by
          change _ = BitSeq.eqSeqs (usumB b ((Qs (t + 1)).map fun p => uadd p.1 p.2))
            (uadd (usumB b ((Qs (t + 1)).map Prod.fst)) (usumB b ((Qs (t + 1)).map Prod.snd))) n
          simp only [Qs, (hQs t ht).2, List.map_cons])
      /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $2n$ sequents per invariant;
      the conclusion is the last invariant ($\vec Z_m$ is the list of the entrywise sums). -/
      have hzw : (List.zip Xs Ys).map (fun p => uadd p.1 p.2) = List.zipWith uadd Xs Ys :=
        List.map_uncurry_zip_eq_zipWith (f := uadd) (l := Xs) (l' := Ys)
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 48) _
          (BitSeq.eqSeqs (usumB b (List.zipWith uadd Xs Ys)) (uadd (usumB b Xs) (usumB b Ys)) n) :=
        (hline Xs.length Xs.length le_rfl).of_eq (by
          simp only [Qs, hQm, hzw, List.map_fst_zip hXY.le, List.map_snd_zip hXY.ge])
      have fin := RealizesEach.of_invariant Inv Xs.length (ℓ := 2 * n)
        (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega : Xs.length ≤ M₁)) _) _)
      rw [hK, hM₂] at fin'
      simp only [Qs, Inv] at fin'
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `usumAddLaw.pack`. -/
def usumAddLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (Xs Ys : List (BitSeq V)) (n : ℕ) :
    List (Derivation V) :=
  (usumAddLaw.pack τ κ).1 V b Xs Ys n

/-- `usumAddLaw_derivable` with the generator named. -/
@[blueprint "uni:usumaddlaw-realized"
  (statement := /-- The statement `usumAddLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem usumAddLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs Ys : List (BitSeq V)) (n M e : ℕ),
      1 ≤ b → Xs.length = Ys.length → Xs.length ≤ 2 ^ b →
      (∀ Y ∈ Xs ++ Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
        (usumAddLaw b Xs Ys n).Realized (usumAddLaw.gen τ κ V b Xs Ys n) (e + 48)
          (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (usumAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumAddLaw_derivable`, from the pack. -/
theorem usumAddLaw' : type_of% @TC0SubExp.ArithImpl.usumAddLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumAddLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b Xs Ys n M e h1 h2 h3 h4
  exact (hc b Xs Ys n M e h1 h2 h3 h4).derivable

/-- The zip of two reversed lists is the reversed list of the pairs. -/
theorem usumSwap_zip_revList {V : Type u} (r : ℕ) (F G : ℕ → BitSeq V) :
    List.zip (BitSeq.revList r F) (BitSeq.revList r G) =
      (List.range r).reverse.map fun j => (F j, G j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [BitSeq.revList_succ, BitSeq.revList_succ, List.zip_cons_cons, ih, List.range_succ,
      List.reverse_append]
    rfl

/-- `usumSwapLaw_derivable` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with a
constant in front. The proof of the library after renaming; the hypotheses of the inner laws are
realized over the index list (`usumSwap_zip_revList`). -/
def usumSwapLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → (ℕ → ℕ → BitSeq V) → ℕ → ℕ → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' : ℕ) (A : ℕ → ℕ → BitSeq V) (r s n M e : ℕ),
        1 ≤ b → 1 ≤ b' → r ≤ 2 ^ b → s ≤ 2 ^ b' →
        (∀ j < r, ∀ k < s, BitSeq.Bounded (A j k) (n + 2 * b + 2 * b') M e) →
          (usumSwapLaw b b' A r s n).Realized (ρ V b b' A r s n) (e + 62)
            (c * ((n + r + s + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumList_cons_realizesEach hτ hκ
    obtain ⟨c₂, hG⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨c₃, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨c₄, hCg⟩ := usumCongrLaw_realized hτ hκ
    obtain ⟨c₅, hZr⟩ := usumZeroLaw_realized hτ hκ
    obtain ⟨c₆, hAd⟩ := usumAddLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b b' A r s n M e hb hb' hr hs
      hbd => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+r+s+2^b+2^{b'})$.
      Notation: $\mathrm{row}_j(q)=(A_{j,q-1},\dots,A_{j,0})$, $\mathrm{col}_k=(A_{r-1,k},\dots,
      A_{0,k})$, $R_q=(\mathrm{usum}_{b'}(\mathrm{row}_j(q)))_{j<r}$,
      $R^+_q=(\mathrm{usum}_{b'}(\mathrm{row}_j(q))+A_{j,q})_{j<r}$,
      $C_q=(\mathrm{usum}_b(\mathrm{col}_k))_{k<q}$. The row sums (read up to $n+2b$) and the
      column sums (read up to $n+2b'$) have size $\le P=\mathrm{usumListSize}(n+2M_1,M_1)$ and
      depth $\le e+11$; the entries of $R^+_q$ have size
      $\le M_2=\mathrm{uaddSize}(n+2M_1,P)$ and depth $\le e+18$. With
      $K=\mathrm{usumListSize}(n,M_2)$ the sums $\mathrm{usum}_b(R_q)$,
      $\mathrm{usum}_{b'}(C_q)$, $\mathrm{usum}_b(\mathrm{col}_k)$ are
      $(n,K,e+22)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + r + s + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      obtain ⟨P, hP⟩ : ∃ P, P = usumListSize (n + 2 * M₁) M₁ := ⟨_, rfl⟩
      obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = uaddSize (n + 2 * M₁) P := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K, K = usumListSize n M₂ := ⟨_, rfl⟩
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hpos' : 0 < 2 ^ b' := Nat.two_pow_pos b'
      have hbM : b ≤ M₁ := by
        have := (Nat.lt_two_pow_self (n := b)).le
        omega
      have hbM' : b' ≤ M₁ := by
        have := (Nat.lt_two_pow_self (n := b')).le
        omega
      have hM₁P : M₁ ≤ P := hP ▸ le_usumListSize _ M₁
      have hPM₂ : P ≤ M₂ := by
        rw [hM₂]
        unfold uaddSize
        exact Nat.le_add_right _ _
      have hA : ∀ j < r, ∀ k < s, BitSeq.Bounded (A j k) (n + 2 * b + 2 * b') M₁ e :=
        fun j hj k hk => (hbd j hj k hk).mono_bdd
      /-- Bounds of the row sums and of the column sums, and of the entries of the lists. -/
      have hrow : ∀ j < r, ∀ q ≤ s, BitSeq.Bounded (usumB b' (BitSeq.revList q fun k => A j k))
          (n + 2 * b) P (e + 11) := fun j hj q hq =>
        (usumList_bounded (n := n + 2 * b) (M := M₁) (fun Z hZ => by
            obtain ⟨k, hk, rfl⟩ := BitSeq.mem_revList.1 hZ
            exact hA j hj k (by omega))
          (by rw [BitSeq.length_revList]; omega) (by omega)).mono_bdd (by
            rw [hP]
            exact usumListSize_mono_left (by omega) M₁)
      have hcol : ∀ k < s, BitSeq.Bounded (usumB b (BitSeq.revList r fun j => A j k))
          (n + 2 * b') P (e + 11) := fun k hk =>
        (usumList_bounded (n := n + 2 * b') (M := M₁) (fun Z hZ => by
            obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hZ
            exact (hA j hj k hk).mono (by omega) le_rfl le_rfl)
          (by rw [BitSeq.length_revList]; omega) (by omega)).mono_bdd (by
            rw [hP]
            exact usumListSize_mono_left (by omega) M₁)
      have hRe : ∀ q ≤ s, ∀ Z ∈ BitSeq.revList r
          (fun j => usumB b' (BitSeq.revList q fun k => A j k)),
          BitSeq.Bounded Z (n + 2 * b) M₂ (e + 11) := fun q hq Z hZ => by
        obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hZ
        exact (hrow j hj q hq).mono_bdd
      have hRpe : ∀ q < s, ∀ Z ∈ BitSeq.revList r
          (fun j => uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q)),
          BitSeq.Bounded Z (n + 2 * b) M₂ (e + 11 + 7) := fun q hq Z hZ => by
        obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hZ
        exact (bounded_uadd_common (hrow j hj q hq.le)
          (((hA j hj q hq).mono (by omega) le_rfl le_rfl).mono_bdd (M' := P)
            (e' := e + 11))).mono le_rfl (by
              rw [hM₂]
              exact usumAdd_uaddSize_mono (by omega) P) le_rfl
      have hcole : ∀ k < s, ∀ Z ∈ BitSeq.revList r (fun j => A j k),
          BitSeq.Bounded Z (n + 2 * b) M₂ (e + 11) := fun k hk Z hZ => by
        obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hZ
        exact ((hA j hj k hk).mono (by omega) le_rfl le_rfl).mono_bdd
      have hCe : ∀ q ≤ s, ∀ Z ∈ BitSeq.revList q
          (fun k => usumB b (BitSeq.revList r fun j => A j k)),
          BitSeq.Bounded Z (n + 2 * b') M₂ (e + 11) := fun q hq Z hZ => by
        obtain ⟨k, hk, rfl⟩ := BitSeq.mem_revList.1 hZ
        exact (hcol k (by omega)).mono_bdd
      have hSR : ∀ q ≤ s, BitSeq.Bounded (usumB b (BitSeq.revList r
          fun j => usumB b' (BitSeq.revList q fun k => A j k))) n K (e + 11 + 11) := fun q hq =>
        hK ▸ usumList_bounded (hRe q hq) (by rw [BitSeq.length_revList]; omega) (by omega)
      have hSC : ∀ q ≤ s, BitSeq.Bounded (usumB b' (BitSeq.revList q
          fun k => usumB b (BitSeq.revList r fun j => A j k))) n K (e + 11 + 11) := fun q hq =>
        hK ▸ usumList_bounded (hCe q hq) (by rw [BitSeq.length_revList]; omega) (by omega)
      have hScol : ∀ k < s, BitSeq.Bounded (usumB b (BitSeq.revList r fun j => A j k)) n K
          (e + 11 + 11) := fun k hk =>
        hK ▸ usumList_bounded (hcole k hk) (by rw [BitSeq.length_revList]; omega) (by omega)
      /-- The invariant at $q\le s$ is
      $\mathrm{Inv}_q=(\mathrm{usum}_b(R_q)\equiv_n\mathrm{usum}_{b'}(C_q))$ ($2n$ sequents). -/
      let H : Set (Sequent V) := {H | H ∈ (usumSwapLaw b b' A r s n).hyps}
      let Inv : ℕ → List (Sequent V) := fun q =>
        BitSeq.eqSeqs
          (usumB b (BitSeq.revList r fun j => usumB b' (BitSeq.revList q fun k => A j k)))
          (usumB b' (BitSeq.revList q fun k => usumB b (BitSeq.revList r fun j => A j k))) n
      have hline : ∀ q k, q ≤ k → q ≤ s → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 62) _
          (BitSeq.eqSeqs
            (usumB b (BitSeq.revList r fun j => usumB b' (BitSeq.revList q fun k => A j k)))
            (usumB b' (BitSeq.revList q fun k => usumB b (BitSeq.revList r fun j => A j k))) n) :=
        fun q k hqk hq =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨q, hqk, hS⟩) (hSR q hq)
          (hSC q hq)).mono_depth
      /-- Base ($q=0$): the entries of $R_0$ are empty sums, which are zero, so
      $\mathrm{usum}_b(R_0)$ is zero by the zero law; $C_0$ is empty and its sum is zero; two
      false formulas are equivalent. -/
      have hNz' : RealizesEach _ H (e + 62) _
          (BitSeq.zeroSeqs (usumB b' ([] : List (BitSeq V))) 0 n) :=
        ((hNil V b' n).apply_nil rfl).mono_depth
      have hR0 : RealizesEach _ H (e + 62) _ (BitSeq.zeroSeqs (usumB b (BitSeq.revList r
          fun j => usumB b' (BitSeq.revList 0 fun k => A j k))) 0 n) :=
        ((hZr b (BitSeq.revList r fun j => usumB b' (BitSeq.revList 0 fun k => A j k)) n M₂
          (e + 11) hb (by rw [BitSeq.length_revList]; exact hr) (hRe 0 (Nat.zero_le s))).of_le
          (d' := e + 62) (by omega)
          (polyBound_mono (n' := M₁) (by rw [BitSeq.length_revList]; omega) le_rfl)).apply
          (r := M₁ * n) le_rfl
          ((usumZeroLaw_hyps_length_le b _ n).trans
            (Nat.mul_le_mul_right n (by rw [BitSeq.length_revList]; omega)))
          ((realizesEach_flatMap (List.range r).reverse fun _ _ => hNz').of_eq (by
            simp only [usumZeroLaw, BitSeq.revList, List.flatMap_reverse, List.flatMap_map,
              List.range_zero, List.map_nil, List.reverse_nil]
            rfl))
      have h0 : RealizesEach _ H (e + 62) _ (Inv 0) :=
        RealizesEach.eqSeqs fun i hi => RealizesEach.iffSeqs_of_false (M := K)
          (hR0.zeroSeqs_bit (Nat.zero_le i) hi) (hNz'.zeroSeqs_bit (Nat.zero_le i) hi)
          (bdd_mono (hSR 0 (Nat.zero_le s) i hi)) (bdd_mono (hSC 0 (Nat.zero_le s) i hi))
      /-- Step ($q<s$), first equivalence: $\mathrm{usum}_b(R_{q+1})\equiv\mathrm{usum}_b(R^+_q)$
      by the congruence law, whose hypotheses are the recurrences
      $\mathrm{usum}_{b'}(\mathrm{row}_j(q+1))\equiv_n\mathrm{usum}_{b'}(\mathrm{row}_j(q))+
      A_{j,q}$ of the $r$ rows. -/
      have hrec : ∀ q < s, ∀ k, ∀ j < r, RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 62) _
          (BitSeq.eqSeqs (usumB b' (BitSeq.revList (q + 1) fun k => A j k))
            (uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q)) n) := fun q hq k j hj =>
        ((hUc _ b' (A j q) (BitSeq.revList q fun k => A j k) n M₁ e hb'
          (by rw [BitSeq.length_revList]; omega) (by rw [BitSeq.length_revList]; omega)
          (List.forall_mem_cons.2 ⟨(hA j hj q hq).mono (by omega) le_rfl le_rfl, fun Z hZ => by
            obtain ⟨k', hk', rfl⟩ := BitSeq.mem_revList.1 hZ
            exact (hA j hj k' (by omega)).mono (by omega) le_rfl le_rfl⟩)).mono_depth
          (d' := e + 62)).of_eq (by rw [BitSeq.revList_succ])
      have s1 : ∀ q < s, RealizesEach _ (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _
          (BitSeq.eqSeqs
            (usumB b (BitSeq.revList r
              fun j => usumB b' (BitSeq.revList (q + 1) fun k => A j k)))
            (usumB b (BitSeq.revList r
              fun j => uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q))) n) :=
        fun q hq =>
        ((hCg b (BitSeq.revList r fun j => usumB b' (BitSeq.revList (q + 1) fun k => A j k))
          (BitSeq.revList r fun j => uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q))
          n M₂ (e + 11 + 7) hb (by simp only [BitSeq.length_revList])
          (by rw [BitSeq.length_revList]; exact hr)
          (fun Z hZ => by
            rcases List.mem_append.1 hZ with hZ | hZ
            · exact (hRe (q + 1) hq Z hZ).mono_bdd
            · exact hRpe q hq Z hZ)).of_le (d' := e + 62) (by omega)
          (polyBound_mono (n' := M₁) (by rw [BitSeq.length_revList]; omega) le_rfl)).apply
          (r := M₁ * (2 * n)) le_rfl
          ((usumCongrLaw_hyps_length_le b _ _ n).trans
            (Nat.mul_le_mul_right _ (by rw [BitSeq.length_revList]; omega)))
          ((realizesEach_flatMap (List.range r).reverse fun j hj =>
            hrec q hq q j (List.mem_range.1 (List.mem_reverse.1 hj))).of_eq (by
            simp only [usumCongrLaw, usumSwap_zip_revList, List.flatMap_map]))
      /-- Second equivalence: $\mathrm{usum}_b(R^+_q)\equiv\mathrm{usum}_b(R_q)+
      \mathrm{usum}_b(\mathrm{col}_q)$ by linearity ($R^+_q$ is the list of the entrywise sums
      of $R_q$ and $\mathrm{col}_q$). -/
      have s2 : ∀ q < s, RealizesEach _ (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _
          (BitSeq.eqSeqs
            (usumB b (BitSeq.revList r
              fun j => uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q)))
            (uadd (usumB b (BitSeq.revList r
              fun j => usumB b' (BitSeq.revList q fun k => A j k)))
              (usumB b (BitSeq.revList r fun j => A j q))) n) := fun q hq =>
        (((hAd b (BitSeq.revList r fun j => usumB b' (BitSeq.revList q fun k => A j k))
          (BitSeq.revList r fun j => A j q) n M₂ (e + 11) hb
          (by simp only [BitSeq.length_revList]) (by rw [BitSeq.length_revList]; exact hr)
          (fun Z hZ => by
            rcases List.mem_append.1 hZ with hZ | hZ
            · exact hRe q hq.le Z hZ
            · exact hcole q hq Z hZ)).of_le (d' := e + 62) (by omega)
          (polyBound_mono (n' := M₁) (by rw [BitSeq.length_revList]; omega) le_rfl)).apply_nil
          rfl).of_eq (by
            change BitSeq.eqSeqs (usumB b (List.zipWith uadd _ _)) _ n = _
            rw [usumSwap_zipWith_revList])
      /-- Third and fourth equivalence: the congruence of addition with the lines of
      $\mathrm{Inv}_q$, and the recurrence for $(\mathrm{usum}_b(\mathrm{col}_q),C_q)$,
      reversed: $\mathrm{usum}_b(R_q)+\mathrm{usum}_b(\mathrm{col}_q)\equiv
      \mathrm{usum}_{b'}(C_q)+\mathrm{usum}_b(\mathrm{col}_q)\equiv\mathrm{usum}_{b'}(C_{q+1})$. -/
      have s3 : ∀ q < s, RealizesEach _ (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _
          (BitSeq.eqSeqs
            (uadd (usumB b (BitSeq.revList r
              fun j => usumB b' (BitSeq.revList q fun k => A j k)))
              (usumB b (BitSeq.revList r fun j => A j q)))
            (uadd (usumB b' (BitSeq.revList q
              fun k => usumB b (BitSeq.revList r fun j => A j k)))
              (usumB b (BitSeq.revList r fun j => A j q))) n) := fun q hq =>
        hG _ _ _ _ _ n K (e + 11 + 11) (e + 62) _ _ (hSR q hq.le) (hSC q hq.le) (hScol q hq)
          (hScol q hq) (by omega) (hline q q le_rfl hq.le)
          (RealizesEach.eqSeqs_refl (hScol q hq)).mono_depth
      have s4 : ∀ q < s, RealizesEach _ (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _
          (BitSeq.eqSeqs
            (uadd (usumB b' (BitSeq.revList q
              fun k => usumB b (BitSeq.revList r fun j => A j k)))
              (usumB b (BitSeq.revList r fun j => A j q)))
            (usumB b' (BitSeq.revList (q + 1)
              fun k => usumB b (BitSeq.revList r fun j => A j k))) n) := fun q hq =>
        (((hUc _ b' (usumB b (BitSeq.revList r fun j => A j q))
          (BitSeq.revList q fun k => usumB b (BitSeq.revList r fun j => A j k)) n M₂ (e + 11) hb'
          (by rw [BitSeq.length_revList]; omega) (by rw [BitSeq.length_revList]; omega)
          (List.forall_mem_cons.2 ⟨(hcol q hq).mono_bdd, hCe q hq.le⟩)).mono_depth
          (d' := e + 62)).eqSeqs_symm).of_eq (by rw [BitSeq.revList_succ])
      have hstep : ∀ q < s,
          RealizesEach _ (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _ (Inv (q + 1)) := fun q hq =>
        (((s1 q hq).eqSeqs_trans (s2 q hq)).eqSeqs_trans (s3 q hq)).eqSeqs_trans (s4 q hq)
      /-- Assembly: the unrolled induction over $q=0,\dots,s$ with $2n$ sequents per invariant;
      the conclusion is the last invariant. -/
      have fin := RealizesEach.of_invariant Inv s (ℓ := 2 * n)
        (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep (hline s s le_rfl le_rfl)
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega : s ≤ M₁)) _) _)
      rw [hK, hM₂, hP] at fin'
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `usumSwapLaw.pack`. -/
def usumSwapLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b b' : ℕ)
    (A : ℕ → ℕ → BitSeq V) (r s n : ℕ) :
    List (Derivation V) :=
  (usumSwapLaw.pack τ κ).1 V b b' A r s n

/-- `usumSwapLaw_derivable` with the generator named. -/
@[blueprint "uni:usumswaplaw-realized"
  (statement := /-- The statement `usumSwapLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumSwapLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' : ℕ) (A : ℕ → ℕ → BitSeq V) (r s n M e : ℕ),
      1 ≤ b → 1 ≤ b' → r ≤ 2 ^ b → s ≤ 2 ^ b' →
      (∀ j < r, ∀ k < s, BitSeq.Bounded (A j k) (n + 2 * b + 2 * b') M e) →
        (usumSwapLaw b b' A r s n).Realized (usumSwapLaw.gen τ κ V b b' A r s n) (e + 62)
          (c * ((n + r + s + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) :=
  (usumSwapLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumSwapLaw_derivable`, from the pack. -/
theorem usumSwapLaw' : type_of% @TC0SubExp.ArithImpl.usumSwapLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumSwapLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b b' A r s n M e h1 h2 h3 h4 h5
  exact (hc b b' A r s n M e h1 h2 h3 h4 h5).derivable

/-- `_root_.TC0SubExp.PTK.DerivesEach.of_lt_or_le` (`ArithImpl/MulLawsList.lean`) with the
derivations named: a pack without a constant. The generator is `if i < j then π₁ else π₂`; it takes
`i j` (not `Ps`). -/
def _root_.TC0SubExp.PTK.of_lt_or_le_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → List (Derivation V) →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ} {Ps : List (Sequent V)}
        {π₁ π₂ : List (Derivation V)} [DecidableEq V] (i j : ℕ)
        (_h₁ : i < j → RealizesEach π₁ hyps d s₁ Ps) (_h₂ : j ≤ i → RealizesEach π₂ hyps d s₂ Ps),
          RealizesEach (ρ V i j π₁ π₂) hyps d (s₁ + s₂) Ps} :=
  ⟨fun _ _ i j π₁ π₂ => if i < j then π₁ else π₂, by
    intro V hyps d s₁ s₂ Ps π₁ π₂ _ i j h₁ h₂
    by_cases h : i < j
    · simp only [h, ↓reduceIte]
      exact (h₁ h).mono_bounds le_rfl (Nat.le_add_right _ _)
    · simp only [h, ↓reduceIte]
      exact (h₂ (Nat.le_of_not_lt h)).mono_bounds le_rfl (Nat.le_add_left _ _)⟩

/-- The generator of `_root_.TC0SubExp.PTK.of_lt_or_le_each.pack`. -/
def _root_.TC0SubExp.PTK.of_lt_or_le_each.gen (V : Type u) [DecidableEq V] (i j : ℕ)
    (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.of_lt_or_le_each.pack).1 V i j π₁ π₂

/-- `_root_.TC0SubExp.PTK.DerivesEach.of_lt_or_le` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-of-lt-or-le-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.of\_lt\_or\_le` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.of_lt_or_le :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ} {Ps : List (Sequent V)}
      {π₁ π₂ : List (Derivation V)} [DecidableEq V] (i j : ℕ)
      (_h₁ : i < j → RealizesEach π₁ hyps d s₁ Ps) (_h₂ : j ≤ i → RealizesEach π₂ hyps d s₂ Ps),
        RealizesEach (_root_.TC0SubExp.PTK.of_lt_or_le_each.gen V i j π₁ π₂) hyps d (s₁ + s₂)
          Ps :=
  (_root_.TC0SubExp.PTK.of_lt_or_le_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.of_lt_or_le`, from the pack. -/
theorem _root_.TC0SubExp.PTK.of_lt_or_le_each' :
    type_of% @TC0SubExp.PTK.DerivesEach.of_lt_or_le.{u} := by
  classical
  intro V hyps d s₁ s₂ Ps i j h₁ h₂
  choose! π₁' h₁' using fun u1 => (h₁ u1).exists_realizesEach
  choose! π₂' h₂' using fun u1 => (h₂ u1).exists_realizesEach
  exact ((_root_.TC0SubExp.PTK.RealizesEach.of_lt_or_le) i j h₁' h₂').derivesEach

/-- `scaleAddLaw_derivable` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def scaleAddLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → ℕ → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (a : Formula V) (j : ℕ) (Y Z : BitSeq V) (n M e : ℕ),
        a.size ≤ M → a.depth ≤ e → BitSeq.Bounded Y n M e → BitSeq.Bounded Z n M e →
          (scaleAddLaw a j Y Z n).Realized (ρ V a j Y Z n) (e + 16) (c * ((n + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ a j Y Z n M e haM hae hY hZ =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $Y'=a2^jY$, $Z'=a2^jZ$ (they are $(n,2M+1,e+1)$-bounded), $C_i=C_i(Y,Z)$,
      $C'_i=C_i(Y',Z')$. The invariant at the position $i\le n$ is
      $\mathrm{Inv}_i=(C'_i\Leftrightarrow a\wedge C_{i-j})$, written as the three sequents
      $C'_i\Rightarrow a$, $C'_i\Rightarrow C_{i-j}$, $a,C_{i-j}\Rightarrow C'_i$ (for $i\le j$:
      $C_{i-j}=C_0=\bot$, the carry $C'_i$ is false). The derivation has depth $e+13$ (the carry
      recurrence of $Y',Z'$). -/
      have ha : a.size ≤ M ∧ a.depth ≤ e := ⟨haM, hae⟩
      have hY' := scaleAdd_bounded_scaleSeq ha hY j
      have hZ' := scaleAdd_bounded_scaleSeq ha hZ j
      let H : Set (Sequent V) := {H | H ∈ (scaleAddLaw a j Y Z n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i => scaleAddInv a j Y Z i
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 16) _ (scaleAddInv a j Y Z i) :=
        fun i k hik hk =>
        (RealizesEach.inv_line (Inv := Inv) hik
          (fun P hP => (scaleAddInv_bdd j ha hY hZ (hik.trans hk) P hP).2)
          (fun P hP => (scaleAddInv_bdd j ha hY hZ (hik.trans hk) P hP).1)).mono_depth
      /-- Base: $C'_0$ and $C_0$ are the formula $\bot$ (the empty disjunction). -/
      have h0 : RealizesEach _ H (e + 16) _ (Inv 0) :=
        (Law.realizes_step_of_abstract (hτ _) _ scaleAddBaseLaw_valid (k := 3) (by decide) _
          (scaleAddBaseLaw_subst a) (bdd_vecCons ha bdd_vecEmpty) (by omega)
          RealizesEach.nil).of_eq (scaleAddInv_of_le a Y Z (Nat.zero_le j)).symm
      /-- Step below the shift ($i<n$, $i<j$): the bits $Y'_i$, $Z'_i$ are the formula $\bot$,
      so the carry recurrence of $Y',Z'$ at $i$ gives that $C'_{i+1}$ is false, which is
      $\mathrm{Inv}_{i+1}$ ($i+1\le j$). -/
      have hstepLow : ∀ i < n, i < j →
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _ (Inv (i + 1)) := fun i hi hij =>
        (Law.realizes_step_of_abstract (hτ _) _ scaleAddLowStepLaw_valid (k := 4) (by decide) _
          (scaleAddLowStepLaw_subst a (carry (scaleSeq a j Y) (scaleSeq a j Z) i)
            (carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)))
          (scaleAddLowStep_atoms j ha hY hZ hi) (by omega)
          (((hR _ (scaleSeq a j Y) (scaleSeq a j Z) n (2 * M + 1) (e + 1) i hY' hZ' hi).mono_depth
            (d' := e + 16)).iffSeqs_congr rfl
            (by rw [scaleSeq_of_lt a Y hij, scaleSeq_of_lt a Z hij]))).of_eq
          (scaleAddInv_of_le a Y Z (Nat.succ_le_of_lt hij)).symm
      /-- Step from the shift on ($j\le i<n$): the step law at $a$, $y=Y_{i-j}$, $z=Z_{i-j}$,
      $c=C_{i-j}$, $c'=C'_i$, $u=C_{i-j+1}$, $u'=C'_{i+1}$; its hypotheses are the carry
      recurrences of $Y',Z'$ at $i$ (the bits are $a\wedge Y_{i-j}$, $a\wedge Z_{i-j}$) and of
      $Y,Z$ at $i-j$, and the lines of $\mathrm{Inv}_i$. -/
      have hstepHigh : ∀ i < n, j ≤ i →
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _ (Inv (i + 1)) := fun i hi hji =>
        (Law.realizes_step_of_abstract (hτ _) _ scaleAddStepLaw_valid (k := 4) (by decide) _
          (scaleAddStepLaw_subst a (Y (i - j)) (Z (i - j)) (carry Y Z (i - j))
            (carry (scaleSeq a j Y) (scaleSeq a j Z) i) (carry Y Z (i - j + 1))
            (carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)))
          (scaleAddStep_atoms ha hY hZ hji hi) (by omega)
          (((((hR _ (scaleSeq a j Y) (scaleSeq a j Z) n (2 * M + 1) (e + 1) i hY' hZ'
              hi).mono_depth (d' := e + 16)).iffSeqs_congr rfl
              (by rw [scaleSeq_of_le a Y hji, scaleSeq_of_le a Z hji])).append
            (hR _ Y Z n M e (i - j) hY hZ (by omega)).mono_depth).append
            (hline i i le_rfl hi.le))).of_eq (scaleAddInv_succ_of_le a Y Z hji).symm
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _ (Inv (i + 1)) := fun i hi =>
        RealizesEach.of_lt_or_le i j (hstepLow i hi) (hstepHigh i hi)
      /-- Bits ($i<n$). Below the shift both sides are false: the left bit is $\bot$, the right
      bit is $\bot\oplus\bot\oplus C'_i$, and $C'_i$ is false by $\mathrm{Inv}_i$. From the
      shift on: the bit law at $a$, $Y_{i-j}$, $Z_{i-j}$, $C_{i-j}$, $C'_i$ with the lines of
      $\mathrm{Inv}_i$. -/
      have hbits : RealizesEach _ (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 16) _
          (BitSeq.eqSeqs (scaleSeq a j (uadd Y Z)) (uadd (scaleSeq a j Y) (scaleSeq a j Z)) n) :=
        RealizesEach.eqSeqs_split (W := j)
          (fun i hi hij =>
            (Law.realizes_step_of_abstract (hτ _) _ scaleAddLowBitLaw_valid (k := 7) (by decide) _
              (scaleAddLowBitLaw_subst a (carry (scaleSeq a j Y) (scaleSeq a j Z) i))
              (scaleAddLowBit_atoms j ha hY hZ hi) (by omega)
              ((hline i n hi.le le_rfl).of_eq (scaleAddInv_of_le a Y Z hij.le))).iffSeqs_congr
              (scaleSeq_of_lt a (uadd Y Z) hij).symm (scaleAdd_uadd_of_lt a Y Z hij).symm)
          (fun i hi hji =>
            (Law.realizes_step_of_abstract (hτ _) _ scaleAddBitLaw_valid (k := 7) (by decide) _
              (scaleAddBitLaw_subst a (Y (i - j)) (Z (i - j)) (carry Y Z (i - j))
                (carry (scaleSeq a j Y) (scaleSeq a j Z) i))
              (scaleAddBit_atoms ha hY hZ hji hi) (by omega)
              (hline i n hi.le le_rfl)).iffSeqs_congr
              (scaleSeq_of_le a (uadd Y Z) hji).symm (scaleAdd_uadd_of_le a Y Z hji).symm)
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ with three sequents per
      invariant. -/
      have fin := RealizesEach.of_invariant Inv n (ℓ := 3) (fun _ _ => le_rfl) h0 hstep hbits
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `scaleAddLaw.pack`. -/
def scaleAddLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (a : Formula V)
    (j : ℕ) (Y Z : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (scaleAddLaw.pack τ κ).1 V a j Y Z n

/-- `scaleAddLaw_derivable` with the generator named. -/
@[blueprint "uni:scaleaddlaw-realized"
  (statement := /-- The statement `scaleAddLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem scaleAddLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (a : Formula V) (j : ℕ) (Y Z : BitSeq V) (n M e : ℕ),
      a.size ≤ M → a.depth ≤ e → BitSeq.Bounded Y n M e → BitSeq.Bounded Z n M e →
        (scaleAddLaw a j Y Z n).Realized (scaleAddLaw.gen τ κ V a j Y Z n) (e + 16)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (scaleAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `scaleAddLaw_derivable`, from the pack. -/
theorem scaleAddLaw' : type_of% @TC0SubExp.ArithImpl.scaleAddLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := scaleAddLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V a j Y Z n M e h1 h2 h3 h4
  exact (hc a j Y Z n M e h1 h2 h3 h4).derivable

/-- `scaleComm_low_derives` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with a
constant in front. The case distinction of the library (`i < j`) is the `if` of
`Realizes.count_dichotomy`. -/
def scaleComm_low.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → BitSeq V → ℕ → ℕ → ℕ →
         Derivation V //
      (∀ q, IsTautGen (τ q)) →
      ∃ c₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (a c : Formula V)
        (Y : BitSeq V) (i j k M e : ℕ),
        a.size ≤ M → a.depth ≤ e → i < j + k →
          Realizes (ρ V a c Y i j k) hyps (e + 4) (c₀ * (M + 1))
            ([scaleSeq a j (scaleSeq c k Y) i] ⟹ [])} :=
  ⟨_, fun hτ => by
    refine ⟨2 + Law.stepConst (scaleCommAndBotLaw (var 0) : Law (Fin 1)),
      fun {V} _ hyps a c Y i j k M e haM hae h => ?_⟩
    /-- Below the outer shift ($i<j$) the bit is $\bot$; otherwise it is $a\wedge\bot$ (the inner
    bit is $\bot$), refuted by the valid law $a\wedge\bot\Rightarrow$. -/
    have key := Realizes.count_dichotomy (hyps := hyps) (i < j)
      (fun hij => (Realizes.bot_nil.mono_depth (d' := e + 4)).zero_congr
        (scaleSeq_of_lt a (scaleSeq c k Y) hij).symm)
      (fun hji => ((Law.realizes_step_of_abstract (hτ _) _ scaleCommAndBotLaw_valid (k := 4)
        (by decide) _ (scaleCommAndBotLaw_subst a) (bdd_vecCons ⟨haM, hae⟩ bdd_vecEmpty) le_rfl
        RealizesEach.nil).head).zero_congr (by
          rw [scaleSeq_of_le a (scaleSeq c k Y) (Nat.le_of_not_lt hji),
            scaleSeq_of_lt c Y (by omega)]))
    refine key.mono_bounds le_rfl ?_
    rw [Nat.add_mul, Nat.zero_add]
    exact Nat.add_le_add_right (by omega) _⟩

/-- The generator of `scaleComm_low.pack`. -/
def scaleComm_low.gen (τ : TautFam) (V : Type u) [DecidableEq V] (a c : Formula V) (Y : BitSeq V)
    (i j k : ℕ) :
    Derivation V :=
  (scaleComm_low.pack τ).1 V a c Y i j k

/-- `scaleComm_low_derives` with the generator named. -/
@[blueprint "uni:scalecomm-low-realized"
  (statement := /-- The statement `scaleComm\_low\_derives` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem scaleComm_low_realizes {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (a c : Formula V)
      (Y : BitSeq V) (i j k M e : ℕ),
      a.size ≤ M → a.depth ≤ e → i < j + k →
        Realizes (scaleComm_low.gen τ V a c Y i j k) hyps (e + 4) (c₀ * (M + 1))
          ([scaleSeq a j (scaleSeq c k Y) i] ⟹ []) :=
  (scaleComm_low.pack τ).2 hτ

/-- The statement of the library, `scaleComm_low_derives`, from the pack. -/
theorem scaleComm_low' : type_of% @TC0SubExp.ArithImpl.scaleComm_low_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := scaleComm_low_realizes hτ
  refine ⟨c, ?_⟩
  intro V hyps a c Y i j k M e h1 h2 h3
  exact (hc hyps a c Y i j k M e h1 h2 h3).derives

/-- `scaleCommLaw_derivable` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def scaleCommLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → ℕ → ℕ → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (a c' : Formula V) (j k : ℕ) (Y : BitSeq V)
        (n M e : ℕ),
        a.size ≤ M → a.depth ≤ e → c'.size ≤ M → c'.depth ≤ e → BitSeq.Bounded Y n M e →
          (scaleCommLaw a c' j k Y n).Realized (ρ V a c' j k Y n) (e + 6)
            (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₀, hLow⟩ := scaleComm_low_realizes hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ a c' j k Y n M e haM hae hcM hce hY =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Both sides are $(n,2(2M+1)+1,e+2)$-bounded. The derivation has depth $e+4$. -/
      have ha : a.size ≤ M ∧ a.depth ≤ e := ⟨haM, hae⟩
      have hc' : c'.size ≤ M ∧ c'.depth ≤ e := ⟨hcM, hce⟩
      have hL : BitSeq.Bounded (scaleSeq a j (scaleSeq c' k Y)) n (2 * (2 * M + 1) + 1)
          (e + 1 + 1) :=
        scaleAdd_bounded_scaleSeq (bdd_mono ha) (scaleAdd_bounded_scaleSeq hc' hY k) j
      have hR : BitSeq.Bounded (scaleSeq c' k (scaleSeq a j Y)) n (2 * (2 * M + 1) + 1)
          (e + 1 + 1) :=
        scaleAdd_bounded_scaleSeq (bdd_mono hc') (scaleAdd_bounded_scaleSeq ha hY j) k
      let H : Set (Sequent V) := {H | H ∈ (scaleCommLaw a c' j k Y n).hyps}
      /-- Positions $i<j+k$: both bits are false (each is $\bot$ or a conjunction with $\bot$),
      and two false formulas are equivalent. Positions $i\ge j+k$: the two bits are
      $a\wedge(c'\wedge Y_{i-(j+k)})$ and $c'\wedge(a\wedge Y_{i-(j+k)})$: the bit law. -/
      have fin : RealizesEach _ H (e + 6) _
          (BitSeq.eqSeqs (scaleSeq a j (scaleSeq c' k Y)) (scaleSeq c' k (scaleSeq a j Y)) n) :=
        RealizesEach.eqSeqs_split (W := j + k)
          (fun i hi hlt => RealizesEach.iffSeqs_of_false (M := 2 * (2 * M + 1) + 1)
            (hLow H a c' Y i j k M e haM hae hlt).mono_depth
            (hLow H c' a Y i k j M e hcM hce (by omega)).mono_depth
            (bdd_mono (hL i hi)) (bdd_mono (hR i hi)))
          (fun i hi hle =>
            (Law.realizes_step_of_abstract (hτ _) _ scaleCommBitLaw_valid (k := 4) (by decide) _
              (scaleCommBitLaw_subst a c' (Y (i - (j + k))))
              (scaleCommBit_atoms ha hc' hY hle hi) (D := e + 6) (by omega)
              RealizesEach.nil).iffSeqs_congr (scaleComm_scaleSeq_of_le a c' Y hle).symm
              (by rw [scaleComm_scaleSeq_of_le c' a Y (by omega : k + j ≤ i), Nat.add_comm k j]))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `scaleCommLaw.pack`. -/
def scaleCommLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (a c' : Formula V) (j k : ℕ)
    (Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (scaleCommLaw.pack τ).1 V a c' j k Y n

/-- `scaleCommLaw_derivable` with the generator named. -/
@[blueprint "uni:scalecommlaw-realized"
  (statement := /-- The statement `scaleCommLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem scaleCommLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (a c' : Formula V) (j k : ℕ) (Y : BitSeq V) (n M e : ℕ),
      a.size ≤ M → a.depth ≤ e → c'.size ≤ M → c'.depth ≤ e → BitSeq.Bounded Y n M e →
        (scaleCommLaw a c' j k Y n).Realized (scaleCommLaw.gen τ V a c' j k Y n) (e + 6)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (scaleCommLaw.pack τ).2 hτ

/-- The statement of the library, `scaleCommLaw_derivable`, from the pack. -/
theorem scaleCommLaw' : type_of% @TC0SubExp.ArithImpl.scaleCommLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := scaleCommLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V a c' j k Y n M e h1 h2 h3 h4 h5
  exact (hc a c' j k Y n M e h1 h2 h3 h4 h5).derivable

/-- `usumScale_congr_derivesEach` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def usumScale_congr.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → ℕ → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
        (a : Formula V) (j : ℕ) (U U' : BitSeq V) (n M e D s : ℕ),
        a.size ≤ M → a.depth ≤ e → BitSeq.Bounded U n M e → BitSeq.Bounded U' n M e → e + 3 ≤ D →
        RealizesEach π₁ hyps D s (BitSeq.eqSeqs U U' n) →
          RealizesEach (ρ V a j U U' n π₁) hyps D (c * (s + M + 1))
            (BitSeq.eqSeqs (scaleSeq a j U) (scaleSeq a j U') n)} :=
  ⟨_, fun hτ => by
    refine ⟨4 + Law.stepConst (usumScaleCongrBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)),
      fun {V} _ _ hyps a j U U' n M e D s haM hae hU hU' hD h => ?_⟩
    /-- Below the shift both bits are the formula $\bot$; from the shift on the bits are
    $a\wedge U_{i-j}$ and $a\wedge U'_{i-j}$: the bit law with $U_{i-j}\Leftrightarrow U'_{i-j}$. -/
    have ha : a.size ≤ M ∧ a.depth ≤ e := ⟨haM, hae⟩
    have key : RealizesEach _ hyps D (2 * (2 * M + 1) + 1 +
        Law.stepConst (usumScaleCongrBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)) * (s + M + 1))
        (BitSeq.eqSeqs (scaleSeq a j U) (scaleSeq a j U') n) :=
      RealizesEach.eqSeqs_split (W := j)
        (fun i hi hij =>
          ((RealizesEach.iffSeqs_refl_le (scaleAdd_bounded_scaleSeq ha hU j i hi)).mono_depth
            (d' := D)).iffSeqs_congr rfl
            (by rw [scaleSeq_of_lt a U hij, scaleSeq_of_lt a U' hij]))
        (fun i hi hji =>
          (Law.realizes_step_of_abstract (hτ _) _ usumScaleCongrBitLaw_valid (k := 3) (by decide) _
            (usumScaleCongrBitLaw_subst a (U (i - j)) (U' (i - j)))
            (usumScaleCongrBit_atoms j ha hU hU' hi) hD
            (h.eqSeqs_bit (by omega : i - j < n))).iffSeqs_congr
            (scaleSeq_of_le a U hji).symm (scaleSeq_of_le a U' hji).symm)
    refine key.mono_bounds le_rfl ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (by omega) _⟩

/-- The generator of `usumScale_congr.pack`. -/
def usumScale_congr.gen (τ : TautFam) (V : Type u) [DecidableEq V] (a : Formula V) (j : ℕ)
    (U U' : BitSeq V) (n : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (usumScale_congr.pack τ).1 V a j U U' n π₁

/-- `usumScale_congr_derivesEach` with the generator named. -/
@[blueprint "uni:usumscale-congr-realized"
  (statement := /-- The statement `usumScale\_congr\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumScale_congr_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (a : Formula V) (j : ℕ) (U U' : BitSeq V) (n M e D s : ℕ),
      a.size ≤ M → a.depth ≤ e → BitSeq.Bounded U n M e → BitSeq.Bounded U' n M e → e + 3 ≤ D →
      RealizesEach π₁ hyps D s (BitSeq.eqSeqs U U' n) →
        RealizesEach (usumScale_congr.gen τ V a j U U' n π₁) hyps D (c * (s + M + 1))
          (BitSeq.eqSeqs (scaleSeq a j U) (scaleSeq a j U') n) :=
  (usumScale_congr.pack τ).2 hτ

/-- The statement of the library, `usumScale_congr_derivesEach`, from the pack. -/
theorem usumScale_congr' : type_of% @TC0SubExp.ArithImpl.usumScale_congr_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := usumScale_congr_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps a j U U' n M e D s h1 h2 h3 h4 h5 h6
  obtain ⟨_, h6'⟩ := h6.exists_realizesEach
  exact (hc hyps a j U U' n M e D s h1 h2 h3 h4 h5 h6').derivesEach

/-- `usumScale_zero_derivesEach` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack
with a constant in front. The case distinction of the library (`i < j`) is the `if` of
`Realizes.count_dichotomy` at each position. -/
def usumScale_zero.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → ℕ → BitSeq V → ℕ → List (Derivation V) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
        (a : Formula V) (j : ℕ) (U : BitSeq V) (n M e D s : ℕ),
        a.size ≤ M → a.depth ≤ e → BitSeq.Bounded U n M e → e + 3 ≤ D →
        RealizesEach π₁ hyps D s (BitSeq.zeroSeqs U 0 n) →
          RealizesEach (ρ V a j U n π₁) hyps D (c * (s + M + 1))
            (BitSeq.zeroSeqs (scaleSeq a j U) 0 n)} :=
  ⟨_, fun hτ => ⟨2 + Law.stepConst (usumScaleZeroBitLaw (var 0) (var 1) : Law (Fin 2)),
    fun {V} _ _ hyps a j U n M e D s haM hae hU hD h => RealizesEach.zeroSeqs fun i _ hi =>
    /- Below the shift the bit is the formula `⊥`; from the shift on it is `a ∧ U (i - j)`,
    which is false with `U (i - j)`. -/
    (Realizes.count_dichotomy (hyps := hyps) (i < j)
      (fun hij => (Realizes.bot_nil.mono_depth (d' := D)).zero_congr
        (scaleSeq_of_lt a U hij).symm)
      (fun hji => ((Law.realizes_step_of_abstract (hτ _) _ usumScaleZeroBitLaw_valid (k := 3)
        (by decide) _ (usumScaleZeroBitLaw_subst a (U (i - j)))
        (usumScaleZeroBit_atoms j ⟨haM, hae⟩ hU hi) hD
        (RealizesEach.single (h.zeroSeqs_bit (Nat.zero_le _) (by omega : i - j < n)))).head
        ).zero_congr (scaleSeq_of_le a U (Nat.le_of_not_lt hji)).symm)).mono_bounds le_rfl
      (by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (by omega) _)⟩⟩

/-- The generator of `usumScale_zero.pack`. -/
def usumScale_zero.gen (τ : TautFam) (V : Type u) [DecidableEq V] (a : Formula V) (j : ℕ)
    (U : BitSeq V) (n : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (usumScale_zero.pack τ).1 V a j U n π₁

/-- `usumScale_zero_derivesEach` with the generator named. -/
@[blueprint "uni:usumscale-zero-realized"
  (statement := /-- The statement `usumScale\_zero\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumScale_zero_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (a : Formula V) (j : ℕ) (U : BitSeq V) (n M e D s : ℕ),
      a.size ≤ M → a.depth ≤ e → BitSeq.Bounded U n M e → e + 3 ≤ D →
      RealizesEach π₁ hyps D s (BitSeq.zeroSeqs U 0 n) →
        RealizesEach (usumScale_zero.gen τ V a j U n π₁) hyps D (c * (s + M + 1))
          (BitSeq.zeroSeqs (scaleSeq a j U) 0 n) :=
  (usumScale_zero.pack τ).2 hτ

/-- The statement of the library, `usumScale_zero_derivesEach`, from the pack. -/
theorem usumScale_zero' : type_of% @TC0SubExp.ArithImpl.usumScale_zero_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := usumScale_zero_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps a j U n M e D s h1 h2 h3 h4 h5
  obtain ⟨_, h5'⟩ := h5.exists_realizesEach
  exact (hc hyps a j U n M e D s h1 h2 h3 h4 h5').derivesEach

/-- `usumScaleLaw_derivable` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with
a constant in front. The proof of the library after renaming, with the explicit suffix chain
`usumList_suffix`. -/
def usumScaleLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → Formula V → ℕ → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (a : Formula V) (j : ℕ) (Ls : List (BitSeq V))
        (n M e : ℕ),
        1 ≤ b → Ls.length ≤ 2 ^ b → a.size ≤ M → a.depth ≤ e →
        (∀ L ∈ Ls, BitSeq.Bounded L (n + 2 * b) M e) →
          (usumScaleLaw b a j Ls n).Realized (ρ V b a j Ls n) (e + 42)
            (c * ((n + Ls.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumList_cons_realizesEach hτ hκ
    obtain ⟨c₂, hG⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨c₃, hSA⟩ := scaleAddLaw_realized hτ hκ
    obtain ⟨c₄, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨c₅, hSC⟩ := usumScale_congr_realizesEach hτ
    obtain ⟨c₆, hSZ⟩ := usumScale_zero_realizesEach hτ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b a j Ls n M e hb hmb haM hae
      hbd => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The scaled
      numbers are $(n+2b,M_2,e+1)$-bounded with $M_2=2M_1+1$. The lists $L_t$ of the last $t$
      numbers ($t\le m$) and the lists $L'_t$ of their scalings. With
      $K=\mathrm{usumListSize}(n,M_2)$: the sums $S_t=\mathrm{usum}_b(L_t)$, the numbers and the
      formula $a$ are $(n,K,e+11)$-bounded; the scalings of these, and the sums
      $\mathrm{usum}_b(L'_t)$, are $(n,2K+1,e+12)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Ls.length + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = 2 * M₁ + 1 := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K, K = usumListSize n M₂ := ⟨_, rfl⟩
      let Ys := usumList_suffix Ls
      obtain ⟨hY0, hYm, hYs, hsub, hlen'⟩ := usumList_suffix_spec Ls
      have hlen : ∀ t, (Ys t).length ≤ t ∧ (Ys t).length ≤ Ls.length := hlen'
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hmM : Ls.length ≤ M₂ := by omega
      have hM₂K : M₂ ≤ K := hK ▸ le_usumListSize n M₂
      have ha₁ : a.size ≤ M₁ ∧ a.depth ≤ e := ⟨by omega, hae⟩
      have haK : a.size ≤ K ∧ a.depth ≤ e + 11 := ⟨by omega, by omega⟩
      have hbd₁ : ∀ Z ∈ Ls, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ => (hbd Z hZ).mono_bdd
      have hsc : ∀ Z ∈ Ls, BitSeq.Bounded (scaleSeq a j Z) (n + 2 * b) M₂ (e + 1) := fun Z hZ =>
        hM₂ ▸ scaleAdd_bounded_scaleSeq ha₁ (hbd₁ Z hZ) j
      have hmap : ∀ t, ∀ Z ∈ (Ys t).map (scaleSeq a j),
          BitSeq.Bounded Z (n + 2 * b) M₂ (e + 1) := fun t Z hZ => by
        obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hZ
        exact hsc X (hsub t X hX)
      have hS : ∀ t, BitSeq.Bounded (usumB b (Ys t)) n K (e + 11) := fun t =>
        hK ▸ usumList_bounded (fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono_bdd)
          ((hlen t).2.trans hmM) (by omega)
      have hXK : ∀ X ∈ Ls, BitSeq.Bounded X n K (e + 11) := fun X hX =>
        hK ▸ usumList_entry_bounded (hbd₁ X hX).mono_bdd
      have hS1 : ∀ t, ∀ X ∈ Ls, t < Ls.length →
          BitSeq.Bounded (usumB b (X :: Ys t)) n K (e + 11) := fun t X hX ht =>
        hK ▸ usumList_bounded (List.forall_mem_cons.2 ⟨(hbd₁ X hX).mono_bdd,
          fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono_bdd⟩)
          (by rw [List.length_cons]; have := (hlen t).1; omega) (by omega)
      have hsS : ∀ t, BitSeq.Bounded (scaleSeq a j (usumB b (Ys t))) n (2 * K + 1) (e + 11 + 1) :=
        fun t => scaleAdd_bounded_scaleSeq haK (hS t) j
      have hS' : ∀ t, BitSeq.Bounded (usumB b ((Ys t).map (scaleSeq a j))) n (2 * K + 1)
          (e + 11 + 1) := fun t =>
        (hK ▸ usumList_bounded (hmap t) (by rw [List.length_map]; exact (hlen t).2.trans hmM)
          (by omega) : BitSeq.Bounded _ n K (e + 1 + 11)).mono le_rfl (by omega) (by omega)
      have hsX : ∀ X ∈ Ls, BitSeq.Bounded (scaleSeq a j X) n (2 * K + 1) (e + 11 + 1) :=
        fun X hX => scaleAdd_bounded_scaleSeq haK (hXK X hX) j
      /-- The invariant at $t\le m$ is $\mathrm{Inv}_t=(a\cdot2^j\cdot\mathrm{usum}_b(L_t)\equiv_n
      \mathrm{usum}_b(L'_t))$ ($2n$ sequents). -/
      let H : Set (Sequent V) := {H | H ∈ (usumScaleLaw b a j Ls n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys t))) (usumB b ((Ys t).map (scaleSeq a j))) n
      have hline : ∀ t k, t ≤ k → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 42) _
          (BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys t)))
            (usumB b ((Ys t).map (scaleSeq a j))) n) := fun t k htk =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨t, htk, hS⟩) (hsS t) (hS' t)).mono_depth
      /-- Base: the empty sum $N$ is zero, so is its scaling, and two false formulas are
      equivalent: $a\cdot2^j\cdot N\equiv_nN$. -/
      have hN : BitSeq.Bounded (usumB b ([] : List (BitSeq V))) n K (e + 11) :=
        hK ▸ usumList_bounded (fun Z hZ => absurd hZ List.not_mem_nil) (Nat.zero_le _) (by omega)
      have hNz : RealizesEach _ H (e + 42) _
          (BitSeq.zeroSeqs (usumB b ([] : List (BitSeq V))) 0 n) :=
        ((hNil V b n).apply_nil rfl).mono_depth
      have hsNz := hSZ H a j (usumB b ([] : List (BitSeq V))) n K (e + 11) (e + 42) _ haK.1 haK.2
        hN (by omega) hNz
      have h0 : RealizesEach _ H (e + 42) _ (Inv 0) :=
        (RealizesEach.eqSeqs (X := scaleSeq a j (usumB b ([] : List (BitSeq V))))
          (Y := usumB b ([] : List (BitSeq V))) fun i hi =>
          RealizesEach.iffSeqs_of_false (M := 2 * K + 1) (hsNz.zeroSeqs_bit (Nat.zero_le i) hi)
            (hNz.zeroSeqs_bit (Nat.zero_le i) hi)
            (bdd_mono (scaleAdd_bounded_scaleSeq haK hN j i hi)) (bdd_mono (hN i hi))).of_eq (by
          change _ = BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys 0)))
            (usumB b ((Ys 0).map (scaleSeq a j))) n
          simp only [Ys, hY0, List.map_nil])
      /-- Step ($t<m$, $L_{t+1}=(X,L_t)$), with $S=\mathrm{usum}_b(L_t)$: the congruence of
      scaling with the recurrence for $(X,L_t)$, the distributivity of scaling, the congruence of
      addition with the lines of $\mathrm{Inv}_t$, and the recurrence for
      $(a2^jX,L'_t)$, reversed:
      $a2^j\,\mathrm{usum}_b(X,L_t)\equiv a2^j(S+X)\equiv a2^jS+a2^jX\equiv
      \mathrm{usum}_b(L'_t)+a2^jX\equiv\mathrm{usum}_b(a2^jX,L'_t)$. -/
      have hstep' : ∀ t, ∀ X ∈ Ls, t < Ls.length →
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
            (BitSeq.eqSeqs (scaleSeq a j (usumB b (X :: Ys t)))
              (usumB b (scaleSeq a j X :: (Ys t).map (scaleSeq a j))) n) :=
        fun t X hX ht =>
        ((((hSC _ a j (usumB b (X :: Ys t)) (uadd (usumB b (Ys t)) X) n (uaddSize n K)
            (e + 11 + 7) (e + 42) _ (haK.1.trans (Nat.le_add_right _ _)) (by omega)
            (hS1 t X hX ht).lift_uadd (bounded_uadd_common (hS t) (hXK X hX)) (by omega)
            ((hUc _ b X (Ys t) n M₂ e hb (by have := (hlen t).1; omega)
              (by have := (hlen t).2; omega)
              (List.forall_mem_cons.2 ⟨(hbd₁ X hX).mono_bdd,
                fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono_bdd⟩)).mono_depth
              (d' := e + 42))).eqSeqs_trans
          ((hSA a j (usumB b (Ys t)) X n K (e + 11) haK.1 haK.2 (hS t)
            (hXK X hX)).apply_nil rfl).mono_depth).eqSeqs_trans
          (hG _ (scaleSeq a j (usumB b (Ys t))) (usumB b ((Ys t).map (scaleSeq a j)))
            (scaleSeq a j X) (scaleSeq a j X) n (2 * K + 1) (e + 11 + 1) (e + 42) _ _ (hsS t)
            (hS' t) (hsX X hX) (hsX X hX) (by omega) (hline t t le_rfl)
            (RealizesEach.eqSeqs_refl (hsX X hX)).mono_depth)).eqSeqs_trans
          ((hUc _ b (scaleSeq a j X) ((Ys t).map (scaleSeq a j)) n M₂ (e + 1) hb
            (by rw [List.length_map]; have := (hlen t).1; omega)
            (by rw [List.length_map]; have := (hlen t).2; omega)
            (List.forall_mem_cons.2 ⟨hsc X hX, hmap t⟩)).mono_depth (d' := e + 42)).eqSeqs_symm)
      have hstep : ∀ t < Ls.length,
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _ (Inv (t + 1)) := fun t ht =>
        (hstep' t (usumList_pick Ls t) (hYs t ht).1 ht).of_eq (by
          change _ = BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys (t + 1))))
            (usumB b ((Ys (t + 1)).map (scaleSeq a j))) n
          simp only [Ys, (hYs t ht).2, List.map_cons])
      /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $2n$ sequents per invariant;
      the conclusion is the last invariant. -/
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ Ls.length, S ∈ Inv j}) (e + 42) _
          (BitSeq.eqSeqs (scaleSeq a j (usumB b Ls)) (usumB b (Ls.map (scaleSeq a j))) n) :=
        (hline Ls.length Ls.length le_rfl).of_eq (by simp only [Ys, hYm])
      have fin := RealizesEach.of_invariant Inv Ls.length (ℓ := 2 * n)
        (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega : Ls.length ≤ M₁)) _) _)
      rw [hK, hM₂] at fin'
      simp only [Ys, Inv] at fin'
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `usumScaleLaw.pack`. -/
def usumScaleLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (a : Formula V) (j : ℕ) (Ls : List (BitSeq V)) (n : ℕ) :
    List (Derivation V) :=
  (usumScaleLaw.pack τ κ).1 V b a j Ls n

/-- `usumScaleLaw_derivable` with the generator named. -/
@[blueprint "uni:usumscalelaw-realized"
  (statement := /-- The statement `usumScaleLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumScaleLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (a : Formula V) (j : ℕ) (Ls : List (BitSeq V))
      (n M e : ℕ),
      1 ≤ b → Ls.length ≤ 2 ^ b → a.size ≤ M → a.depth ≤ e →
      (∀ L ∈ Ls, BitSeq.Bounded L (n + 2 * b) M e) →
        (usumScaleLaw b a j Ls n).Realized (usumScaleLaw.gen τ κ V b a j Ls n) (e + 42)
          (c * ((n + Ls.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (usumScaleLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumScaleLaw_derivable`, from the pack. -/
theorem usumScaleLaw' : type_of% @TC0SubExp.ArithImpl.usumScaleLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumScaleLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b a j Ls n M e h1 h2 h3 h4 h5
  exact (hc b a j Ls n M e h1 h2 h3 h4 h5).derivable

/-- `_root_.TC0SubExp.PTK.DerivesEach.zeroSeqs_of_top` (`ArithImpl/MulLawsList.lean`) with the
derivations named: a pack without a constant. The generator is an `if` at each position (`i < n -
1`). -/
def _root_.TC0SubExp.PTK.zeroSeqs_of_top_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → List (Derivation V) → Derivation V →
         List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ a n : ℕ} {X : BitSeq V}
        {π₁ : List (Derivation V)} {π₂ : Derivation V} [DecidableEq V]
        (_h : RealizesEach π₁ hyps d s₁ (BitSeq.zeroSeqs X a (n - 1)))
        (_h₀ : Realizes π₂ hyps d s₂ ([X (n - 1)] ⟹ [])),
          RealizesEach (ρ V a n X π₁ π₂) hyps d (s₁ + s₂) (BitSeq.zeroSeqs X a n)} :=
  ⟨fun _ _ a n _ π₁ π₂ => (List.range' a (n - a)).map fun i =>
      if i < n - 1 then (π₁.drop (i - a)).headD [] else π₂, by
    intro V hyps d s₁ s₂ a n X π₁ π₂ _ h h₀
    refine RealizesEach.zeroSeqs fun i ha hb => ?_
    by_cases h' : i < n - 1
    · simp only [h', ↓reduceIte]
      exact (h.zeroSeqs_bit ha h').mono_bounds le_rfl (Nat.le_add_right _ _)
    · simp only [h', ↓reduceIte]
      have hi : i = n - 1 := by omega
      rw [hi]
      exact h₀.mono_bounds le_rfl (Nat.le_add_left _ _)⟩

/-- The generator of `_root_.TC0SubExp.PTK.zeroSeqs_of_top_each.pack`. -/
def _root_.TC0SubExp.PTK.zeroSeqs_of_top_each.gen (V : Type u) [DecidableEq V] (a n : ℕ)
    (X : BitSeq V) (π₁ : List (Derivation V)) (π₂ : Derivation V) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.zeroSeqs_of_top_each.pack).1 V a n X π₁ π₂

/-- `_root_.TC0SubExp.PTK.DerivesEach.zeroSeqs_of_top` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-zeroseqs-of-top-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.zeroSeqs\_of\_top` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.zeroSeqs_of_top :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ a n : ℕ} {X : BitSeq V}
      {π₁ : List (Derivation V)} {π₂ : Derivation V} [DecidableEq V]
      (_h : RealizesEach π₁ hyps d s₁ (BitSeq.zeroSeqs X a (n - 1)))
      (_h₀ : Realizes π₂ hyps d s₂ ([X (n - 1)] ⟹ [])),
        RealizesEach (_root_.TC0SubExp.PTK.zeroSeqs_of_top_each.gen V a n X π₁ π₂) hyps d (s₁ + s₂)
          (BitSeq.zeroSeqs X a n) :=
  (_root_.TC0SubExp.PTK.zeroSeqs_of_top_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.zeroSeqs_of_top`, from the pack.
-/
theorem _root_.TC0SubExp.PTK.zeroSeqs_of_top_each' :
    type_of% @TC0SubExp.PTK.DerivesEach.zeroSeqs_of_top.{u} := by
  classical
  intro V hyps d s₁ s₂ a n X h h₀
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  obtain ⟨_, h₀'⟩ := h₀.exists_realizes
  exact ((_root_.TC0SubExp.PTK.RealizesEach.zeroSeqs_of_top) h' h₀').derivesEach

/-- `usumEqZeroLaw_derivable` (`ArithImpl/MulLawsList.lean`) with the derivations named: a pack with
a constant in front. The proof of the library after renaming, with the explicit suffix chain
`usumList_suffix`; the conclusions are realized position by position (`usumList_pick_rev`). -/
def usumEqZeroLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → List (BitSeq V) → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs : List (BitSeq V)) (W n M e : ℕ),
        1 ≤ b → Xs.length ≤ 2 ^ b → W + Nat.clog 2 (Xs.length + 1) + 3 ≤ n →
        (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
          (usumEqZeroLaw b Xs W n).Realized (ρ V b Xs W n) (e + 48)
            (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumList_cons_realizesEach hτ hκ
    obtain ⟨c₂, hHi⟩ := usumHighLaw_realized hτ hκ
    obtain ⟨c₃, hEz⟩ := uaddEqZeroLaw_realized hτ hκ
    obtain ⟨c₄, hCm⟩ := uaddCommLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b Xs W n M e hb hmb hWn hbd =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The lists $L_t$
      of the last $t$ numbers ($t\le m$): $L_0=()$, $L_{t+1}=(X,L_t)$, $L_m$ is the whole list;
      every number of the list is the head $X$ of some $L_{t+1}$. The sums
      $S_t=\mathrm{usum}_b(L_t)$ and the numbers are $(n,K,e+11)$-bounded with
      $K=\mathrm{usumListSize}(n,M_1)$. The horizon satisfies $n\ge3$, and
      $W+\lceil\log_2(|L_t|+1)\rceil\le n-1$ for every $t$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      obtain ⟨K, hK⟩ : ∃ K, K = usumListSize n M₁ := ⟨_, rfl⟩
      let Ys := usumList_suffix Xs
      obtain ⟨hY0, hYm, hYs, hsub, hlen'⟩ := usumList_suffix_spec Xs
      have hlen : ∀ t, (Ys t).length ≤ t ∧ (Ys t).length ≤ Xs.length := hlen'
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hmM : Xs.length ≤ M₁ := by omega
      have hn1 : n - 1 + 1 = n := by omega
      have hhor : ∀ t, W + Nat.clog 2 ((Ys t).length + 1) + 3 ≤ n := fun t =>
        usumEqZero_horizon hWn (hlen t).2
      have hbd₁ : ∀ Z ∈ Xs, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ => (hbd Z hZ).mono_bdd
      have hS : ∀ t, BitSeq.Bounded (usumB b (Ys t)) n K (e + 11) := fun t =>
        hK ▸ usumList_bounded (fun Z hZ => hbd₁ Z (hsub t Z hZ)) ((hlen t).2.trans hmM) (by omega)
      have hXK : ∀ X ∈ Xs, BitSeq.Bounded X n K (e + 11) := fun X hX =>
        hK ▸ usumList_entry_bounded (hbd₁ X hX)
      /-- The induction runs \emph{downwards} from the whole list: the invariant number $k$ is
      $\mathrm{Inv}_k=((S_{m-k})_i\Rightarrow)_{i<n}$ ($n$ sequents). -/
      let H : Set (Sequent V) := {H | H ∈ (usumEqZeroLaw b Xs W n).hyps}
      let Inv : ℕ → List (Sequent V) := fun k =>
        BitSeq.zeroSeqs (usumB b (Ys (Xs.length - k))) 0 n
      have hline : ∀ t k, t ≤ Xs.length → Xs.length - t ≤ k →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.zeroSeqs (usumB b (Ys t)) 0 n) := fun t k ht hk =>
        (RealizesEach.zeroSeqs_of_hyps (fun P hP => Or.inr ⟨Xs.length - t, hk, by
            change P ∈ BitSeq.zeroSeqs (usumB b (Ys (Xs.length - (Xs.length - t)))) 0 n
            rw [Nat.sub_sub_self ht]
            exact hP⟩) (fun i _ hi => hS t i hi)).mono_depth
      /-- The hypotheses of the law for a number $X$ of the list: $X_i\Rightarrow$,
      $W\le i<n$. -/
      have hXW : ∀ k, ∀ X ∈ Xs, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) (M₁ + 1)
          (BitSeq.zeroSeqs X W n) := fun k X hX =>
        (RealizesEach.zeroSeqs_of_hyps
          (fun P hP => Or.inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨X, hX, hP⟩)))
          (fun i _ hi => hbd₁ X hX i (by omega))).mono_depth
      /-- One position down ($t<m$, $L_{t+1}=(X,L_t)$, $S=S_t$), from the invariant for
      $L_{t+1}$: the recurrence gives $S+X\equiv_n\underline0$; the top bit $S_{n-1}$ is false by
      the magnitude bound for $L_t$, and $X_{n-1}$ by a hypothesis of the law; so the law of zero
      sums at the horizon $n-1$ gives $S\equiv_{n-1}\underline0$, and, after commutativity,
      $X\equiv_{n-1}\underline0$; with the two top bits: $S\equiv_n\underline0$ and
      $X\equiv_n\underline0$. -/
      have hdown : ∀ t k, ∀ X ∈ Xs, t < Xs.length → Ys (t + 1) = X :: Ys t →
          Xs.length - (t + 1) ≤ k →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.zeroSeqs (usumB b (Ys t)) 0 n ++ BitSeq.zeroSeqs X 0 n) :=
        fun t k X hX ht heq hk => by
        have hI : RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.zeroSeqs (usumB b (X :: Ys t)) 0 n) :=
          (hline (t + 1) k ht hk).of_eq (by rw [heq])
        have r1 : RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.eqSeqs (usumB b (X :: Ys t)) (uadd (usumB b (Ys t)) X) n) :=
          (hUc _ b X (Ys t) n M₁ e hb (by have := (hlen t).1; omega)
            (by have := (hlen t).2; omega)
            (List.forall_mem_cons.2 ⟨hbd₁ X hX, fun Z hZ => hbd₁ Z (hsub t Z hZ)⟩)).mono_depth
        have z1 : RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.zeroSeqs (uadd (usumB b (Ys t)) X) 0 n) :=
          r1.eqSeqs_symm.zeroSeqs_of_eqSeqs_zeroSeqs hI
        have high : RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.zeroSeqs (usumB b (Ys t)) (W + Nat.clog 2 ((Ys t).length + 1)) n) :=
          ((hHi b (Ys t) W n M₁ e hb (by have := (hlen t).2; omega) (hhor t)
            (fun Z hZ => hbd₁ Z (hsub t Z hZ))).of_le (d' := e + 48) (by omega)
            (polyBound_mono (n' := M₁) (by have := (hlen t).2; omega) le_rfl)).apply
            (r := M₁ * n) le_rfl
            ((usumHighLaw_hyps_length_le b (Ys t) W n).trans
              (Nat.mul_le_mul_right n ((hlen t).2.trans hmM)))
            (realizesEach_flatMap (Ys t) fun Z hZ => hXW k Z (hsub t Z hZ))
        have Stop : Realizes _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            ([usumB b (Ys t) (n - 1)] ⟹ []) :=
          high.zeroSeqs_bit (by have := hhor t; omega) (by omega)
        have Xtop : Realizes _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _ ([X (n - 1)] ⟹ []) :=
          (hXW k X hX).zeroSeqs_bit (by omega) (by omega)
        have e4 : RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.zeroSeqs (usumB b (Ys t)) 0 (n - 1)) :=
          ((hEz (usumB b (Ys t)) X (n - 1) K (e + 11) ((hS t).mono hn1.le le_rfl le_rfl)
            ((hXK X hX).mono hn1.le le_rfl le_rfl)).of_le (d' := e + 48) (by omega)
            (polyBound_mono (n' := n) (Nat.sub_le n 1) le_rfl)).apply (r := n + 3) le_rfl
            ((length_uaddEqZeroLaw_hyps _ _ (n - 1)).trans (by omega))
            ((z1.of_eq (by rw [hn1])).append (RealizesEach.cons Stop (RealizesEach.single Xtop)))
        have z2 : RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.zeroSeqs (uadd X (usumB b (Ys t))) 0 n) :=
          (((hCm X (usumB b (Ys t)) n K (e + 11) (hXK X hX) (hS t)).apply_nil rfl).mono_depth
            (d' := e + 48)).zeroSeqs_of_eqSeqs_zeroSeqs z1
        have e6 : RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
            (BitSeq.zeroSeqs X 0 (n - 1)) :=
          ((hEz X (usumB b (Ys t)) (n - 1) K (e + 11) ((hXK X hX).mono hn1.le le_rfl le_rfl)
            ((hS t).mono hn1.le le_rfl le_rfl)).of_le (d' := e + 48) (by omega)
            (polyBound_mono (n' := n) (Nat.sub_le n 1) le_rfl)).apply (r := n + 3) le_rfl
            ((length_uaddEqZeroLaw_hyps _ _ (n - 1)).trans (by omega))
            ((z2.of_eq (by rw [hn1])).append (RealizesEach.cons Xtop (RealizesEach.single Stop)))
        exact (e4.zeroSeqs_of_top Stop).append (e6.zeroSeqs_of_top Xtop)
      /-- Base: $\mathrm{Inv}_0$ is the hypothesis $\mathrm{usum}_b(\vec X)\equiv_n\underline0$
      of the law. -/
      have h0 : RealizesEach _ H (e + 48) _ (Inv 0) :=
        ((RealizesEach.zeroSeqs_of_hyps (hyps := H) (X := usumB b (Ys Xs.length))
          (fun P hP => List.mem_append_left _ (by
            rw [show Ys Xs.length = Xs from hYm] at hP; exact hP))
          (fun i _ hi => hS Xs.length i hi)).mono_depth (d' := e + 48)).of_eq (by
          change _ = BitSeq.zeroSeqs (usumB b (Ys (Xs.length - 0))) 0 n
          rw [Nat.sub_zero])
      /-- Step ($k<m$): $\mathrm{Inv}_{k+1}$ is the first half of one position down at
      $t=m-(k+1)$. -/
      have hstep : ∀ k < Xs.length,
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _ (Inv (k + 1)) := fun k hk =>
        (hdown (Xs.length - (k + 1)) k (usumList_pick Xs (Xs.length - (k + 1)))
          (hYs (Xs.length - (k + 1)) (by omega)).1 (by omega)
          (hYs (Xs.length - (k + 1)) (by omega)).2 (by omega)).left
      /-- Conclusions: every number $X$ of the list is the head of some $L_{t+1}$, and
      $X\equiv_n\underline0$ is the second half of one position down at $t$. -/
      have hconcl : RealizesEach _ (H ∪ {P | ∃ j ≤ Xs.length, P ∈ Inv j}) (e + 48) _
          (Xs.flatMap fun X => BitSeq.zeroSeqs X 0 n) :=
        (realizesEach_flatMap (List.range Xs.length) fun i hi =>
          (hdown (Xs.length - 1 - i) Xs.length (usumList_pick Xs (Xs.length - 1 - i))
            (hYs _ (by have := List.mem_range.1 hi; omega)).1
            (by have := List.mem_range.1 hi; omega)
            (hYs _ (by have := List.mem_range.1 hi; omega)).2 (Nat.sub_le _ _)).right).of_eq (by
          conv_rhs => rw [← usumList_pick_rev Xs]
          rw [List.flatMap_map])
      /-- Assembly: the unrolled induction over $k=0,\dots,m$ with $n$ sequents per
      invariant. -/
      have fin := RealizesEach.of_invariant Inv Xs.length (ℓ := n)
        (fun t _ => (BitSeq.length_zeroSeqs _ _ _).le) h0 hstep hconcl
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hmM) _) _)
      rw [hK] at fin'
      simp only [Ys, Inv] at fin'
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `usumEqZeroLaw.pack`. -/
def usumEqZeroLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (Xs : List (BitSeq V)) (W n : ℕ) :
    List (Derivation V) :=
  (usumEqZeroLaw.pack τ κ).1 V b Xs W n

/-- `usumEqZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:usumeqzerolaw-realized"
  (statement := /-- The statement `usumEqZeroLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumEqZeroLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs : List (BitSeq V)) (W n M e : ℕ),
      1 ≤ b → Xs.length ≤ 2 ^ b → W + Nat.clog 2 (Xs.length + 1) + 3 ≤ n →
      (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
        (usumEqZeroLaw b Xs W n).Realized (usumEqZeroLaw.gen τ κ V b Xs W n) (e + 48)
          (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (usumEqZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumEqZeroLaw_derivable`, from the pack. -/
theorem usumEqZeroLaw' : type_of% @TC0SubExp.ArithImpl.usumEqZeroLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumEqZeroLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b Xs W n M e h1 h2 h3 h4
  exact (hc b Xs W n M e h1 h2 h3 h4).derivable

end ArithImpl

end TC0SubExp
