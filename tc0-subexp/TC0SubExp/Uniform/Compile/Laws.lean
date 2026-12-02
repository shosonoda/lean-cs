import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.MulLaws
import TC0SubExp.Uniform.Arith.MulLawsSigned
import TC0SubExp.Uniform.Arith.SumLaws
import TC0SubExp.Uniform.Arith.ProdPackage
import TC0SubExp.Cert.Compile.Can

/-!
# The laws of the arithmetic package erased to natural-number variables (stage U4, part P2a)

The 22 laws of `ArithPackage` are laws over `ArithVar m B`, a type that depends on the data; a
certificate of a generator `xLaw.gen … B : List (Derivation (ArithVar m B))` cannot be stated.
The compile layer uses a law only through `Law.Derivable.assign` and its two chained forms
(`Cert/Compile/Can.lean`, Section 2), that is, substituted by interfaces over some type `V`.
This file gives every law a generator over `ℕ`, whose type does not depend on the data:

* `ArithVar.code` (injective) numbers the formal input bits, `inputN B t` is the `t`-th formal
  input as an interface over `ℕ`, `Law.erase L` is the law with its variables renamed;
* `decodeN m B xs z` is the substitution back from numbers to the bits of interfaces `xs t`; it
  sends numbers that code no formal input to the formula `z` (a default: every statement about
  it carries the hypothesis that `xs` agrees with the interfaces of the law on `t < m`, and
  bounds the size and the depth of `z` like those of the interfaces);
* `Law.Realized.assign_erase`, `assign_chain_erase`, `assign_chain_append_erase`: the realized
  forms of `Law.Derivable.assign`, `assign_chain`, `assign_chain_append` for an erased law; the
  generator is the erased generator followed by the substitution `decodeN`
  (`eraseAssign.gen`), after the derivations of the canonicality hypotheses
  (`eraseChain.gen`);
* the erased laws of the constructed package (`xLawN.gen`, `xLawN_realized`): the generator is
  the interface-level generator of the twin at `V = ℕ`, applied to `inputN`; its proof is the
  proof of the twin's pack with `input` replaced by `inputN`;
* `ArithPackageGen`: an arithmetic package with a generator for each of its 22 laws, and its
  instance `arithPackageGen` on the constructed package `arithPackage`.

Three laws are proved in full as templates (`addCanLawN`: two inputs; `sumSuccLawN`: a family
of `m + 1` inputs; `mulEqZeroLawN`: hypotheses beyond the canonicality of the inputs). The
other 19 are reported holes (`sorry` with `-- HINT:` and `-- TEMPLATE:` lines), so the instance
`arithPackageGen` is not a result before they are filled.
-/

namespace TC0SubExp

universe u v

open Formula ArithVar PTK

/-! ## 1. Codes of the formal input bits -/

/-- The code of a formal input bit: `sign t ↦ t (B + 1)`, `bit t i ↦ t (B + 1) + i + 1`. -/
@[blueprint "uni:arithvar-code"
  (statement := /-- The \emph{code} of a formal input bit of $\mathrm{ArithVar}(m,B)$: the sign
    bit of the $t$-th input has the code $t(B+1)$, its $i$-th magnitude bit the code
    $t(B+1)+i+1$. Distinct bits have distinct codes. -/)]
def ArithVar.code {m B : ℕ} : ArithVar m B → ℕ
  | .sign t => t.val * (B + 1)
  | .bit t i => t.val * (B + 1) + i.val + 1

namespace ArithImpl

/-- The `t`-th formal input of width `B` as an interface over `ℕ`: its bits are the variables
with the codes of the bits of `ArithVar.input t`. -/
@[blueprint "uni:input-n"
  (statement := /-- The $t$-th formal input of width $B$ over $\mathbb N$: the $B$-interface
    whose sign bit is the variable $t(B+1)$ and whose $i$-th magnitude bit is the variable
    $t(B+1)+i+1$. -/)]
def inputN (B t : ℕ) : Interface ℕ B where
  sign := .var (t * (B + 1))
  mag i := .var (t * (B + 1) + i.val + 1)

/-- The magnitude bits of `inputN` as a list over `List.range`. -/
theorem inputN_mags (B t : ℕ) :
    (inputN B t).mags = (List.range B).map fun i => Formula.var (t * (B + 1) + i + 1) := by
  simp [Interface.mags, inputN, List.ofFn_eq_map, List.finRange_eq_pmap_range, List.map_pmap]

/-- Renaming the formal inputs by their codes gives `inputN`. -/
theorem input_subst_code {m B : ℕ} (t : Fin m) :
    (ArithVar.input t : Interface (ArithVar m B) B).subst (fun v => .var v.code) =
      inputN B t := by
  simp [Interface.subst, ArithVar.input, inputN, ArithVar.code]

/-- The erased formal inputs have depth `0` and size `B + 1`. -/
theorem depth_size_inputN (B t : ℕ) : (inputN B t).depth = 0 ∧ (inputN B t).size = B + 1 := by
  have h := depth_size_input (m := t + 1) (B := B) ⟨t, Nat.lt_succ_self t⟩
  have e := input_subst_code (m := t + 1) (B := B) ⟨t, Nat.lt_succ_self t⟩
  simp only at e
  rw [← e]
  have hs := Interface.size_subst_le (θ := fun v : ArithVar (t + 1) B => Formula.var v.code)
    (M := 1) (fun _ => le_rfl) le_rfl (ArithVar.input ⟨t, Nat.lt_succ_self t⟩)
  have hd := Interface.depth_subst_le (θ := fun v : ArithVar (t + 1) B => Formula.var v.code)
    (e := 0) (fun _ => le_rfl) (ArithVar.input ⟨t, Nat.lt_succ_self t⟩)
  have hw := Interface.width_lt_size
    ((ArithVar.input ⟨t, Nat.lt_succ_self t⟩ : Interface (ArithVar (t + 1) B) B).subst
      fun v => Formula.var v.code)
  rw [h.1] at hd
  rw [h.2] at hs
  omega

/-! ## 2. Decoding and erased laws -/

/-- The decoding substitution: the variable `n` is the bit `n % (B + 1)` of the interface
`xs (n / (B + 1))` (`0` is the sign bit, `i + 1` the `i`-th magnitude bit); numbers of no formal
input (`n / (B + 1) ≥ m`) go to the formula `z`. Every statement about `decodeN` bounds the size
and the depth of `z` by those of the interfaces (the depth of `⊥` is `1`, so a fixed default
would add `1` to the depth of an instance of depth `0`): at `V = ℕ` take `z = .var 0`, for
`m ≥ 1` take `z = (xs 0).sign`. -/
@[blueprint "uni:decode-n"
  (statement := /-- The \emph{decoding substitution} for $m$ interfaces $X_0,X_1,\dots$ of width
    $B$ and a formula $z$: the variable $n$ with $t=\lfloor n/(B+1)\rfloor<m$ and
    $r=n\bmod(B+1)$ is sent to the sign bit of $X_t$ if $r=0$ and to its magnitude bit $r-1$
    otherwise; every other variable is sent to $z$. On the codes of the formal input bits it is
    the substitution of the interfaces $X_t$ for the formal inputs. -/)]
def decodeN {V : Type u} (m B : ℕ) (xs : ℕ → Interface V B) (z : Formula V) (n : ℕ) :
    Formula V :=
  if n / (B + 1) < m then
    (if n % (B + 1) = 0 then (xs (n / (B + 1))).sign
     else (xs (n / (B + 1))).mags.getD (n % (B + 1) - 1) z)
  else z

/-- On the code of a formal input bit, `decodeN` is the substitution `ArithVar.assign`. -/
theorem decodeN_code {V : Type u} {m B : ℕ} (xs : Fin m → Interface V B) (xs' : ℕ → Interface V B)
    (hxs : ∀ t : Fin m, xs' t = xs t) (z : Formula V) (v : ArithVar m B) :
    decodeN m B xs' z v.code = ArithVar.assign xs v := by
  cases v with
  | sign t =>
    have hdiv : t.val * (B + 1) / (B + 1) = t.val := Nat.mul_div_cancel _ (Nat.succ_pos B)
    simp [decodeN, ArithVar.code, ArithVar.assign, hdiv, hxs]
  | bit t i =>
    have hlt : i.val + 1 < B + 1 := by omega
    have hdiv : (t.val * (B + 1) + i.val + 1) / (B + 1) = t.val := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos B),
        Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : (t.val * (B + 1) + i.val + 1) % (B + 1) = i.val + 1 := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    simp [decodeN, ArithVar.code, ArithVar.assign, hdiv, hmod, hxs, Interface.mags]

/-- Every value of `decodeN` is a bit of one of the interfaces `xs t`, `t < m`, or `z`. -/
theorem decodeN_cases {V : Type u} (m B : ℕ) (xs : ℕ → Interface V B) (z : Formula V) (n : ℕ) :
    decodeN m B xs z n = z ∨ ∃ t < m, decodeN m B xs z n ∈ (xs t).bits := by
  unfold decodeN
  split_ifs with h1 h2
  · exact Or.inr ⟨_, h1, List.mem_cons_self⟩
  · rcases Nat.lt_or_ge (n % (B + 1) - 1) (xs (n / (B + 1))).mags.length with h3 | h3
    · refine Or.inr ⟨_, h1, List.mem_cons_of_mem _ ?_⟩
      rw [List.getD_eq_getElem _ _ h3]
      exact List.getElem_mem h3
    · exact Or.inl (List.getD_eq_default _ _ h3)
  · exact Or.inl rfl

/-- The values of `decodeN` have size at most `M` if the interfaces `xs t`, `t < m`, and the
formula `z` do. -/
theorem size_decodeN_le {V : Type u} {m B : ℕ} {xs : ℕ → Interface V B} {z : Formula V} {M : ℕ}
    (hM : ∀ t < m, (xs t).size ≤ M) (hz : z.size ≤ M) (n : ℕ) :
    (decodeN m B xs z n).size ≤ M := by
  rcases decodeN_cases m B xs z n with h | ⟨t, ht, hmem⟩
  · rw [h]
    exact hz
  · exact (Formula.size_le_sizeList hmem).trans (hM t ht)

/-- The values of `decodeN` have depth at most `e` if the interfaces `xs t`, `t < m`, and the
formula `z` do. -/
theorem depth_decodeN_le {V : Type u} {m B : ℕ} {xs : ℕ → Interface V B} {z : Formula V} {e : ℕ}
    (he : ∀ t < m, (xs t).depth ≤ e) (hz : z.depth ≤ e) (n : ℕ) :
    (decodeN m B xs z n).depth ≤ e := by
  rcases decodeN_cases m B xs z n with h | ⟨t, ht, hmem⟩
  · rw [h]
    exact hz
  · exact (Formula.depth_le_depthList hmem).trans (he t ht)

end ArithImpl

/-- The erased law: `L` with its formal input bits renamed to their codes. -/
@[blueprint "uni:law-erase"
  (statement := /-- The \emph{erasure} of a law $L$ over $\mathrm{ArithVar}(m,B)$: the law over
    $\mathbb N$ obtained by renaming every formal input bit to its code. -/)]
abbrev Law.erase {m B : ℕ} (L : Law (ArithVar m B)) : Law ℕ := L.subst fun v => .var v.code

namespace Law

variable {V : Type u} {W : Type v} {X : Type*}

/-- Two substitutions in a row. -/
theorem subst_subst (θ : V → Formula W) (η : W → Formula X) (L : Law V) :
    (L.subst θ).subst η = L.subst fun v => (θ v).subst η := by
  simp [Law.subst, List.map_map, Function.comp_def, Sequent.subst_subst]

end Law

namespace ArithImpl

/-- The erased law substituted by `decodeN` is the instance of the law at the interfaces. -/
theorem erase_subst_decodeN {V : Type u} {m B : ℕ} (L : Law (ArithVar m B))
    (xs : Fin m → Interface V B) (xs' : ℕ → Interface V B) (hxs : ∀ t : Fin m, xs' t = xs t)
    (z : Formula V) :
    (Law.erase L).subst (decodeN m B xs' z) = L.subst (ArithVar.assign xs) := by
  rw [Law.erase, Law.subst_subst]
  congr 1
  funext v
  simp [decodeN_code xs xs' hxs]


/-! ## 3. The instance of an erased law at given interfaces -/

/-- The generator of an instance of an erased law: the substitution `decodeN` applied to every
line of every member of the erased generator `πs`. -/
@[blueprint "uni:erase-assign-gen"
  (statement := /-- The generator of the instance of an erased law at interfaces
    $X_0,\dots,X_{m-1}$: the decoding substitution applied to every line of every member of the
    generator of the erased law. -/)]
def eraseAssign.gen {V : Type u} (m B : ℕ) (xs : ℕ → Interface V B) (z : Formula V)
    (πs : List (Derivation ℕ)) : List (Derivation V) :=
  πs.map (List.map (Sequent.subst (decodeN m B xs z)))

/-- The generator of an instance of an erased law with its canonicality hypotheses
discharged: the derivations `σ 0, …, σ (m - 1)` of the canonicality sequents of the
interfaces, in front of every member of `eraseAssign.gen`. -/
@[blueprint "uni:erase-chain-gen"
  (statement := /-- The generator of the instance of an erased law with discharged
    canonicality hypotheses: the derivations $\sigma_0,\dots,\sigma_{m-1}$ of the
    canonicality sequents of the interfaces, concatenated, in front of every member of the
    generator of the instance. -/)]
def eraseChain.gen {V : Type u} (m B : ℕ) (xs : ℕ → Interface V B) (z : Formula V)
    (σ : ℕ → Derivation V) (πs : List (Derivation ℕ)) : List (Derivation V) :=
  (eraseAssign.gen m B xs z πs).map ((List.range m).flatMap σ ++ ·)

/-- The bounds on the interfaces `xs t`, `t : Fin m`, are bounds on `xs' t`, `t < m`. -/
theorem bounds_of_agree {V : Type u} {m B : ℕ} {xs : Fin m → Interface V B}
    {xs' : ℕ → Interface V B} (hxs : ∀ t : Fin m, xs' t = xs t) {M e : ℕ}
    (hM : ∀ t, (xs t).size ≤ M) (he : ∀ t, (xs t).depth ≤ e) :
    (∀ t < m, (xs' t).size ≤ M) ∧ ∀ t < m, (xs' t).depth ≤ e :=
  ⟨fun t ht => (hxs ⟨t, ht⟩).symm ▸ hM ⟨t, ht⟩, fun t ht => (hxs ⟨t, ht⟩).symm ▸ he ⟨t, ht⟩⟩

end ArithImpl

open ArithImpl in
/-- `Law.Derivable.assign` for an erased law, with the generator named: the erased generator
followed by the substitution `decodeN`. -/
@[blueprint "uni:law-realized-assign-erase"
  (statement := /-- \emph{Instance of an erased law, with realizers.} Let $L$ be a law on $m$
    formal inputs of width $B$ whose erasure is realized by $(\pi_1,\dots,\pi_t)$ with depth $d$
    and size $s$, and let $X_0,\dots,X_{m-1}$ be $B$-interfaces of size $\le M$ and depth
    $\le e$ ($M\ge1$), and $z$ a formula of size $\le M$ and depth $\le e$. Then the decoding
    substitution applied to every line of every $\pi_j$ realizes the instance
    $L[X_0,\dots,X_{m-1}]$ with depth $d+e$ and size $sM$. -/)]
theorem Law.Realized.assign_erase {V : Type u} {m B : ℕ} {L : Law (ArithVar m B)}
    {πs : List (Derivation ℕ)} {d s : ℕ} (h : (Law.erase L).Realized πs d s)
    (xs : Fin m → Interface V B) (xs' : ℕ → Interface V B) (hxs : ∀ t : Fin m, xs' t = xs t)
    (z : Formula V) {M e : ℕ} (hM : ∀ t, (xs t).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ t, (xs t).depth ≤ e) (hz : z.size ≤ M) (hze : z.depth ≤ e) :
    (L.subst (ArithVar.assign xs)).Realized (eraseAssign.gen m B xs' z πs) (d + e) (s * M) := by
  rw [← erase_subst_decodeN L xs xs' hxs z]
  obtain ⟨hM', he'⟩ := bounds_of_agree hxs hM he
  exact h.subst (size_decodeN_le hM' hz) h1 (depth_decodeN_le he' hze)

open ArithImpl in
/-- `Law.Derivable.assign_chain_append` for an erased law, with the generator named. -/
@[blueprint "uni:law-realized-assign-chain-append-erase"
  (statement := /-- \emph{Instance of an erased law with provably canonical operands, further
    hypotheses, with realizers.} Let $L$ be a law on $m$ formal inputs of width $B$ with
    hypotheses $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1}),H_1,\dots,H_r$, whose erasure is
    realized with depth $d$ and size $s$. Let $X_0,\dots,X_{m-1}$ and $z$ be as for the instance
    of an erased law, and let $\sigma_i$ realize
    $\mathsf{PTK}[D,t_i]\vdash_{\mathcal H}\mathrm{Can}(X_i)$ with $D\ge d+e$. Then the
    members of the generator of the instance, each after the concatenation of the $\sigma_i$,
    realize the conclusions of $L[\vec X]$ with depth $D$ and size $\sum_it_i+sM$, from
    $\mathcal H\cup\{H_1[\vec X],\dots,H_r[\vec X]\}$. -/)]
theorem Law.Realized.assign_chain_append_erase {V : Type u} {m B : ℕ} {L : Law (ArithVar m B)}
    {πs : List (Derivation ℕ)} {d s : ℕ} (h : (Law.erase L).Realized πs d s)
    (Hs : List (Sequent (ArithVar m B))) (hL : L.hyps = ArithVar.canSeqs m B ++ Hs)
    {hyps : Set (Sequent V)} (xs : Fin m → Interface V B) (xs' : ℕ → Interface V B)
    (hxs : ∀ t : Fin m, xs' t = xs t) (z : Formula V) {M e D : ℕ} {t : Fin m → ℕ}
    {σ : ℕ → Derivation V} (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ i, (xs i).depth ≤ e) (hz : z.size ≤ M) (hze : z.depth ≤ e) (hD : d + e ≤ D)
    (hcan : ∀ i : Fin m, Realizes (σ i) hyps D (t i) (xs i).canSeq) :
    RealizesEach (eraseChain.gen m B xs' z σ πs)
      (hyps ∪ {H | H ∈ Hs.map (Sequent.subst (ArithVar.assign xs))}) D (∑ i, t i + s * M)
      (L.subst (ArithVar.assign xs)).concl := by
  have key := h.assign_erase xs xs' hxs z hM h1 he hz hze
  unfold eraseChain.gen
  refine List.forall₂_map_left_iff.2 (List.Forall₂.imp (fun π S hπ => ?_) key)
  have hfl : (List.range m).flatMap σ = (List.finRange m).flatMap fun i : Fin m => σ i.val := by
    rw [← List.map_coe_finRange_eq_range]
    exact List.flatMap_map ..
  have hsum : ∑ i, t i = ((List.finRange m).map t).sum := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [hfl, hsum]
  refine Realizes.chain_list (List.finRange m) (f := fun i => (xs i).canSeq)
    (fun i _ => (hcan i).mono_hyps Set.subset_union_left) ((hπ.mono hD le_rfl ?_))
  intro H hH
  have hH' : H ∈ (ArithVar.canSeqs m B ++ Hs).map (Sequent.subst (ArithVar.assign xs)) := by
    rw [← hL]
    exact hH
  rw [List.map_append, ArithVar.canSeqs_subst_assign, List.mem_append, List.mem_ofFn] at hH'
  rcases hH' with ⟨i, rfl⟩ | hH'
  · exact Or.inr (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  · exact Or.inl (Or.inr hH')

open ArithImpl in
/-- `Law.Derivable.assign_chain` for an erased law, with the generator named. -/
@[blueprint "uni:law-realized-assign-chain-erase"
  (statement := /-- \emph{Instance of an erased law with provably canonical operands, with
    realizers.} As the previous statement, for a law whose hypotheses are exactly
    $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})$: the conclusions of $L[\vec X]$ are
    realized from $\mathcal H$ with depth $D$ and size $\sum_it_i+sM$. -/)]
theorem Law.Realized.assign_chain_erase {V : Type u} {m B : ℕ} {L : Law (ArithVar m B)}
    {πs : List (Derivation ℕ)} {d s : ℕ} (h : (Law.erase L).Realized πs d s)
    (hL : L.hyps = ArithVar.canSeqs m B) {hyps : Set (Sequent V)} (xs : Fin m → Interface V B)
    (xs' : ℕ → Interface V B) (hxs : ∀ t : Fin m, xs' t = xs t) (z : Formula V) {M e D : ℕ}
    {t : Fin m → ℕ} {σ : ℕ → Derivation V} (hM : ∀ i, (xs i).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ i, (xs i).depth ≤ e) (hz : z.size ≤ M) (hze : z.depth ≤ e) (hD : d + e ≤ D)
    (hcan : ∀ i : Fin m, Realizes (σ i) hyps D (t i) (xs i).canSeq) :
    RealizesEach (eraseChain.gen m B xs' z σ πs) hyps D (∑ i, t i + s * M)
      (L.subst (ArithVar.assign xs)).concl := by
  refine (h.assign_chain_append_erase [] (by simpa using hL) xs xs' hxs z hM h1 he hz hze hD
    hcan).mono_hyps ?_
  rintro H (hH | hH)
  · exact hH
  · simp at hH

namespace ArithImpl

/-! ## 4. Tools for the erased laws -/

/-- Renaming the formal input bits by their codes does not increase size and depth. -/
theorem size_depth_subst_code {m B B' : ℕ} (x : Interface (ArithVar m B) B') :
    (x.subst fun v => Formula.var v.code).size ≤ x.size ∧
      (x.subst fun v => Formula.var v.code).depth ≤ x.depth := by
  have hs := Interface.size_subst_le (θ := fun v : ArithVar m B => Formula.var v.code)
    (M := 1) (fun _ => le_rfl) le_rfl x
  have hd := Interface.depth_subst_le (θ := fun v : ArithVar m B => Formula.var v.code)
    (e := 0) (fun _ => le_rfl) x
  omega

/-- The canonicality hypotheses of an erased law: the canonicality sequents of the erased
formal inputs. -/
theorem canSeqs_map_subst_code (m B : ℕ) :
    (ArithVar.canSeqs m B).map (Sequent.subst fun v => Formula.var v.code) =
      List.ofFn fun t : Fin m => (inputN B t).canSeq := by
  simp [ArithVar.canSeqs, List.map_ofFn, Function.comp_def, Interface.canSeq_subst,
    input_subst_code]

/-- The canonicality sequent of an erased formal input is a hypothesis of the erased law. -/
theorem mem_canSeqs_erase {m B : ℕ} (t : Fin m) :
    (inputN B t).canSeq ∈
      (ArithVar.canSeqs m B).map (Sequent.subst fun v => Formula.var v.code) := by
  rw [canSeqs_map_subst_code]
  exact List.mem_ofFn.2 ⟨t, rfl⟩

/-- The hypotheses of an erased law whose hypotheses are the canonicality sequents, as the list
of the canonicality sequents of the erased inputs (for the generators that take the list of
hypotheses, `mulI_assoc.gen` and `mulI_add.gen`). -/
theorem listHyps_erase {m B : ℕ} (L : Law (ArithVar m B)) (hL : L.hyps = ArithVar.canSeqs m B) :
    ListHyps {H | H ∈ (Law.erase L).hyps} (List.ofFn fun t : Fin m => (inputN B t).canSeq) :=
  ⟨fun P => by
    change P ∈ L.hyps.map _ ↔ _
    rw [hL, canSeqs_map_subst_code]⟩

/-! ## 5. The template laws -/

/-! ### Template 1: canonicity of `Add` (two inputs) -/

/-- The erased generator of `addCanLaw`: the generator of `addI_can` at `V = ℕ` on the erased
formal inputs. -/
@[blueprint "uni:addcanlaw-n-gen"
  (statement := /-- The generator of the erased law $\mathrm{Can}(x),\mathrm{Can}(y)\vdash
    \mathrm{Can}(\mathsf{Add}(x,y))$: the generator of the canonicality of $\mathsf{Add}$ over
    $\mathbb N$, applied to the two erased formal inputs. -/)]
def addCanLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  [addI_can.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (inputN B 1)]

/-- The conclusions of the erased law `addCanLaw`. -/
theorem addCanLawN_concl (B : ℕ) :
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addCanLaw B)).concl =
      [(addI (inputN B 0) (inputN B 1)).canSeq] := by
  simp only [Law.erase, Law.subst_hyps_concl, addCanLaw_concl, List.map_cons, List.map_nil,
    Interface.canSeq_subst, addI_subst]
  simp only [input_subst_code]
  rfl

/-- The erased law `addCanLaw` is realized by `addCanLawN.gen` (the proof of the twin's pack
with the erased formal inputs). -/
@[blueprint "uni:addcanlaw-n-realized"
  (statement := /-- The erasure of the law
    $\mathrm{Can}(x),\mathrm{Can}(y)\vdash\mathrm{Can}(\mathsf{Add}(x,y))$ of the addition
    template is realized by its erased generator with depth $80$ and size $cB^c$. -/)]
theorem addCanLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAdd addTemplate).addCanLaw B)).Realized (addCanLawN.gen B)
      addD₀ (c * B ^ c) := by
  classical
  obtain ⟨c₁, h₁⟩ := addI_can_realizes isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The erased formal inputs have size $B+1$ and depth $0$: depth $27\le d_0$. -/
    have key := h₁ {H | H ∈ (Law.erase ((ArithTemplates.ofAdd addTemplate).addCanLaw B)).hyps}
      (inputN B 0) (inputN B 1) (B + 1) 0 (depth_size_inputN B 0).2.le
      (depth_size_inputN B 1).2.le (depth_size_inputN B 0).1.le (depth_size_inputN B 1).1.le
    have fin := Law.Realized.of_concl_eq
      ((RealizesEach.single key).mono_bounds (d' := addD₀) (by decide) le_rfl)
      (addCanLawN_concl B)
    exact fin
  case hg => poly_bdd

/-! ### Template 2: the recurrence of `Sum` (a family of `m + 1` inputs) -/

/-- The erased generator of `sumSuccLaw`: the generator of `sumI_succ` at `V = ℕ` on the family
of the erased formal inputs. -/
@[blueprint "uni:sumsucclaw-n-gen"
  (statement := /-- The generator of the erased law
    $\mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)$:
    the generator of the recurrence of $\mathsf{Sum}$ over $\mathbb N$, applied to the family
    of the $m+1$ erased formal inputs. -/)]
def sumSuccLawN.gen (m B : ℕ) : List (Derivation ℕ) :=
  sumI_succ.gen tautFam (carryRecGen tautFam) ℕ m B fun t => inputN B t

/-- The conclusions of the erased law `sumSuccLaw`. -/
theorem sumSuccLawN_concl (m B : ℕ) :
    (Law.erase ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B)).concl =
      (sumI (fun t : Fin (m + 1) => inputN B t) ≐
        addI ((sumI fun t : Fin m => inputN B (t.castSucc : Fin (m + 1))).pad
            (le_max_left (B + Nat.clog 2 (m + 1)) B))
          ((inputN B (Fin.last m : Fin (m + 1))).pad
            (le_max_right (B + Nat.clog 2 (m + 1)) B))) := by
  simp only [Law.erase, Law.subst_hyps_concl, sumSuccLaw_concl, Interface.eqSeqs_subst,
    addI_subst, Interface.subst_pad, sumI_subst, input_subst_code]

/-- The erased law `sumSuccLaw` is realized by `sumSuccLawN.gen`. -/
@[blueprint "uni:sumsucclaw-n-realized"
  (statement := /-- The erasure of the recurrence law of the iterated-addition template is
    realized by its erased generator with depth $100$ and size $c(m+1+B)^c$. -/)]
theorem sumSuccLawN_realized : ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B)).Realized
      (sumSuccLawN.gen m B) sumD₀ (c * (m + 1 + B) ^ c) := by
  obtain ⟨c₁, h₁⟩ := sumI_succ_realizesEach isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
  case main =>
    /-- All sizes are expressed in $k=m+1+B\ge1$. The erased formal inputs have size
    $B+1\le k+1$ and depth $0$: depth $80\le d_0$. -/
    obtain ⟨k, hk⟩ : ∃ k, k = m + 1 + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ (Law.erase ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B)).hyps}
      (fun t : Fin (m + 1) => inputN B t) k (k + 1) 0
      (by omega) (fun t => (depth_size_inputN B t).2.le.trans (by omega))
      (fun t => (depth_size_inputN B t).1.le)
    have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := sumD₀) (by decide))
      (sumSuccLawN_concl m B)
    exact fin
  case hg => poly_bdd

/-! ### Template 3: no zero divisors (hypotheses beyond canonicity) -/

/-- The erased hypotheses of `mulEqZeroLaw` beyond the canonicality of the inputs: the
nonvanishing sequent of the first erased input and the sequents of
`Mul(x, y) ≐ 0`. -/
theorem mulEqZeroLawN_hyps (B : ℕ) :
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw
      B)).hyps =
      (ArithVar.canSeqs 2 B).map (Sequent.subst fun v => Formula.var v.code) ++
        [(inputN B 0).nzSeq] ++
        (mulI (inputN B 0) (inputN B 1) ≐ Interface.const (2 * B) 0) := by
  simp only [Law.erase, Law.subst_hyps_concl, mulEqZeroLaw_hyps, List.map_append,
    List.map_cons, List.map_nil, Interface.nzSeq_subst, Interface.eqSeqs_subst, mulI_subst,
    Interface.subst_const, input_subst_code]
  rfl

/-- The erased generator of `mulEqZeroLaw`: the generator of `mulI_eqZero` at `V = ℕ` on the
erased formal inputs, with the hypotheses of the erased law as one-line derivations. -/
@[blueprint "uni:muleqzerolaw-n-gen"
  (statement := /-- The generator of the erased law
    $\mathrm{Can}(x),\mathrm{Can}(y),\ x\ne0,\ \mathsf{Mul}(x,y)\doteq\underline0\vdash
    y\doteq\underline0$: the generator of the law of no zero divisors over $\mathbb N$,
    applied to the two erased formal inputs and to the hypotheses of the erased law, each as a
    derivation of one line. -/)]
def mulEqZeroLawN.gen (B : ℕ) : List (Derivation ℕ) :=
  mulI_eqZero.gen tautFam (carryRecGen tautFam) ℕ B (inputN B 0) (inputN B 1)
    (hypLe.gen (inputN B 1).canSeq) (hypLe.gen (inputN B 0).nzSeq)
    ((mulI (inputN B 0) (inputN B 1) ≐ Interface.const (2 * B) 0).map hypLe.gen)

/-- The erased law `mulEqZeroLaw` is realized by `mulEqZeroLawN.gen`. -/
@[blueprint "uni:muleqzerolaw-n-realized"
  (statement := /-- The erasure of the law of no zero divisors of the multiplication template
    is realized by its erased generator with depth $120$ and size $cB^c$. -/)]
theorem mulEqZeroLawN_realized : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw
      B)).Realized (mulEqZeroLawN.gen B) mulD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_eqZero_realizesEach.{0} isTautGen_tautFam
    (isCarryRecGen_carryRecGen.{0} isTautGen_tautFam)
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Realized.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The hypotheses of the erased law: $\mathrm{Can}(y)$ and $\Rightarrow x_0,\dots,x_{B-1}$
    (size $\le B+2$) and the sequents of $\mathsf{Mul}(x,y)\doteq\underline0$ (size
    $\le2K+3$ and depth $\le16$, where $K=6539\,(B+1)^7+2B+1$ bounds the sizes of
    $\mathsf{Mul}(x,y)$ and of $\underline0$); depth $58\le d_0$. -/
    have hH : ∀ P, P ∈ (ArithVar.canSeqs 2 B).map (Sequent.subst fun v => Formula.var v.code) ++
        [(inputN B 0).nzSeq] ++ (mulI (inputN B 0) (inputN B 1) ≐ Interface.const (2 * B) 0) →
        P ∈ {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
          mulTemplate).mulEqZeroLaw B)).hyps} := fun P hP => by
      rw [Set.mem_ofPred_eq, mulEqZeroLawN_hyps]
      exact hP
    have hin₀ := depth_size_inputN B 0
    have hin₁ := depth_size_inputN B 1
    have hsd₁ := size_depth_canSeq_le (x := inputN B 1) le_rfl le_rfl
    have hsd₀ := size_depth_nzSeq (inputN B 0)
    have hcan : Realizes _ {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate
          sumTemplate mulTemplate).mulEqZeroLaw B)).hyps}
        (0 + 58) (B + 2) (inputN B 1).canSeq :=
      Realizes.hyp_le
        (hH _ (List.mem_append_left _ (List.mem_append_left _ (mem_canSeqs_erase 1))))
        (by omega) (by omega)
    have hnz : Realizes _ {H | H ∈ (Law.erase ((ArithTemplates.ofAddSumMul addTemplate
          sumTemplate mulTemplate).mulEqZeroLaw B)).hyps}
        (0 + 58) (B + 2) (inputN B 0).nzSeq :=
      Realizes.hyp_le (hH _ (by simp)) (by omega) (by omega)
    have hmul : mulI (inputN B 0) (inputN B 1) =
        (mulTemplate B).subst fun v => Formula.var v.code := by
      simp [mulTemplate, mulI_subst, input_subst_code]
    have hw := size_depth_subst_code (mulTemplate B)
    rw [← hmul] at hw
    have hw₁ := size_mulTemplate_le B
    have hw₂ := depth_mulTemplate_le B
    have ho := size_depth_const_zero (V := ℕ) (2 * B)
    have hsd := fun S hS => size_depth_of_mem_interface_eqSeqs
      (w := mulI (inputN B 0) (inputN B 1))
      (w' := (Interface.const (2 * B) 0 : Interface ℕ (2 * B)))
      (M := 6539 * (B + 1) ^ 7 + (2 * B + 1)) (e := 15) (S := S)
      ((hw.1.trans hw₁).trans (Nat.le_add_right _ _)) (ho.1.trans (Nat.le_add_left _ _))
      (hw.2.trans hw₂) (ho.2.trans (by omega)) hS
    have hweq := RealizesEach.of_hyps (d := 0 + 58)
      (fun S hS => hH S (List.mem_append_right _ hS))
      (fun S hS => (hsd S hS).2.trans (by omega)) (fun S hS => (hsd S hS).1)
    have key := h₁ _ (inputN B 0) (inputN B 1) (B + 1) 0 _ _ _ hin₀.2.le hin₁.2.le
      hin₀.1.le hin₁.1.le hcan hnz hweq
    have hc : (Law.erase ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
        mulTemplate).mulEqZeroLaw B)).concl = (inputN B 1 ≐ Interface.const B 0) := by
      simp only [Law.erase, Law.subst_hyps_concl, ArithTemplates.mulEqZeroLaw,
        Interface.eqSeqs_subst, Interface.subst_const, input_subst_code]
      rfl
    have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide)) hc
    exact fin
  case hg => poly_bdd

end ArithImpl

/-! ## 6. Packages with erased law generators -/

/-- An arithmetic package with a generator over `ℕ` for each of its 22 laws: the generator
realizes the erased law with the bounds of the package (`d₀`, `c₀`). These are the only
derivations of laws that the compile layer uses (through `Law.Realized.assign_erase`,
`assign_chain_erase`, `assign_chain_append_erase`). A structure with `Prop` fields: its
instance on the constructed package is `ArithImpl.arithPackageGen`. -/
@[blueprint "uni:arith-package-gen"
  (statement := /-- An \emph{arithmetic package with law generators} is an arithmetic package
    together with, for each of its 22 laws, a function from the parameters of the law
    ($B$; $m,B$; $B,B'$ with $B\le B'$; $m,B,B'$ with $B\le B'$) to lists of lists of lines
    over $\mathbb N$ that realizes the erasure of the law with depth $d_0$ and the size bound of
    the package ($c_0B^{c_0}$, $c_0(m+B)^{c_0}$, $c_0B'^{c_0}$, $c_0(m+B')^{c_0}$ or
    $c_0(m+1+B)^{c_0}$, as for its derivability). -/)]
structure ArithPackageGen extends ArithPackage where
  /-- The erased generator of the law I2: `Can(x), Can(y) ⊢ Can(Add(x, y))`. -/
  addCanGen : ℕ → List (Derivation ℕ)
  /-- The erased law `addCanLaw` is realized by `addCanGen`. -/
  addCanLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.addCanLaw B)).Realized (addCanGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I2: `Can(x), Can(y) ⊢ Can(Mul(x, y))`. -/
  mulCanGen : ℕ → List (Derivation ℕ)
  /-- The erased law `mulCanLaw` is realized by `mulCanGen`. -/
  mulCanLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.mulCanLaw B)).Realized (mulCanGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I2: `Can(x⃗) ⊢ Can(Sum_m(x⃗))`. -/
  sumCanGen : ℕ → ℕ → List (Derivation ℕ)
  /-- The erased law `sumCanLaw` is realized by `sumCanGen`. -/
  sumCanLaw_realized : ∀ m B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.sumCanLaw m B)).Realized (sumCanGen m B) d₀ (c₀ * (m + B) ^ c₀)
  /-- The erased generator of the law I2: `Can(x⃗) ⊢ Can(Prod_m(x⃗))`. -/
  prodCanGen : ℕ → ℕ → List (Derivation ℕ)
  /-- The erased law `prodCanLaw` is realized by `prodCanGen`. -/
  prodCanLaw_realized : ∀ m B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.prodCanLaw m B)).Realized (prodCanGen m B) d₀ (c₀ * (m + B) ^ c₀)
  /-- The erased generator of the law I2: `Add_{B'}(pad x, pad y) ≐ Add_B(x, y)`. -/
  addPaddingGen : (B B' : ℕ) → B ≤ B' → List (Derivation ℕ)
  /-- The erased law `addPaddingLaw` is realized by `addPaddingGen`. -/
  addPaddingLaw_realized : ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (Law.erase (toArithTemplates.addPaddingLaw B B' h)).Realized (addPaddingGen B B' h) d₀
      (c₀ * B' ^ c₀)
  /-- The erased generator of the law I2: `Mul_{B'}(pad x, pad y) ≐ Mul_B(x, y)`. -/
  mulPaddingGen : (B B' : ℕ) → B ≤ B' → List (Derivation ℕ)
  /-- The erased law `mulPaddingLaw` is realized by `mulPaddingGen`. -/
  mulPaddingLaw_realized : ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (Law.erase (toArithTemplates.mulPaddingLaw B B' h)).Realized (mulPaddingGen B B' h) d₀
      (c₀ * B' ^ c₀)
  /-- The erased generator of the law I2: `Sum_{m,B'}(pad x⃗) ≐ Sum_{m,B}(x⃗)`. -/
  sumPaddingGen : (m B B' : ℕ) → B ≤ B' → List (Derivation ℕ)
  /-- The erased law `sumPaddingLaw` is realized by `sumPaddingGen`. -/
  sumPaddingLaw_realized : ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (Law.erase (toArithTemplates.sumPaddingLaw m B B' h)).Realized (sumPaddingGen m B B' h) d₀
      (c₀ * (m + B') ^ c₀)
  /-- The erased generator of the law I2: `Prod_{m,B'}(pad x⃗) ≐ Prod_{m,B}(x⃗)`. -/
  prodPaddingGen : (m B B' : ℕ) → B ≤ B' → List (Derivation ℕ)
  /-- The erased law `prodPaddingLaw` is realized by `prodPaddingGen`. -/
  prodPaddingLaw_realized : ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (Law.erase (toArithTemplates.prodPaddingLaw m B B' h)).Realized (prodPaddingGen m B B' h) d₀
      (c₀ * (m + B') ^ c₀)
  /-- The erased generator of the law I3: commutativity of addition. -/
  addCommGen : ℕ → List (Derivation ℕ)
  /-- The erased law `addCommLaw` is realized by `addCommGen`. -/
  addCommLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.addCommLaw B)).Realized (addCommGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3: associativity of addition. -/
  addAssocGen : ℕ → List (Derivation ℕ)
  /-- The erased law `addAssocLaw` is realized by `addAssocGen`. -/
  addAssocLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.addAssocLaw B)).Realized (addAssocGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3: `Add(x, 0) ≐ x`. -/
  addZeroGen : ℕ → List (Derivation ℕ)
  /-- The erased law `addZeroLaw` is realized by `addZeroGen`. -/
  addZeroLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.addZeroLaw B)).Realized (addZeroGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3: `Add(x, Neg x) ≐ 0`. -/
  addNegGen : ℕ → List (Derivation ℕ)
  /-- The erased law `addNegLaw` is realized by `addNegGen`. -/
  addNegLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.addNegLaw B)).Realized (addNegGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3: commutativity of multiplication. -/
  mulCommGen : ℕ → List (Derivation ℕ)
  /-- The erased law `mulCommLaw` is realized by `mulCommGen`. -/
  mulCommLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.mulCommLaw B)).Realized (mulCommGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3: associativity of multiplication. -/
  mulAssocGen : ℕ → List (Derivation ℕ)
  /-- The erased law `mulAssocLaw` is realized by `mulAssocGen`. -/
  mulAssocLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.mulAssocLaw B)).Realized (mulAssocGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3: `Mul(x, 1) ≐ x`. -/
  mulOneGen : ℕ → List (Derivation ℕ)
  /-- The erased law `mulOneLaw` is realized by `mulOneGen`. -/
  mulOneLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.mulOneLaw B)).Realized (mulOneGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3: distributivity. -/
  mulAddGen : ℕ → List (Derivation ℕ)
  /-- The erased law `mulAddLaw` is realized by `mulAddGen`. -/
  mulAddLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.mulAddLaw B)).Realized (mulAddGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3 (O1): nonnegativity of squares. -/
  sqNonnegGen : ℕ → List (Derivation ℕ)
  /-- The erased law `sqNonnegLaw` is realized by `sqNonnegGen`. -/
  sqNonnegLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.sqNonnegLaw B)).Realized (sqNonnegGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3 (O2): a sum of nonnegative numbers is nonnegative. -/
  addNonnegGen : ℕ → List (Derivation ℕ)
  /-- The erased law `addNonnegLaw` is realized by `addNonnegGen`. -/
  addNonnegLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.addNonnegLaw B)).Realized (addNonnegGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3 (O3): a nonnegative summand of a zero sum vanishes. -/
  addEqZeroGen : ℕ → List (Derivation ℕ)
  /-- The erased law `addEqZeroLaw` is realized by `addEqZeroGen`. -/
  addEqZeroLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.addEqZeroLaw B)).Realized (addEqZeroGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I3 (O4): no zero divisors. -/
  mulEqZeroGen : ℕ → List (Derivation ℕ)
  /-- The erased law `mulEqZeroLaw` is realized by `mulEqZeroGen`. -/
  mulEqZeroLaw_realized : ∀ B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.mulEqZeroLaw B)).Realized (mulEqZeroGen B) d₀ (c₀ * B ^ c₀)
  /-- The erased generator of the law I4: `Sum_{m+1}(x_0..x_m) ≐ Add(Sum_m(x_0..x_{m-1}), x_m)`. -/
  sumSuccGen : ℕ → ℕ → List (Derivation ℕ)
  /-- The erased law `sumSuccLaw` is realized by `sumSuccGen`. -/
  sumSuccLaw_realized : ∀ m B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.sumSuccLaw m B)).Realized (sumSuccGen m B) d₀
      (c₀ * (m + 1 + B) ^ c₀)
  /-- The erased generator of the law I4:
  `Prod_{m+1}(x_0..x_m) ≐ Mul(Prod_m(x_0..x_{m-1}), x_m)`. -/
  prodSuccGen : ℕ → ℕ → List (Derivation ℕ)
  /-- The erased law `prodSuccLaw` is realized by `prodSuccGen`. -/
  prodSuccLaw_realized : ∀ m B : ℕ, 1 ≤ B →
    (Law.erase (toArithTemplates.prodSuccLaw m B)).Realized (prodSuccGen m B) d₀
      (c₀ * (m + 1 + B) ^ c₀)

end TC0SubExp
