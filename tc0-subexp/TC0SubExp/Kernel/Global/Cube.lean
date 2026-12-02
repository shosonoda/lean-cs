import TC0SubExp.Kernel.GlobalDefs
import TC0SubExp.Atlas.Interface

/-!
# K5, part 1: the cube of an orbit

`Sig.cubePos`, `Sig.srcWord`, `Sig.tgtWord` are inverse bijections; the cells of an orbit are
the positions of its cube; padded rows and columns are labelled `false`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

/-! ## 2. The cube of an orbit -/

namespace Atlas

open Kernel

section Sig

variable {d L : ℕ}

@[blueprint "aux:global-cube-sym2-mk-inf-sup"
  (statement := /-- An unordered pair of letters is the pair of its smaller and its larger
    letter: $\{\min z,\max z\}=z$. -/)]
lemma cube_sym2_mk_inf_sup (z : Sym2 (Fin L)) : s(z.inf, z.sup) = z := by
  induction z using Sym2.inductionOn with
  | hf a b =>
    rw [Sym2.inf_mk, Sym2.sup_mk]
    rcases le_total a b with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    · rw [inf_eq_right.2 h, sup_eq_left.2 h, Sym2.eq_swap]

@[blueprint "aux:global-cube-sym2-is-diag-iff"
  (statement := /-- An unordered pair of letters consists of twice the same letter iff its
    smaller and its larger letter coincide. -/)]
lemma cube_sym2_isDiag_iff (z : Sym2 (Fin L)) : z.IsDiag ↔ z.inf = z.sup := by
  induction z using Sym2.inductionOn with
  | hf a b => rw [Sym2.mk_isDiag_iff, Sym2.inf_mk, Sym2.sup_mk, inf_eq_sup]

@[blueprint "aux:global-cube-mem-active-iff"
  (statement := /-- A direction $s$ is active in $\sigma$ iff $\sigma_s$ is not a pair of
    twice the same letter. -/)]
lemma Sig.cube_mem_active_iff (σ : Sig d L) (s : Fin d) : s ∈ σ.active ↔ ¬ (σ s).IsDiag := by
  simp [Sig.active]

@[blueprint "aux:global-cube-mem-antipode"
  (statement := /-- $i\in\bar p$ iff $i\notin p$. -/)]
lemma cube_mem_antipode {D : ℕ} (p : Pos D) (i : Fin D) : i ∈ antipode p ↔ i ∉ p := by
  simp [antipode, Finset.mem_symmDiff]

@[blueprint "aux:global-cube-antipode-antipode"
  (statement := /-- The antipode is an involution: $\bar{\bar p}=p$. -/)]
lemma cube_antipode_antipode {D : ℕ} (p : Pos D) : antipode (antipode p) = p := by
  ext i
  rw [cube_mem_antipode, cube_mem_antipode, not_not]

@[blueprint "aux:global-dir-index-some"
  (statement := /-- The local index is the inverse of the enumeration of the active
    directions: $s$ has local index $i$ in $\sigma$ iff $\mathrm{dir}_\sigma(i)=s$.
    (Tested: T1.2.) -/)]
theorem Sig.dirIndex_eq_some_iff (σ : Sig d L) (s : Fin d) (i : Fin σ.active.card) :
    σ.dirIndex s = some i ↔ σ.dir i = s := by
  classical
  unfold Sig.dirIndex Sig.dir
  by_cases h : s ∈ σ.active
  · rw [dite_eq_left h, Option.some_inj, OrderIso.symm_apply_eq, Subtype.ext_iff,
      Finset.coe_orderIsoOfFin_apply]
    exact eq_comm
  · rw [dite_eq_right h]
    constructor
    · intro h'
      cases h'
    · intro h'
      exact absurd (h' ▸ Finset.orderEmbOfFin_mem _ _ i) h

@[blueprint "aux:global-dir-index-none"
  (statement := /-- A direction has no local index iff it is not active.
    (Tested: T1.2.) -/)]
theorem Sig.dirIndex_eq_none_iff (σ : Sig d L) (s : Fin d) :
    σ.dirIndex s = none ↔ s ∉ σ.active := by
  classical
  unfold Sig.dirIndex
  by_cases h : s ∈ σ.active
  · simp [h]
  · simp [h]

@[blueprint "aux:global-dir-mem"
  (statement := /-- The enumerated directions are active, and the enumeration is strictly
    increasing. (Tested: T1.2.) -/)]
theorem Sig.dir_mem_and_strictMono (σ : Sig d L) :
    (∀ i, σ.dir i ∈ σ.active) ∧ StrictMono σ.dir := by
  constructor
  · intro i
    exact Finset.orderEmbOfFin_mem _ _ i
  · exact (σ.active.orderEmbOfFin rfl).strictMono

@[blueprint "aux:global-cube-exists-dir-eq"
  (statement := /-- Every active direction is enumerated: if $s\in D_\sigma$ then
    $s=\mathrm{dir}_\sigma(i)$ for some local index $i$. -/)]
lemma Sig.cube_exists_dir_eq (σ : Sig d L) {s : Fin d} (hs : s ∈ σ.active) :
    ∃ i, σ.dir i = s := by
  cases hi : σ.dirIndex s with
  | none => exact absurd hs ((Sig.dirIndex_eq_none_iff σ s).1 hi)
  | some i => exact ⟨i, (Sig.dirIndex_eq_some_iff σ s i).1 hi⟩

@[blueprint "aux:global-cube-inf-ne-sup"
  (statement := /-- In an active direction the two letters of the signature are different:
    $\min\sigma_s\ne\max\sigma_s$ for $s=\mathrm{dir}_\sigma(i)$. -/)]
lemma Sig.cube_inf_ne_sup (σ : Sig d L) (i : Fin σ.active.card) :
    (σ (σ.dir i)).inf ≠ (σ (σ.dir i)).sup := fun h =>
  (σ.cube_mem_active_iff _).1 (σ.dir_mem_and_strictMono.1 i) ((cube_sym2_isDiag_iff _).2 h)

@[blueprint "aux:global-src-word-dir"
  (statement := /-- The letters of the source word of a position: in the $i$-th active
    direction it is the larger letter of the pair if $p_i=1$ and the smaller one if $p_i=0$.
    Hence the row and the column at position $p$ lie in the physical block of this letter,
    and $p_i$ (the side of $p$ in the row splitting) tells which of the two blocks of the
    orbit it is. (Tested: T1.2.) -/)]
theorem Sig.srcWord_dir (σ : Sig d L) (p : Pos σ.active.card) (i : Fin σ.active.card) :
    σ.srcWord p (σ.dir i)
      = if side i p then (σ (σ.dir i)).sup else (σ (σ.dir i)).inf := by
  classical
  unfold Sig.srcWord
  have h : σ.dirIndex (σ.dir i) = some i := Sig.dirIndex_eq_some_iff σ (σ.dir i) i |>.mpr rfl
  rw [h]
  simp only [side]
  by_cases hp : i ∈ p
  · simp [hp]
  · simp [hp]

@[blueprint "aux:global-cube-src-word-dir-mem"
  (statement := /-- The source word of $p$ in the $i$-th active direction $s$, in terms of
    membership: $\max\sigma_s$ if $i\in p$ and $\min\sigma_s$ otherwise. -/)]
lemma Sig.cube_srcWord_dir (σ : Sig d L) (p : Pos σ.active.card) (i : Fin σ.active.card) :
    σ.srcWord p (σ.dir i) = if i ∈ p then (σ (σ.dir i)).sup else (σ (σ.dir i)).inf := by
  rw [Sig.srcWord_dir]
  by_cases hp : i ∈ p
  · simp [side, hp]
  · simp [side, hp]

@[blueprint "aux:global-cube-tgt-word-dir-mem"
  (statement := /-- The target word of $p$ in the $i$-th active direction $s$:
    $\min\sigma_s$ if $i\in p$ and $\max\sigma_s$ otherwise (the other letter). -/)]
lemma Sig.cube_tgtWord_dir (σ : Sig d L) (p : Pos σ.active.card) (i : Fin σ.active.card) :
    σ.tgtWord p (σ.dir i) = if i ∈ p then (σ (σ.dir i)).inf else (σ (σ.dir i)).sup := by
  unfold Sig.tgtWord
  rw [Sig.cube_srcWord_dir]
  by_cases hp : i ∈ p
  · rw [ite_eq_right ((cube_mem_antipode p i).not.2 (not_not.2 hp)), ite_eq_left hp]
  · rw [ite_eq_left ((cube_mem_antipode p i).2 hp), ite_eq_right hp]

@[blueprint "aux:global-src-word-inactive"
  (statement := /-- In a direction $s$ that is not active all the words of the orbit have the
    same letter, the unique letter of $\sigma_s$. (Tested: T1.2.) -/)]
theorem Sig.srcWord_of_notMem (σ : Sig d L) (p : Pos σ.active.card) {s : Fin d}
    (hs : s ∉ σ.active) : σ.srcWord p s = (σ s).inf ∧ (σ s).inf = (σ s).sup := by
  constructor
  · unfold Sig.srcWord
    rw [(Sig.dirIndex_eq_none_iff σ s).2 hs]
  · exact (cube_sym2_isDiag_iff _).1 (not_not.1 ((σ.cube_mem_active_iff s).not.1 hs))

@[blueprint "aux:global-sig-src-tgt"
  (statement := /-- The source and target words of a position of the cube of $\sigma$ form an
    ordered pair of signature $\sigma$. (Tested: T1.2.) -/)]
theorem Sig.sig_srcWord_tgtWord (σ : Sig d L) (p : Pos σ.active.card) :
    sig (σ.srcWord p) (σ.tgtWord p) = σ := by
  funext s
  change s(σ.srcWord p s, σ.tgtWord p s) = σ s
  by_cases hs : s ∈ σ.active
  · obtain ⟨i, hi⟩ := σ.cube_exists_dir_eq hs
    subst hi
    rw [Sig.cube_srcWord_dir, Sig.cube_tgtWord_dir]
    by_cases hp : i ∈ p
    · rw [ite_eq_left hp, ite_eq_left hp, Sym2.eq_swap]
      exact cube_sym2_mk_inf_sup _
    · rw [ite_eq_right hp, ite_eq_right hp]
      exact cube_sym2_mk_inf_sup _
  · have h1 := (σ.srcWord_of_notMem p hs).1
    have h2 : σ.tgtWord p s = (σ s).inf := (σ.srcWord_of_notMem (antipode p) hs).1
    have h3 := (σ.srcWord_of_notMem p hs).2
    rw [h1, h2]
    exact (congrArg (fun t => s((σ s).inf, t)) h3).trans (cube_sym2_mk_inf_sup _)

@[blueprint "aux:global-cube-mem-cube-pos"
  (statement := /-- $i\in\mathrm{pos}_\sigma(a)$ iff $a$ has the larger letter of $\sigma$ in
    the $i$-th active direction. -/)]
lemma Sig.cube_mem_cubePos (σ : Sig d L) (a : Word d L) (i : Fin σ.active.card) :
    i ∈ σ.cubePos a ↔ a (σ.dir i) = (σ (σ.dir i)).sup := by
  simp [Sig.cubePos]

@[blueprint "aux:global-cube-pos-src"
  (statement := /-- The position of the source word of $p$ is $p$. (Tested: T1.2.) -/)]
theorem Sig.cubePos_srcWord (σ : Sig d L) (p : Pos σ.active.card) :
    σ.cubePos (σ.srcWord p) = p := by
  ext i
  rw [Sig.cube_mem_cubePos, Sig.cube_srcWord_dir]
  by_cases hp : i ∈ p
  · simp [hp]
  · simp [hp, σ.cube_inf_ne_sup i]

@[blueprint "aux:global-cube-ite-sup-inf"
  (statement := /-- For two letters $u,v$: the letter ``$u\vee v$ if $u=u\vee v$, and
    $u\wedge v$ otherwise'' is $u$, and the letter ``$u\wedge v$ if $u=u\vee v$, and
    $u\vee v$ otherwise'' is $v$. -/)]
lemma cube_ite_sup_inf (u v : Fin L) :
    (if u = u ⊔ v then u ⊔ v else u ⊓ v) = u ∧ (if u = u ⊔ v then u ⊓ v else u ⊔ v) = v := by
  by_cases h : u = u ⊔ v
  · rw [ite_eq_left h, ite_eq_left h]
    exact ⟨h.symm, inf_eq_right.2 (left_eq_sup.1 h)⟩
  · rw [ite_eq_right h, ite_eq_right h]
    have hle : u ≤ v := le_of_not_ge fun hvu => h (left_eq_sup.2 hvu)
    exact ⟨inf_eq_left.2 hle, sup_eq_right.2 hle⟩

@[blueprint "aux:global-cube-src-word-cube-pos-apply"
  (statement := /-- Letter by letter: the source word of the position of $a$ in the cube of
    $\sigma(a,b)$ has the letter $a_s$ in every direction $s$, and the target word has the
    letter $b_s$. -/)]
lemma Sig.cube_srcWord_cubePos_apply (a b : Word d L) (s : Fin d) :
    (sig a b).srcWord ((sig a b).cubePos a) s = a s ∧
      (sig a b).tgtWord ((sig a b).cubePos a) s = b s := by
  by_cases hs : s ∈ (sig a b).active
  · obtain ⟨i, hi⟩ := (sig a b).cube_exists_dir_eq hs
    subst hi
    rw [Sig.cube_srcWord_dir, Sig.cube_tgtWord_dir]
    simp only [Sig.cube_mem_cubePos]
    exact cube_ite_sup_inf _ _
  · have h1 := ((sig a b).srcWord_of_notMem ((sig a b).cubePos a) hs).1
    have h2 : (sig a b).tgtWord ((sig a b).cubePos a) s = (sig a b s).inf :=
      ((sig a b).srcWord_of_notMem (antipode ((sig a b).cubePos a)) hs).1
    have h3 : a s ⊓ b s = a s ⊔ b s := ((sig a b).srcWord_of_notMem ((sig a b).cubePos a) hs).2
    have h4 : a s = b s := inf_eq_sup.1 h3
    rw [h1, h2]
    change a s ⊓ b s = a s ∧ a s ⊓ b s = b s
    exact ⟨inf_eq_left.2 h4.le, inf_eq_right.2 h4.ge⟩

@[blueprint "aux:global-src-word-cube-pos"
  (statement := /-- An ordered pair of words $(a,b)$ is recovered from the position of $a$
    in the cube of its signature: the source word of that position is $a$ and its target
    word is $b$. Together with the two previous statements: the ordered pairs of signature
    $\sigma$ are in bijection with the positions of the cube $\{0,1\}^{|D_\sigma|}$.
    (Tested: T1.2.) -/)]
theorem Sig.srcWord_cubePos (a b : Word d L) :
    (sig a b).srcWord ((sig a b).cubePos a) = a ∧
      (sig a b).tgtWord ((sig a b).cubePos a) = b :=
  ⟨funext fun s => (Sig.cube_srcWord_cubePos_apply a b s).1,
    funext fun s => (Sig.cube_srcWord_cubePos_apply a b s).2⟩

@[blueprint "aux:global-cube-src-word-cube-pos-of-eq"
  (statement := /-- If the ordered pair $(a,b)$ has signature $\sigma$, the source word of
    the position $\mathrm{pos}_\sigma(a)$ is $a$ and its target word is $b$. -/)]
lemma Sig.cube_srcWord_cubePos_of_eq {σ : Sig d L} {a b : Word d L} (h : sig a b = σ) :
    σ.srcWord (σ.cubePos a) = a ∧ σ.tgtWord (σ.cubePos a) = b := by
  subst h
  exact Sig.srcWord_cubePos a b

@[blueprint "aux:global-cube-pos-tgt"
  (statement := /-- The target word of a cell is at the antipodal position:
    $\mathrm{pos}_{\sigma(a,b)}(b)=\overline{\mathrm{pos}_{\sigma(a,b)}(a)}$.
    (Tested: T1.2.) -/)]
theorem Sig.cubePos_tgt (a b : Word d L) :
    (sig a b).cubePos b = antipode ((sig a b).cubePos a) := by
  classical
  have h1 : (sig a b).srcWord (antipode ((sig a b).cubePos a)) = b :=
    (Sig.srcWord_cubePos a b).2
  have h2 := Sig.cubePos_srcWord (sig a b) (antipode ((sig a b).cubePos a))
  rw [h1] at h2
  exact h2

end Sig

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "aux:global-orbit-dim-le"
  (statement := /-- An orbit has at most $d$ active directions. (Tested: T2.4.) -/)]
theorem orbitDim_le (A : Atlas G d L) (ω : A.Orbit) : A.orbitDim ω ≤ d := by
  simp only [Atlas.orbitDim]
  simpa using Finset.card_le_univ ω.signature.active

@[blueprint "aux:global-cell-unique"
  (statement := /-- \textbf{The cells of an orbit are the positions of its cube.} For every
    orbit $\omega$ and every position $p\in\{0,1\}^{d_\omega}$ there is exactly one cell of
    $\omega$ whose source word is at position $p$. (Tested: T1.3.) -/)]
theorem existsUnique_cell (A : Atlas G d L) (ω : A.Orbit) (p : Pos (A.orbitDim ω)) :
    ∃! x : A.Cell, x.orbit = ω ∧ ω.signature.cubePos x.src = p := by
  obtain ⟨x, ⟨hx, hsrc, -⟩, huniq⟩ := A.orbit_complete ω (ω.signature.srcWord p)
    (ω.signature.tgtWord p) (Sig.sig_srcWord_tgtWord ω.signature p)
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · rw [hsrc]
    exact Sig.cubePos_srcWord ω.signature p
  · rintro y ⟨hy, hpos⟩
    have hσ : sig y.src y.tgt = ω.signature := congrArg Atlas.Orbit.signature hy
    have h := Sig.cube_srcWord_cubePos_of_eq hσ
    rw [hpos] at h
    exact huniq y ⟨hy, h.1.symm, h.2.symm⟩

@[blueprint "aux:global-cell-words"
  (statement := /-- The words of a cell are the source and target words of its position.
    (Tested: T1.3.) -/)]
theorem cell_src_tgt (A : Atlas G d L) (x : A.Cell) :
    x.src = x.orbit.signature.srcWord x.pos ∧ x.tgt = x.orbit.signature.tgtWord x.pos :=
  ⟨(Sig.srcWord_cubePos x.src x.tgt).1.symm, (Sig.srcWord_cubePos x.src x.tgt).2.symm⟩

@[blueprint "aux:global-num-cells"
  (statement := /-- $N=\sum_\omega q_\omega=\sum_\omega 2^{d_\omega}$. (Tested: T1.3.) -/)]
theorem sum_two_pow_orbitDim (A : Atlas G d L) :
    ∑ ω : A.Orbit, 2 ^ A.orbitDim ω = A.numCells := by
  rw [A.numCells_eq_sum_sig,
    Fintype.sum_equiv A.orbitEquiv (fun ω => 2 ^ A.orbitDim ω)
      (fun y => 2 ^ y.1.active.card) (fun _ => rfl),
    Fintype.sum_sigma]
  simp [Sig.orbitSize, mul_comm]

@[blueprint "aux:global-cube-place-eq"
  (statement := /-- Two wires placed in the same orbit whose source words are at the same
    position of its cube are equal (a cell holds at most one wire). -/)]
lemma cube_eq_of_place (A : Atlas G d L) (ω : A.Orbit) {e e' : E}
    (h : (A.place e).orbit = ω) (h' : (A.place e').orbit = ω)
    (hp : ω.signature.cubePos (A.labU (G.src e)) = ω.signature.cubePos (A.labU (G.src e'))) :
    e = e' :=
  A.place_injective
    ((A.existsUnique_cell ω (ω.signature.cubePos (A.labU (G.src e')))).unique ⟨h, hp⟩ ⟨h', rfl⟩)

@[blueprint "aux:global-cube-pos-lab-v"
  (statement := /-- For a wire $e$ placed in the orbit $\omega$, the word of its
    $V$-endpoint is at the antipodal position of the word of its $U$-endpoint. -/)]
lemma cube_cubePos_labV (A : Atlas G d L) (ω : A.Orbit) {e : E} (h : (A.place e).orbit = ω) :
    ω.signature.cubePos (A.labV (G.tgt e)) =
      antipode (ω.signature.cubePos (A.labU (G.src e))) := by
  subst h
  exact Sig.cubePos_tgt _ _

@[blueprint "aux:global-cube-src-word-lab"
  (statement := /-- For a wire $e$ placed in the orbit $\omega$: the source word of the
    position of the word of its $U$-endpoint is this word, and the source word of the
    position of the word of its $V$-endpoint is the word of the $V$-endpoint. -/)]
lemma cube_srcWord_lab (A : Atlas G d L) (ω : A.Orbit) {e : E} (h : (A.place e).orbit = ω) :
    ω.signature.srcWord (ω.signature.cubePos (A.labU (G.src e))) = A.labU (G.src e) ∧
      ω.signature.srcWord (ω.signature.cubePos (A.labV (G.tgt e))) = A.labV (G.tgt e) := by
  have hσ : sig (A.labU (G.src e)) (A.labV (G.tgt e)) = ω.signature :=
    congrArg Atlas.Orbit.signature h
  have h1 := Sig.cube_srcWord_cubePos_of_eq hσ
  refine ⟨h1.1, ?_⟩
  rw [A.cube_cubePos_labV ω h]
  exact h1.2

section Labels

variable [Fintype E]

@[blueprint "aux:global-row-label-place"
  (statement := /-- The row of the cell of a wire $e$ is labelled $x_e$:
    $x^{\omega}_{p}=x_e$ for the orbit $\omega$ and the position $p$ of the cell of $e$.
    (Tested: T1.4.) -/)]
theorem rowLabel_place (A : Atlas G d L) (x : E → Bool) (e : E) :
    A.rowLabel (A.place e).orbit x (A.place e).pos = x e := by
  classical
  unfold rowLabel
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨e', he', hp, hx⟩
    have hee : e' = e := A.cube_eq_of_place _ he' rfl hp
    rw [← hee]
    exact hx
  · intro hx
    exact ⟨e, rfl, rfl, hx⟩

@[blueprint "aux:global-col-label-place"
  (statement := /-- The column of the cell of a wire $e$, at the antipodal position, is
    labelled $y_e$: $y^{\omega}_{\bar p}=y_e$ for the orbit $\omega$ and the position $p$ of
    the cell of $e$. (Tested: T1.4.) -/)]
theorem colLabel_place (A : Atlas G d L) (y : E → Bool) (e : E) :
    A.colLabel (A.place e).orbit y (antipode (A.place e).pos) = y e := by
  classical
  unfold Atlas.colLabel
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨e', he', hp, hy⟩
    rw [A.cube_cubePos_labV _ he'] at hp
    have hp' := congrArg antipode hp
    rw [cube_antipode_antipode, cube_antipode_antipode] at hp'
    have hee : e' = e := A.cube_eq_of_place _ he' rfl hp'
    rw [← hee]
    exact hy
  · intro hy
    exact ⟨e, rfl, A.cube_cubePos_labV _ rfl, hy⟩

@[blueprint "aux:global-row-label-padded"
  (statement := /-- \textbf{Dummy labels.} If the cell of the orbit $\omega$ at position $p$
    is padded (no wire is placed in it), its row is labelled $0$. (Tested: T1.4.) -/)]
theorem rowLabel_eq_false (A : Atlas G d L) (ω : A.Orbit) (x : E → Bool) (p : Pos (A.orbitDim ω))
    (h : ∀ e, (A.place e).orbit = ω → ω.signature.cubePos (A.labU (G.src e)) ≠ p) :
    A.rowLabel ω x p = false := by
  classical
  unfold rowLabel
  rw [decide_eq_false_iff_not]
  rintro ⟨e, he, hp, hx⟩
  exact h e he hp

@[blueprint "aux:global-col-label-padded"
  (statement := /-- \textbf{Dummy labels.} If the cell of the orbit $\omega$ at position $p$
    is padded, its column (at the antipodal position $\bar p$) is labelled $0$.
    (Tested: T1.4.) -/)]
theorem colLabel_eq_false (A : Atlas G d L) (ω : A.Orbit) (y : E → Bool) (p : Pos (A.orbitDim ω))
    (h : ∀ e, (A.place e).orbit = ω → ω.signature.cubePos (A.labU (G.src e)) ≠ p) :
    A.colLabel ω y (antipode p) = false := by
  classical
  unfold Atlas.colLabel
  rw [decide_eq_false_iff_not]
  rintro ⟨e, he, hpos, hy⟩
  exact h e he (by
    have hs : sig (A.labU (G.src e)) (A.labV (G.tgt e)) = ω.signature := by
      rw [← he]
      rfl
    have h1 : ω.signature.cubePos (A.labV (G.tgt e)) =
        antipode (ω.signature.cubePos (A.labU (G.src e))) := by
      rw [← hs]
      exact Sig.cubePos_tgt _ _
    rw [hpos] at h1
    have h2 := congrArg antipode h1
    simpa [antipode] using h2.symm)

@[blueprint "aux:global-row-label-local"
  (statement := /-- \textbf{Rows lie in physical blocks.} The label of the row at position
    $p$ of an orbit only depends on the $U$-endpoint bits of the physical block $(s,g)$,
    where $g$ is the $s$-th letter of the source word of $p$. (Tested: T1.7.) -/)]
theorem rowLabel_congr (A : Atlas G d L) (s : Fin d) (g : Fin L) {x x' : E → Bool}
    (hx : ∀ e, A.labU (G.src e) s = g → x e = x' e) (ω : A.Orbit) (p : Pos (A.orbitDim ω))
    (hp : ω.signature.srcWord p s = g) : A.rowLabel ω x p = A.rowLabel ω x' p := by
  classical
  unfold rowLabel
  refine decide_eq_decide.2 (exists_congr fun e => and_congr_right fun he =>
    and_congr_right fun hpos => ?_)
  have h1 := (A.cube_srcWord_lab ω he).1
  rw [hpos] at h1
  rw [hx e (by rw [← h1]; exact hp)]

@[blueprint "aux:global-col-label-local"
  (statement := /-- \textbf{Columns lie in physical blocks.} The label of the column at
    position $p$ of an orbit only depends on the $V$-endpoint bits of the physical block
    $(s,g)$, where $g$ is the $s$-th letter of the source word of $p$ (the target word of the
    cell of this column). (Tested: T1.7.) -/)]
theorem colLabel_congr (A : Atlas G d L) (s : Fin d) (g : Fin L) {y y' : E → Bool}
    (hy : ∀ e, A.labV (G.tgt e) s = g → y e = y' e) (ω : A.Orbit) (p : Pos (A.orbitDim ω))
    (hp : ω.signature.srcWord p s = g) : A.colLabel ω y p = A.colLabel ω y' p := by
  classical
  unfold Atlas.colLabel
  refine decide_eq_decide.2 (exists_congr fun e => and_congr_right fun he =>
    and_congr_right fun hpos => ?_)
  have h1 := (A.cube_srcWord_lab ω he).2
  rw [hpos] at h1
  rw [hy e (by rw [← h1]; exact hp)]

end Labels

end Atlas

end Atlas

end TC0SubExp
