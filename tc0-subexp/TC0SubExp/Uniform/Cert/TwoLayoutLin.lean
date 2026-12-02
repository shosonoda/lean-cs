import TC0SubExp.Uniform.Cert.CommonLin
import TC0SubExp.Uniform.Cert.Literals
import TC0SubExp.Certified.TwoLayoutLin

/-!
# The steps of the two-layout certificate, with the lists named (stage U5, parts M3)

Every producing statement of `Certified/TwoLayoutLin.lean` (namespace `Certified.Lin`) as a
pack `L.X.pack` whose witness is the generator `L.X.gen`, the realized statement
`LRealizes.X` (`Derives` replaced by `LRealizes`), and the library's statement recovered from
it (`example : type_of% @Certified.Lin.X`), with the conventions of
`Uniform/Cert/CommonLin.lean`:

* **Constants in front**: the pack is a subtype whose witness is a function of all the data
  and whose property is the realized statement with its `∃ C K`; the witness is found by
  higher-order pattern unification inside the existential.
* **Premises that are derivations** become lists with their realizations: one list (the test
  of `two_trans_case`), a family over the assignments (the tests of `two_trans_cases`), or a
  family indexed like the premises (`two_coord_step`, `two_step`, `two_base`, `two_final`).
* The truth-table axiom of `two_trans_case` is the one-step list of its raw form
  (`LRealizes.ax_tt`), which does not contain the proofs of the axiom.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO

universe u v w

namespace Lin

/-! ### The symbolic next block -/

namespace L

/-- `Certified.Lin.two_trans_case`; the test is a list. -/
def twoTransCase.pack : {σ : ∀ {V : Type u} [DecidableEq V] {β : Type v}, List (Atom V) →
      List V → List β → ℤ → Expr V → (V → Option Bool) → (β → Expr V) → (β → Expr V) →
      (β → ℤ) → List (FStep V) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {β : Type v} (H : Set (Judgement V))
      (c d : ℕ) (Λ : List (Atom V)) (Xs : List V) (l : List β) (Δ' : ℤ) (gk : Expr V)
      (ρ : V → Option Bool) (gy E : β → Expr V) (e : β → ℤ) (W : ℕ) (πt : List (FStep V)),
      1 ≤ W → d + 5 ≤ c → Literals.IsLits Λ → Λ.length ≤ W → 2 ^ Xs.length ≤ W →
      l.length ≤ W → Δ'.natAbs.size ≤ W → gk.size ≤ W → (∀ h, (gy h).size ≤ W) →
      (∀ h, (E h).size ≤ W) → (∀ h, (e h).natAbs.size ≤ W) → gk.opDepth ≤ d →
      (∀ h, (gy h).opDepth ≤ d) → (∀ h, (E h).opDepth ≤ d) →
      (∀ v b, ρ v = some b → Atom.lit v b ∈ Λ) → (∀ P ∈ Λ, P.vars ⊆ Xs) →
      (∀ h, (E h).vars ⊆ Xs) →
      (∀ (σ : V → Bool) h, (∀ P ∈ Λ, P.Holds σ) → (E h).eval σ = e h) →
      LRealizes πt H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gk.restrict ρ))
        (.sum (l.map fun h => .mul (.const (e h)) (gy h)))]) →
      LRealizes (σ Λ Xs l Δ' gk ρ gy E e πt) H c (C * W ^ K)
        (Λ ⟹ᶜ [.eq (.mul (.const Δ') gk) (.sum (l.map fun h => .mul (E h) (gy h)))])} :=
  ⟨_, ⟨_, _, fun {V} _ {β} H c d Λ Xs l Δ' gk ρ gy E e W πt hW hc hΛ hΛl h2 hl hΔ' hgk hgy
      hE he hdgk hdgy hdE hρ hΛv hEv hEval htest => by
    have hΛd : Atom.depthList Λ ≤ c := hΛ.depthList_le c
    have hΛW : Atom.sizeList Λ ≤ W := by rw [hΛ.sizeList]; exact hΛl
    have hsr : (gk.restrict ρ).size ≤ W := (Literals.size_restrict_le ρ gk).trans hgk
    have hdr : (gk.restrict ρ).opDepth ≤ d := by rw [Literals.opDepth_restrict]; exact hdgk
    /- `Δ' · g_k = Δ' · g_k^ρ` -/
    have t1 := LRealizes.restrict_eq (H := H) (c := c) (Γ := Λ) gk ρ
      (fun v _ b hb => hρ v b hb) hΛd (by omega)
    have t2 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) (.const Δ') hΛd (by cert_od)) t1
      (by cert_od)
    /- `= ∑ e_h · g'_h` -/
    have t3 := Lists.LRealizes.weaken (Γ := Λ) htest hΛd
    /- `= ∑ E_h · g'_h` -/
    have htt : ∀ h, LRealizes [.ax (.tt Xs (Λ.map ofAtom)
        ([Atom.eq (.const (e h)) (E h)].map ofAtom))] H c
        (2 ^ Xs.length * (Λ ⟹ᶜ [.eq (.const (e h)) (E h)]).weight)
        (Λ ⟹ᶜ [.eq (.const (e h)) (E h)]) := fun h =>
      LRealizes.ax_tt Xs Λ [.eq (.const (e h)) (E h)] hΛv
        (fun P hP => by
          obtain rfl := List.mem_singleton.1 hP
          simpa only [Atom.vars, Expr.vars, List.nil_append] using hEv h)
        (fun σ hσ => ⟨_, List.mem_singleton_self _, (hEval σ h hσ).symm⟩)
        (Judgement.depth_le_iff.2 ⟨Atom.depthList_le_iff.1 hΛd, fun P hP => by
          obtain rfl := List.mem_singleton.1 hP
          have := hdE h
          simp only [Atom.depth, Expr.opDepth]
          omega⟩)
    have t4 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Λ) l
      (fun h => .mul (.const (e h)) (gy h)) (fun h => .mul (E h) (gy h)) _ _
      (fun h _ => LRealizes.congr_mul (htt h)
        (LRealizes.eq_refl (H := H) (gy h) hΛd (by cert_od)) (by cert_od))
      hΛd (by cert_od)
    refine (LRealizes.eq_trans (LRealizes.eq_trans t2 t3) t4).mono_cost ?_
    cert_bd⟩⟩

/-- The generator of `two_trans_case`. -/
def twoTransCase.gen {V : Type u} [DecidableEq V] {β : Type v} (Λ : List (Atom V)) (Xs : List V)
    (l : List β) (Δ' : ℤ) (gk : Expr V) (ρ : V → Option Bool) (gy E : β → Expr V) (e : β → ℤ)
    (πt : List (FStep V)) : List (FStep V) :=
  twoTransCase.pack.1 Λ Xs l Δ' gk ρ gy E e πt

end L

@[blueprint "uni:two-trans-case"
  (statement := /-- \emph{The symbolic transition, one case, with the lists named}: if $\pi$
    realizes the test of \texttt{Certified.Lin.two\_trans\_case} (cost $\le W$), the generator
    realizes its conclusion
    $\Lambda\Rightarrow\underline{\Delta'}\cdot g_k=\sum(E_h\cdot g'_h)_{h\in l}$, with
    absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_trans_case : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {β : Type v}
    (H : Set (Judgement V)) (c d : ℕ) (Λ : List (Atom V)) (Xs : List V) (l : List β) (Δ' : ℤ)
    (gk : Expr V) (ρ : V → Option Bool) (gy E : β → Expr V) (e : β → ℤ) (W : ℕ)
    (πt : List (FStep V)),
    1 ≤ W → d + 5 ≤ c → Literals.IsLits Λ → Λ.length ≤ W → 2 ^ Xs.length ≤ W → l.length ≤ W →
    Δ'.natAbs.size ≤ W → gk.size ≤ W → (∀ h, (gy h).size ≤ W) → (∀ h, (E h).size ≤ W) →
    (∀ h, (e h).natAbs.size ≤ W) → gk.opDepth ≤ d → (∀ h, (gy h).opDepth ≤ d) →
    (∀ h, (E h).opDepth ≤ d) → (∀ v b, ρ v = some b → Atom.lit v b ∈ Λ) →
    (∀ P ∈ Λ, P.vars ⊆ Xs) → (∀ h, (E h).vars ⊆ Xs) →
    (∀ (σ : V → Bool) h, (∀ P ∈ Λ, P.Holds σ) → (E h).eval σ = e h) →
    LRealizes πt H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gk.restrict ρ))
      (.sum (l.map fun h => .mul (.const (e h)) (gy h)))]) →
    LRealizes (L.twoTransCase.gen Λ Xs l Δ' gk ρ gy E e πt) H c (C * W ^ K)
      (Λ ⟹ᶜ [.eq (.mul (.const Δ') gk) (.sum (l.map fun h => .mul (E h) (gy h)))]) :=
  L.twoTransCase.pack.2

example : type_of% @Certified.Lin.two_trans_case.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_trans_case.{u, v}
  refine ⟨C, K, fun {V β} H c d Λ Xs l Δ' gk ρ gy E e W hW hc hΛ hΛl h2 hl hΔ' hgk hgy hE he
    hdgk hdgy hdE hρ hΛv hEv hEval htest => ?_⟩
  classical
  obtain ⟨πt, hπt⟩ := htest.exists_lrealizes
  exact (h H c d Λ Xs l Δ' gk ρ gy E e W πt hW hc hΛ hΛl h2 hl hΔ' hgk hgy hE he hdgk hdgy hdE
    hρ hΛv hEv hEval hπt).derives

namespace L

/-- `Certified.Lin.two_trans_cases`; the tests are a family of lists over the assignments. -/
def twoTransCases.pack : {σ : ∀ {V : Type u} [DecidableEq V] {β : Type v}, List V → List β →
      ℤ → Expr V → ((V → Bool) → V → Option Bool) → (β → Expr V) → (β → Expr V) →
      ((V → Bool) → β → ℤ) → ((V → Bool) → List (FStep V)) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {β : Type v} (H : Set (Judgement V))
      (c d : ℕ) (Xs : List V) (l : List β) (Δ' : ℤ) (gk : Expr V)
      (ρ : (V → Bool) → V → Option Bool) (gy E : β → Expr V) (e : (V → Bool) → β → ℤ) (W : ℕ)
      (πt : (V → Bool) → List (FStep V)),
      1 ≤ W → d + 5 ≤ c → 2 ^ Xs.length ≤ W → l.length ≤ W → Δ'.natAbs.size ≤ W →
      gk.size ≤ W → (∀ h, (gy h).size ≤ W) → (∀ h, (E h).size ≤ W) →
      (∀ a h, (e a h).natAbs.size ≤ W) → gk.opDepth ≤ d → (∀ h, (gy h).opDepth ≤ d) →
      (∀ h, (E h).opDepth ≤ d) → (∀ a v b, ρ a v = some b → v ∈ Xs ∧ b = a v) →
      (∀ h, (E h).vars ⊆ Xs) →
      (∀ (a σ : V → Bool) h, (∀ v ∈ Xs, σ v = a v) → (E h).eval σ = e a h) →
      (∀ a, LRealizes (πt a) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gk.restrict (ρ a)))
        (.sum (l.map fun h => .mul (.const (e a h)) (gy h)))])) →
      LRealizes (σ Xs l Δ' gk ρ gy E e πt) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const Δ') gk) (.sum (l.map fun h => .mul (E h) (gy h)))])} :=
  ⟨_, by
    obtain ⟨C₀, K₀, hcase⟩ := LRealizes.two_trans_case.{u, v}
    exact ⟨_, _, fun {V} _ {β} H c d Xs l Δ' gk ρ gy E e W πt hW hc h2 hl hΔ' hgk hgy hE he
        hdgk hdgy hdE hρ hEv hEval htest => by
      have hX : Xs.length ≤ W := Nat.lt_two_pow_self.le.trans h2
      have h := LRealizes.cases_assign (H := H) (c := c) Xs (Γ := [])
        (Δ := [.eq (.mul (.const Δ') gk) (.sum (l.map fun h => .mul (E h) (gy h)))])
        (s := C₀ * W ^ K₀)
        (fun a => L.twoTransCase.gen (Xs.map fun v => Atom.lit v (a v)) Xs l Δ' gk (ρ a) gy E
          (e a) (πt a))
        (fun a => by
          rw [List.append_nil]
          exact hcase H c d (Xs.map fun v => Atom.lit v (a v)) Xs l Δ' gk (ρ a) gy E (e a) W
            (πt a) hW hc (Literals.isLits_map_assign Xs a) (by rw [List.length_map]; exact hX)
            h2 hl hΔ' hgk hgy hE (he a) hdgk hdgy hdE
            (fun v b hb => by
              obtain ⟨hv, rfl⟩ := hρ a v b hb
              exact List.mem_map.2 ⟨v, hv, rfl⟩)
            (fun P hP => by
              obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hP
              intro w hw
              obtain rfl := List.mem_singleton.1 hw
              exact hv)
            hEv
            (fun σ h hσ => hEval a σ h fun v hv => hσ _ (List.mem_map.2 ⟨v, hv, rfl⟩))
            (htest a))
      refine h.mono_cost ?_
      clear h
      cert_bd⟩⟩

/-- The generator of `two_trans_cases`: the case split over the assignments of `Xs`, one case
of the symbolic transition in each. -/
def twoTransCases.gen {V : Type u} [DecidableEq V] {β : Type v} (Xs : List V) (l : List β)
    (Δ' : ℤ) (gk : Expr V) (ρ : (V → Bool) → V → Option Bool) (gy E : β → Expr V)
    (e : (V → Bool) → β → ℤ) (πt : (V → Bool) → List (FStep V)) : List (FStep V) :=
  twoTransCases.pack.1 Xs l Δ' gk ρ gy E e πt

end L

@[blueprint "uni:two-trans-cases"
  (statement := /-- \textbf{The symbolic next block, with the lists named.} If the family of
    lists $\pi_a$ realizes the tests of \texttt{Certified.Lin.two\_trans\_cases} (cost
    $\le W$, one for every assignment $a$), the generator realizes
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline{\Delta'}\cdot g_k=\sum\bigl(E_h\cdot g'_h\bigr)_{h\in l},$$
    with absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_trans_cases : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {β : Type v}
    (H : Set (Judgement V)) (c d : ℕ) (Xs : List V) (l : List β) (Δ' : ℤ) (gk : Expr V)
    (ρ : (V → Bool) → V → Option Bool) (gy E : β → Expr V) (e : (V → Bool) → β → ℤ) (W : ℕ)
    (πt : (V → Bool) → List (FStep V)),
    1 ≤ W → d + 5 ≤ c → 2 ^ Xs.length ≤ W → l.length ≤ W → Δ'.natAbs.size ≤ W →
    gk.size ≤ W → (∀ h, (gy h).size ≤ W) → (∀ h, (E h).size ≤ W) →
    (∀ a h, (e a h).natAbs.size ≤ W) → gk.opDepth ≤ d → (∀ h, (gy h).opDepth ≤ d) →
    (∀ h, (E h).opDepth ≤ d) → (∀ a v b, ρ a v = some b → v ∈ Xs ∧ b = a v) →
    (∀ h, (E h).vars ⊆ Xs) →
    (∀ (a σ : V → Bool) h, (∀ v ∈ Xs, σ v = a v) → (E h).eval σ = e a h) →
    (∀ a, LRealizes (πt a) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gk.restrict (ρ a)))
      (.sum (l.map fun h => .mul (.const (e a h)) (gy h)))])) →
    LRealizes (L.twoTransCases.gen Xs l Δ' gk ρ gy E e πt) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ') gk) (.sum (l.map fun h => .mul (E h) (gy h)))]) :=
  L.twoTransCases.pack.2

example : type_of% @Certified.Lin.two_trans_cases.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_trans_cases.{u, v}
  refine ⟨C, K, fun {V β} H c d Xs l Δ' gk ρ gy E e W hW hc h2 hl hΔ' hgk hgy hE he hdgk hdgy
    hdE hρ hEv hEval htest => ?_⟩
  classical
  choose πt hπt using fun a => (htest a).exists_lrealizes
  exact (h H c d Xs l Δ' gk ρ gy E e W πt hW hc h2 hl hΔ' hgk hgy hE he hdgk hdgy hdE hρ hEv
    hEval hπt).derives

/-! ### The coordinates of the next level -/

namespace L

/-- `Certified.Lin.two_coord_step`; the premises are families of lists. -/
def twoCoordStep.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v} {α : Type w},
      List ι → List α → ι → ℤ → (ι → ι → ℤ) → (α → ι → ℤ) → (ι → ℤ) → (ι → Expr V) →
      (ι → Expr V) → (ι → Expr V) → (α → Expr V) → (ι → List (FStep V)) →
      (ι → List (FStep V)) → (ι → List (FStep V)) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} {α : Type w}
      (H : Set (Judgement V)) (c : ℕ) (l : List ι) (l₁ : List α) (i₀ : ι) (Δ : ℤ)
      (P : ι → ι → ℤ) (M : α → ι → ℤ) (M' : ι → ℤ) (Vx Vx' T : ι → Expr V) (E : α → Expr V)
      (W : ℕ) (πA πI πT : ι → List (FStep V)),
      1 ≤ W → 6 ≤ c → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
      (∀ i i', (P i i').natAbs.size ≤ W) → (∀ k i, (M k i).natAbs.size ≤ W) →
      (∀ i, (M' i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) →
      (∀ i, (T i).size ≤ W) → (∀ k, (E k).size ≤ W) →
      (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
      (∀ k, (E k).opDepth ≤ 0) →
      (∀ i, LRealizes (πA i) H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
      (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
        (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
      (∀ i, LRealizes (πT i) H c W ([] ⟹ᶜ [.eq
        (.sum (l₁.map fun k => .mul (E k) (.const (M k i))))
        (.sum (l.map fun i' => .mul (.mul (.const (M' i')) (T i')) (.const (P i' i))))])) →
      LRealizes (σ l l₁ i₀ Δ P M M' Vx Vx' T E πA πI πT) H c (C * W ^ K) ([] ⟹ᶜ [.eq
        (.sum (l₁.map fun k =>
          .mul (.sum (l.map fun i => .mul (.const (M k i)) (Vx i))) (E k)))
        (.mul (.const Δ) (.sum (l.map fun i => .mul (.const (M' i)) (Vx' i))))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hassoc⟩ := LRealizes.sum_mul_sum_assoc.{u, w, v}
    obtain ⟨C₂, K₂, hmid⟩ := LRealizes.basis_step_mid.{u, v}
    obtain ⟨C₃, K₃, hright⟩ := LRealizes.basis_step_right.{u, v}
    exact ⟨_, _, fun {V} _ {ι α} H c l l₁ i₀ Δ P M M' Vx Vx' T E W πA πI πT hW hc hl hl₁ hΔ hP
        hM hM' hV hV' hT hE hdV hdV' hdT hdE hA hI hTT => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ 2 * W + 3 := by simp
      have hW2 : 1 ≤ 2 * W + 3 := by omega
      have hc' : 1 + 5 ≤ c := by omega
      have hsV : ∀ i, (Vx i).size ≤ 2 * W + 3 := fun i => (hV i).trans (by omega)
      have hdE1 : ∀ k, (E k).opDepth ≤ 1 := fun k => (hdE k).trans (by omega)
      /- `∑ C_k · E_k = ∑ E_k · ∑ M_{ki} · V_i` -/
      have b1 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l₁
        (fun k => .mul (.sum (l.map fun i => .mul (.const (M k i)) (Vx i))) (E k))
        (fun k => .mul (E k) (.sum (l.map fun i => .mul (.const (M k i)) (Vx i)))) _ _
        (fun k _ => LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
          (.mulComm (.sum (l.map fun i => .mul (.const (M k i)) (Vx i))) (E k)) rfl rfl hΓ
          (by cert_od))
        hΓ (by cert_od)
      /- `= ∑_i (∑_k E_k · M_{ki}) · V_i` -/
      have b2 := hassoc H c 1 [] l₁ l E (fun k i => .const (M k i)) Vx (2 * W + 3) hW2 hc' hΓ
        hΓW (by omega) (by omega) (fun k => (hE k).trans (by omega))
        (fun k i => size_const_le (hM k i)) hsV hdE1 (fun k i => by cert_od) hdV
      /- `= ∑_i (∑_{i'} (M'_{i'} · T_{i'}) · P_{i'i}) · V_i` -/
      have b3 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l
        (fun i => .mul (.sum (l₁.map fun k => .mul (E k) (.const (M k i)))) (Vx i))
        (fun i => .mul (.sum (l.map fun i' =>
          .mul (.mul (.const (M' i')) (T i')) (.const (P i' i)))) (Vx i)) _ _
        (fun i _ => LRealizes.congr_mul (hTT i)
          (LRealizes.eq_refl (H := H) (Vx i) hΓ (by cert_od)) (by cert_od))
        hΓ (by cert_od)
      /- `= ∑_{i'} (M'_{i'} · T_{i'}) · (Δ · V_{i'})` -/
      have b4 := hmid H c l Δ P (fun _ i' => M' i') Vx T W πI hW hc hl hΔ hP
        (fun _ i' => hM' i') hV hT hdV hdT hI i₀
      /- `= Δ · ∑_{i'} M'_{i'} · V'_{i'}` -/
      have b5 := hright H c l Δ (fun _ i' => M' i') Vx Vx' T W πA hW hc hl hΔ
        (fun _ i' => hM' i') hV hV' hT hdV hdV' hdT hA i₀
      refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans
        (LRealizes.eq_trans b1 b2) b3) b4) b5).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `two_coord_step`. -/
def twoCoordStep.gen {V : Type u} [DecidableEq V] {ι : Type v} {α : Type w} (l : List ι)
    (l₁ : List α) (i₀ : ι) (Δ : ℤ) (P : ι → ι → ℤ) (M : α → ι → ℤ) (M' : ι → ℤ)
    (Vx Vx' T : ι → Expr V) (E : α → Expr V) (πA πI πT : ι → List (FStep V)) :
    List (FStep V) :=
  twoCoordStep.pack.1 l l₁ i₀ Δ P M M' Vx Vx' T E πA πI πT

end L

@[blueprint "uni:two-coord-step"
  (statement := /-- \textbf{The coordinates of the next level, with the lists named.} If the
    families of lists $\pi^A$, $\pi^I$, $\pi^T$ realize the recurrences, the flattened prefix
    identities and the local identities of \texttt{Certified.Lin.two\_coord\_step} (cost
    $\le W$), the generator realizes
    $\Rightarrow\sum(C_k\cdot E_k)_{k\in l_1}=\underline\Delta\cdot C'$, with absolute
    constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_coord_step : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    {α : Type w} (H : Set (Judgement V)) (c : ℕ) (l : List ι) (l₁ : List α) (i₀ : ι) (Δ : ℤ)
    (P : ι → ι → ℤ) (M : α → ι → ℤ) (M' : ι → ℤ) (Vx Vx' T : ι → Expr V) (E : α → Expr V)
    (W : ℕ) (πA πI πT : ι → List (FStep V)),
    1 ≤ W → 6 ≤ c → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ k i, (M k i).natAbs.size ≤ W) →
    (∀ i, (M' i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) →
    (∀ i, (T i).size ≤ W) → (∀ k, (E k).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    (∀ k, (E k).opDepth ≤ 0) →
    (∀ i, LRealizes (πA i) H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
    (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    (∀ i, LRealizes (πT i) H c W ([] ⟹ᶜ [.eq (.sum (l₁.map fun k => .mul (E k) (.const (M k i))))
      (.sum (l.map fun i' => .mul (.mul (.const (M' i')) (T i')) (.const (P i' i))))])) →
    LRealizes (L.twoCoordStep.gen l l₁ i₀ Δ P M M' Vx Vx' T E πA πI πT) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.sum (l₁.map fun k => .mul (.sum (l.map fun i => .mul (.const (M k i)) (Vx i))) (E k)))
        (.mul (.const Δ) (.sum (l.map fun i => .mul (.const (M' i)) (Vx' i))))]) :=
  L.twoCoordStep.pack.2

example : type_of% @Certified.Lin.two_coord_step.{u, v, w} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_coord_step.{u, v, w}
  refine ⟨C, K, fun {V ι α} H c l l₁ i₀ Δ P M M' Vx Vx' T E W hW hc hl hl₁ hΔ hP hM hM' hV hV'
    hT hE hdV hdV' hdT hdE hA hI hTT => ?_⟩
  classical
  choose πA hπA using fun i => (hA i).exists_lrealizes
  choose πI hπI using fun i => (hI i).exists_lrealizes
  choose πT hπT using fun i => (hTT i).exists_lrealizes
  exact (h H c l l₁ i₀ Δ P M M' Vx Vx' T E W πA πI πT hW hc hl hl₁ hΔ hP hM hM' hV hV' hT hE
    hdV hdV' hdT hdE hπA hπI hπT).derives

/-! ### The step of the induction, the base and the comparison at the last level -/

namespace L

/-- `Certified.Lin.two_step_left`; the transitions are a family of lists. -/
def twoStepLeft.pack : {σ : ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w},
      List α → List β → ℤ → ℤ → Expr V → (α → Expr V) → (α → Expr V) → (β → Expr V) →
      (α → β → Expr V) → (α → List (FStep V)) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w}
      (H : Set (Judgement V)) (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ Δ' : ℤ) (g : Expr V)
      (Cx gx : α → Expr V) (gy : β → Expr V) (E : α → β → Expr V) (W : ℕ)
      (πT : α → List (FStep V)),
      1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
      Δ'.natAbs.size ≤ W → g.size ≤ W → (∀ k, (Cx k).size ≤ W) → (∀ k, (gx k).size ≤ W) →
      (∀ h, (gy h).size ≤ W) → (∀ k h, (E k h).size ≤ W) →
      g.opDepth ≤ d → (∀ k, (Cx k).opDepth ≤ d) → (∀ k, (gx k).opDepth ≤ d) →
      (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
      ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun k => .mul (Cx k) (gx k)))]) ∈ H →
      (∀ k, LRealizes (πT k) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gx k))
        (.sum (l₂.map fun h => .mul (E k h) (gy h)))])) →
      LRealizes (σ l₁ l₂ Δ Δ' g Cx gx gy E πT) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const Δ) (.mul (.const Δ') g))
          (.sum (l₁.map fun k =>
            .mul (Cx k) (.sum (l₂.map fun h => .mul (E k h) (gy h)))))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hcomm⟩ := LRealizes.mul_left_comm'.{u}
    exact ⟨_, _, fun {V} _ {α β} H c d l₁ l₂ Δ Δ' g Cx gx gy E W πT hW hc hl₁ hl₂ hΔ hΔ' hg
        hCx hgx hgy hE hdg hdCx hdgx hdgy hdE hI hT => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ W + 2 := by simp
      have hW2 : 1 ≤ W + 2 := by omega
      have hsc : ∀ z : ℤ, z.natAbs.size ≤ W → (Expr.const z : Expr V).size ≤ W + 2 :=
        fun z hz => by simp only [Expr.size]; omega
      /- `Δ · (Δ' · g) = Δ' · (Δ · g)` -/
      have s1 := hcomm H c d [] (.const Δ) (.const Δ') g (W + 2) hW2 hc hΓ hΓW (hsc Δ hΔ)
        (hsc Δ' hΔ') (hg.trans (by omega)) (by cert_od) (by cert_od) hdg
      /- `= Δ' · ∑ C_k · g_k` -/
      have s2 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) (.const Δ') hΓ (by cert_od))
        (LRealizes.hyp_eq hI (by cert_od) (by cert_od)) (by cert_od)
      /- `= ∑ Δ' · (C_k · g_k)` -/
      have s3 := LRealizes.eq_symm (LRealizes.sum_const_mul (H := H) (c := c) (Γ := []) l₁
        (.const Δ') (fun k => .mul (Cx k) (gx k)) hΓ (by cert_od))
      /- `= ∑ C_k · (Δ' · g_k)` -/
      have s4 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l₁
        (fun k => .mul (.const Δ') (.mul (Cx k) (gx k)))
        (fun k => .mul (Cx k) (.mul (.const Δ') (gx k))) _ _
        (fun k _ => hcomm H c d [] (.const Δ') (Cx k) (gx k) (W + 2) hW2 hc hΓ hΓW
          (hsc Δ' hΔ') ((hCx k).trans (by omega)) ((hgx k).trans (by omega)) (by cert_od)
          (hdCx k) (hdgx k))
        hΓ (by cert_od)
      /- `= ∑ C_k · ∑ E_{kh} · g'_h` -/
      have s5 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l₁
        (fun k => .mul (Cx k) (.mul (.const Δ') (gx k)))
        (fun k => .mul (Cx k) (.sum (l₂.map fun h => .mul (E k h) (gy h)))) _ _
        (fun k _ => LRealizes.congr_mul (LRealizes.eq_refl (H := H) (Cx k) hΓ (by cert_od))
          (hT k) (by cert_od))
        hΓ (by cert_od)
      refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans
        (LRealizes.eq_trans s1 s2) s3) s4) s5).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `two_step_left`. -/
def twoStepLeft.gen {V : Type u} [DecidableEq V] {α : Type v} {β : Type w} (l₁ : List α)
    (l₂ : List β) (Δ Δ' : ℤ) (g : Expr V) (Cx gx : α → Expr V) (gy : β → Expr V)
    (E : α → β → Expr V) (πT : α → List (FStep V)) : List (FStep V) :=
  twoStepLeft.pack.1 l₁ l₂ Δ Δ' g Cx gx gy E πT

end L

@[blueprint "uni:two-step-left"
  (statement := /-- \emph{The step of the induction of \texttt{thm:two}, left half, with the
    lists named}: if the family of lists $\pi^T$ realizes the symbolic transitions of
    \texttt{Certified.Lin.two\_step\_left} (cost $\le W$), the generator realizes its
    conclusion, with absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_step_left : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v}
    {β : Type w} (H : Set (Judgement V)) (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ Δ' : ℤ)
    (g : Expr V) (Cx gx : α → Expr V) (gy : β → Expr V) (E : α → β → Expr V) (W : ℕ)
    (πT : α → List (FStep V)),
    1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
    Δ'.natAbs.size ≤ W → g.size ≤ W → (∀ k, (Cx k).size ≤ W) → (∀ k, (gx k).size ≤ W) →
    (∀ h, (gy h).size ≤ W) → (∀ k h, (E k h).size ≤ W) →
    g.opDepth ≤ d → (∀ k, (Cx k).opDepth ≤ d) → (∀ k, (gx k).opDepth ≤ d) →
    (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
    ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun k => .mul (Cx k) (gx k)))]) ∈ H →
    (∀ k, LRealizes (πT k) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gx k))
      (.sum (l₂.map fun h => .mul (E k h) (gy h)))])) →
    LRealizes (L.twoStepLeft.gen l₁ l₂ Δ Δ' g Cx gx gy E πT) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ) (.mul (.const Δ') g))
        (.sum (l₁.map fun k => .mul (Cx k) (.sum (l₂.map fun h => .mul (E k h) (gy h)))))]) :=
  L.twoStepLeft.pack.2

example : type_of% @Certified.Lin.two_step_left.{u, v, w} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_step_left.{u, v, w}
  refine ⟨C, K, fun {V α β} H c d l₁ l₂ Δ Δ' g Cx gx gy E W hW hc hl₁ hl₂ hΔ hΔ' hg hCx hgx hgy
    hE hdg hdCx hdgx hdgy hdE hI hT => ?_⟩
  classical
  choose πT hπT using fun k => (hT k).exists_lrealizes
  exact (h H c d l₁ l₂ Δ Δ' g Cx gx gy E W πT hW hc hl₁ hl₂ hΔ hΔ' hg hCx hgx hgy hE hdg hdCx
    hdgx hdgy hdE hI hπT).derives

namespace L

/-- `Certified.Lin.two_step_right`; the coordinate identities are a family of lists. -/
def twoStepRight.pack : {σ : ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w},
      List α → List β → ℤ → (α → Expr V) → (β → Expr V) → (β → Expr V) →
      (α → β → Expr V) → (β → List (FStep V)) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w}
      (H : Set (Judgement V)) (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ : ℤ)
      (Cx : α → Expr V) (Cy gy : β → Expr V) (E : α → β → Expr V) (W : ℕ)
      (πC : β → List (FStep V)),
      1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
      (∀ k, (Cx k).size ≤ W) → (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) →
      (∀ k h, (E k h).size ≤ W) → (∀ k, (Cx k).opDepth ≤ d) →
      (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
      (∀ h, LRealizes (πC h) H c W ([] ⟹ᶜ [.eq (.sum (l₁.map fun k => .mul (Cx k) (E k h)))
        (.mul (.const Δ) (Cy h))])) →
      LRealizes (σ l₁ l₂ Δ Cx Cy gy E πC) H c (C * W ^ K) ([] ⟹ᶜ [.eq
        (.sum (l₁.map fun k => .mul (Cx k) (.sum (l₂.map fun h => .mul (E k h) (gy h)))))
        (.mul (.const Δ) (.sum (l₂.map fun h => .mul (Cy h) (gy h))))])} :=
  ⟨_, by
    obtain ⟨C₂, K₂, hassoc⟩ := LRealizes.sum_mul_sum_assoc.{u, v, w}
    exact ⟨_, _, fun {V} _ {α β} H c d l₁ l₂ Δ Cx Cy gy E W πC hW hc hl₁ hl₂ hΔ hCx hCy hgy hE
        hdCx hdCy hdgy hdE hCo => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ W := by simp
      /- `∑_k C_k · ∑_h E_{kh} · g'_h = ∑_h (∑_k C_k · E_{kh}) · g'_h` -/
      have s6 := hassoc H c d [] l₁ l₂ Cx E gy W hW hc hΓ hΓW hl₁ hl₂ hCx hE hgy hdCx hdE hdgy
      /- `= ∑_h (Δ · C'_h) · g'_h` -/
      have s7 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l₂
        (fun h => .mul (.sum (l₁.map fun k => .mul (Cx k) (E k h))) (gy h))
        (fun h => .mul (.mul (.const Δ) (Cy h)) (gy h)) _ _
        (fun h _ => LRealizes.congr_mul (hCo h)
          (LRealizes.eq_refl (H := H) (gy h) hΓ (by cert_od)) (by cert_od))
        hΓ (by cert_od)
      /- `= ∑_h Δ · (C'_h · g'_h)` -/
      have s8 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l₂
        (fun h => .mul (.mul (.const Δ) (Cy h)) (gy h))
        (fun h => .mul (.const Δ) (.mul (Cy h) (gy h))) _ _
        (fun h _ => LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
          (.mulAssoc (.const Δ) (Cy h) (gy h)) rfl rfl hΓ (by cert_od))
        hΓ (by cert_od)
      /- `= Δ · ∑_h C'_h · g'_h` -/
      have s9 := LRealizes.sum_const_mul (H := H) (c := c) (Γ := []) l₂ (.const Δ)
        (fun h => .mul (Cy h) (gy h)) hΓ (by cert_od)
      refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans s6 s7) s8)
        s9).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `two_step_right`. -/
def twoStepRight.gen {V : Type u} [DecidableEq V] {α : Type v} {β : Type w} (l₁ : List α)
    (l₂ : List β) (Δ : ℤ) (Cx : α → Expr V) (Cy gy : β → Expr V) (E : α → β → Expr V)
    (πC : β → List (FStep V)) : List (FStep V) :=
  twoStepRight.pack.1 l₁ l₂ Δ Cx Cy gy E πC

end L

@[blueprint "uni:two-step-right"
  (statement := /-- \emph{The step of the induction of \texttt{thm:two}, right half, with the
    lists named}: if the family of lists $\pi^C$ realizes the coordinate identities of
    \texttt{Certified.Lin.two\_step\_right} (cost $\le W$), the generator realizes its
    conclusion, with absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_step_right : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v}
    {β : Type w} (H : Set (Judgement V)) (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ : ℤ)
    (Cx : α → Expr V) (Cy gy : β → Expr V) (E : α → β → Expr V) (W : ℕ)
    (πC : β → List (FStep V)),
    1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
    (∀ k, (Cx k).size ≤ W) → (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) →
    (∀ k h, (E k h).size ≤ W) → (∀ k, (Cx k).opDepth ≤ d) →
    (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
    (∀ h, LRealizes (πC h) H c W ([] ⟹ᶜ [.eq (.sum (l₁.map fun k => .mul (Cx k) (E k h)))
      (.mul (.const Δ) (Cy h))])) →
    LRealizes (L.twoStepRight.gen l₁ l₂ Δ Cx Cy gy E πC) H c (C * W ^ K) ([] ⟹ᶜ [.eq
      (.sum (l₁.map fun k => .mul (Cx k) (.sum (l₂.map fun h => .mul (E k h) (gy h)))))
      (.mul (.const Δ) (.sum (l₂.map fun h => .mul (Cy h) (gy h))))]) :=
  L.twoStepRight.pack.2

example : type_of% @Certified.Lin.two_step_right.{u, v, w} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_step_right.{u, v, w}
  refine ⟨C, K, fun {V α β} H c d l₁ l₂ Δ Cx Cy gy E W hW hc hl₁ hl₂ hΔ hCx hCy hgy hE hdCx
    hdCy hdgy hdE hCo => ?_⟩
  classical
  choose πC hπC using fun h => (hCo h).exists_lrealizes
  exact (h H c d l₁ l₂ Δ Cx Cy gy E W πC hW hc hl₁ hl₂ hΔ hCx hCy hgy hE hdCx hdCy hdgy hdE
    hπC).derives

namespace L

/-- `Certified.Lin.two_step`; the premises are families of lists. -/
def twoStep.pack : {σ : ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w},
      List α → List β → ℤ → ℤ → Expr V → (α → Expr V) → (α → Expr V) → (β → Expr V) →
      (β → Expr V) → (α → β → Expr V) → (α → List (FStep V)) → (β → List (FStep V)) →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w}
      (H : Set (Judgement V)) (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ Δ' : ℤ) (g : Expr V)
      (Cx gx : α → Expr V) (Cy gy : β → Expr V) (E : α → β → Expr V) (W : ℕ)
      (πT : α → List (FStep V)) (πC : β → List (FStep V)),
      1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
      Δ'.natAbs.size ≤ W → g.size ≤ W → (∀ k, (Cx k).size ≤ W) → (∀ k, (gx k).size ≤ W) →
      (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) → (∀ k h, (E k h).size ≤ W) →
      g.opDepth ≤ d → (∀ k, (Cx k).opDepth ≤ d) → (∀ k, (gx k).opDepth ≤ d) →
      (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
      Δ ≠ 0 →
      ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun k => .mul (Cx k) (gx k)))]) ∈ H →
      (∀ k, LRealizes (πT k) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gx k))
        (.sum (l₂.map fun h => .mul (E k h) (gy h)))])) →
      (∀ h, LRealizes (πC h) H c W ([] ⟹ᶜ [.eq (.sum (l₁.map fun k => .mul (Cx k) (E k h)))
        (.mul (.const Δ) (Cy h))])) →
      LRealizes (σ l₁ l₂ Δ Δ' g Cx gx Cy gy E πT πC) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const Δ') g) (.sum (l₂.map fun h => .mul (Cy h) (gy h)))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hleft⟩ := LRealizes.two_step_left.{u, v, w}
    obtain ⟨C₂, K₂, hright⟩ := LRealizes.two_step_right.{u, v, w}
    exact ⟨_, _, fun {V} _ {α β} H c d l₁ l₂ Δ Δ' g Cx gx Cy gy E W πT πC hW hc hl₁ hl₂ hΔ hΔ'
        hg hCx hgx hCy hgy hE hdg hdCx hdgx hdCy hdgy hdE hΔ0 hI hT hCo => by
      have e1 := hleft H c d l₁ l₂ Δ Δ' g Cx gx gy E W πT hW hc hl₁ hl₂ hΔ hΔ' hg hCx hgx hgy
        hE hdg hdCx hdgx hdgy hdE hI hT
      have e2 := hright H c d l₁ l₂ Δ Cx Cy gy E W πC hW hc hl₁ hl₂ hΔ hCx hCy hgy hE hdCx hdCy
        hdgy hdE hCo
      /- cancellation of `Δ ≠ 0` -/
      refine (LRealizes.eq_of_const_mul_eq hΔ0 (LRealizes.eq_trans e1 e2)
        (by cert_od)).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `two_step`. -/
def twoStep.gen {V : Type u} [DecidableEq V] {α : Type v} {β : Type w} (l₁ : List α)
    (l₂ : List β) (Δ Δ' : ℤ) (g : Expr V) (Cx gx : α → Expr V) (Cy gy : β → Expr V)
    (E : α → β → Expr V) (πT : α → List (FStep V)) (πC : β → List (FStep V)) :
    List (FStep V) :=
  twoStep.pack.1 l₁ l₂ Δ Δ' g Cx gx Cy gy E πT πC

end L

@[blueprint "uni:two-step"
  (statement := /-- \textbf{One step of the induction of \texttt{thm:two}, with the lists
    named.} If the families of lists $\pi^T$, $\pi^C$ realize the symbolic transitions and the
    coordinate identities of \texttt{Certified.Lin.two\_step} (cost $\le W$), the generator
    (the two halves, a transitivity and one cancellation of $\Delta\ne0$) realizes
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline{\Delta'}\cdot g=\sum\bigl(C'_h\cdot g'_h\bigr)_{h\in l_2},$$
    with absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_step : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v}
    {β : Type w} (H : Set (Judgement V)) (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ Δ' : ℤ)
    (g : Expr V) (Cx gx : α → Expr V) (Cy gy : β → Expr V) (E : α → β → Expr V) (W : ℕ)
    (πT : α → List (FStep V)) (πC : β → List (FStep V)),
    1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
    Δ'.natAbs.size ≤ W → g.size ≤ W → (∀ k, (Cx k).size ≤ W) → (∀ k, (gx k).size ≤ W) →
    (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) → (∀ k h, (E k h).size ≤ W) →
    g.opDepth ≤ d → (∀ k, (Cx k).opDepth ≤ d) → (∀ k, (gx k).opDepth ≤ d) →
    (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
    Δ ≠ 0 →
    ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun k => .mul (Cx k) (gx k)))]) ∈ H →
    (∀ k, LRealizes (πT k) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gx k))
      (.sum (l₂.map fun h => .mul (E k h) (gy h)))])) →
    (∀ h, LRealizes (πC h) H c W ([] ⟹ᶜ [.eq (.sum (l₁.map fun k => .mul (Cx k) (E k h)))
      (.mul (.const Δ) (Cy h))])) →
    LRealizes (L.twoStep.gen l₁ l₂ Δ Δ' g Cx gx Cy gy E πT πC) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ') g) (.sum (l₂.map fun h => .mul (Cy h) (gy h)))]) :=
  L.twoStep.pack.2

example : type_of% @Certified.Lin.two_step.{u, v, w} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_step.{u, v, w}
  refine ⟨C, K, fun {V α β} H c d l₁ l₂ Δ Δ' g Cx gx Cy gy E W hW hc hl₁ hl₂ hΔ hΔ' hg hCx hgx
    hCy hgy hE hdg hdCx hdgx hdCy hdgy hdE hΔ0 hI hT hCo => ?_⟩
  classical
  choose πT hπT using fun k => (hT k).exists_lrealizes
  choose πC hπC using fun h => (hCo h).exists_lrealizes
  exact (h H c d l₁ l₂ Δ Δ' g Cx gx Cy gy E W πT πC hW hc hl₁ hl₂ hΔ hΔ' hg hCx hgx hCy hgy hE
    hdg hdCx hdgx hdCy hdgy hdE hΔ0 hI hπT hπC).derives

namespace L

/-- `Certified.Lin.two_base`; the premises are a family of lists. -/
def twoBase.pack : {σ : ∀ {V : Type u} [DecidableEq V] {β : Type v}, List β → ℤ → Expr V →
      (β → Expr V) → (β → Expr V) → (β → List (FStep V)) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {β : Type v} (H : Set (Judgement V)) (c d : ℕ)
      (l : List β) (Δ : ℤ) (g : Expr V) (Cy gy : β → Expr V) (W : ℕ)
      (πg : β → List (FStep V)),
      1 ≤ W → d + 5 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → g.size ≤ W →
      (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) → g.opDepth ≤ d →
      (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ h, (Cy h).vars = []) →
      (∀ σ : V → Bool, (l.map fun h => (Cy h).eval σ).sum = Δ) →
      (∀ h, LRealizes (πg h) H c W ([] ⟹ᶜ [.eq g (gy h)])) →
      LRealizes (σ l Δ g Cy gy πg) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l.map fun h => .mul (Cy h) (gy h)))])} :=
  ⟨_, ⟨_, _, fun {V} _ {β} H c d l Δ g Cy gy W πg hW hc hl hΔ hg hCy hgy hdg hdCy hdgy hvars
      hval hgg => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    /- `∑ C_h · g = ∑ C_h · g_h` -/
    have e1 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun h => .mul (Cy h) g) (fun h => .mul (Cy h) (gy h)) _ _
      (fun h _ => LRealizes.congr_mul (LRealizes.eq_refl (H := H) (Cy h) hΓ (by cert_od))
        (hgg h) (by cert_od))
      hΓ (by cert_od)
    /- `∑ C_h · g = (∑ C_h) · g` -/
    have e2 := LRealizes.sum_mul_const (H := H) (c := c) (Γ := []) l Cy g hΓ (by cert_od)
    /- `(∑ C_h) · g = Δ · g` -/
    have e3 := LRealizes.congr_mul
      (LRealizes.closed_eq (H := H) (c := c) (Γ := []) (.sum (l.map Cy)) (.const Δ)
        (varsList_map_eq_nil l Cy hvars) rfl
        (fun σ => by
          rw [eval_sum_map]
          exact hval σ)
        hΓ (by cert_od))
      (LRealizes.eq_refl (H := H) g hΓ (by cert_od)) (by cert_od)
    refine (LRealizes.eq_trans (LRealizes.eq_symm e3)
      (LRealizes.eq_trans (LRealizes.eq_symm e2) e1)).mono_cost ?_
    cert_bd⟩⟩

/-- The generator of `two_base`. -/
def twoBase.gen {V : Type u} [DecidableEq V] {β : Type v} (l : List β) (Δ : ℤ) (g : Expr V)
    (Cy gy : β → Expr V) (πg : β → List (FStep V)) : List (FStep V) :=
  twoBase.pack.1 l Δ g Cy gy πg

end L

@[blueprint "uni:two-base"
  (statement := /-- \textbf{The invariant of level $0$, with the lists named}: if the family
    of lists $\pi^g$ realizes the premises $\Rightarrow g=g_h$ of
    \texttt{Certified.Lin.two\_base} (cost $\le W$), the generator realizes
    $\Rightarrow\underline\Delta\cdot g=\sum(C_h\cdot g_h)_{h\in l}$, with absolute constants
    $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_base : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {β : Type v}
    (H : Set (Judgement V)) (c d : ℕ) (l : List β) (Δ : ℤ) (g : Expr V) (Cy gy : β → Expr V)
    (W : ℕ) (πg : β → List (FStep V)),
    1 ≤ W → d + 5 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → g.size ≤ W →
    (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) → g.opDepth ≤ d →
    (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ h, (Cy h).vars = []) →
    (∀ σ : V → Bool, (l.map fun h => (Cy h).eval σ).sum = Δ) →
    (∀ h, LRealizes (πg h) H c W ([] ⟹ᶜ [.eq g (gy h)])) →
    LRealizes (L.twoBase.gen l Δ g Cy gy πg) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l.map fun h => .mul (Cy h) (gy h)))]) :=
  L.twoBase.pack.2

example : type_of% @Certified.Lin.two_base.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_base.{u, v}
  refine ⟨C, K, fun {V β} H c d l Δ g Cy gy W hW hc hl hΔ hg hCy hgy hdg hdCy hdgy hvars hval
    hgg => ?_⟩
  classical
  choose πg hπg using fun h => (hgg h).exists_lrealizes
  exact (h H c d l Δ g Cy gy W πg hW hc hl hΔ hg hCy hgy hdg hdCy hdgy hvars hval hπg).derives

namespace L

/-- `Certified.Lin.two_final_left`; the prefix identities are a family of lists. -/
def twoFinalLeft.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v}, List ι → ℤ →
      (ι → ℤ) → (ι → ι → ℤ) → (ι → ℤ) → (ι → Expr V) → (ι → List (FStep V)) →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} (H : Set (Judgement V))
      (c : ℕ) (l : List ι) (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ) (wv : ι → ℤ)
      (Vx : ι → Expr V) (W : ℕ) (πI : ι → List (FStep V)),
      1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) →
      (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i, (wv i).natAbs.size ≤ W) →
      (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx i).opDepth ≤ 1) →
      (∀ i', (l.map fun i => u i * P i i').sum = wv i') →
      (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
        (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
      LRealizes (σ l Δ u P wv Vx πI) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const Δ) (.sum (l.map fun i => .mul (.const (u i)) (Vx i))))
          (.sum (l.map fun i => .mul (.const (wv i)) (Vx i)))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hcomm⟩ := LRealizes.mul_left_comm'.{u}
    obtain ⟨C₂, K₂, hcomp⟩ := LRealizes.lincomb_comp.{u, v, v}
    exact ⟨_, _, fun {V} _ {ι} H c l Δ u P wv Vx W πI hW hc hl hΔ hu hP hw hV hdV huP hfl => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ W + 2 := by simp
      have hΓW' : Atom.sizeList ([] : List (Atom V)) ≤ W := by simp
      have hW2 : 1 ≤ W + 2 := by omega
      have hc' : 1 + 5 ≤ c := by omega
      have hsc : ∀ z : ℤ, z.natAbs.size ≤ W → (Expr.const z : Expr V).size ≤ W + 2 :=
        fun z hz => by simp only [Expr.size]; omega
      /- `Δ · ∑ uᵢ · Vᵢ = ∑ Δ · (uᵢ · Vᵢ)` -/
      have f1 := LRealizes.eq_symm (LRealizes.sum_const_mul (H := H) (c := c) (Γ := []) l
        (.const Δ) (fun i => .mul (.const (u i)) (Vx i)) hΓ (by cert_od))
      /- `= ∑ uᵢ · ∑ P_{ii'} · V_{i'}` -/
      have f2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l
        (fun i => .mul (.const Δ) (.mul (.const (u i)) (Vx i)))
        (fun i => .mul (.const (u i)) (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i'))))
        _ _
        (fun i _ => LRealizes.eq_trans
          (hcomm H c 1 [] (.const Δ) (.const (u i)) (Vx i) (W + 2) hW2 hc' hΓ hΓW (hsc Δ hΔ)
            (hsc _ (hu i)) ((hV i).trans (by omega)) (by cert_od) (by cert_od) (hdV i))
          (LRealizes.congr_mul (LRealizes.eq_refl (H := H) (.const (u i)) hΓ (by cert_od))
            (hfl i) (by cert_od)))
        hΓ (by cert_od)
      /- `= ∑ w_{i'} · V_{i'}` -/
      have f3 := hcomp H c 1 [] l l u P Vx wv W hW hc' hΓ hΓW' hl hl hu hP hw hV hdV huP
      refine (LRealizes.eq_trans (LRealizes.eq_trans f1 f2) f3).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `two_final_left`. -/
def twoFinalLeft.gen {V : Type u} [DecidableEq V] {ι : Type v} (l : List ι) (Δ : ℤ)
    (u : ι → ℤ) (P : ι → ι → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V) (πI : ι → List (FStep V)) :
    List (FStep V) :=
  twoFinalLeft.pack.1 l Δ u P wv Vx πI

end L

@[blueprint "uni:two-final-left"
  (statement := /-- \emph{The comparison at the last level, first representation, with the
    lists named}: if the family of lists $\pi^I$ realizes the flattened prefix identities of
    \texttt{Certified.Lin.two\_final\_left} (cost $\le W$), the generator realizes its
    conclusion, with absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_final_left : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    (H : Set (Judgement V)) (c : ℕ) (l : List ι) (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ)
    (wv : ι → ℤ) (Vx : ι → Expr V) (W : ℕ) (πI : ι → List (FStep V)),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i, (wv i).natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx i).opDepth ≤ 1) →
    (∀ i', (l.map fun i => u i * P i i').sum = wv i') →
    (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    LRealizes (L.twoFinalLeft.gen l Δ u P wv Vx πI) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ) (.sum (l.map fun i => .mul (.const (u i)) (Vx i))))
        (.sum (l.map fun i => .mul (.const (wv i)) (Vx i)))]) :=
  L.twoFinalLeft.pack.2

example : type_of% @Certified.Lin.two_final_left.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_final_left.{u, v}
  refine ⟨C, K, fun {V ι} H c l Δ u P wv Vx W hW hc hl hΔ hu hP hw hV hdV huP hfl => ?_⟩
  classical
  choose πI hπI using fun i => (hfl i).exists_lrealizes
  exact (h H c l Δ u P wv Vx W πI hW hc hl hΔ hu hP hw hV hdV huP hπI).derives

namespace L

/-- `Certified.Lin.two_final_right`; the closed evaluations are a family of lists. -/
def twoFinalRight.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v} {β : Type w},
      List ι → List β → ℤ → Expr V → (β → ι → ℤ) → (β → ℤ) → (ι → ℤ) → (ι → Expr V) →
      (β → Expr V) → (β → List (FStep V)) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} {β : Type w}
      (H : Set (Judgement V)) (c d : ℕ) (l : List ι) (l₁ : List β) (Δ : ℤ) (g : Expr V)
      (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V) (gy : β → Expr V) (W : ℕ)
      (πq : β → List (FStep V)),
      1 ≤ W → d + 5 ≤ c → 3 ≤ d → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
      g.size ≤ W → (∀ h i, (M h i).natAbs.size ≤ W) → (∀ h, (q h).natAbs.size ≤ W) →
      (∀ i, (wv i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ h, (gy h).size ≤ W) →
      g.opDepth ≤ d → (∀ i, (Vx i).opDepth ≤ 1) → (∀ h, (gy h).opDepth ≤ d) →
      (∀ i', (l₁.map fun h => q h * M h i').sum = wv i') →
      ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun h =>
        .mul (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (gy h)))]) ∈ H →
      (∀ h, LRealizes (πq h) H c W ([] ⟹ᶜ [.eq (gy h) (.const (q h))])) →
      LRealizes (σ l l₁ Δ g M q wv Vx gy πq) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const Δ) g)
          (.sum (l.map fun i => .mul (.const (wv i)) (Vx i)))])} :=
  ⟨_, by
    obtain ⟨C₃, K₃, hcomp'⟩ := LRealizes.lincomb_comp.{u, w, v}
    exact ⟨_, _, fun {V} _ {ι β} H c d l l₁ Δ g M q wv Vx gy W πq hW hc hd hl hl₁ hΔ hg hM hq hw
        hV hgy hdg hdV hdgy hqM hI hcl => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW' : Atom.sizeList ([] : List (Atom V)) ≤ W := by simp
      have hc' : 1 + 5 ≤ c := by omega
      /- `Δ · g = ∑ C_h · g_h` -/
      have g1 := LRealizes.hyp_eq (c := c) hI (by cert_od) (by cert_od)
      /- `= ∑ q_h · C_h` -/
      have g2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l₁
        (fun h => .mul (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (gy h))
        (fun h => .mul (.const (q h)) (.sum (l.map fun i => .mul (.const (M h i)) (Vx i)))) _ _
        (fun h _ => LRealizes.eq_trans
          (LRealizes.congr_mul (LRealizes.eq_refl (H := H)
            (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) hΓ (by cert_od)) (hcl h)
            (by cert_od))
          (LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
            (.mulComm (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (.const (q h))) rfl
            rfl hΓ (by cert_od)))
        hΓ (by cert_od)
      /- `= ∑ w_i · V_i` -/
      have g3 := hcomp' H c 1 [] l₁ l q M Vx wv W hW hc' hΓ hΓW' hl₁ hl hq hM hw hV hdV hqM
      refine (LRealizes.eq_trans (LRealizes.eq_trans g1 g2) g3).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `two_final_right`. -/
def twoFinalRight.gen {V : Type u} [DecidableEq V] {ι : Type v} {β : Type w} (l : List ι)
    (l₁ : List β) (Δ : ℤ) (g : Expr V) (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ)
    (Vx : ι → Expr V) (gy : β → Expr V) (πq : β → List (FStep V)) : List (FStep V) :=
  twoFinalRight.pack.1 l l₁ Δ g M q wv Vx gy πq

end L

@[blueprint "uni:two-final-right"
  (statement := /-- \emph{The comparison at the last level, second representation, with the
    lists named}: if the family of lists $\pi^q$ realizes the closed evaluations of
    \texttt{Certified.Lin.two\_final\_right} (cost $\le W$), the generator realizes its
    conclusion, with absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_final_right : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    {β : Type w} (H : Set (Judgement V)) (c d : ℕ) (l : List ι) (l₁ : List β) (Δ : ℤ)
    (g : Expr V) (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V) (gy : β → Expr V)
    (W : ℕ) (πq : β → List (FStep V)),
    1 ≤ W → d + 5 ≤ c → 3 ≤ d → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
    g.size ≤ W → (∀ h i, (M h i).natAbs.size ≤ W) → (∀ h, (q h).natAbs.size ≤ W) →
    (∀ i, (wv i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ h, (gy h).size ≤ W) →
    g.opDepth ≤ d → (∀ i, (Vx i).opDepth ≤ 1) → (∀ h, (gy h).opDepth ≤ d) →
    (∀ i', (l₁.map fun h => q h * M h i').sum = wv i') →
    ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun h =>
      .mul (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (gy h)))]) ∈ H →
    (∀ h, LRealizes (πq h) H c W ([] ⟹ᶜ [.eq (gy h) (.const (q h))])) →
    LRealizes (L.twoFinalRight.gen l l₁ Δ g M q wv Vx gy πq) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l.map fun i => .mul (.const (wv i)) (Vx i)))]) :=
  L.twoFinalRight.pack.2

example : type_of% @Certified.Lin.two_final_right.{u, v, w} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_final_right.{u, v, w}
  refine ⟨C, K, fun {V ι β} H c d l l₁ Δ g M q wv Vx gy W hW hc hd hl hl₁ hΔ hg hM hq hw hV hgy
    hdg hdV hdgy hqM hI hcl => ?_⟩
  classical
  choose πq hπq using fun h => (hcl h).exists_lrealizes
  exact (h H c d l l₁ Δ g M q wv Vx gy W πq hW hc hd hl hl₁ hΔ hg hM hq hw hV hgy hdg hdV hdgy
    hqM hI hπq).derives

namespace L

/-- `Certified.Lin.two_final`; the premises are families of lists. -/
def twoFinal.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v} {β : Type w},
      List ι → List β → ℤ → Expr V → (ι → ℤ) → (ι → ι → ℤ) → (β → ι → ℤ) → (β → ℤ) →
      (ι → ℤ) → (ι → Expr V) → (β → Expr V) → (β → List (FStep V)) → (ι → List (FStep V)) →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} {β : Type w}
      (H : Set (Judgement V)) (c d : ℕ) (l : List ι) (l₁ : List β) (Δ : ℤ) (g : Expr V)
      (u : ι → ℤ) (P : ι → ι → ℤ) (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V)
      (gy : β → Expr V) (W : ℕ) (πq : β → List (FStep V)) (πI : ι → List (FStep V)),
      1 ≤ W → d + 5 ≤ c → 3 ≤ d → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
      g.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) → (∀ i i', (P i i').natAbs.size ≤ W) →
      (∀ h i, (M h i).natAbs.size ≤ W) → (∀ h, (q h).natAbs.size ≤ W) →
      (∀ i, (wv i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ h, (gy h).size ≤ W) →
      g.opDepth ≤ d → (∀ i, (Vx i).opDepth ≤ 1) → (∀ h, (gy h).opDepth ≤ d) → Δ ≠ 0 →
      (∀ i', (l.map fun i => u i * P i i').sum = wv i') →
      (∀ i', (l₁.map fun h => q h * M h i').sum = wv i') →
      ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun h =>
        .mul (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (gy h)))]) ∈ H →
      (∀ h, LRealizes (πq h) H c W ([] ⟹ᶜ [.eq (gy h) (.const (q h))])) →
      (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
        (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
      LRealizes (σ l l₁ Δ g u P M q wv Vx gy πq πI) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.sum (l.map fun i => .mul (.const (u i)) (Vx i))) g])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hleft⟩ := LRealizes.two_final_left.{u, v}
    obtain ⟨C₂, K₂, hright⟩ := LRealizes.two_final_right.{u, v, w}
    exact ⟨_, _, fun {V} _ {ι β} H c d l l₁ Δ g u P M q wv Vx gy W πq πI hW hc hd hl hl₁ hΔ hg
        hu hP hM hq hw hV hgy hdg hdV hdgy hΔ0 huP hqM hI hcl hfl => by
      have e1 := hleft H c l Δ u P wv Vx W πI hW (by omega) hl hΔ hu hP hw hV hdV huP hfl
      have e2 := hright H c d l l₁ Δ g M q wv Vx gy W πq hW hc hd hl hl₁ hΔ hg hM hq hw hV hgy
        hdg hdV hdgy hqM hI hcl
      /- cancellation of `Δ ≠ 0` -/
      refine (LRealizes.eq_of_const_mul_eq hΔ0 (LRealizes.eq_trans e1 (LRealizes.eq_symm e2))
        (by cert_od)).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `two_final`. -/
def twoFinal.gen {V : Type u} [DecidableEq V] {ι : Type v} {β : Type w} (l : List ι)
    (l₁ : List β) (Δ : ℤ) (g : Expr V) (u : ι → ℤ) (P : ι → ι → ℤ) (M : β → ι → ℤ)
    (q : β → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V) (gy : β → Expr V) (πq : β → List (FStep V))
    (πI : ι → List (FStep V)) : List (FStep V) :=
  twoFinal.pack.1 l l₁ Δ g u P M q wv Vx gy πq πI

end L

@[blueprint "uni:two-final"
  (statement := /-- \textbf{The comparison at the last level, with the lists named.} If the
    families of lists $\pi^q$, $\pi^I$ realize the closed evaluations and the flattened prefix
    identities of \texttt{Certified.Lin.two\_final} (cost $\le W$), the generator (the two
    halves, a transitivity and one cancellation of $\Delta\ne0$) realizes
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\bigl(\underline{u_i}\cdot V_i\bigr)_{i\in l}=g,$$
    with absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.two_final : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    {β : Type w} (H : Set (Judgement V)) (c d : ℕ) (l : List ι) (l₁ : List β) (Δ : ℤ)
    (g : Expr V) (u : ι → ℤ) (P : ι → ι → ℤ) (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ)
    (Vx : ι → Expr V) (gy : β → Expr V) (W : ℕ) (πq : β → List (FStep V))
    (πI : ι → List (FStep V)),
    1 ≤ W → d + 5 ≤ c → 3 ≤ d → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
    g.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) → (∀ i i', (P i i').natAbs.size ≤ W) →
    (∀ h i, (M h i).natAbs.size ≤ W) → (∀ h, (q h).natAbs.size ≤ W) →
    (∀ i, (wv i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ h, (gy h).size ≤ W) →
    g.opDepth ≤ d → (∀ i, (Vx i).opDepth ≤ 1) → (∀ h, (gy h).opDepth ≤ d) → Δ ≠ 0 →
    (∀ i', (l.map fun i => u i * P i i').sum = wv i') →
    (∀ i', (l₁.map fun h => q h * M h i').sum = wv i') →
    ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun h =>
      .mul (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (gy h)))]) ∈ H →
    (∀ h, LRealizes (πq h) H c W ([] ⟹ᶜ [.eq (gy h) (.const (q h))])) →
    (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    LRealizes (L.twoFinal.gen l l₁ Δ g u P M q wv Vx gy πq πI) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.sum (l.map fun i => .mul (.const (u i)) (Vx i))) g]) :=
  L.twoFinal.pack.2

example : type_of% @Certified.Lin.two_final.{u, v, w} := by
  obtain ⟨C, K, h⟩ := LRealizes.two_final.{u, v, w}
  refine ⟨C, K, fun {V ι β} H c d l l₁ Δ g u P M q wv Vx gy W hW hc hd hl hl₁ hΔ hg hu hP hM hq
    hw hV hgy hdg hdV hdgy hΔ0 huP hqM hI hcl hfl => ?_⟩
  classical
  choose πq hπq using fun h => (hcl h).exists_lrealizes
  choose πI hπI using fun i => (hfl i).exists_lrealizes
  exact (h H c d l l₁ Δ g u P M q wv Vx gy W πq πI hW hc hd hl hl₁ hΔ hg hu hP hM hq hw hV hgy
    hdg hdV hdgy hΔ0 huP hqM hI hπq hπI).derives

end Lin

end Certified

end TC0SubExp
