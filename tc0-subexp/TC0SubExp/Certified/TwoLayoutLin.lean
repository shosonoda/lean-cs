import TC0SubExp.Certified.CommonLin
import TC0SubExp.Cert.Literals

/-!
# The certified layer: the steps of the two-layout certificate, in abstract form

Theorem module, independent of block products (helper of `TC0SubExp.Certified.TwoLayout`):
derived rules of `Cert.Derives` for abstract expressions, in the style of
`TC0SubExp.Certified.CommonLin` (one budget `W` for all sizes, cost `C * W ^ K` with absolute
constants found by `cert_bd`).

The certificate of `thm:two` proves, for the expression `g` of the second representation, the
invariant

`Δ_j · g = ∑_h C_{j,h} · g^{p_{j,h}}`    (level `j`)

by induction on `j`. In the rules below `g`, `g^{p}` and the coordinates `C` are arbitrary
expressions of operation depth `≤ d` (in the application `d = 3`), and the derivations have
operation depth `d + 5`.

* `Cert.Expr.restrict_restrict`: two successive restrictions are one restriction (an equality
  of expressions);
* `Lin.natAbs_size_eval_le`: the number of binary digits of a value of an expression is at
  most `|e| ^ (od(e) + 1)`;
* `Lin.two_trans_case`, `Lin.two_trans_cases`: **the symbolic next block**. From the tests
  `Δ' · g_k^{X ↦ a} = ∑_h e_h(a) · g'_h` for all assignments `a` of a list `X` of variables
  (constants `e_h(a)`), the identity `Δ' · g_k = ∑_h E_h · g'_h` with expressions `E_h` on the
  variables `X` whose value at `a` is `e_h(a)`: congruence under the literals `X = a` in every
  case, one truth table per `h`, and the case split over `X`;
* `Lin.two_coord_step`: **the coordinates of the next level**,
  `∑_k C_k · E_k = Δ · C'`, for `C_k = ∑_i M_{ki} · V_i`, `C' = ∑_i M'_i · V'_i`, from the
  recurrences `V'_i = V_i · T_i`, the flattened prefix identities of the level and the local
  truth tables `∑_k E_k · M_{ki} = ∑_{i'} (M'_{i'} · T_{i'}) · P_{i'i}`;
* `Lin.two_step`: **the step of the induction**, from the invariant of level `j` (a
  hypothesis), the symbolic transitions and the coordinate identities; one cancellation of
  `Δ_j ≠ 0`;
* `Lin.two_base`: the invariant of level `0`;
* `Lin.two_final`: **the comparison at the last level**: from the invariant of level `L` with
  closed restrictions `g^{p_h} = q_h` and the flattened prefix identities of the first
  representation, `∑_i u_i · V_i = g` (one cancellation of `Δ_L ≠ 0`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Cert

namespace Expr

universe u

variable {V : Type u}

@[blueprint "aux:certified-two-override-override"
  (statement := /-- Overriding a list of truth values of the variables $\mathbf x$ by
    $\rho_2$ and then by $\rho_1$ is overriding by the partial assignment
    $\rho_1\triangleright\rho_2$ ($\rho_1$ where it is defined, $\rho_2$ elsewhere). -/)]
theorem overrideList_overrideList (ρ₁ ρ₂ : V → Option Bool) (xs : List V) (a : List Bool) :
    overrideList ρ₁ xs (overrideList ρ₂ xs a)
      = overrideList (fun v => (ρ₁ v).or (ρ₂ v)) xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => rfl
    | cons b a =>
      simp only [overrideList, List.zipWith_cons_cons] at ih ⊢
      rw [ih]
      cases ρ₁ x <;> rfl

/-- Two successive restrictions are one restriction. -/
@[blueprint "aux:certified-two-restrict-restrict"
  (statement := /-- \emph{Successive restrictions.} For partial assignments $\rho_1,\rho_2$
    and every expression $e$: $(e^{\rho_1})^{\rho_2}=e^{\rho_1\triangleright\rho_2}$, an
    equality of expressions ($\rho_1\triangleright\rho_2$ is $\rho_1$ where it is defined and
    $\rho_2$ elsewhere). So the restriction of $[\![G]\!]^{p}$ to an assignment $a$ of the
    next block is the expression $[\![G]\!]^{(p,a)}$ itself. -/)]
theorem restrict_restrict (ρ₁ ρ₂ : V → Option Bool) (e : Expr V) :
    (e.restrict ρ₁).restrict ρ₂ = e.restrict fun v => (ρ₁ v).or (ρ₂ v) := by
  induction e with
  | const k => rfl
  | tab xs f => simp only [restrict, overrideList_overrideList]
  | neg a ih => simp only [restrict, ih]
  | add a b iha ihb => simp only [restrict, iha, ihb]
  | mul a b iha ihb => simp only [restrict, iha, ihb]
  | sum es ih =>
    simp only [restrict, restrictList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he
  | prod es ih =>
    simp only [restrict, restrictList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he

end Expr

end Cert

namespace Certified

open Cert

universe u v w

namespace Lin

@[blueprint "aux:certified-two-size-eval"
  (statement := /-- The value of an expression $e$ under any assignment has at most
    $|e|^{\mathrm{od}(e)+1}$ binary digits (it is smaller than $2^{w(e)}$, and the width is at
    most $|e|^{\mathrm{od}(e)+1}$). This bounds the constants that are values of explicit
    expressions without any estimate of determinants. -/)]
theorem natAbs_size_eval_le {V : Type u} (e : Expr V) (σ : V → Bool) :
    (e.eval σ).natAbs.size ≤ e.size ^ (e.opDepth + 1) :=
  (Nat.size_le.2 (Expr.natAbs_eval_lt σ e)).trans (Expr.width_le_size_pow e)

/-! ## The symbolic next block -/

/-- One case of the symbolic transition: under the literals of an assignment of the block. -/
@[blueprint "aux:certified-two-trans-case"
  (statement := /-- \emph{The symbolic transition, one case.} There are absolute constants
    $C,K$ with the following property. Let $\Lambda$ be a list of literals on the variables
    of a list $X$, $\rho$ a partial assignment all of whose literals are in $\Lambda$, $g_k$,
    $g'_h$, $E_h$ ($h\in l$) expressions of operation depth $\le d$, the $E_h$ on the
    variables $X$ and with the constant value $e_h$ under the literals $\Lambda$. Let
    $c\ge d+5$ and $W\ge1$ a budget for $|\Lambda|$, $2^{|X|}$, the length of $l$, the sizes
    of the expressions and the numbers of binary digits of $\Delta'$, $e_h$. From a
    derivation of cost $\le W$ of the test
    $\Rightarrow\underline{\Delta'}\cdot g_k^{\rho}=\sum(\underline{e_h}\cdot g'_h)_{h\in l}$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\Lambda\Rightarrow
      \underline{\Delta'}\cdot g_k=\sum\bigl(E_h\cdot g'_h\bigr)_{h\in l}$$
    (congruence under literals $g_k=g_k^\rho$, the test, and one truth table
    $\Lambda\Rightarrow\underline{e_h}=E_h$ on $X$ for every $h$). -/)]
theorem two_trans_case : ∃ C K : ℕ, ∀ {V : Type u} {β : Type v} (H : Set (Judgement V))
    (c d : ℕ) (Λ : List (Atom V)) (Xs : List V) (l : List β) (Δ' : ℤ) (gk : Expr V)
    (ρ : V → Option Bool) (gy E : β → Expr V) (e : β → ℤ) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Literals.IsLits Λ → Λ.length ≤ W → 2 ^ Xs.length ≤ W → l.length ≤ W →
    Δ'.natAbs.size ≤ W → gk.size ≤ W → (∀ h, (gy h).size ≤ W) → (∀ h, (E h).size ≤ W) →
    (∀ h, (e h).natAbs.size ≤ W) → gk.opDepth ≤ d → (∀ h, (gy h).opDepth ≤ d) →
    (∀ h, (E h).opDepth ≤ d) → (∀ v b, ρ v = some b → Atom.lit v b ∈ Λ) →
    (∀ P ∈ Λ, P.vars ⊆ Xs) → (∀ h, (E h).vars ⊆ Xs) →
    (∀ (σ : V → Bool) h, (∀ P ∈ Λ, P.Holds σ) → (E h).eval σ = e h) →
    Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gk.restrict ρ))
      (.sum (l.map fun h => .mul (.const (e h)) (gy h)))]) →
    Derives H c (C * W ^ K)
      (Λ ⟹ᶜ [.eq (.mul (.const Δ') gk) (.sum (l.map fun h => .mul (E h) (gy h)))]) :=
  ⟨_, _, fun {V β} H c d Λ Xs l Δ' gk ρ gy E e W hW hc hΛ hΛl h2 hl hΔ' hgk hgy hE he hdgk
      hdgy hdE hρ hΛv hEv hEval htest => by
    have hΛd : Atom.depthList Λ ≤ c := hΛ.depthList_le c
    have hΛW : Atom.sizeList Λ ≤ W := by rw [hΛ.sizeList]; exact hΛl
    have hsr : (gk.restrict ρ).size ≤ W := (Literals.size_restrict_le ρ gk).trans hgk
    have hdr : (gk.restrict ρ).opDepth ≤ d := by rw [Literals.opDepth_restrict]; exact hdgk
    /- `Δ' · g_k = Δ' · g_k^ρ` -/
    have t1 := Derives.restrict_eq (H := H) (c := c) (Γ := Λ) gk ρ (fun v _ b hb => hρ v b hb)
      hΛd (by omega)
    have t2 := Derives.congr_mul (Derives.eq_refl (H := H) (.const Δ') hΛd (by cert_od)) t1
      (by cert_od)
    /- `= ∑ e_h · g'_h` -/
    have t3 := Lists.weaken (Γ := Λ) htest hΛd
    /- `= ∑ E_h · g'_h` -/
    have htt : ∀ h, Derives H c
        (2 ^ Xs.length * (Λ ⟹ᶜ [.eq (.const (e h)) (E h)]).weight)
        (Λ ⟹ᶜ [.eq (.const (e h)) (E h)]) := fun h =>
      Derives.ax (.tt Xs Λ [.eq (.const (e h)) (E h)] hΛv
        (fun P hP => by
          obtain rfl := List.mem_singleton.1 hP
          simpa only [Atom.vars, Expr.vars, List.nil_append] using hEv h)
        (fun σ hσ => ⟨_, List.mem_singleton_self _, (hEval σ h hσ).symm⟩))
        (Judgement.depth_le_iff.2 ⟨Atom.depthList_le_iff.1 hΛd, fun P hP => by
          obtain rfl := List.mem_singleton.1 hP
          have := hdE h
          simp only [Atom.depth, Expr.opDepth]
          omega⟩)
    have t4 := Derives.congr_sum_map (H := H) (c := c) (Γ := Λ) l
      (fun h => .mul (.const (e h)) (gy h)) (fun h => .mul (E h) (gy h)) _
      (fun h _ => Derives.congr_mul (htt h)
        (Derives.eq_refl (H := H) (gy h) hΛd (by cert_od)) (by cert_od))
      hΛd (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans t2 t3) t4).mono_cost ?_
    cert_bd⟩

/-- The symbolic transition, by a case split over the assignments of a list of variables. -/
@[blueprint "aux:certified-two-trans-cases"
  (statement := /-- \textbf{The symbolic next block} (abstract form). There are absolute
    constants $C,K$ with the following property. Let $X$ be a list of variables, and for
    every assignment $a$ let $\rho_a$ be a partial assignment that only fixes variables of
    $X$, to their values under $a$. Let $g_k$, $g'_h$, $E_h$ ($h\in l$) be expressions of
    operation depth $\le d$, the $E_h$ on the variables $X$ with the value $e_h(a)$ under
    every assignment that agrees with $a$ on $X$. Let $c\ge d+5$ and $W\ge1$ a budget for
    $2^{|X|}$, the length of $l$, the sizes of the expressions and the numbers of binary
    digits of $\Delta'$, $e_h(a)$. From derivations of cost $\le W$ of the tests
    $$\Rightarrow\underline{\Delta'}\cdot g_k^{\rho_a}
      =\sum\bigl(\underline{e_h(a)}\cdot g'_h\bigr)_{h\in l}\qquad\text{for all }a:$$
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline{\Delta'}\cdot g_k=\sum\bigl(E_h\cdot g'_h\bigr)_{h\in l}.$$
    The case split over the $2^{|X|}$ assignments of $X$; the cost is $2^{|X|}$ times the
    cost of a case. (Paper, proof of \texttt{thm:two}: the transition tests for all
    assignments $a$ of the block give the symbolic transition
    $\Delta_{j+1}g(p_{j,k},X_j,z)=\sum_h(M_{j+1}D_j(X_j)B_j)_{hk}\,g(p_{j+1,h},z)$.) -/)]
theorem two_trans_cases : ∃ C K : ℕ, ∀ {V : Type u} {β : Type v} (H : Set (Judgement V))
    (c d : ℕ) (Xs : List V) (l : List β) (Δ' : ℤ) (gk : Expr V)
    (ρ : (V → Bool) → V → Option Bool) (gy E : β → Expr V) (e : (V → Bool) → β → ℤ) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → 2 ^ Xs.length ≤ W → l.length ≤ W → Δ'.natAbs.size ≤ W →
    gk.size ≤ W → (∀ h, (gy h).size ≤ W) → (∀ h, (E h).size ≤ W) →
    (∀ a h, (e a h).natAbs.size ≤ W) → gk.opDepth ≤ d → (∀ h, (gy h).opDepth ≤ d) →
    (∀ h, (E h).opDepth ≤ d) → (∀ a v b, ρ a v = some b → v ∈ Xs ∧ b = a v) →
    (∀ h, (E h).vars ⊆ Xs) →
    (∀ (a σ : V → Bool) h, (∀ v ∈ Xs, σ v = a v) → (E h).eval σ = e a h) →
    (∀ a, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gk.restrict (ρ a)))
      (.sum (l.map fun h => .mul (.const (e a h)) (gy h)))])) →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ') gk) (.sum (l.map fun h => .mul (E h) (gy h)))]) := by
  obtain ⟨C₀, K₀, hcase⟩ := two_trans_case.{u, v}
  exact ⟨_, _, fun {V β} H c d Xs l Δ' gk ρ gy E e W hW hc h2 hl hΔ' hgk hgy hE he hdgk hdgy
      hdE hρ hEv hEval htest => by
    have hX : Xs.length ≤ W := Nat.lt_two_pow_self.le.trans h2
    have h := Derives.cases_assign (H := H) (c := c) Xs (Γ := [])
      (Δ := [.eq (.mul (.const Δ') gk) (.sum (l.map fun h => .mul (E h) (gy h)))])
      (s := C₀ * W ^ K₀) (fun a => by
        rw [List.append_nil]
        exact hcase H c d (Xs.map fun v => Atom.lit v (a v)) Xs l Δ' gk (ρ a) gy E (e a) W hW
          hc (Literals.isLits_map_assign Xs a) (by rw [List.length_map]; exact hX) h2 hl hΔ'
          hgk hgy hE (he a) hdgk hdgy hdE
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
    cert_bd⟩

/-! ## The coordinates of the next level -/

/-- The coordinate identity of the step: `∑_k C_k · E_k = Δ · C'`. -/
@[blueprint "aux:certified-two-coord-step"
  (statement := /-- \textbf{The coordinates of the next level} (abstract form). There are
    absolute constants $C,K$ with the following property. Let $l$ (terms) and $l_1$ (columns
    of the basis) be lists of indices, $\Delta$ an integer, $P$, $M$ integer matrices, $M'$
    an integer vector, $V_i$, $V'_i$ expressions of operation depth $\le1$ and $T_i$, $E_k$ of
    operation depth $0$. Let $c\ge6$ and $W\ge1$ a budget for all sizes. Assume derivations
    of cost $\le W$ of
    \begin{enumerate}
    \item the recurrences $\Rightarrow V'_i=V_i\cdot T_i$;
    \item the flattened prefix identities
      $\Rightarrow\underline\Delta\cdot V_i=\sum(\underline{P_{ii'}}\cdot V_{i'})_{i'\in l}$;
    \item the local identities $\Rightarrow\sum(E_k\cdot\underline{M_{ki}})_{k\in l_1}
      =\sum((\underline{M'_{i'}}\cdot T_{i'})\cdot\underline{P_{i'i}})_{i'\in l}$.
    \end{enumerate}
    Then, with $C_k=\sum(\underline{M_{ki}}\cdot V_i)_{i\in l}$ and
    $C'=\sum(\underline{M'_i}\cdot V'_i)_{i\in l}$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\bigl(C_k\cdot E_k\bigr)_{k\in l_1}=\underline\Delta\cdot C'.$$
    Derivation: $\sum_kE_k\cdot\sum_i\underline{M_{ki}}\cdot V_i
    =\sum_i(\sum_kE_k\cdot\underline{M_{ki}})\cdot V_i
    =\sum_i(\sum_{i'}(\underline{M'_{i'}}\cdot T_{i'})\cdot\underline{P_{i'i}})\cdot V_i
    =\sum_{i'}(\underline{M'_{i'}}\cdot T_{i'})\cdot(\underline\Delta\cdot V_{i'})
    =\underline\Delta\cdot\sum_{i'}\underline{M'_{i'}}\cdot V'_{i'}$; the last two steps are
    those of the step of \texttt{lem:basis}. (Semantically
    $M_{j+1}D_j(x)B_j\,c_j(x)=\Delta_j\,c_{j+1}(x)$.) All lines have operation depth
    $\le6$. -/)]
theorem two_coord_step : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} {α : Type w}
    (H : Set (Judgement V)) (c : ℕ) (l : List ι) (l₁ : List α) (_i₀ : ι) (Δ : ℤ)
    (P : ι → ι → ℤ) (M : α → ι → ℤ) (M' : ι → ℤ) (Vx Vx' T : ι → Expr V) (E : α → Expr V)
    (W : ℕ),
    1 ≤ W → 6 ≤ c → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ k i, (M k i).natAbs.size ≤ W) →
    (∀ i, (M' i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) →
    (∀ i, (T i).size ≤ W) → (∀ k, (E k).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    (∀ k, (E k).opDepth ≤ 0) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (.sum (l₁.map fun k => .mul (E k) (.const (M k i))))
      (.sum (l.map fun i' => .mul (.mul (.const (M' i')) (T i')) (.const (P i' i))))])) →
    Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq
      (.sum (l₁.map fun k => .mul (.sum (l.map fun i => .mul (.const (M k i)) (Vx i))) (E k)))
      (.mul (.const Δ) (.sum (l.map fun i => .mul (.const (M' i)) (Vx' i))))]) := by
  obtain ⟨C₁, K₁, hassoc⟩ := sum_mul_sum_assoc.{u, w, v}
  obtain ⟨C₂, K₂, hmid⟩ := basis_step_mid.{u, v}
  obtain ⟨C₃, K₃, hright⟩ := basis_step_right.{u, v}
  exact ⟨_, _, fun {V ι α} H c l l₁ i₀ Δ P M M' Vx Vx' T E W hW hc hl hl₁ hΔ hP hM hM' hV hV'
      hT hE hdV hdV' hdT hdE hA hI hTT => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ 2 * W + 3 := by simp
    have hW2 : 1 ≤ 2 * W + 3 := by omega
    have hc' : 1 + 5 ≤ c := by omega
    have hsV : ∀ i, (Vx i).size ≤ 2 * W + 3 := fun i => (hV i).trans (by omega)
    have hdE1 : ∀ k, (E k).opDepth ≤ 1 := fun k => (hdE k).trans (by omega)
    /- `∑ C_k · E_k = ∑ E_k · ∑ M_{ki} · V_i` -/
    have b1 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l₁
      (fun k => .mul (.sum (l.map fun i => .mul (.const (M k i)) (Vx i))) (E k))
      (fun k => .mul (E k) (.sum (l.map fun i => .mul (.const (M k i)) (Vx i)))) _
      (fun k _ => Derives.ax_ctx (H := H) (c := c) (Γ := [])
        (.mulComm (.sum (l.map fun i => .mul (.const (M k i)) (Vx i))) (E k)) rfl rfl hΓ
        (by cert_od))
      hΓ (by cert_od)
    /- `= ∑_i (∑_k E_k · M_{ki}) · V_i` -/
    have b2 := hassoc H c 1 [] l₁ l E (fun k i => .const (M k i)) Vx (2 * W + 3) hW2 hc' hΓ
      hΓW (by omega) (by omega) (fun k => (hE k).trans (by omega))
      (fun k i => size_const_le (hM k i)) hsV hdE1 (fun k i => by cert_od) hdV
    /- `= ∑_i (∑_{i'} (M'_{i'} · T_{i'}) · P_{i'i}) · V_i` -/
    have b3 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun i => .mul (.sum (l₁.map fun k => .mul (E k) (.const (M k i)))) (Vx i))
      (fun i => .mul (.sum (l.map fun i' =>
        .mul (.mul (.const (M' i')) (T i')) (.const (P i' i)))) (Vx i)) _
      (fun i _ => Derives.congr_mul (hTT i) (Derives.eq_refl (H := H) (Vx i) hΓ (by cert_od))
        (by cert_od))
      hΓ (by cert_od)
    /- `= ∑_{i'} (M'_{i'} · T_{i'}) · (Δ · V_{i'})` -/
    have b4 := hmid H c l Δ P (fun _ i' => M' i') Vx T W hW hc hl hΔ hP (fun _ i' => hM' i') hV
      hT hdV hdT hI i₀
    /- `= Δ · ∑_{i'} M'_{i'} · V'_{i'}` -/
    have b5 := hright H c l Δ (fun _ i' => M' i') Vx Vx' T W hW hc hl hΔ (fun _ i' => hM' i')
      hV hV' hT hdV hdV' hdT hA i₀
    refine (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans b1 b2) b3)
      b4) b5).mono_cost ?_
    cert_bd⟩

/-! ## The step of the induction, the base and the comparison at the last level -/

/-- The left half of the step of `thm:two`. -/
@[blueprint "aux:certified-two-step-left"
  (statement := /-- \emph{The step of the induction of \texttt{thm:two}, left half.} Under
    the hypotheses of the abstract step (the invariant
    $\Rightarrow\underline\Delta\cdot g=\sum(C_k\cdot g_k)_{k\in l_1}$ a hypothesis of
    $\mathcal H$, the symbolic transitions of cost $\le W$), there are absolute constants
    $C,K$ with
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline\Delta\cdot(\underline{\Delta'}\cdot g)
      =\sum\Bigl(C_k\cdot\sum\bigl(E_{kh}\cdot g'_h\bigr)_{h\in l_2}\Bigr)_{k\in l_1}:$$
    the invariant multiplied by $\underline{\Delta'}$, the constant moved into every term,
    and the symbolic transitions. -/)]
theorem two_step_left : ∃ C K : ℕ, ∀ {V : Type u} {α : Type v} {β : Type w}
    (H : Set (Judgement V)) (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ Δ' : ℤ) (g : Expr V)
    (Cx gx : α → Expr V) (gy : β → Expr V) (E : α → β → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
    Δ'.natAbs.size ≤ W → g.size ≤ W → (∀ k, (Cx k).size ≤ W) → (∀ k, (gx k).size ≤ W) →
    (∀ h, (gy h).size ≤ W) → (∀ k h, (E k h).size ≤ W) →
    g.opDepth ≤ d → (∀ k, (Cx k).opDepth ≤ d) → (∀ k, (gx k).opDepth ≤ d) →
    (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
    ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun k => .mul (Cx k) (gx k)))]) ∈ H →
    (∀ k, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gx k))
      (.sum (l₂.map fun h => .mul (E k h) (gy h)))])) →
    Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq (.mul (.const Δ) (.mul (.const Δ') g))
      (.sum (l₁.map fun k => .mul (Cx k) (.sum (l₂.map fun h => .mul (E k h) (gy h)))))]) := by
  obtain ⟨C₁, K₁, hcomm⟩ := mul_left_comm'.{u}
  exact ⟨_, _, fun {V α β} H c d l₁ l₂ Δ Δ' g Cx gx gy E W hW hc hl₁ hl₂ hΔ hΔ' hg hCx hgx
      hgy hE hdg hdCx hdgx hdgy hdE hI hT => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ W + 2 := by simp
    have hW2 : 1 ≤ W + 2 := by omega
    have hsc : ∀ z : ℤ, z.natAbs.size ≤ W → (Expr.const z : Expr V).size ≤ W + 2 :=
      fun z hz => by simp only [Expr.size]; omega
    /- `Δ · (Δ' · g) = Δ' · (Δ · g)` -/
    have s1 := hcomm H c d [] (.const Δ) (.const Δ') g (W + 2) hW2 hc hΓ hΓW (hsc Δ hΔ)
      (hsc Δ' hΔ') (hg.trans (by omega)) (by cert_od) (by cert_od) hdg
    /- `= Δ' · ∑ C_k · g_k` -/
    have s2 := Derives.congr_mul (Derives.eq_refl (H := H) (.const Δ') hΓ (by cert_od))
      (hyp_eq hI (by cert_od) (by cert_od)) (by cert_od)
    /- `= ∑ Δ' · (C_k · g_k)` -/
    have s3 := Derives.eq_symm (Derives.sum_const_mul (H := H) (c := c) (Γ := []) l₁
      (.const Δ') (fun k => .mul (Cx k) (gx k)) hΓ (by cert_od))
    /- `= ∑ C_k · (Δ' · g_k)` -/
    have s4 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l₁
      (fun k => .mul (.const Δ') (.mul (Cx k) (gx k)))
      (fun k => .mul (Cx k) (.mul (.const Δ') (gx k))) _
      (fun k _ => hcomm H c d [] (.const Δ') (Cx k) (gx k) (W + 2) hW2 hc hΓ hΓW (hsc Δ' hΔ')
        ((hCx k).trans (by omega)) ((hgx k).trans (by omega)) (by cert_od) (hdCx k) (hdgx k))
      hΓ (by cert_od)
    /- `= ∑ C_k · ∑ E_{kh} · g'_h` -/
    have s5 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l₁
      (fun k => .mul (Cx k) (.mul (.const Δ') (gx k)))
      (fun k => .mul (Cx k) (.sum (l₂.map fun h => .mul (E k h) (gy h)))) _
      (fun k _ => Derives.congr_mul (Derives.eq_refl (H := H) (Cx k) hΓ (by cert_od)) (hT k)
        (by cert_od))
      hΓ (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans s1 s2) s3)
      s4) s5).mono_cost ?_
    cert_bd⟩

/-- The right half of the step of `thm:two`. -/
@[blueprint "aux:certified-two-step-right"
  (statement := /-- \emph{The step of the induction of \texttt{thm:two}, right half.} Under
    the hypotheses of the abstract step (the coordinate identities of cost $\le W$), there
    are absolute constants $C,K$ with
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\Bigl(C_k\cdot\sum\bigl(E_{kh}\cdot g'_h\bigr)_{h\in l_2}\Bigr)_{k\in l_1}
      =\underline\Delta\cdot\sum\bigl(C'_h\cdot g'_h\bigr)_{h\in l_2}:$$
    a linear combination of linear combinations, the coordinate identities, and the common
    factor $\underline\Delta$. -/)]
theorem two_step_right : ∃ C K : ℕ, ∀ {V : Type u} {α : Type v} {β : Type w}
    (H : Set (Judgement V)) (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ : ℤ)
    (Cx : α → Expr V) (Cy gy : β → Expr V) (E : α → β → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
    (∀ k, (Cx k).size ≤ W) → (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) →
    (∀ k h, (E k h).size ≤ W) → (∀ k, (Cx k).opDepth ≤ d) →
    (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
    (∀ h, Derives H c W ([] ⟹ᶜ [.eq (.sum (l₁.map fun k => .mul (Cx k) (E k h)))
      (.mul (.const Δ) (Cy h))])) →
    Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq
      (.sum (l₁.map fun k => .mul (Cx k) (.sum (l₂.map fun h => .mul (E k h) (gy h)))))
      (.mul (.const Δ) (.sum (l₂.map fun h => .mul (Cy h) (gy h))))]) := by
  obtain ⟨C₂, K₂, hassoc⟩ := sum_mul_sum_assoc.{u, v, w}
  exact ⟨_, _, fun {V α β} H c d l₁ l₂ Δ Cx Cy gy E W hW hc hl₁ hl₂ hΔ hCx hCy hgy hE hdCx
      hdCy hdgy hdE hCo => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ W := by simp
    /- `∑_k C_k · ∑_h E_{kh} · g'_h = ∑_h (∑_k C_k · E_{kh}) · g'_h` -/
    have s6 := hassoc H c d [] l₁ l₂ Cx E gy W hW hc hΓ hΓW hl₁ hl₂ hCx hE hgy hdCx hdE hdgy
    /- `= ∑_h (Δ · C'_h) · g'_h` -/
    have s7 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l₂
      (fun h => .mul (.sum (l₁.map fun k => .mul (Cx k) (E k h))) (gy h))
      (fun h => .mul (.mul (.const Δ) (Cy h)) (gy h)) _
      (fun h _ => Derives.congr_mul (hCo h) (Derives.eq_refl (H := H) (gy h) hΓ (by cert_od))
        (by cert_od))
      hΓ (by cert_od)
    /- `= ∑_h Δ · (C'_h · g'_h)` -/
    have s8 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l₂
      (fun h => .mul (.mul (.const Δ) (Cy h)) (gy h))
      (fun h => .mul (.const Δ) (.mul (Cy h) (gy h))) _
      (fun h _ => Derives.ax_ctx (H := H) (c := c) (Γ := [])
        (.mulAssoc (.const Δ) (Cy h) (gy h)) rfl rfl hΓ (by cert_od))
      hΓ (by cert_od)
    /- `= Δ · ∑_h C'_h · g'_h` -/
    have s9 := Derives.sum_const_mul (H := H) (c := c) (Γ := []) l₂ (.const Δ)
      (fun h => .mul (Cy h) (gy h)) hΓ (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans s6 s7) s8) s9).mono_cost ?_
    cert_bd⟩

/-- One step of the induction of `thm:two`, for abstract expressions. -/
@[blueprint "aux:certified-two-step"
  (statement := /-- \textbf{One step of the induction of \texttt{thm:two}} (abstract form).
    There are absolute constants $C,K$ with the following property. Let $l_1$, $l_2$ be lists
    of indices (the columns of the bases of two consecutive levels), $\Delta\ne0$ and
    $\Delta'$ integers, and $g$, $C_k$, $g_k$ ($k\in l_1$), $C'_h$, $g'_h$ ($h\in l_2$),
    $E_{kh}$ expressions of operation depth $\le d$. Let $c\ge d+5$ and $W\ge1$ a budget for
    all sizes. Assume that the invariant of the level,
    $\Rightarrow\underline\Delta\cdot g=\sum(C_k\cdot g_k)_{k\in l_1}$, is a hypothesis of
    $\mathcal H$, and derivations of cost $\le W$ of
    \begin{enumerate}
    \item the symbolic transitions
      $\Rightarrow\underline{\Delta'}\cdot g_k=\sum(E_{kh}\cdot g'_h)_{h\in l_2}$;
    \item the coordinate identities
      $\Rightarrow\sum(C_k\cdot E_{kh})_{k\in l_1}=\underline\Delta\cdot C'_h$.
    \end{enumerate}
    Then
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline{\Delta'}\cdot g=\sum\bigl(C'_h\cdot g'_h\bigr)_{h\in l_2}.$$
    Derivation: $\underline\Delta\cdot(\underline{\Delta'}\cdot g)
    =\underline{\Delta'}\cdot\sum_kC_k\cdot g_k=\sum_kC_k\cdot(\underline{\Delta'}\cdot g_k)
    =\sum_kC_k\cdot\sum_hE_{kh}\cdot g'_h=\sum_h(\sum_kC_k\cdot E_{kh})\cdot g'_h
    =\sum_h(\underline\Delta\cdot C'_h)\cdot g'_h
    =\underline\Delta\cdot\sum_hC'_h\cdot g'_h$, and one cancellation of $\Delta\ne0$. The
    deepest line, $\sum_kC_k\cdot\sum_hE_{kh}\cdot g'_h$, has operation depth $d+4$. (Paper,
    proof of \texttt{thm:two}: ``multiply by $\Delta_{j+1}$, substitute the symbolic
    transition, and cancel $\Delta_j$''; semantic template:
    \texttt{TransitionTest.step}.) -/)]
theorem two_step : ∃ C K : ℕ, ∀ {V : Type u} {α : Type v} {β : Type w} (H : Set (Judgement V))
    (c d : ℕ) (l₁ : List α) (l₂ : List β) (Δ Δ' : ℤ) (g : Expr V) (Cx gx : α → Expr V)
    (Cy gy : β → Expr V) (E : α → β → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → l₁.length ≤ W → l₂.length ≤ W → Δ.natAbs.size ≤ W →
    Δ'.natAbs.size ≤ W → g.size ≤ W → (∀ k, (Cx k).size ≤ W) → (∀ k, (gx k).size ≤ W) →
    (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) → (∀ k h, (E k h).size ≤ W) →
    g.opDepth ≤ d → (∀ k, (Cx k).opDepth ≤ d) → (∀ k, (gx k).opDepth ≤ d) →
    (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ k h, (E k h).opDepth ≤ d) →
    Δ ≠ 0 →
    ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun k => .mul (Cx k) (gx k)))]) ∈ H →
    (∀ k, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ') (gx k))
      (.sum (l₂.map fun h => .mul (E k h) (gy h)))])) →
    (∀ h, Derives H c W ([] ⟹ᶜ [.eq (.sum (l₁.map fun k => .mul (Cx k) (E k h)))
      (.mul (.const Δ) (Cy h))])) →
    Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq (.mul (.const Δ') g)
      (.sum (l₂.map fun h => .mul (Cy h) (gy h)))]) := by
  obtain ⟨C₁, K₁, hleft⟩ := two_step_left.{u, v, w}
  obtain ⟨C₂, K₂, hright⟩ := two_step_right.{u, v, w}
  exact ⟨_, _, fun {V α β} H c d l₁ l₂ Δ Δ' g Cx gx Cy gy E W hW hc hl₁ hl₂ hΔ hΔ' hg hCx hgx
      hCy hgy hE hdg hdCx hdgx hdCy hdgy hdE hΔ0 hI hT hCo => by
    have e1 := hleft H c d l₁ l₂ Δ Δ' g Cx gx gy E W hW hc hl₁ hl₂ hΔ hΔ' hg hCx hgx hgy hE
      hdg hdCx hdgx hdgy hdE hI hT
    have e2 := hright H c d l₁ l₂ Δ Cx Cy gy E W hW hc hl₁ hl₂ hΔ hCx hCy hgy hE hdCx hdCy
      hdgy hdE hCo
    /- cancellation of `Δ ≠ 0` -/
    refine (Derives.eq_of_const_mul_eq hΔ0 (Derives.eq_trans e1 e2) (by cert_od)).mono_cost ?_
    cert_bd⟩

/-- The invariant of level `0`. -/
@[blueprint "aux:certified-two-base"
  (statement := /-- \textbf{The invariant of level $0$} (abstract form). There are absolute
    constants $C,K$ with the following property. Let $l$ be a list of indices, $\Delta$ an
    integer, $g$, $g_h$ expressions and $C_h$ \emph{closed} expressions ($h\in l$), all of
    operation depth $\le d$, such that $\sum_hC_h$ has the value $\Delta$. Let $c\ge d+5$ and
    $W\ge1$ a budget for all sizes. From derivations of cost $\le W$ of
    $\Rightarrow g=g_h$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline\Delta\cdot g=\sum\bigl(C_h\cdot g_h\bigr)_{h\in l}$$
    ($\sum_hC_h\cdot g=(\sum_hC_h)\cdot g$ and one closed evaluation). (At level $0$ no
    variable is fixed, $g^{p_{0,h}}$ is $g$ with re-tabulated tables, and
    $\sum_hc_{0,h}=\Delta_0$.) -/)]
theorem two_base : ∃ C K : ℕ, ∀ {V : Type u} {β : Type v} (H : Set (Judgement V)) (c d : ℕ)
    (l : List β) (Δ : ℤ) (g : Expr V) (Cy gy : β → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → g.size ≤ W →
    (∀ h, (Cy h).size ≤ W) → (∀ h, (gy h).size ≤ W) → g.opDepth ≤ d →
    (∀ h, (Cy h).opDepth ≤ d) → (∀ h, (gy h).opDepth ≤ d) → (∀ h, (Cy h).vars = []) →
    (∀ σ : V → Bool, (l.map fun h => (Cy h).eval σ).sum = Δ) →
    (∀ h, Derives H c W ([] ⟹ᶜ [.eq g (gy h)])) →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l.map fun h => .mul (Cy h) (gy h)))]) :=
  ⟨_, _, fun {V β} H c d l Δ g Cy gy W hW hc hl hΔ hg hCy hgy hdg hdCy hdgy hvars hval hgg => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    /- `∑ C_h · g = ∑ C_h · g_h` -/
    have e1 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun h => .mul (Cy h) g) (fun h => .mul (Cy h) (gy h)) _
      (fun h _ => Derives.congr_mul (Derives.eq_refl (H := H) (Cy h) hΓ (by cert_od)) (hgg h)
        (by cert_od))
      hΓ (by cert_od)
    /- `∑ C_h · g = (∑ C_h) · g` -/
    have e2 := Derives.sum_mul_const (H := H) (c := c) (Γ := []) l Cy g hΓ (by cert_od)
    /- `(∑ C_h) · g = Δ · g` -/
    have e3 := Derives.congr_mul
      (Derives.closed_eq (H := H) (c := c) (Γ := []) (.sum (l.map Cy)) (.const Δ)
        (varsList_map_eq_nil l Cy hvars) rfl
        (fun σ => by
          rw [eval_sum_map]
          exact hval σ)
        hΓ (by cert_od))
      (Derives.eq_refl (H := H) g hΓ (by cert_od)) (by cert_od)
    refine (Derives.eq_trans (Derives.eq_symm e3)
      (Derives.eq_trans (Derives.eq_symm e2) e1)).mono_cost ?_
    cert_bd⟩

/-- The first representation at the last level. -/
@[blueprint "aux:certified-two-final-left"
  (statement := /-- \emph{The comparison at the last level, first representation.} There are
    absolute constants $C,K$ such that, for integers $\Delta$, $u_i$, $P_{ii'}$ and
    $w_{i'}=\sum_{i\in l}u_iP_{ii'}$, expressions $V_i$ of operation depth $\le1$, $c\ge6$
    and a budget $W\ge1$ for all sizes: from derivations of cost $\le W$ of the flattened
    prefix identities
    $\Rightarrow\underline\Delta\cdot V_i=\sum(\underline{P_{ii'}}\cdot V_{i'})_{i'\in l}$,
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline\Delta\cdot\sum\bigl(\underline{u_i}\cdot V_i\bigr)_{i\in l}
      =\sum\bigl(\underline{w_{i'}}\cdot V_{i'}\bigr)_{i'\in l}.$$
    (As in the zero test of \texttt{thm:common}, with $u^TP$ not necessarily zero.) -/)]
theorem two_final_left : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} (H : Set (Judgement V))
    (c : ℕ) (l : List ι) (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ) (wv : ι → ℤ)
    (Vx : ι → Expr V) (W : ℕ),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i, (wv i).natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx i).opDepth ≤ 1) →
    (∀ i', (l.map fun i => u i * P i i').sum = wv i') →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ) (.sum (l.map fun i => .mul (.const (u i)) (Vx i))))
        (.sum (l.map fun i => .mul (.const (wv i)) (Vx i)))]) := by
  obtain ⟨C₁, K₁, hcomm⟩ := mul_left_comm'.{u}
  obtain ⟨C₂, K₂, hcomp⟩ := lincomb_comp.{u, v, v}
  exact ⟨_, _, fun {V ι} H c l Δ u P wv Vx W hW hc hl hΔ hu hP hw hV hdV huP hfl => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ W + 2 := by simp
    have hΓW' : Atom.sizeList ([] : List (Atom V)) ≤ W := by simp
    have hW2 : 1 ≤ W + 2 := by omega
    have hc' : 1 + 5 ≤ c := by omega
    have hsc : ∀ z : ℤ, z.natAbs.size ≤ W → (Expr.const z : Expr V).size ≤ W + 2 :=
      fun z hz => by simp only [Expr.size]; omega
    /- `Δ · ∑ uᵢ · Vᵢ = ∑ Δ · (uᵢ · Vᵢ)` -/
    have f1 := Derives.eq_symm (Derives.sum_const_mul (H := H) (c := c) (Γ := []) l
      (.const Δ) (fun i => .mul (.const (u i)) (Vx i)) hΓ (by cert_od))
    /- `= ∑ uᵢ · ∑ P_{ii'} · V_{i'}` -/
    have f2 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun i => .mul (.const Δ) (.mul (.const (u i)) (Vx i)))
      (fun i => .mul (.const (u i)) (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))) _
      (fun i _ => Derives.eq_trans
        (hcomm H c 1 [] (.const Δ) (.const (u i)) (Vx i) (W + 2) hW2 hc' hΓ hΓW (hsc Δ hΔ)
          (hsc _ (hu i)) ((hV i).trans (by omega)) (by cert_od) (by cert_od) (hdV i))
        (Derives.congr_mul (Derives.eq_refl (H := H) (.const (u i)) hΓ (by cert_od)) (hfl i)
          (by cert_od)))
      hΓ (by cert_od)
    /- `= ∑ w_{i'} · V_{i'}` -/
    have f3 := hcomp H c 1 [] l l u P Vx wv W hW hc' hΓ hΓW' hl hl hu hP hw hV hdV huP
    refine (Derives.eq_trans (Derives.eq_trans f1 f2) f3).mono_cost ?_
    cert_bd⟩

/-- The second representation at the last level. -/
@[blueprint "aux:certified-two-final-right"
  (statement := /-- \emph{The comparison at the last level, second representation.} There are
    absolute constants $C,K$ such that, for integers $\Delta$, $q_h$, $M_{hi}$ and
    $w_i=\sum_{h\in l_1}q_hM_{hi}$, expressions $V_i$ of operation depth $\le1$ and $g$,
    $g_h$ of operation depth $\le d$ ($d\ge3$), $c\ge d+5$ and a budget $W\ge1$ for all
    sizes: if the invariant
    $\Rightarrow\underline\Delta\cdot g=\sum(C_h\cdot g_h)_{h\in l_1}$,
    $C_h=\sum(\underline{M_{hi}}\cdot V_i)_{i\in l}$, is a hypothesis of $\mathcal H$, then
    from derivations of cost $\le W$ of the closed evaluations
    $\Rightarrow g_h=\underline{q_h}$,
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline\Delta\cdot g=\sum\bigl(\underline{w_i}\cdot V_i\bigr)_{i\in l}$$
    (the closed evaluations, commutativity, and the composition of two constant linear
    combinations). -/)]
theorem two_final_right : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} {β : Type w}
    (H : Set (Judgement V)) (c d : ℕ) (l : List ι) (l₁ : List β) (Δ : ℤ) (g : Expr V)
    (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V) (gy : β → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → 3 ≤ d → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
    g.size ≤ W → (∀ h i, (M h i).natAbs.size ≤ W) → (∀ h, (q h).natAbs.size ≤ W) →
    (∀ i, (wv i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ h, (gy h).size ≤ W) →
    g.opDepth ≤ d → (∀ i, (Vx i).opDepth ≤ 1) → (∀ h, (gy h).opDepth ≤ d) →
    (∀ i', (l₁.map fun h => q h * M h i').sum = wv i') →
    ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun h =>
      .mul (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (gy h)))]) ∈ H →
    (∀ h, Derives H c W ([] ⟹ᶜ [.eq (gy h) (.const (q h))])) →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l.map fun i => .mul (.const (wv i)) (Vx i)))]) := by
  obtain ⟨C₃, K₃, hcomp'⟩ := lincomb_comp.{u, w, v}
  exact ⟨_, _, fun {V ι β} H c d l l₁ Δ g M q wv Vx gy W hW hc hd hl hl₁ hΔ hg hM hq hw hV hgy
      hdg hdV hdgy hqM hI hcl => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW' : Atom.sizeList ([] : List (Atom V)) ≤ W := by simp
    have hc' : 1 + 5 ≤ c := by omega
    /- `Δ · g = ∑ C_h · g_h` -/
    have g1 := hyp_eq (c := c) hI (by cert_od) (by cert_od)
    /- `= ∑ q_h · C_h` -/
    have g2 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l₁
      (fun h => .mul (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (gy h))
      (fun h => .mul (.const (q h)) (.sum (l.map fun i => .mul (.const (M h i)) (Vx i)))) _
      (fun h _ => Derives.eq_trans
        (Derives.congr_mul (Derives.eq_refl (H := H)
          (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) hΓ (by cert_od)) (hcl h)
          (by cert_od))
        (Derives.ax_ctx (H := H) (c := c) (Γ := [])
          (.mulComm (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (.const (q h))) rfl
          rfl hΓ (by cert_od)))
      hΓ (by cert_od)
    /- `= ∑ w_i · V_i` -/
    have g3 := hcomp' H c 1 [] l₁ l q M Vx wv W hW hc' hΓ hΓW' hl₁ hl hq hM hw hV hdV hqM
    refine (Derives.eq_trans (Derives.eq_trans g1 g2) g3).mono_cost ?_
    cert_bd⟩

/-- The comparison at the last level. -/
@[blueprint "aux:certified-two-final"
  (statement := /-- \textbf{The comparison at the last level} (abstract form). There are
    absolute constants $C,K$ with the following property. Let $l$ (terms) and $l_1$ (columns
    of the last basis) be lists of indices, $\Delta\ne0$ an integer, $u$, $q$, $w$ integer
    vectors and $P$, $M$ integer matrices with
    $\sum_{i\in l}u_iP_{ii'}=w_{i'}=\sum_{h\in l_1}q_hM_{hi'}$ for all $i'$; let $V_i$ be
    expressions of operation depth $\le1$ and $g$, $g_h$ expressions of operation depth
    $\le d$, $d\ge3$. Let $c\ge d+5$ and $W\ge1$ a budget for all sizes. Assume that the
    invariant of the last level,
    $\Rightarrow\underline\Delta\cdot g=\sum(C_h\cdot g_h)_{h\in l_1}$ with
    $C_h=\sum(\underline{M_{hi}}\cdot V_i)_{i\in l}$, is a hypothesis of $\mathcal H$, and
    derivations of cost $\le W$ of
    \begin{enumerate}
    \item the closed evaluations $\Rightarrow g_h=\underline{q_h}$;
    \item the flattened prefix identities
      $\Rightarrow\underline\Delta\cdot V_i=\sum(\underline{P_{ii'}}\cdot V_{i'})_{i'\in l}$.
    \end{enumerate}
    Then
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\bigl(\underline{u_i}\cdot V_i\bigr)_{i\in l}=g .$$
    Derivation: $\underline\Delta\cdot\sum_i\underline{u_i}\cdot V_i
    =\sum_i\underline{u_i}\cdot\sum_{i'}\underline{P_{ii'}}\cdot V_{i'}
    =\sum_{i'}\underline{w_{i'}}\cdot V_{i'}
    =\sum_h\underline{q_h}\cdot\sum_i\underline{M_{hi}}\cdot V_i
    =\sum_hC_h\cdot g_h=\underline\Delta\cdot g$, and one cancellation of $\Delta\ne0$.
    (Paper, proof of \texttt{thm:two}: ``at $j=L$ the right side contains only the constants
    $g(p_{L,h})=f(p_{L,h})$; compare with $\Delta_Lf=(u^TB_L)(M_Lv_L)$ and cancel
    $\Delta_L$''.) -/)]
theorem two_final : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} {β : Type w} (H : Set (Judgement V))
    (c d : ℕ) (l : List ι) (l₁ : List β) (Δ : ℤ) (g : Expr V) (u : ι → ℤ) (P : ι → ι → ℤ)
    (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V) (gy : β → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → 3 ≤ d → l.length ≤ W → l₁.length ≤ W → Δ.natAbs.size ≤ W →
    g.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) → (∀ i i', (P i i').natAbs.size ≤ W) →
    (∀ h i, (M h i).natAbs.size ≤ W) → (∀ h, (q h).natAbs.size ≤ W) →
    (∀ i, (wv i).natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) → (∀ h, (gy h).size ≤ W) →
    g.opDepth ≤ d → (∀ i, (Vx i).opDepth ≤ 1) → (∀ h, (gy h).opDepth ≤ d) → Δ ≠ 0 →
    (∀ i', (l.map fun i => u i * P i i').sum = wv i') →
    (∀ i', (l₁.map fun h => q h * M h i').sum = wv i') →
    ([] ⟹ᶜ [.eq (.mul (.const Δ) g) (.sum (l₁.map fun h =>
      .mul (.sum (l.map fun i => .mul (.const (M h i)) (Vx i))) (gy h)))]) ∈ H →
    (∀ h, Derives H c W ([] ⟹ᶜ [.eq (gy h) (.const (q h))])) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.sum (l.map fun i => .mul (.const (u i)) (Vx i))) g]) := by
  obtain ⟨C₁, K₁, hleft⟩ := two_final_left.{u, v}
  obtain ⟨C₂, K₂, hright⟩ := two_final_right.{u, v, w}
  exact ⟨_, _, fun {V ι β} H c d l l₁ Δ g u P M q wv Vx gy W hW hc hd hl hl₁ hΔ hg hu hP hM hq
      hw hV hgy hdg hdV hdgy hΔ0 huP hqM hI hcl hfl => by
    have e1 := hleft H c l Δ u P wv Vx W hW (by omega) hl hΔ hu hP hw hV hdV huP hfl
    have e2 := hright H c d l l₁ Δ g M q wv Vx gy W hW hc hd hl hl₁ hΔ hg hM hq hw hV hgy hdg
      hdV hdgy hqM hI hcl
    /- cancellation of `Δ ≠ 0` -/
    refine (Derives.eq_of_const_mul_eq hΔ0 (Derives.eq_trans e1 (Derives.eq_symm e2))
      (by cert_od)).mono_cost ?_
    cert_bd⟩

end Lin

end Certified

end TC0SubExp
