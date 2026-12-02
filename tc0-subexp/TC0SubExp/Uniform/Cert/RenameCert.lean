import TC0SubExp.Uniform.Cert.Rename
import TC0SubExp.Uniform.Cert.ListsBCert

/-!
# The certificate of the renaming generator (stage U5, part M)

The generator of the renaming (`L.rename.gen θ π = π.map (FStep.map θ)`) renames every table
term of every step: a recursion over the expressions. The model has no unbounded recursion over
`FExpr`; as for the restriction (`Uniform/Cert/RestrictCert.lean`), the renaming is computed by
a recursion of depth `k` (`FExpr.mapN`, an operation at bound `0` gives the constant `0`), equal
to the renaming on every expression of operation depth at most `k` (`FExpr.mapN_eq`), and
extended to atoms, judgements, raw axioms (24 kinds) and steps. Every expression written in a
step occurs in an atom of the step (for an axiom: in its judgement), so the bounded renaming of
a list of depth at most `k` is its renaming (`FCert.mapN_eq`).

* `FStep.mapN_polyTime k`: for every constant `k` and every polynomial-time map of variables
  `θ` (given as a function of the input and the variable), the bounded renaming of a step is
  polynomial-time.
* `L.rename.gen_polyTime k`: the generator of the renaming, on lists of depth at most `k` (the
  depth bound `c` of every realized statement, `LRealizes.depth`), is polynomial-time.
-/

namespace TC0SubExp

namespace CertFO

open Cert

universe u v

/-! ### The renaming by a recursion of bounded depth -/

section MapN

variable {V : Type u} {W : Type v}

/-- The renaming of a first-order expression by a recursion of depth `k`. -/
@[blueprint "uni:renamecert-fexpr-mapn"
  (statement := /-- For a map $\theta$ of variables and a bound $k$, the \emph{renaming at
    depth $k$} of a first-order expression: constants are kept, the variable list of a table
    term is renamed, an operation at bound $0$ gives the constant $0$, and at bound $k+1$ the
    operation is applied to the renamings at depth $k$ of its arguments. -/)]
def FExpr.mapN (θ : V → W) : ℕ → FExpr V → FExpr W
  | _, .const c => .const c
  | _, .tab xs vals => .tab (xs.map θ) vals
  | 0, .neg _ => .const 0
  | 0, .add _ _ => .const 0
  | 0, .mul _ _ => .const 0
  | 0, .sum _ => .const 0
  | 0, .prod _ => .const 0
  | k + 1, .neg a => .neg (FExpr.mapN θ k a)
  | k + 1, .add a b => .add (FExpr.mapN θ k a) (FExpr.mapN θ k b)
  | k + 1, .mul a b => .mul (FExpr.mapN θ k a) (FExpr.mapN θ k b)
  | k + 1, .sum es => .sum (es.map (FExpr.mapN θ k))
  | k + 1, .prod es => .prod (es.map (FExpr.mapN θ k))

theorem FExpr.opDepth_le_opDepthList {e : FExpr V} :
    ∀ {es : List (FExpr V)}, e ∈ es → e.opDepth ≤ FExpr.opDepthList es
  | _ :: es, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [FExpr.opDepthList]
    · have := FExpr.opDepth_le_opDepthList h
      simp only [FExpr.opDepthList]
      omega

/-- The renaming at depth `k` is the renaming on expressions of operation depth at most `k`. -/
@[blueprint "uni:renamecert-fexpr-mapn-eq"
  (statement := /-- If $\mathrm{od}(e)\le k$, the renaming at depth $k$ of $e$ is
    $e^\theta$. -/)]
theorem FExpr.mapN_eq (θ : V → W) (e : FExpr V) :
    ∀ {k : ℕ}, e.opDepth ≤ k → e.mapN θ k = e.map θ := by
  induction e with
  | const c => intro k _; cases k <;> rfl
  | tab xs vals => intro k _; cases k <;> rfl
  | neg a ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [FExpr.opDepth] at hk; omega⟩
    simp only [FExpr.opDepth] at hk
    simp only [FExpr.mapN, FExpr.map, ih (k := k) (by omega)]
  | add a b iha ihb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [FExpr.opDepth] at hk; omega⟩
    simp only [FExpr.opDepth] at hk
    simp only [FExpr.mapN, FExpr.map, iha (k := k) (by omega), ihb (k := k) (by omega)]
  | mul a b iha ihb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [FExpr.opDepth] at hk; omega⟩
    simp only [FExpr.opDepth] at hk
    simp only [FExpr.mapN, FExpr.map, iha (k := k) (by omega), ihb (k := k) (by omega)]
  | sum es ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [FExpr.opDepth] at hk; omega⟩
    simp only [FExpr.opDepth] at hk
    simp only [FExpr.mapN, FExpr.map, FExpr.mapList_eq_map]
    exact congrArg _ (List.map_congr_left fun e he =>
      ih e he ((FExpr.opDepth_le_opDepthList he).trans (by omega)))
  | prod es ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [FExpr.opDepth] at hk; omega⟩
    simp only [FExpr.opDepth] at hk
    simp only [FExpr.mapN, FExpr.map, FExpr.mapList_eq_map]
    exact congrArg _ (List.map_congr_left fun e he =>
      ih e he ((FExpr.opDepth_le_opDepthList he).trans (by omega)))

theorem FExpr.map_mapN_eq (θ : V → W) {k : ℕ} {es : List (FExpr V)}
    (h : FExpr.opDepthList es ≤ k) : es.map (FExpr.mapN θ k) = es.map (FExpr.map θ) :=
  List.map_congr_left fun _ he =>
    FExpr.mapN_eq θ _ ((FExpr.opDepth_le_opDepthList he).trans h)

/-- The renaming at depth `k` of an atom. -/
def FAtom.mapN (θ : V → W) (k : ℕ) : FAtom V → FAtom W
  | .lit x b => .lit (θ x) b
  | .eq a b => .eq (a.mapN θ k) (b.mapN θ k)
  | .nonneg a => .nonneg (a.mapN θ k)

theorem FAtom.mapN_eq (θ : V → W) {k : ℕ} {P : FAtom V} (h : P.depth ≤ k) :
    P.mapN θ k = P.map θ := by
  cases P with
  | lit x b => rfl
  | eq a b =>
    simp only [FAtom.depth, max_le_iff] at h
    simp only [FAtom.mapN, FAtom.map, FExpr.mapN_eq θ _ h.1, FExpr.mapN_eq θ _ h.2]
  | nonneg a =>
    simp only [FAtom.depth] at h
    simp only [FAtom.mapN, FAtom.map, FExpr.mapN_eq θ _ h]

theorem FAtom.map_mapN_eq (θ : V → W) {k : ℕ} {Ps : List (FAtom V)}
    (h : FAtom.depthList Ps ≤ k) : Ps.map (FAtom.mapN θ k) = Ps.map (FAtom.map θ) :=
  List.map_congr_left fun _ hP => FAtom.mapN_eq θ ((FAtom.depth_le_of_mem hP).trans h)

/-- The renaming at depth `k` of a judgement. -/
def FJudgement.mapN (θ : V → W) (k : ℕ) (J : FJudgement V) : FJudgement W :=
  ⟨J.ante.map (FAtom.mapN θ k), J.succ.map (FAtom.mapN θ k)⟩

theorem FJudgement.mapN_eq (θ : V → W) {k : ℕ} {J : FJudgement V} (h : J.depth ≤ k) :
    J.mapN θ k = J.map θ := by
  simp only [FJudgement.depth, max_le_iff] at h
  simp only [FJudgement.mapN, FJudgement.map, FAtom.map_mapN_eq θ h.1, FAtom.map_mapN_eq θ h.2]

/-- The renaming at depth `k` of a raw axiom. -/
def FAxiom.mapN (θ : V → W) (k : ℕ) : FAxiom V → FAxiom W
  | .tt X Γ Δ => .tt (X.map θ) (Γ.map (FAtom.mapN θ k)) (Δ.map (FAtom.mapN θ k))
  | .refl a => .refl (a.mapN θ k)
  | .symm a b => .symm (a.mapN θ k) (b.mapN θ k)
  | .trans a b c => .trans (a.mapN θ k) (b.mapN θ k) (c.mapN θ k)
  | .congrNeg a a' => .congrNeg (a.mapN θ k) (a'.mapN θ k)
  | .congrAdd a a' b b' => .congrAdd (a.mapN θ k) (a'.mapN θ k) (b.mapN θ k) (b'.mapN θ k)
  | .congrMul a a' b b' => .congrMul (a.mapN θ k) (a'.mapN θ k) (b.mapN θ k) (b'.mapN θ k)
  | .congrSum es es' => .congrSum (es.map (FExpr.mapN θ k)) (es'.map (FExpr.mapN θ k))
  | .congrProd es es' => .congrProd (es.map (FExpr.mapN θ k)) (es'.map (FExpr.mapN θ k))
  | .congrNonneg a b => .congrNonneg (a.mapN θ k) (b.mapN θ k)
  | .addComm a b => .addComm (a.mapN θ k) (b.mapN θ k)
  | .addAssoc a b c => .addAssoc (a.mapN θ k) (b.mapN θ k) (c.mapN θ k)
  | .addZero a => .addZero (a.mapN θ k)
  | .addNeg a => .addNeg (a.mapN θ k)
  | .mulComm a b => .mulComm (a.mapN θ k) (b.mapN θ k)
  | .mulAssoc a b c => .mulAssoc (a.mapN θ k) (b.mapN θ k) (c.mapN θ k)
  | .mulOne a => .mulOne (a.mapN θ k)
  | .mulAdd a b c => .mulAdd (a.mapN θ k) (b.mapN θ k) (c.mapN θ k)
  | .sumSnoc es e => .sumSnoc (es.map (FExpr.mapN θ k)) (e.mapN θ k)
  | .prodSnoc es e => .prodSnoc (es.map (FExpr.mapN θ k)) (e.mapN θ k)
  | .sqNonneg a => .sqNonneg (a.mapN θ k)
  | .addNonneg a b => .addNonneg (a.mapN θ k) (b.mapN θ k)
  | .addEqZero a b => .addEqZero (a.mapN θ k) (b.mapN θ k)
  | .mulEqZero a b => .mulEqZero (a.mapN θ k) (b.mapN θ k)

theorem FAxiom.mapN_eq (θ : V → W) {k : ℕ} {a : FAxiom V} (h : a.judgement.depth ≤ k) :
    a.mapN θ k = a.map θ := by
  cases a <;>
    simp only [FAxiom.judgement, FJudgement.depth, FAtom.depthList, FAtom.depth,
      FExpr.opDepth, max_le_iff, Nat.zero_le, and_true, true_and] at h <;>
    simp only [FAxiom.mapN, FAxiom.map]
  case tt X Γ Δ => rw [FAtom.map_mapN_eq θ h.1, FAtom.map_mapN_eq θ h.2]
  all_goals simp (disch := omega) only [FExpr.mapN_eq, FExpr.map_mapN_eq]

/-- The renaming at depth `k` of a step. -/
def FStep.mapN (θ : V → W) (k : ℕ) : FStep V → FStep W
  | .hyp J => .hyp (J.mapN θ k)
  | .ax a => .ax (a.mapN θ k)
  | .struct J₀ J => .struct (J₀.mapN θ k) (J.mapN θ k)
  | .cut P J => .cut (P.mapN θ k) (J.mapN θ k)

theorem FStep.mapN_eq (θ : V → W) {k : ℕ} {s : FStep V} (h : s.depth ≤ k) :
    s.mapN θ k = s.map θ := by
  cases s with
  | hyp J => exact congrArg FStep.hyp (FJudgement.mapN_eq θ h)
  | ax a => exact congrArg FStep.ax (FAxiom.mapN_eq θ h)
  | struct J₀ J =>
    simp only [FStep.depth, max_le_iff] at h
    simp only [FStep.mapN, FStep.map, FJudgement.mapN_eq θ h.1, FJudgement.mapN_eq θ h.2]
  | cut P J =>
    simp only [FStep.depth, max_le_iff] at h
    simp only [FStep.mapN, FStep.map, FAtom.mapN_eq θ h.1, FJudgement.mapN_eq θ h.2]

/-- The renaming at depth `k` of a list of depth at most `k` is its renaming. -/
@[blueprint "uni:renamecert-fcert-mapn-eq"
  (statement := /-- If a flat certificate $\pi$ has operation depth at most $k$, its renaming
    at depth $k$ step by step is its renaming $\pi^\theta$ (every expression written in a
    step occurs in an atom of the step). -/)]
theorem FCert.mapN_eq (θ : V → W) {k : ℕ} {π : List (FStep V)} (h : FCert.depth π ≤ k) :
    π.map (FStep.mapN θ k) = π.map (FStep.map θ) :=
  List.map_congr_left fun _ hs => FStep.mapN_eq θ ((FCert.depth_le_of_mem hs).trans h)

end MapN

/-! ### Certificates -/

section Cert

variable [PolyTimeCertFOModel] {V W : Type} [HasCode V] [HasCode W]

/-- **The renaming at depth `k` is polynomial-time**, for every constant `k`. -/
@[blueprint "uni:renamecert-fexpr-mapn-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$ and every
    map $\theta$ of variables that is a polynomial-time function of the input and the
    variable, the renaming at depth $k$ is a polynomial-time function of the input and the
    expression. -/)]
theorem FExpr.mapN_polyTime (k : ℕ) : ∀ {α : Type} [HasCode α] {θ : α → V → W}
    {e : α → FExpr V}, PolyTime (fun p : α × V => θ p.1 p.2) → PolyTime e →
      PolyTime fun x => FExpr.mapN (θ x) k (e x) := by
  induction k with
  | zero =>
    intro α _ θ e hθ he
    obtain ⟨Θ, hΘ, rfl⟩ : ∃ Θ : α × V → W, PolyTime Θ ∧ θ = fun x v => Θ (x, v) :=
      ⟨_, hθ, rfl⟩
    exact PolyTime.fexprCases (F := fun x e => FExpr.mapN (fun v => Θ (x, v)) 0 e)
      (f1 := fun _ c => .const c)
      (f2 := fun x xs vals => .tab (xs.map fun v => Θ (x, v)) vals)
      (f3 := fun _ _ => .const 0) (f4 := fun _ _ _ => .const 0) (f5 := fun _ _ _ => .const 0)
      (f6 := fun _ _ => .const 0) (f7 := fun _ _ => .const 0)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) he (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  | succ k ih =>
    intro α _ θ e hθ he
    obtain ⟨Θ, hΘ, rfl⟩ : ∃ Θ : α × V → W, PolyTime Θ ∧ θ = fun x v => Θ (x, v) :=
      ⟨_, hθ, rfl⟩
    have h1 := ih (α := α × FExpr V) (θ := fun q v => Θ (q.1, v)) (e := fun q => q.2)
      (by fun_prop) (by fun_prop)
    have h2 := ih (α := α × (FExpr V × FExpr V)) (θ := fun q v => Θ (q.1, v))
      (e := fun q => q.2.1) (by fun_prop) (by fun_prop)
    have h3 := ih (α := α × (FExpr V × FExpr V)) (θ := fun q v => Θ (q.1, v))
      (e := fun q => q.2.2) (by fun_prop) (by fun_prop)
    have h4 := ih (α := (α × List (FExpr V)) × FExpr V) (θ := fun q v => Θ (q.1.1, v))
      (e := fun q => q.2) (by fun_prop) (by fun_prop)
    have h5 : PolyTime fun q : α × List (FExpr V) =>
        q.2.map (FExpr.mapN (fun v => Θ (q.1, v)) k) :=
      PolyTime.map (f := fun (q : α × List (FExpr V)) e => FExpr.mapN (fun v => Θ (q.1, v)) k e)
        h4 (by fun_prop)
    exact PolyTime.fexprCases (F := fun x e => FExpr.mapN (fun v => Θ (x, v)) (k + 1) e)
      (f1 := fun _ c => .const c)
      (f2 := fun x xs vals => .tab (xs.map fun v => Θ (x, v)) vals)
      (f3 := fun x a => .neg (FExpr.mapN (fun v => Θ (x, v)) k a))
      (f4 := fun x a b => .add (FExpr.mapN (fun v => Θ (x, v)) k a)
        (FExpr.mapN (fun v => Θ (x, v)) k b))
      (f5 := fun x a b => .mul (FExpr.mapN (fun v => Θ (x, v)) k a)
        (FExpr.mapN (fun v => Θ (x, v)) k b))
      (f6 := fun x es => .sum (es.map (FExpr.mapN (fun v => Θ (x, v)) k)))
      (f7 := fun x es => .prod (es.map (FExpr.mapN (fun v => Θ (x, v)) k)))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) he (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `FExpr.mapN` with operands (the form used by `fun_prop`). -/
@[fun_prop] theorem FExpr.mapN_polyTime' (k : ℕ) {α : Type} [HasCode α] {θ : α → V → W}
    {e : α → FExpr V} (hθ : PolyTime fun p : α × V => θ p.1 p.2) (he : PolyTime e) :
    PolyTime fun x => FExpr.mapN (θ x) k (e x) :=
  FExpr.mapN_polyTime k hθ he

variable {α : Type} [HasCode α]

@[fun_prop] theorem FAtom.mapN_polyTime (k : ℕ) {θ : α → V → W} {P : α → FAtom V}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hP : PolyTime P) :
    PolyTime fun x => FAtom.mapN (θ x) k (P x) := by
  obtain ⟨Θ, hΘ, rfl⟩ : ∃ Θ : α × V → W, PolyTime Θ ∧ θ = fun x v => Θ (x, v) :=
    ⟨_, hθ, rfl⟩
  refine PolyTime.fatomCases (F := fun x P => FAtom.mapN (fun v => Θ (x, v)) k P)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) hP ?_ ?_ ?_ <;>
    (simp only [FAtom.mapN]; fun_prop)

@[fun_prop] theorem FJudgement.mapN_polyTime (k : ℕ) {θ : α → V → W}
    {J : α → FJudgement V} (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hJ : PolyTime J) :
    PolyTime fun x => FJudgement.mapN (θ x) k (J x) := by
  obtain ⟨Θ, hΘ, rfl⟩ : ∃ Θ : α × V → W, PolyTime Θ ∧ θ = fun x v => Θ (x, v) :=
    ⟨_, hθ, rfl⟩
  unfold FJudgement.mapN
  fun_prop

@[fun_prop] theorem FAxiom.mapN_polyTime (k : ℕ) {θ : α → V → W} {a : α → FAxiom V}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (ha : PolyTime a) :
    PolyTime fun x => FAxiom.mapN (θ x) k (a x) := by
  obtain ⟨Θ, hΘ, rfl⟩ : ∃ Θ : α × V → W, PolyTime Θ ∧ θ = fun x v => Θ (x, v) :=
    ⟨_, hθ, rfl⟩
  refine PolyTime.faxiomCases (F := fun x a => FAxiom.mapN (fun v => Θ (x, v)) k a)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [FAxiom.mapN]; fun_prop)

@[fun_prop] theorem FStep.mapN_polyTime (k : ℕ) {θ : α → V → W} {s : α → FStep V}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hs : PolyTime s) :
    PolyTime fun x => FStep.mapN (θ x) k (s x) := by
  obtain ⟨Θ, hΘ, rfl⟩ : ∃ Θ : α × V → W, PolyTime Θ ∧ θ = fun x v => Θ (x, v) :=
    ⟨_, hθ, rfl⟩
  refine PolyTime.fstepCases (F := fun x s => FStep.mapN (fun v => Θ (x, v)) k s)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hs ?_ ?_ ?_ ?_ <;>
    (simp only [FStep.mapN]; fun_prop)

end Cert

end CertFO

namespace Cert

open CertFO

section Certs

variable [PolyTimeCertFOModel] {α V W : Type} [HasCode α] [HasCode V] [HasCode W]
  [DecidableEq V] [DecidableEq W]

/-- **The certificate of the renaming generator**, on lists of operation depth at most a
constant `k`. -/
@[blueprint "uni:rename-gen-poly-time"
  (statement := /-- For every constant $k$: if $\theta$ is a polynomial-time function of the
    input and the variable, $\pi$ is a polynomial-time function of the input and every
    $\pi(x)$ has operation depth at most $k$, then the renaming $\pi(x)^{\theta(x)}$ (the
    generator of the renaming) is a polynomial-time function of the input. -/)]
theorem L.rename.gen_polyTime (k : ℕ) {θ : α → V → W} {π : α → List (FStep V)}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hπ : PolyTime π)
    (hk : ∀ x, FCert.depth (π x) ≤ k) :
    PolyTime fun x => L.rename.gen (θ x) (π x) :=
  (show PolyTime fun x => (π x).map (FStep.mapN (θ x) k) by fun_prop).congr fun x =>
    FCert.mapN_eq (θ x) (hk x)

theorem L.renameOfHyps.gen_polyTime (k : ℕ) {θ : α → V → W} {π : α → List (FStep V)}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hπ : PolyTime π)
    (hk : ∀ x, FCert.depth (π x) ≤ k) :
    PolyTime fun x => L.renameOfHyps.gen (θ x) (π x) :=
  L.rename.gen_polyTime k hθ hπ hk

theorem L.renameClosed.gen_polyTime (k : ℕ) {θ : α → V → W} {π : α → List (FStep V)}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hπ : PolyTime π)
    (hk : ∀ x, FCert.depth (π x) ≤ k) :
    PolyTime fun x => L.renameClosed.gen (θ x) (π x) :=
  L.rename.gen_polyTime k hθ hπ hk

theorem L.renameClauses.gen_polyTime (k : ℕ) {θ : α → V → W} {π : α → List (FStep V)}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hπ : PolyTime π)
    (hk : ∀ x, FCert.depth (π x) ≤ k) :
    PolyTime fun x => L.renameClauses.gen (θ x) (π x) :=
  L.rename.gen_polyTime k hθ hπ hk

end Certs

end Cert

end TC0SubExp
