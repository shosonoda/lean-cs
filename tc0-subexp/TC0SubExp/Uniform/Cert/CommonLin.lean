import TC0SubExp.Uniform.Cert.ListsB
import TC0SubExp.Certified.CommonLin

/-!
# Linear combinations in the calculus, with the lists named (stage U5, parts M)

Every producing statement of `Certified/CommonLin.lean` (namespace `Certified.Lin`) as a pack
`L.X.pack` whose witness is the generator `L.X.gen`, the realized statement `LRealizes.X`
(`Derives` replaced by `LRealizes`), and the library's statement recovered from it
(`example : type_of% @Certified.Lin.X`).

* **Constants in front.** The statements have the form `∃ C K, ∀ (data) W, … → Derives …`.
  The pack is a subtype whose witness is a function of all the data and whose property is the
  realized statement with its `∃ C K`: the witness is found by higher-order pattern
  unification inside the existential, and the library's proof survives with `Derives.` ↦
  `LRealizes.` and the lists of the premises passed to the callees.
* **Premises that are derivations** become lists with their realizations: a family of lists
  indexed like the premises (`basis_step`, `common_zero`), or a list of pairs (judgement,
  list) for the levels of `chain_levels` (as `chain_list`).
* **`chain_levels`** (an induction on the level): the generator first, by a recursion on the
  level; the realized statement by the library's induction.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO

universe u v w

namespace Lin

/-! ### A hypothesis, and rearrangements of products -/

namespace L

/-- `Certified.Lin.hyp_eq`. -/
def hypEq.pack {V : Type u} [DecidableEq V] (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      ([] ⟹ᶜ [.eq a b]) ∈ H → a.opDepth ≤ c → b.opDepth ≤ c →
      LRealizes ρ H c (a.size + b.size + 2) ([] ⟹ᶜ [.eq a b])} :=
  ⟨_, fun {H c} hJ ha hb => by
    refine (LRealizes.hyp hJ ?_).mono_cost ?_
    · simp only [Judgement.depth, Atom.depthList, Atom.depth]
      omega
    · simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size]
      omega⟩

/-- The generator of `hyp_eq`. -/
def hypEq.gen {V : Type u} [DecidableEq V] (a b : Expr V) : List (FStep V) := (hypEq.pack a b).1

end L

@[blueprint "uni:common-hyp-eq"
  (statement := /-- \emph{A hypothesis, with the list named.} If $\Rightarrow a=b$ is a
    hypothesis of $\mathcal H$ and $\mathrm{od}(a),\mathrm{od}(b)\le c$, the one-step list
    realizes $\mathsf{Cert}[c,\ |a|+|b|+2]\vdash_{\mathcal H}\ \Rightarrow a=b$. -/)]
theorem LRealizes.hyp_eq {V : Type u} [DecidableEq V] {H : Set (Judgement V)} {c : ℕ}
    {a b : Expr V} (hJ : ([] ⟹ᶜ [.eq a b]) ∈ H) (ha : a.opDepth ≤ c) (hb : b.opDepth ≤ c) :
    LRealizes (L.hypEq.gen a b) H c (a.size + b.size + 2) ([] ⟹ᶜ [.eq a b]) :=
  (L.hypEq.pack a b).2 hJ ha hb

example : type_of% @Certified.Lin.hyp_eq.{u} := fun hJ ha hb => by
  classical
  exact (LRealizes.hyp_eq hJ ha hb).derives

namespace L

/-- `Certified.Lin.mul_rot`. -/
def mulRot.pack : {σ : ∀ {V : Type u} [DecidableEq V], List (Atom V) → Expr V → Expr V →
      Expr V → Expr V → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] (H : Set (Judgement V)) (c d : ℕ)
      (Γ : List (Atom V)) (a b v t : Expr V) (W : ℕ),
      1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → a.size ≤ W →
      b.size ≤ W → v.size ≤ W → t.size ≤ W → a.opDepth ≤ d → b.opDepth ≤ d → v.opDepth ≤ d →
      t.opDepth ≤ d →
      LRealizes (σ Γ a b v t) H c (C * W ^ K)
        (Γ ⟹ᶜ [.eq (.mul a (.mul b (.mul v t))) (.mul (.mul b t) (.mul a v))])} :=
  ⟨_, ⟨_, _, fun {V} _ H c d Γ a b v t W hW hc hΓ hΓW ha hb hv ht hda hdb hdv hdt => by
    have s1 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) b hΓ (by cert_od))
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm v t) rfl rfl hΓ (by cert_od))
      (by cert_od)
    have s2 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ)
      (.mulAssoc b t v) rfl rfl hΓ (by cert_od))
    have s3 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) a hΓ (by cert_od))
      (LRealizes.eq_trans s1 s2) (by cert_od)
    have s4 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ)
      (.mulAssoc a (.mul b t) v) rfl rfl hΓ (by cert_od))
    have s5 := LRealizes.congr_mul
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm a (.mul b t)) rfl rfl hΓ
        (by cert_od))
      (LRealizes.eq_refl (H := H) v hΓ (by cert_od)) (by cert_od)
    have s6 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc (.mul b t) a v) rfl rfl
      hΓ (by cert_od)
    refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans s3 s4) s5)
      s6).mono_cost ?_
    cert_bd⟩⟩

/-- The generator of `mul_rot`. -/
def mulRot.gen {V : Type u} [DecidableEq V] (Γ : List (Atom V)) (a b v t : Expr V) :
    List (FStep V) :=
  mulRot.pack.1 Γ a b v t

end L

@[blueprint "uni:common-mul-rot"
  (statement := /-- \emph{$a\cdot(b\cdot(v\cdot t))=(b\cdot t)\cdot(a\cdot v)$, with the list
    named}: the generator realizes the conclusion of \texttt{Certified.Lin.mul\_rot}, with
    absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.mul_rot : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] (H : Set (Judgement V))
    (c d : ℕ) (Γ : List (Atom V)) (a b v t : Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → a.size ≤ W → b.size ≤ W →
    v.size ≤ W → t.size ≤ W → a.opDepth ≤ d → b.opDepth ≤ d → v.opDepth ≤ d →
    t.opDepth ≤ d →
    LRealizes (L.mulRot.gen Γ a b v t) H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq (.mul a (.mul b (.mul v t))) (.mul (.mul b t) (.mul a v))]) :=
  L.mulRot.pack.2

example : type_of% @Certified.Lin.mul_rot.{u} := by
  obtain ⟨C, K, h⟩ := LRealizes.mul_rot.{u}
  exact ⟨C, K, fun {V} => by
    classical
    exact fun H c d Γ a b v t W h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      (h H c d Γ a b v t W h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).derives⟩

namespace L

/-- `Certified.Lin.mul_left_comm'`. -/
def mulLeftComm'.pack : {σ : ∀ {V : Type u} [DecidableEq V], List (Atom V) → Expr V →
      Expr V → Expr V → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] (H : Set (Judgement V)) (c d : ℕ)
      (Γ : List (Atom V)) (a b v : Expr V) (W : ℕ),
      1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → a.size ≤ W →
      b.size ≤ W → v.size ≤ W → a.opDepth ≤ d → b.opDepth ≤ d → v.opDepth ≤ d →
      LRealizes (σ Γ a b v) H c (C * W ^ K)
        (Γ ⟹ᶜ [.eq (.mul a (.mul b v)) (.mul b (.mul a v))])} :=
  ⟨_, ⟨_, _, fun {V} _ H c d Γ a b v W hW hc hΓ hΓW ha hb hv hda hdb hdv => by
    have s1 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ)
      (.mulAssoc a b v) rfl rfl hΓ (by cert_od))
    have s2 := LRealizes.congr_mul
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm a b) rfl rfl hΓ (by cert_od))
      (LRealizes.eq_refl (H := H) v hΓ (by cert_od)) (by cert_od)
    have s3 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc b a v) rfl rfl hΓ
      (by cert_od)
    refine (LRealizes.eq_trans (LRealizes.eq_trans s1 s2) s3).mono_cost ?_
    cert_bd⟩⟩

/-- The generator of `mul_left_comm'`. -/
def mulLeftComm'.gen {V : Type u} [DecidableEq V] (Γ : List (Atom V)) (a b v : Expr V) :
    List (FStep V) :=
  mulLeftComm'.pack.1 Γ a b v

end L

@[blueprint "uni:common-mul-left-comm"
  (statement := /-- \emph{$a\cdot(b\cdot v)=b\cdot(a\cdot v)$, with the list named}: the
    generator realizes the conclusion of \texttt{Certified.Lin.mul\_left\_comm'}, with absolute
    constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.mul_left_comm' : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V]
    (H : Set (Judgement V)) (c d : ℕ) (Γ : List (Atom V)) (a b v : Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → a.size ≤ W → b.size ≤ W →
    v.size ≤ W → a.opDepth ≤ d → b.opDepth ≤ d → v.opDepth ≤ d →
    LRealizes (L.mulLeftComm'.gen Γ a b v) H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq (.mul a (.mul b v)) (.mul b (.mul a v))]) :=
  L.mulLeftComm'.pack.2

example : type_of% @Certified.Lin.mul_left_comm'.{u} := by
  obtain ⟨C, K, h⟩ := LRealizes.mul_left_comm'.{u}
  refine ⟨C, K, fun {V} => ?_⟩
  classical
  intros
  apply LRealizes.derives
  apply h <;> assumption

/-! ### Linear combinations -/

namespace L

/-- `Certified.Lin.mul_sum_assoc`. -/
def mulSumAssoc.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v}, List (Atom V) →
      List ι → Expr V → (ι → Expr V) → (ι → Expr V) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} (H : Set (Judgement V))
      (c d : ℕ) (Γ : List (Atom V)) (l : List ι) (a : Expr V) (b x : ι → Expr V) (W : ℕ),
      1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l.length ≤ W →
      a.size ≤ W → (∀ k, (b k).size ≤ W) → (∀ k, (x k).size ≤ W) → a.opDepth ≤ d →
      (∀ k, (b k).opDepth ≤ d) → (∀ k, (x k).opDepth ≤ d) →
      LRealizes (σ Γ l a b x) H c (C * W ^ K)
        (Γ ⟹ᶜ [.eq (.mul a (.sum (l.map fun k => .mul (b k) (x k))))
          (.sum (l.map fun k => .mul (.mul a (b k)) (x k)))])} :=
  ⟨_, ⟨_, _, fun {V} _ {ι} H c d Γ l a b x W hW hc hΓ hΓW hl ha hb hx hda hdb hdx => by
    have e1 := LRealizes.eq_symm (LRealizes.sum_const_mul (H := H) (c := c) (Γ := Γ) l a
      (fun k => .mul (b k) (x k)) hΓ (by cert_od))
    have e2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) l
      (fun k => .mul a (.mul (b k) (x k))) (fun k => .mul (.mul a (b k)) (x k)) _ _
      (fun k _ => LRealizes.eq_symm (LRealizes.ax_ctx (.mulAssoc a (b k) (x k)) rfl rfl hΓ
        (by cert_od)))
      hΓ (by cert_od)
    refine (LRealizes.eq_trans e1 e2).mono_cost ?_
    cert_bd⟩⟩

/-- The generator of `mul_sum_assoc`. -/
def mulSumAssoc.gen {V : Type u} [DecidableEq V] {ι : Type v} (Γ : List (Atom V)) (l : List ι)
    (a : Expr V) (b x : ι → Expr V) : List (FStep V) :=
  mulSumAssoc.pack.1 Γ l a b x

end L

@[blueprint "uni:common-mul-sum-assoc"
  (statement := /-- \emph{A scalar times a linear combination, with the list named}: the
    generator realizes the conclusion of \texttt{Certified.Lin.mul\_sum\_assoc},
    $a\cdot\sum(b_k\cdot x_k)_{k\in l}=\sum((a\cdot b_k)\cdot x_k)_{k\in l}$, with absolute
    constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.mul_sum_assoc : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    (H : Set (Judgement V)) (c d : ℕ) (Γ : List (Atom V)) (l : List ι) (a : Expr V)
    (b x : ι → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l.length ≤ W → a.size ≤ W →
    (∀ k, (b k).size ≤ W) → (∀ k, (x k).size ≤ W) → a.opDepth ≤ d →
    (∀ k, (b k).opDepth ≤ d) → (∀ k, (x k).opDepth ≤ d) →
    LRealizes (L.mulSumAssoc.gen Γ l a b x) H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq (.mul a (.sum (l.map fun k => .mul (b k) (x k))))
        (.sum (l.map fun k => .mul (.mul a (b k)) (x k)))]) :=
  L.mulSumAssoc.pack.2

example : type_of% @Certified.Lin.mul_sum_assoc.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.mul_sum_assoc.{u, v}
  refine ⟨C, K, fun {V} => ?_⟩
  classical
  intros
  apply LRealizes.derives
  apply h <;> assumption

namespace L

/-- `Certified.Lin.sum_mul_sum_assoc`. -/
def sumMulSumAssoc.pack : {σ : ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w},
      List (Atom V) → List α → List β → (α → Expr V) → (α → β → Expr V) → (β → Expr V) →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w}
      (H : Set (Judgement V)) (c d : ℕ) (Γ : List (Atom V)) (l₁ : List α) (l₂ : List β)
      (a : α → Expr V) (b : α → β → Expr V) (x : β → Expr V) (W : ℕ),
      1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l₁.length ≤ W →
      l₂.length ≤ W → (∀ i, (a i).size ≤ W) → (∀ i k, (b i k).size ≤ W) →
      (∀ k, (x k).size ≤ W) → (∀ i, (a i).opDepth ≤ d) → (∀ i k, (b i k).opDepth ≤ d) →
      (∀ k, (x k).opDepth ≤ d) →
      LRealizes (σ Γ l₁ l₂ a b x) H c (C * W ^ K)
        (Γ ⟹ᶜ [.eq
          (.sum (l₁.map fun i => .mul (a i) (.sum (l₂.map fun k => .mul (b i k) (x k)))))
          (.sum (l₂.map fun k => .mul (.sum (l₁.map fun i => .mul (a i) (b i k))) (x k)))])} :=
  ⟨_, by
    obtain ⟨C₀, K₀, h₀⟩ := LRealizes.mul_sum_assoc.{u, w}
    exact ⟨_, _, fun {V} _ {α β} H c d Γ l₁ l₂ a b x W hW hc hΓ hΓW hl₁ hl₂ ha hb hx hda hdb
        hdx => by
      have s1 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) l₁
        (fun i => .mul (a i) (.sum (l₂.map fun k => .mul (b i k) (x k))))
        (fun i => .sum (l₂.map fun k => .mul (.mul (a i) (b i k)) (x k))) _ _
        (fun i _ => h₀ H c d Γ l₂ (a i) (b i) x W hW hc hΓ hΓW hl₂ (ha i) (hb i) hx (hda i)
          (hdb i) hdx)
        hΓ (by cert_od)
      have s2 := LRealizes.sum_comm (H := H) (c := c) (Γ := Γ) l₁ l₂
        (fun i k => .mul (.mul (a i) (b i k)) (x k)) (d := d + 2) (fun i _ k _ => by cert_od)
        hΓ (by omega)
      have s3 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) l₂
        (fun k => .sum (l₁.map fun i => .mul (.mul (a i) (b i k)) (x k)))
        (fun k => .mul (.sum (l₁.map fun i => .mul (a i) (b i k))) (x k)) _ _
        (fun k _ => LRealizes.sum_mul_const (H := H) (c := c) (Γ := Γ) l₁
          (fun i => .mul (a i) (b i k)) (x k) hΓ (by cert_od))
        hΓ (by cert_od)
      refine (LRealizes.eq_trans (LRealizes.eq_trans s1 s2) s3).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `sum_mul_sum_assoc`. -/
def sumMulSumAssoc.gen {V : Type u} [DecidableEq V] {α : Type v} {β : Type w}
    (Γ : List (Atom V)) (l₁ : List α) (l₂ : List β) (a : α → Expr V) (b : α → β → Expr V)
    (x : β → Expr V) : List (FStep V) :=
  sumMulSumAssoc.pack.1 Γ l₁ l₂ a b x

end L

@[blueprint "uni:common-sum-mul-sum-assoc"
  (statement := /-- \emph{A linear combination of linear combinations, with the list
    named}: the generator realizes the conclusion of
    \texttt{Certified.Lin.sum\_mul\_sum\_assoc}, with absolute constants $C,K$, under its
    hypotheses. -/)]
theorem LRealizes.sum_mul_sum_assoc : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v}
    {β : Type w} (H : Set (Judgement V)) (c d : ℕ) (Γ : List (Atom V)) (l₁ : List α)
    (l₂ : List β) (a : α → Expr V) (b : α → β → Expr V) (x : β → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l₁.length ≤ W →
    l₂.length ≤ W → (∀ i, (a i).size ≤ W) → (∀ i k, (b i k).size ≤ W) →
    (∀ k, (x k).size ≤ W) → (∀ i, (a i).opDepth ≤ d) → (∀ i k, (b i k).opDepth ≤ d) →
    (∀ k, (x k).opDepth ≤ d) →
    LRealizes (L.sumMulSumAssoc.gen Γ l₁ l₂ a b x) H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq
        (.sum (l₁.map fun i => .mul (a i) (.sum (l₂.map fun k => .mul (b i k) (x k)))))
        (.sum (l₂.map fun k => .mul (.sum (l₁.map fun i => .mul (a i) (b i k))) (x k)))]) :=
  L.sumMulSumAssoc.pack.2

example : type_of% @Certified.Lin.sum_mul_sum_assoc.{u, v, w} := by
  obtain ⟨C, K, h⟩ := LRealizes.sum_mul_sum_assoc.{u, v, w}
  refine ⟨C, K, fun {V} => ?_⟩
  classical
  intros
  apply LRealizes.derives
  apply h <;> assumption

namespace L

/-- `Certified.Lin.lincomb_comp`. -/
def lincombComp.pack : {σ : ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w},
      List (Atom V) → List α → List β → (α → ℤ) → (α → β → ℤ) → (β → Expr V) → (β → ℤ) →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v} {β : Type w}
      (H : Set (Judgement V)) (c d : ℕ) (Γ : List (Atom V)) (l₁ : List α) (l₂ : List β)
      (u : α → ℤ) (M : α → β → ℤ) (x : β → Expr V) (q : β → ℤ) (W : ℕ),
      1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l₁.length ≤ W →
      l₂.length ≤ W → (∀ i, (u i).natAbs.size ≤ W) → (∀ i k, (M i k).natAbs.size ≤ W) →
      (∀ k, (q k).natAbs.size ≤ W) → (∀ k, (x k).size ≤ W) → (∀ k, (x k).opDepth ≤ d) →
      (∀ k, (l₁.map fun i => u i * M i k).sum = q k) →
      LRealizes (σ Γ l₁ l₂ u M x q) H c (C * W ^ K)
        (Γ ⟹ᶜ [.eq
          (.sum (l₁.map fun i => .mul (.const (u i))
            (.sum (l₂.map fun k => .mul (.const (M i k)) (x k)))))
          (.sum (l₂.map fun k => .mul (.const (q k)) (x k)))])} :=
  ⟨_, by
    obtain ⟨C₀, K₀, h₀⟩ := LRealizes.sum_mul_sum_assoc.{u, v, w}
    exact ⟨_, _, fun {V} _ {α β} H c d Γ l₁ l₂ u M x q W hW hc hΓ hΓW hl₁ hl₂ hu hM hq hx hdx
        hval => by
      have hW2 : 1 ≤ W + 2 := by omega
      have s1 := h₀ H c d Γ l₁ l₂ (fun i => .const (u i)) (fun i k => .const (M i k)) x
        (W + 2) hW2 hc hΓ (by omega) (by omega) (by omega)
        (fun i => by have := hu i; simp only [Expr.size]; omega)
        (fun i k => by have := hM i k; simp only [Expr.size]; omega)
        (fun k => by have := hx k; omega) (fun i => by cert_od) (fun i k => by cert_od) hdx
      have s2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := Γ) l₂
        (fun k => .mul (.sum (l₁.map fun i => .mul (.const (u i)) (.const (M i k)))) (x k))
        (fun k => .mul (.const (q k)) (x k)) _ _
        (fun k _ => LRealizes.congr_mul
          (LRealizes.closed_eq (H := H) (c := c) (Γ := Γ)
            (.sum (l₁.map fun i => .mul (.const (u i)) (.const (M i k)))) (.const (q k))
            (varsList_map_eq_nil l₁ _ fun i => rfl) rfl
            (fun σ => by
              rw [eval_sum_map]
              simp only [Expr.eval]
              exact hval k)
            hΓ (by cert_od))
          (LRealizes.eq_refl (H := H) (x k) hΓ (by cert_od)) (by cert_od))
        hΓ (by cert_od)
      refine (LRealizes.eq_trans s1 s2).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `lincomb_comp`. -/
def lincombComp.gen {V : Type u} [DecidableEq V] {α : Type v} {β : Type w}
    (Γ : List (Atom V)) (l₁ : List α) (l₂ : List β) (u : α → ℤ) (M : α → β → ℤ)
    (x : β → Expr V) (q : β → ℤ) : List (FStep V) :=
  lincombComp.pack.1 Γ l₁ l₂ u M x q

end L

@[blueprint "uni:common-lincomb-comp"
  (statement := /-- \emph{Composition of constant linear combinations, with the list named}:
    the generator realizes the conclusion of \texttt{Certified.Lin.lincomb\_comp}, with
    absolute constants $C,K$, under its hypotheses. -/)]
theorem LRealizes.lincomb_comp : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {α : Type v}
    {β : Type w} (H : Set (Judgement V)) (c d : ℕ) (Γ : List (Atom V)) (l₁ : List α)
    (l₂ : List β) (u : α → ℤ) (M : α → β → ℤ) (x : β → Expr V) (q : β → ℤ) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l₁.length ≤ W →
    l₂.length ≤ W → (∀ i, (u i).natAbs.size ≤ W) → (∀ i k, (M i k).natAbs.size ≤ W) →
    (∀ k, (q k).natAbs.size ≤ W) → (∀ k, (x k).size ≤ W) → (∀ k, (x k).opDepth ≤ d) →
    (∀ k, (l₁.map fun i => u i * M i k).sum = q k) →
    LRealizes (L.lincombComp.gen Γ l₁ l₂ u M x q) H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq
        (.sum (l₁.map fun i => .mul (.const (u i))
          (.sum (l₂.map fun k => .mul (.const (M i k)) (x k)))))
        (.sum (l₂.map fun k => .mul (.const (q k)) (x k)))]) :=
  L.lincombComp.pack.2

example : type_of% @Certified.Lin.lincomb_comp.{u, v, w} := by
  obtain ⟨C, K, h⟩ := LRealizes.lincomb_comp.{u, v, w}
  refine ⟨C, K, fun {V} => ?_⟩
  classical
  intros
  apply LRealizes.derives
  apply h <;> assumption

/-! ### Levels with sharing -/

namespace L

/-- The generator of `chain_levels`: the chain rule for the list of the level `j`, then for
the levels below it (a recursion on the level; the realized statement is proved by the
library's induction). -/
def chainLevels.gen {V : Type u} [DecidableEq V] (G : Judgement V)
    (Zs : ℕ → List (Judgement V × List (FStep V))) : ℕ → List (FStep V) → List (FStep V)
  | 0, π => Cert.L.chainList.gen G (Zs 0) π
  | j + 1, π => chainLevels.gen G Zs j (Cert.L.chainList.gen G (Zs (j + 1)) π)

end L

@[blueprint "uni:common-chain-levels"
  (statement := /-- \emph{Induction over levels with sharing, with the lists named.} Let
    $(\mathcal Z_j)_{j\le n}$ be lists of at most $m$ pairs $(J,\pi_J)$ such that $\pi_J$
    realizes $\mathsf{Cert}[c,t_0]\vdash_{\mathcal H}J$ for the pairs of $\mathcal Z_0$, and
    $\mathsf{Cert}[c,t]\vdash_{\mathcal H\cup\mathcal J_j}J$ for those of $\mathcal Z_{j+1}$
    ($j<n$; $\mathcal J_j$ the judgements of $\mathcal Z_j$). Then for every $j\le n$: if $\pi$
    realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H\cup\mathcal J_j}G$, the generator realizes
    $\mathsf{Cert}[c,\ m\,t_0+j\,m\,t+s]\vdash_{\mathcal H}G$. -/)]
theorem LRealizes.chain_levels {V : Type u} [DecidableEq V] {H : Set (Judgement V)} {c : ℕ}
    (Zs : ℕ → List (Judgement V × List (FStep V))) (t₀ t n m : ℕ)
    (hm : ∀ j ≤ n, (Zs j).length ≤ m)
    (h0 : ∀ z ∈ Zs 0, LRealizes z.2 H c t₀ z.1)
    (hstep : ∀ j < n, ∀ z ∈ Zs (j + 1),
      LRealizes z.2 (H ∪ {J' | J' ∈ (Zs j).map Prod.fst}) c t z.1) :
    ∀ j ≤ n, ∀ (G : Judgement V) (s : ℕ) (π : List (FStep V)),
      LRealizes π (H ∪ {J' | J' ∈ (Zs j).map Prod.fst}) c s G →
      LRealizes (L.chainLevels.gen G Zs j π) H c (m * t₀ + j * (m * t) + s) G := by
  have hsum : ∀ (l : List (Judgement V × List (FStep V))) (a : ℕ), l.length ≤ m →
      ((l.map Prod.fst).map fun _ => a).sum ≤ m * a := fun l a hl => by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_map]
    exact Nat.mul_le_mul_right _ hl
  intro j
  induction j with
  | zero =>
    intro _ G s π hG
    refine (LRealizes.chain_list (Zs 0) (fun _ => t₀) h0 hG).mono_cost ?_
    have := hsum (Zs 0) t₀ (hm 0 (Nat.zero_le n))
    omega
  | succ j ih =>
    intro hj G s π hG
    have h1 : LRealizes (L.chainList.gen G (Zs (j + 1)) π)
        (H ∪ {J' | J' ∈ (Zs j).map Prod.fst}) c
        ((((Zs (j + 1)).map Prod.fst).map fun _ => t).sum + s) G :=
      LRealizes.chain_list (Zs (j + 1)) (fun _ => t) (hstep j (by omega))
        (hG.mono_hyps (Set.union_subset_union_left _ Set.subset_union_left))
    refine (ih (by omega) G _ _ h1).mono_cost ?_
    have := hsum (Zs (j + 1)) t (hm (j + 1) hj)
    have e : (j + 1) * (m * t) = j * (m * t) + m * t := by ring
    omega

example : type_of% @Certified.Lin.chain_levels.{u} := fun {V H c} Js t₀ t n m hm h0 hstep => by
  classical
  let Zs : ℕ → List (Judgement V × List (FStep V)) := fun j => match j with
    | 0 => (Js 0).map fun J => (J, if h : ∃ π, LRealizes π H c t₀ J then h.choose else [])
    | j + 1 => (Js (j + 1)).map fun J =>
      (J, if h : ∃ π, LRealizes π (H ∪ {J' | J' ∈ Js j}) c t J then h.choose else [])
  have hZ : ∀ j, (Zs j).map Prod.fst = Js j := by
    intro j
    cases j <;> simp [Zs, List.map_map, Function.comp_def]
  intro j hj G s hG
  rw [← hZ j] at hG
  obtain ⟨π, hπ⟩ := hG.exists_lrealizes
  refine (LRealizes.chain_levels Zs t₀ t n m (fun j hj => ?_) (fun z hz => ?_)
    (fun j hj z hz => ?_) j hj G s π hπ).derives
  · rw [← List.length_map (f := Prod.fst), hZ]
    exact hm j hj
  · obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hz
    have hex : ∃ π, LRealizes π H c t₀ J := (h0 J hJ).exists_lrealizes
    simp only [hex, dite_true]
    exact hex.choose_spec
  · obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hz
    have hex : ∃ π, LRealizes π (H ∪ {J' | J' ∈ Js j}) c t J :=
      (hstep j hj J hJ).exists_lrealizes
    simp only [hex, dite_true, hZ j]
    exact hex.choose_spec

/-! ### The step of the prefix-basis induction and the zero test -/

namespace L

/-- `Certified.Lin.basis_step_left`; the premises are families of lists. -/
def basisStepLeft.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v}, List ι → ℤ → ℤ →
      (ι → ι → ℤ) → (ι → ι → ℤ) → (ι → Expr V) → (ι → Expr V) → (ι → Expr V) →
      (ι → List (FStep V)) → (ι → List (FStep V)) → (ι → ι → List (FStep V)) → ι →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} (H : Set (Judgement V)) (c : ℕ)
      (l : List ι) (Δ Δ' : ℤ) (P P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (W : ℕ)
      (πA πI : ι → List (FStep V)) (πT : ι → ι → List (FStep V)),
      1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → Δ'.natAbs.size ≤ W →
      (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
      (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
      (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
      (∀ i, LRealizes (πA i) H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
      (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
        (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
      (∀ i i', LRealizes (πT i i') H c W ([] ⟹ᶜ [.eq
        (.mul (.mul (.const Δ') (T i)) (.const (P i i')))
        (.sum (l.map fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i'))))])) →
      ∀ i, LRealizes (σ l Δ Δ' P P' Vx Vx' T πA πI πT i) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const Δ) (.mul (.const Δ') (Vx' i)))
        (.sum (l.map fun i' => .mul (.sum (l.map fun i'' =>
          .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i')))) (Vx i')))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hrot⟩ := LRealizes.mul_rot.{u}
    obtain ⟨C₂, K₂, hG0⟩ := LRealizes.mul_sum_assoc.{u, v}
    exact ⟨_, _, fun {V} _ {ι} H c l Δ Δ' P P' Vx Vx' T W πA πI πT hW hc hl hΔ hΔ' hP hP' hV
        hV' hT hdV hdV' hdT hA hI hTT i => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ 2 * W + 3 := by simp
      have hW2 : 1 ≤ 2 * W + 3 := by omega
      have hc' : 1 + 5 ≤ c := by omega
      have hdT1 : ∀ i, (T i).opDepth ≤ 1 := fun i => (hdT i).trans (by omega)
      have hsV : ∀ i, (Vx i).size ≤ 2 * W + 3 := fun i => (hV i).trans (by omega)
      have hsT : ∀ i, (T i).size ≤ 2 * W + 3 := fun i => (hT i).trans (by omega)
      /- `Δ · (Δ' · V'ᵢ) = Δ · (Δ' · (Vᵢ · Tᵢ))` -/
      have c1 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) (.const Δ) hΓ (by cert_od))
        (LRealizes.congr_mul (LRealizes.eq_refl (H := H) (.const Δ') hΓ (by cert_od)) (hA i)
          (by cert_od)) (by cert_od)
      /- `= (Δ' · Tᵢ) · (Δ · Vᵢ)` -/
      have c2 := hrot H c 1 [] (.const Δ) (.const Δ') (Vx i) (T i) (2 * W + 3) hW2 hc' hΓ hΓW
        (size_const_le hΔ) (size_const_le hΔ') (hsV i) (hsT i) (by cert_od) (by cert_od)
        (hdV i) (hdT1 i)
      /- `= (Δ' · Tᵢ) · ∑ P_{ii'} · V_{i'}` -/
      have c3 := LRealizes.congr_mul
        (LRealizes.eq_refl (H := H) (.mul (.const Δ') (T i)) hΓ (by cert_od)) (hI i)
        (by cert_od)
      /- `= ∑ ((Δ' · Tᵢ) · P_{ii'}) · V_{i'}` -/
      have c4 := hG0 H c 1 [] l (.mul (.const Δ') (T i)) (fun i' => .const (P i i')) Vx
        (2 * W + 3) hW2 hc' hΓ hΓW (by omega)
        (by have := hΔ'; have := hT i; simp only [Expr.size]; omega)
        (fun i' => size_const_le (hP i i')) hsV (by cert_od) (fun i' => by cert_od) hdV
      /- `= ∑ (∑ (P'_{ii''} · T_{i''}) · P_{i''i'}) · V_{i'}` -/
      have c5 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l
        (fun i' => .mul (.mul (.mul (.const Δ') (T i)) (.const (P i i'))) (Vx i'))
        (fun i' => .mul (.sum (l.map fun i'' =>
          .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i')))) (Vx i')) _ _
        (fun i' _ => LRealizes.congr_mul (hTT i i')
          (LRealizes.eq_refl (H := H) (Vx i') hΓ (by cert_od)) (by cert_od))
        hΓ (by cert_od)
      refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans
        (LRealizes.eq_trans c1 c2) c3) c4) c5).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `basis_step_left`. -/
def basisStepLeft.gen {V : Type u} [DecidableEq V] {ι : Type v} (l : List ι) (Δ Δ' : ℤ)
    (P P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (πA πI : ι → List (FStep V))
    (πT : ι → ι → List (FStep V)) (i : ι) : List (FStep V) :=
  basisStepLeft.pack.1 l Δ Δ' P P' Vx Vx' T πA πI πT i

end L

@[blueprint "uni:common-basis-step-left"
  (statement := /-- \emph{The step of the prefix-basis induction, left half, with the lists
    named}: if the families of lists $\pi^A$, $\pi^I$, $\pi^T$ realize the premises of
    \texttt{Certified.Lin.basis\_step\_left} (cost $\le W$), the generator realizes its
    conclusion, with absolute constants $C,K$. -/)]
theorem LRealizes.basis_step_left : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    (H : Set (Judgement V)) (c : ℕ) (l : List ι) (Δ Δ' : ℤ) (P P' : ι → ι → ℤ)
    (Vx Vx' T : ι → Expr V) (W : ℕ) (πA πI : ι → List (FStep V))
    (πT : ι → ι → List (FStep V)),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → Δ'.natAbs.size ≤ W →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    (∀ i, LRealizes (πA i) H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
    (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    (∀ i i', LRealizes (πT i i') H c W ([] ⟹ᶜ [.eq
      (.mul (.mul (.const Δ') (T i)) (.const (P i i')))
      (.sum (l.map fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i'))))])) →
    ∀ i, LRealizes (L.basisStepLeft.gen l Δ Δ' P P' Vx Vx' T πA πI πT i) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ) (.mul (.const Δ') (Vx' i)))
      (.sum (l.map fun i' => .mul (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i')))) (Vx i')))]) :=
  L.basisStepLeft.pack.2

example : type_of% @Certified.Lin.basis_step_left.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.basis_step_left.{u, v}
  refine ⟨C, K, fun {V ι} H c l Δ Δ' P P' Vx Vx' T W hW hc hl hΔ hΔ' hP hP' hV hV' hT hdV hdV'
    hdT hA hI hTT i => ?_⟩
  classical
  choose πA hπA using fun i => (hA i).exists_lrealizes
  choose πI hπI using fun i => (hI i).exists_lrealizes
  choose πT hπT using fun i i' => (hTT i i').exists_lrealizes
  exact (h H c l Δ Δ' P P' Vx Vx' T W πA πI πT hW hc hl hΔ hΔ' hP hP' hV hV' hT hdV hdV' hdT
    hπA hπI hπT i).derives

namespace L

/-- `Certified.Lin.basis_step_mid`; the premises are a family of lists. -/
def basisStepMid.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v}, List ι → ℤ →
      (ι → ι → ℤ) → (ι → ι → ℤ) → (ι → Expr V) → (ι → Expr V) → (ι → List (FStep V)) → ι →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} (H : Set (Judgement V)) (c : ℕ)
      (l : List ι) (Δ : ℤ) (P P' : ι → ι → ℤ) (Vx T : ι → Expr V) (W : ℕ)
      (πI : ι → List (FStep V)),
      1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W →
      (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
      (∀ i, (Vx i).size ≤ W) → (∀ i, (T i).size ≤ W) →
      (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
      (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
        (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
      ∀ i, LRealizes (σ l Δ P P' Vx T πI i) H c (C * W ^ K) ([] ⟹ᶜ [.eq
        (.sum (l.map fun i' => .mul (.sum (l.map fun i'' =>
          .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i')))) (Vx i')))
        (.sum (l.map fun i'' =>
          .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i''))))])} :=
  ⟨_, by
    obtain ⟨C₃, K₃, hG1⟩ := LRealizes.sum_mul_sum_assoc.{u, v, v}
    exact ⟨_, _, fun {V} _ {ι} H c l Δ P P' Vx T W πI hW hc hl hΔ hP hP' hV hT hdV hdT hI
        i => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ 2 * W + 3 := by simp
      have hW2 : 1 ≤ 2 * W + 3 := by omega
      have hc' : 1 + 5 ≤ c := by omega
      have hsV : ∀ i, (Vx i).size ≤ 2 * W + 3 := fun i => (hV i).trans (by omega)
      /- `∑ (∑ (P'_{ii''} · T_{i''}) · P_{i''i'}) · V_{i'}
        = ∑ (P'_{ii''} · T_{i''}) · ∑ P_{i''i'} · V_{i'}` -/
      have c6 := LRealizes.eq_symm (hG1 H c 1 [] l l
        (fun i'' => .mul (.const (P' i i'')) (T i''))
        (fun i'' i' => .const (P i'' i')) Vx (2 * W + 3) hW2 hc' hΓ hΓW (by omega) (by omega)
        (fun i'' => by have := hP' i i''; have := hT i''; simp only [Expr.size]; omega)
        (fun i'' i' => size_const_le (hP i'' i')) hsV (fun i'' => by cert_od)
        (fun i'' i' => by cert_od) hdV)
      /- `= ∑ (P'_{ii''} · T_{i''}) · (Δ · V_{i''})` -/
      have c7 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l
        (fun i'' => .mul (.mul (.const (P' i i'')) (T i''))
          (.sum (l.map fun i' => .mul (.const (P i'' i')) (Vx i'))))
        (fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i''))) _ _
        (fun i'' _ => LRealizes.congr_mul
          (LRealizes.eq_refl (H := H) (.mul (.const (P' i i'')) (T i'')) hΓ (by cert_od))
          (LRealizes.eq_symm (hI i'')) (by cert_od))
        hΓ (by cert_od)
      refine (LRealizes.eq_trans c6 c7).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `basis_step_mid`. -/
def basisStepMid.gen {V : Type u} [DecidableEq V] {ι : Type v} (l : List ι) (Δ : ℤ)
    (P P' : ι → ι → ℤ) (Vx T : ι → Expr V) (πI : ι → List (FStep V)) (i : ι) :
    List (FStep V) :=
  basisStepMid.pack.1 l Δ P P' Vx T πI i

end L

@[blueprint "uni:common-basis-step-mid"
  (statement := /-- \emph{The step of the prefix-basis induction, middle part, with the lists
    named}: if the family of lists $\pi^I$ realizes the premises of
    \texttt{Certified.Lin.basis\_step\_mid} (cost $\le W$), the generator realizes its
    conclusion, with absolute constants $C,K$. -/)]
theorem LRealizes.basis_step_mid : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    (H : Set (Judgement V)) (c : ℕ) (l : List ι) (Δ : ℤ) (P P' : ι → ι → ℤ)
    (Vx T : ι → Expr V) (W : ℕ) (πI : ι → List (FStep V)),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (T i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    ∀ i, LRealizes (L.basisStepMid.gen l Δ P P' Vx T πI i) H c (C * W ^ K) ([] ⟹ᶜ [.eq
      (.sum (l.map fun i' => .mul (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i')))) (Vx i')))
      (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i''))))]) :=
  L.basisStepMid.pack.2

example : type_of% @Certified.Lin.basis_step_mid.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.basis_step_mid.{u, v}
  refine ⟨C, K, fun {V ι} H c l Δ P P' Vx T W hW hc hl hΔ hP hP' hV hT hdV hdT hI i => ?_⟩
  classical
  choose πI hπI using fun i => (hI i).exists_lrealizes
  exact (h H c l Δ P P' Vx T W πI hW hc hl hΔ hP hP' hV hT hdV hdT hπI i).derives

namespace L

/-- `Certified.Lin.basis_step_right`; the premises are a family of lists. -/
def basisStepRight.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v}, List ι → ℤ →
      (ι → ι → ℤ) → (ι → Expr V) → (ι → Expr V) → (ι → Expr V) → (ι → List (FStep V)) → ι →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} (H : Set (Judgement V)) (c : ℕ)
      (l : List ι) (Δ : ℤ) (P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (W : ℕ)
      (πA : ι → List (FStep V)),
      1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W →
      (∀ i i', (P' i i').natAbs.size ≤ W) →
      (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
      (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
      (∀ i, LRealizes (πA i) H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
      ∀ i, LRealizes (σ l Δ P' Vx Vx' T πA i) H c (C * W ^ K) ([] ⟹ᶜ [.eq
        (.sum (l.map fun i'' =>
          .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i''))))
        (.mul (.const Δ) (.sum (l.map fun i'' => .mul (.const (P' i i'')) (Vx' i''))))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hrot⟩ := LRealizes.mul_rot.{u}
    exact ⟨_, _, fun {V} _ {ι} H c l Δ P' Vx Vx' T W πA hW hc hl hΔ hP' hV hV' hT hdV hdV' hdT
        hA i => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ 2 * W + 3 := by simp
      have hW2 : 1 ≤ 2 * W + 3 := by omega
      have hc' : 1 + 5 ≤ c := by omega
      have hdT1 : ∀ i, (T i).opDepth ≤ 1 := fun i => (hdT i).trans (by omega)
      have hsV : ∀ i, (Vx i).size ≤ 2 * W + 3 := fun i => (hV i).trans (by omega)
      have hsT : ∀ i, (T i).size ≤ 2 * W + 3 := fun i => (hT i).trans (by omega)
      /- `∑ (P'_{ii''} · T_{i''}) · (Δ · V_{i''}) = ∑ Δ · (P'_{ii''} · (V_{i''} · T_{i''}))` -/
      have c8 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l
        (fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i'')))
        (fun i'' => .mul (.const Δ) (.mul (.const (P' i i'')) (.mul (Vx i'') (T i'')))) _ _
        (fun i'' _ => LRealizes.eq_symm (hrot H c 1 [] (.const Δ) (.const (P' i i'')) (Vx i'')
          (T i'') (2 * W + 3) hW2 hc' hΓ hΓW (size_const_le hΔ) (size_const_le (hP' i i''))
          (hsV i'') (hsT i'') (by cert_od) (by cert_od) (hdV i'') (hdT1 i'')))
        hΓ (by cert_od)
      /- `= ∑ Δ · (P'_{ii''} · V'_{i''})` -/
      have c9 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l
        (fun i'' => .mul (.const Δ) (.mul (.const (P' i i'')) (.mul (Vx i'') (T i''))))
        (fun i'' => .mul (.const Δ) (.mul (.const (P' i i'')) (Vx' i''))) _ _
        (fun i'' _ => LRealizes.congr_mul
          (LRealizes.eq_refl (H := H) (.const Δ) hΓ (by cert_od))
          (LRealizes.congr_mul (LRealizes.eq_refl (H := H) (.const (P' i i'')) hΓ (by cert_od))
            (LRealizes.eq_symm (hA i'')) (by cert_od)) (by cert_od))
        hΓ (by cert_od)
      /- `= Δ · ∑ P'_{ii''} · V'_{i''}` -/
      have c10 := LRealizes.sum_const_mul (H := H) (c := c) (Γ := []) l (.const Δ)
        (fun i'' => .mul (.const (P' i i'')) (Vx' i'')) hΓ (by cert_od)
      refine (LRealizes.eq_trans (LRealizes.eq_trans c8 c9) c10).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `basis_step_right`. -/
def basisStepRight.gen {V : Type u} [DecidableEq V] {ι : Type v} (l : List ι) (Δ : ℤ)
    (P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (πA : ι → List (FStep V)) (i : ι) :
    List (FStep V) :=
  basisStepRight.pack.1 l Δ P' Vx Vx' T πA i

end L

@[blueprint "uni:common-basis-step-right"
  (statement := /-- \emph{The step of the prefix-basis induction, right part, with the lists
    named}: if the family of lists $\pi^A$ realizes the recurrences of
    \texttt{Certified.Lin.basis\_step\_right} (cost $\le W$), the generator realizes its
    conclusion, with absolute constants $C,K$. -/)]
theorem LRealizes.basis_step_right : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    (H : Set (Judgement V)) (c : ℕ) (l : List ι) (Δ : ℤ) (P' : ι → ι → ℤ)
    (Vx Vx' T : ι → Expr V) (W : ℕ) (πA : ι → List (FStep V)),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W →
    (∀ i i', (P' i i').natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    (∀ i, LRealizes (πA i) H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
    ∀ i, LRealizes (L.basisStepRight.gen l Δ P' Vx Vx' T πA i) H c (C * W ^ K) ([] ⟹ᶜ [.eq
      (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i''))))
      (.mul (.const Δ) (.sum (l.map fun i'' => .mul (.const (P' i i'')) (Vx' i''))))]) :=
  L.basisStepRight.pack.2

example : type_of% @Certified.Lin.basis_step_right.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.basis_step_right.{u, v}
  refine ⟨C, K, fun {V ι} H c l Δ P' Vx Vx' T W hW hc hl hΔ hP' hV hV' hT hdV hdV' hdT hA
    i => ?_⟩
  classical
  choose πA hπA using fun i => (hA i).exists_lrealizes
  exact (h H c l Δ P' Vx Vx' T W πA hW hc hl hΔ hP' hV hV' hT hdV hdV' hdT hπA i).derives

namespace L

/-- `Certified.Lin.basis_step`; the premises are families of lists. -/
def basisStep.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v}, List ι → ℤ → ℤ →
      (ι → ι → ℤ) → (ι → ι → ℤ) → (ι → Expr V) → (ι → Expr V) → (ι → Expr V) →
      (ι → List (FStep V)) → (ι → List (FStep V)) → (ι → ι → List (FStep V)) → ι →
      List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} (H : Set (Judgement V)) (c : ℕ)
      (l : List ι) (Δ Δ' : ℤ) (P P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (W : ℕ)
      (πA πI : ι → List (FStep V)) (πT : ι → ι → List (FStep V)),
      1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → Δ'.natAbs.size ≤ W →
      (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
      (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
      (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
      Δ ≠ 0 →
      (∀ i, LRealizes (πA i) H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
      (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
        (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
      (∀ i i', LRealizes (πT i i') H c W ([] ⟹ᶜ [.eq
        (.mul (.mul (.const Δ') (T i)) (.const (P i i')))
        (.sum (l.map fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i'))))])) →
      ∀ i, LRealizes (σ l Δ Δ' P P' Vx Vx' T πA πI πT i) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const Δ') (Vx' i))
        (.sum (l.map fun i'' => .mul (.const (P' i i'')) (Vx' i'')))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hleft⟩ := LRealizes.basis_step_left.{u, v}
    obtain ⟨C₂, K₂, hmid⟩ := LRealizes.basis_step_mid.{u, v}
    obtain ⟨C₃, K₃, hright⟩ := LRealizes.basis_step_right.{u, v}
    exact ⟨_, _, fun {V} _ {ι} H c l Δ Δ' P P' Vx Vx' T W πA πI πT hW hc hl hΔ hΔ' hP hP' hV
        hV' hT hdV hdV' hdT hΔ0 hA hI hTT i => by
      have e1 := hleft H c l Δ Δ' P P' Vx Vx' T W πA πI πT hW hc hl hΔ hΔ' hP hP' hV hV' hT
        hdV hdV' hdT hA hI hTT i
      have e2 := hmid H c l Δ P P' Vx T W πI hW hc hl hΔ hP hP' hV hT hdV hdT hI i
      have e3 := hright H c l Δ P' Vx Vx' T W πA hW hc hl hΔ hP' hV hV' hT hdV hdV' hdT hA i
      /- cancellation of `Δ ≠ 0` -/
      refine (LRealizes.eq_of_const_mul_eq hΔ0
        (LRealizes.eq_trans (LRealizes.eq_trans e1 e2) e3) (by cert_od)).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `basis_step`. -/
def basisStep.gen {V : Type u} [DecidableEq V] {ι : Type v} (l : List ι) (Δ Δ' : ℤ)
    (P P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (πA πI : ι → List (FStep V))
    (πT : ι → ι → List (FStep V)) (i : ι) : List (FStep V) :=
  basisStep.pack.1 l Δ Δ' P P' Vx Vx' T πA πI πT i

end L

@[blueprint "uni:common-basis-step"
  (statement := /-- \textbf{One step of the prefix-basis induction, with the lists named.}
    There are absolute constants $C,K$ with the following property. Under the hypotheses of
    \texttt{Certified.Lin.basis\_step}, if the families of lists $\pi^A$, $\pi^I$, $\pi^T$
    realize its three families of premises (cost $\le W$, operation depth $c$), then for every
    $i$ the generator realizes
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow\underline{\Delta'}\cdot V'_i
      =\sum\bigl(\underline{P'_{ii''}}\cdot V'_{i''}\bigr)_{i''\in l}.$$
    The generator is the composition of the generators of the three parts, two
    transitivities and one cancellation, as in the library's proof. -/)]
theorem LRealizes.basis_step : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    (H : Set (Judgement V)) (c : ℕ) (l : List ι) (Δ Δ' : ℤ) (P P' : ι → ι → ℤ)
    (Vx Vx' T : ι → Expr V) (W : ℕ) (πA πI : ι → List (FStep V))
    (πT : ι → ι → List (FStep V)),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → Δ'.natAbs.size ≤ W →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    Δ ≠ 0 →
    (∀ i, LRealizes (πA i) H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
    (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    (∀ i i', LRealizes (πT i i') H c W ([] ⟹ᶜ [.eq
      (.mul (.mul (.const Δ') (T i)) (.const (P i i')))
      (.sum (l.map fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i'))))])) →
    ∀ i, LRealizes (L.basisStep.gen l Δ Δ' P P' Vx Vx' T πA πI πT i) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const Δ') (Vx' i))
      (.sum (l.map fun i'' => .mul (.const (P' i i'')) (Vx' i'')))]) :=
  L.basisStep.pack.2

example : type_of% @Certified.Lin.basis_step.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.basis_step.{u, v}
  refine ⟨C, K, fun {V ι} H c l Δ Δ' P P' Vx Vx' T W hW hc hl hΔ hΔ' hP hP' hV hV' hT hdV hdV'
    hdT hΔ0 hA hI hTT i => ?_⟩
  classical
  choose πA hπA using fun i => (hA i).exists_lrealizes
  choose πI hπI using fun i => (hI i).exists_lrealizes
  choose πT hπT using fun i i' => (hTT i i').exists_lrealizes
  exact (h H c l Δ Δ' P P' Vx Vx' T W πA πI πT hW hc hl hΔ hΔ' hP hP' hV hV' hT hdV hdV' hdT
    hΔ0 hπA hπI hπT i).derives

namespace L

/-- `Certified.Lin.common_zero`; the premises are a family of lists. -/
def commonZero.pack : {σ : ∀ {V : Type u} [DecidableEq V] {ι : Type v}, List ι → ℤ →
      (ι → ℤ) → (ι → ι → ℤ) → (ι → Expr V) → (ι → List (FStep V)) → List (FStep V) //
    ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v} (H : Set (Judgement V)) (c : ℕ)
      (l : List ι) (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ) (Vx : ι → Expr V) (W : ℕ)
      (πI : ι → List (FStep V)),
      1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) →
      (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) →
      (∀ i, (Vx i).opDepth ≤ 1) → Δ ≠ 0 → (∀ i', (l.map fun i => u i * P i i').sum = 0) →
      (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
        (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
      LRealizes (σ l Δ u P Vx πI) H c (C * W ^ K)
        ([] ⟹ᶜ [.eq (.sum (l.map fun i => .mul (.const (u i)) (Vx i))) (.const 0)])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hcomm⟩ := LRealizes.mul_left_comm'.{u}
    obtain ⟨C₂, K₂, hcomp⟩ := LRealizes.lincomb_comp.{u, v, v}
    exact ⟨_, _, fun {V} _ {ι} H c l Δ u P Vx W πI hW hc hl hΔ hu hP hV hdV hΔ0 huP hI => by
      have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
      have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ W + 2 := by simp
      have hΓW' : Atom.sizeList ([] : List (Atom V)) ≤ W := by simp
      have hW2 : 1 ≤ W + 2 := by omega
      have hc' : 1 + 5 ≤ c := by omega
      have hsc : ∀ z : ℤ, z.natAbs.size ≤ W → (Expr.const z : Expr V).size ≤ W + 2 :=
        fun z hz => by simp only [Expr.size]; omega
      /- `Δ · ∑ uᵢ · Vᵢ = ∑ Δ · (uᵢ · Vᵢ)` -/
      have d1 := LRealizes.eq_symm (LRealizes.sum_const_mul (H := H) (c := c) (Γ := []) l
        (.const Δ) (fun i => .mul (.const (u i)) (Vx i)) hΓ (by cert_od))
      /- `= ∑ uᵢ · ∑ P_{ii'} · V_{i'}` -/
      have d2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) l
        (fun i => .mul (.const Δ) (.mul (.const (u i)) (Vx i)))
        (fun i => .mul (.const (u i)) (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i'))))
        _ _
        (fun i _ => LRealizes.eq_trans
          (hcomm H c 1 [] (.const Δ) (.const (u i)) (Vx i) (W + 2) hW2 hc' hΓ hΓW (hsc Δ hΔ)
            (hsc _ (hu i)) ((hV i).trans (by omega)) (by cert_od) (by cert_od) (hdV i))
          (LRealizes.congr_mul (LRealizes.eq_refl (H := H) (.const (u i)) hΓ (by cert_od))
            (hI i) (by cert_od)))
        hΓ (by cert_od)
      /- `= ∑ 0 · V_{i'}` -/
      have d3 := hcomp H c 1 [] l l u P Vx (fun _ => 0) W hW hc' hΓ hΓW' hl hl hu hP
        (fun _ => by simp) hV hdV huP
      /- `= 0` -/
      have d4 := LRealizes.sum_zero (H := H) (c := c) (Γ := []) l
        (fun k => .mul (.const 0) (Vx k)) _ _
        (fun k _ => LRealizes.zero_mul (H := H) (c := c) (Γ := []) (Vx k) hΓ (by cert_od))
        hΓ (by cert_od)
      have dtot := LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans d1 d2) d3) d4
      /- cancellation of `Δ ≠ 0` -/
      refine (LRealizes.eq_zero_of_const_mul hΔ0 dtot).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `common_zero`. -/
def commonZero.gen {V : Type u} [DecidableEq V] {ι : Type v} (l : List ι) (Δ : ℤ)
    (u : ι → ℤ) (P : ι → ι → ℤ) (Vx : ι → Expr V) (πI : ι → List (FStep V)) :
    List (FStep V) :=
  commonZero.pack.1 l Δ u P Vx πI

end L

@[blueprint "uni:common-zero"
  (statement := /-- \textbf{The zero test, with the lists named.} There are absolute
    constants $C,K$ with the following property. Under the hypotheses of
    \texttt{Certified.Lin.common\_zero}, if the family of lists $\pi^I$ realizes the lines
    $\Rightarrow\underline\Delta\cdot V_i=\sum(\underline{P_{ii'}}\cdot V_{i'})_{i'\in l}$
    (cost $\le W$), the generator realizes
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\bigl(\underline{u_i}\cdot V_i\bigr)_{i\in l}=\underline0 .$$ -/)]
theorem LRealizes.common_zero : ∃ C K : ℕ, ∀ {V : Type u} [DecidableEq V] {ι : Type v}
    (H : Set (Judgement V)) (c : ℕ) (l : List ι) (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ)
    (Vx : ι → Expr V) (W : ℕ) (πI : ι → List (FStep V)),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → Δ ≠ 0 → (∀ i', (l.map fun i => u i * P i i').sum = 0) →
    (∀ i, LRealizes (πI i) H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    LRealizes (L.commonZero.gen l Δ u P Vx πI) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.sum (l.map fun i => .mul (.const (u i)) (Vx i))) (.const 0)]) :=
  L.commonZero.pack.2

example : type_of% @Certified.Lin.common_zero.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.common_zero.{u, v}
  refine ⟨C, K, fun {V ι} H c l Δ u P Vx W hW hc hl hΔ hu hP hV hdV hΔ0 huP hI => ?_⟩
  classical
  choose πI hπI using fun i => (hI i).exists_lrealizes
  exact (h H c l Δ u P Vx W πI hW hc hl hΔ hu hP hV hdV hΔ0 huP hπI).derives

end Lin

end Certified

end TC0SubExp
