import TC0SubExp.Uniform.CertFO.Back

/-!
# Flat first-order certificates

A first-order certificate of `TC0SubExp.Uniform.CertFO.Defs` is a tree (`FProof`). This module
defines the **flat** form that the generators of the uniform layer write and that the compile
generator reads: a list of steps, each of which carries its conclusion; the premises of a step
are earlier conclusions (a list of lines, as for a PTK derivation).

* `FStep V`: `hyp J` (a hypothesis), `ax a` (a raw axiom), `struct J₀ J` (the structural rule
  from the earlier conclusion `J₀`), `cut P J` (cut on `P`; the premises `Γ ⟹ P, Δ` and
  `P, Γ ⟹ Δ` are determined by `P` and `J = Γ ⟹ Δ`). Chain and monotonicity leave no step.
* `FStep.concl`, `FStep.cost`, `FStep.depth`, `FStep.full`. The cost of a step is the cost of
  its rule **including the weights of the premises it uses**: a premise is used as a
  hypothesis of the derivation, at the cost of its weight (the rule `hyp` of the calculus).
  This makes the soundness bound exact (`FCert.sound`) when a conclusion is used many times.
  The depth of a step covers every atom written in it (premise and cut atom too), so that a
  bound on the depth bounds every expression of the certificate.
* `FCert.check H t`: every step is admissible for the hypotheses `H` and the earlier
  conclusions, and every table term of every step is **full** (exactly `2 ^ q` values on `q`
  variables), so that no statement about an accepted certificate depends on the default value
  `0` of `tabFun`.
* `FCert.sound`, `FCert.sound_derives`, `FCert.compile`, `FCert.cnf_refutation`: every
  conclusion of an accepted certificate has a derivation over the twins, of the calculus, and a
  PTK derivation, with the depth and the cost of the whole certificate.
* `FCert.ofProof`: the post-order flattening of a tree; it is accepted when the tree is accepted
  and full, with the same conclusion, at most the depth and at most twice the cost.
-/

namespace TC0SubExp

namespace CertFO

open Cert

universe u

/-! ### Full tables -/

mutual
/-- Every table term has exactly `2 ^ q` values on `q` variables. -/
@[blueprint "uni:certfo-full"
  (statement := /-- A first-order expression is \emph{full} if the list of values of every
    table term on $q$ variables has exactly $2^q$ entries. On full expressions the table
    function reads every entry and never its default value. -/)]
def FExpr.full {V : Type u} : FExpr V → Bool
  | .const _ => true
  | .tab xs vals => decide (vals.length = 2 ^ xs.length)
  | .neg a => FExpr.full a
  | .add a b => FExpr.full a && FExpr.full b
  | .mul a b => FExpr.full a && FExpr.full b
  | .sum es => FExpr.fullList es
  | .prod es => FExpr.fullList es
/-- Every expression of the list is full. -/
def FExpr.fullList {V : Type u} : List (FExpr V) → Bool
  | [] => true
  | e :: es => FExpr.full e && FExpr.fullList es
end

namespace FExpr

variable {V : Type u}

theorem fullList_eq_all (es : List (FExpr V)) : fullList es = es.all full := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [fullList, ih]

theorem fullList_ofExprList {es : List (Expr V)} (h : ∀ e ∈ es, (ofExpr e).full = true) :
    fullList (ofExprList es) = true := by
  rw [fullList_eq_all, ofExprList_eq_map, List.all_eq_true]
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact h e' he'

/-- The first-order form of an expression of the library is full. -/
theorem full_ofExpr (e : Expr V) : (ofExpr e).full = true := by
  induction e with
  | const c => rfl
  | tab xs f => simp [ofExpr, full, tabulate, Cert.EncSize.length_assignments]
  | neg a ih => simpa only [ofExpr, full] using ih
  | add a b iha ihb => simp only [ofExpr, full, iha, ihb, Bool.and_self]
  | mul a b iha ihb => simp only [ofExpr, full, iha, ihb, Bool.and_self]
  | sum es ih => simpa only [ofExpr, full] using fullList_ofExprList ih
  | prod es ih => simpa only [ofExpr, full] using fullList_ofExprList ih

end FExpr

/-- Every table term of the atom is full. -/
def FAtom.full {V : Type u} : FAtom V → Bool
  | .lit _ _ => true
  | .eq a b => a.full && b.full
  | .nonneg a => a.full

/-- Every table term of the judgement is full. -/
def FJudgement.full {V : Type u} (J : FJudgement V) : Bool :=
  J.ante.all FAtom.full && J.succ.all FAtom.full

/-- Every table term of the axiom is full (every expression of an axiom occurs in its
judgement). -/
def FAxiom.full {V : Type u} (a : FAxiom V) : Bool := a.judgement.full

/-! ### Steps -/

/-- One step of a flat first-order certificate. Every step carries its conclusion; the premises
of `struct` and `cut` are earlier conclusions. -/
@[blueprint "uni:certfo-fstep"
  (statement := /-- A \emph{step} of a flat first-order certificate is one of: a hypothesis
    $J$; a raw axiom $a$; a structural step $(J_0,J)$ (from the earlier conclusion $J_0$ to
    $J$); a cut $(P,\ \Gamma\Rightarrow\Delta)$ (from the earlier conclusions
    $\Gamma\Rightarrow P,\Delta$ and $P,\Gamma\Rightarrow\Delta$). -/)]
inductive FStep (V : Type u) : Type u
  /-- The hypothesis `J`. -/
  | hyp (J : FJudgement V)
  /-- The raw axiom `a`. -/
  | ax (a : FAxiom V)
  /-- The structural rule from the earlier conclusion `J₀` to `J`. -/
  | struct (J₀ J : FJudgement V)
  /-- Cut on `P` with the conclusion `J = Γ ⟹ Δ`. -/
  | cut (P : FAtom V) (J : FJudgement V)
  deriving DecidableEq

namespace FStep

variable {V : Type u}

/-- The left premise `Γ ⟹ P, Δ` of a cut on `P` with the conclusion `Γ ⟹ Δ`. -/
def cutLeft (P : FAtom V) (J : FJudgement V) : FJudgement V := ⟨J.ante, P :: J.succ⟩

/-- The right premise `P, Γ ⟹ Δ` of a cut on `P` with the conclusion `Γ ⟹ Δ`. -/
def cutRight (P : FAtom V) (J : FJudgement V) : FJudgement V := ⟨P :: J.ante, J.succ⟩

/-- The conclusion of a step. -/
@[blueprint "uni:certfo-fstep-concl"
  (statement := /-- The conclusion of a step: $J$ for a hypothesis, a structural step and a cut
    with conclusion $J$; the judgement of $a$ for an axiom $a$. -/)]
def concl : FStep V → FJudgement V
  | hyp J => J
  | ax a => a.judgement
  | struct _ J => J
  | cut _ J => J

/-- The cost of a step: the cost of its rule in the calculus, the premises used as hypotheses
(each at the cost of its weight). -/
@[blueprint "uni:certfo-fstep-cost"
  (statement := /-- The cost of a step: $\mathrm{wt}(J)$ for a hypothesis $J$;
    $\mathrm{cost}(a)$ for an axiom; $\mathrm{wt}(J_0)+\mathrm{wt}(J)$ for a structural step;
    $\mathrm{wt}(\Gamma\Rightarrow P,\Delta)+\mathrm{wt}(P,\Gamma\Rightarrow\Delta)+
    \mathrm{wt}(\Gamma\Rightarrow\Delta)$ for a cut. It is the cost of deriving the conclusion
    from the premises taken as hypotheses. -/)]
def cost : FStep V → ℕ
  | hyp J => J.weight
  | ax a => a.cost
  | struct J₀ J => J₀.weight + J.weight
  | cut P J => (cutLeft P J).weight + (cutRight P J).weight + J.weight

/-- The operation depth of a step: the largest operation depth of an atom written in it. -/
@[blueprint "uni:certfo-fstep-depth"
  (statement := /-- The operation depth of a step: the largest operation depth of an atom
    written in the step (conclusion, premise of a structural step, cut atom). -/)]
def depth : FStep V → ℕ
  | hyp J => J.depth
  | ax a => a.judgement.depth
  | struct J₀ J => max J₀.depth J.depth
  | cut P J => max P.depth J.depth

/-- Every table term written in the step is full. -/
def full : FStep V → Bool
  | hyp J => J.full
  | ax a => a.full
  | struct J₀ J => J₀.full && J.full
  | cut P J => P.full && J.full

/-- The local check of a step, for the hypotheses `H` and the earlier conclusions `E`. -/
@[blueprint "uni:certfo-fstep-ok"
  (statement := /-- A step is \emph{admissible} for a list $\mathcal H$ of hypotheses and a
    list $E$ of earlier conclusions: a hypothesis lies in $\mathcal H$ or in $E$; an axiom is
    admissible; for a structural step $(J_0,J)$, $J_0\in E$ and the atoms of $J_0$ occur on
    the same sides of $J$; for a cut $(P,\Gamma\Rightarrow\Delta)$ both premises lie in
    $E$. -/)]
def ok [DecidableEq V] (H E : List (FJudgement V)) : FStep V → Bool
  | hyp J => decide (J ∈ H) || decide (J ∈ E)
  | ax a => a.ok
  | struct J₀ J => decide (J₀ ∈ E) && (decide (J₀.ante ⊆ J.ante) && decide (J₀.succ ⊆ J.succ))
  | cut P J => decide (cutLeft P J ∈ E) && decide (cutRight P J ∈ E)

theorem concl_depth_le (s : FStep V) : s.concl.depth ≤ s.depth := by
  cases s <;> simp [concl, depth]

end FStep

/-! ### Certificates -/

namespace FCert

variable {V : Type u}

/-- The checker from a list `E` of earlier conclusions (a left fold). -/
def checkFrom [DecidableEq V] (H : List (FJudgement V)) :
    List (FJudgement V) → List (FStep V) → Bool
  | _, [] => true
  | E, s :: t => (s.ok H E && s.full) && checkFrom H (s.concl :: E) t

/-- The checker of a flat certificate for a list of hypotheses. -/
@[blueprint "uni:certfo-fcert-check"
  (statement := /-- A flat first-order certificate (a list of steps) is \emph{accepted} for a
    list $\mathcal H$ of hypotheses if every step is admissible for $\mathcal H$ and the
    conclusions of the steps before it, and every table term written in a step is full. -/)]
def check [DecidableEq V] (H : List (FJudgement V)) (t : List (FStep V)) : Bool :=
  checkFrom H [] t

/-- The cost of a flat certificate: the sum of the costs of its steps. -/
@[blueprint "uni:certfo-fcert-cost"
  (statement := /-- The cost of a flat certificate: the sum of the costs of its steps. -/)]
def cost (t : List (FStep V)) : ℕ := (t.map FStep.cost).sum

/-- The operation depth of a flat certificate: the largest depth of a step. -/
@[blueprint "uni:certfo-fcert-depth"
  (statement := /-- The operation depth of a flat certificate: the largest operation depth of
    one of its steps ($0$ for the empty certificate). -/)]
def depth (t : List (FStep V)) : ℕ := listMax (t.map FStep.depth)

/-- Every table term of the certificate is full. -/
def full (t : List (FStep V)) : Bool := t.all FStep.full

theorem cost_nil : cost ([] : List (FStep V)) = 0 := rfl

theorem cost_cons (s : FStep V) (t : List (FStep V)) : cost (s :: t) = s.cost + cost t := by
  simp [cost]

theorem cost_append (t t' : List (FStep V)) : cost (t ++ t') = cost t + cost t' := by
  simp [cost]

theorem depth_le_iff {t : List (FStep V)} {c : ℕ} : depth t ≤ c ↔ ∀ s ∈ t, s.depth ≤ c := by
  constructor
  · intro h s hs
    exact (le_listMax (List.mem_map.2 ⟨s, hs, rfl⟩)).trans h
  · intro h
    refine listMax_le fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact h s hs

theorem depth_le_of_mem {t : List (FStep V)} {s : FStep V} (hs : s ∈ t) : s.depth ≤ depth t :=
  depth_le_iff.1 le_rfl s hs

theorem depth_cons (s : FStep V) (t : List (FStep V)) :
    depth (s :: t) = max s.depth (depth t) := rfl

theorem depth_append (t t' : List (FStep V)) : depth (t ++ t') = max (depth t) (depth t') := by
  apply le_antisymm
  · rw [depth_le_iff]
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact (depth_le_of_mem hs).trans (le_max_left _ _)
    · exact (depth_le_of_mem hs).trans (le_max_right _ _)
  · refine max_le (depth_le_iff.2 fun s hs => ?_) (depth_le_iff.2 fun s hs => ?_)
    · exact depth_le_of_mem (List.mem_append_left _ hs)
    · exact depth_le_of_mem (List.mem_append_right _ hs)

theorem checkFrom_append [DecidableEq V] (H : List (FJudgement V)) :
    ∀ (E : List (FJudgement V)) (t t' : List (FStep V)),
      checkFrom H E (t ++ t') =
        (checkFrom H E t && checkFrom H ((t.map FStep.concl).reverse ++ E) t')
  | E, [], t' => by simp [checkFrom]
  | E, s :: t, t' => by
    simp only [List.cons_append, checkFrom, checkFrom_append H (s.concl :: E) t t',
      List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      Bool.and_assoc]

theorem full_of_checkFrom [DecidableEq V] {H E : List (FJudgement V)} {t : List (FStep V)}
    (h : checkFrom H E t = true) : full t = true := by
  induction t generalizing E with
  | nil => rfl
  | cons s t ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    have h2 := ih h.2
    simp only [full, List.all_cons, h.1.2, Bool.true_and] at h2 ⊢
    exact h2

/-- An accepted certificate is full. -/
theorem full_of_check [DecidableEq V] {H : List (FJudgement V)} {t : List (FStep V)}
    (h : check H t = true) : full t = true :=
  full_of_checkFrom h

/-! ### Soundness -/

section Sound

variable [DecidableEq V]

/-- One admissible step derives its conclusion from the hypotheses and the earlier conclusions
at its cost. -/
theorem FStep.derives_of_ok {H E : List (FJudgement V)} {s : FStep V} {c : ℕ}
    (h : s.ok H E = true) (hE : ∀ J ∈ E, J.depth ≤ c) (hc : s.depth ≤ c) :
    FDerives {J | J ∈ H ∨ J ∈ E} c s.cost s.concl := by
  cases s with
  | hyp J =>
    simp only [FStep.ok, Bool.or_eq_true, decide_eq_true_eq] at h
    exact FDerives.hyp h hc
  | ax a => exact FDerives.ax a h hc
  | struct J₀ J =>
    simp only [FStep.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hΓ, hΔ⟩ := h
    have d0 : FDerives {J | J ∈ H ∨ J ∈ E} c J₀.weight ⟨J₀.ante, J₀.succ⟩ :=
      FDerives.hyp (J := J₀) (Or.inr h0) (hE J₀ h0)
    exact FDerives.struct d0 hΓ hΔ ((le_max_right _ _).trans hc)
  | cut P J =>
    simp only [FStep.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    have d1 : FDerives {J | J ∈ H ∨ J ∈ E} c (FStep.cutLeft P J).weight
        ⟨J.ante, P :: J.succ⟩ := FDerives.hyp (Or.inr h.1) (hE _ h.1)
    have d2 : FDerives {J | J ∈ H ∨ J ∈ E} c (FStep.cutRight P J).weight
        ⟨P :: J.ante, J.succ⟩ := FDerives.hyp (Or.inr h.2) (hE _ h.2)
    exact FDerives.cut P d1 d2

theorem sound_aux {H : List (FJudgement V)} {c : ℕ} :
    ∀ (t : List (FStep V)) (E : List (FJudgement V)), checkFrom H E t = true →
      (∀ J ∈ E, J.depth ≤ c) → depth t ≤ c →
        ∀ J ∈ t.map FStep.concl, FDerives {J | J ∈ H ∨ J ∈ E} c (cost t) J
  | [], _, _, _, _, J, hJ => by simp at hJ
  | s :: t, E, h, hE, hc, J, hJ => by
    simp only [checkFrom, Bool.and_eq_true] at h
    rw [depth_cons, max_le_iff] at hc
    have ds := FStep.derives_of_ok h.1.1 hE hc.1
    have hE' : ∀ J ∈ s.concl :: E, J.depth ≤ c := by
      intro J hJ
      rcases List.mem_cons.1 hJ with rfl | hJ
      · exact (FStep.concl_depth_le s).trans hc.1
      · exact hE J hJ
    rw [cost_cons]
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact ds.mono le_rfl (Nat.le_add_right _ _)
    · have dt := sound_aux t (s.concl :: E) h.2 hE' hc.2 J hJ
      have hset : {J | J ∈ H ∨ J ∈ s.concl :: E} =
          insert s.concl {J | J ∈ H ∨ J ∈ E} := by
        ext J
        simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]
        tauto
      rw [hset] at dt
      exact FDerives.chain ds dt

/-- **Soundness of the flat checker**: every conclusion of an accepted flat certificate is
derivable over the twins from the hypotheses, with the depth and the cost of the whole
certificate. -/
@[blueprint "uni:certfo-fcert-sound"
  (statement := /-- \emph{Soundness of the flat checker.} If the flat certificate $t$ is
    accepted for the list $\mathcal H$ of hypotheses, then for every conclusion $J$ of a step
    of $t$, $\mathsf{Cert}^{\mathrm{fo}}[\mathrm{od}(t),\mathrm{cost}(t)]\vdash_{\mathcal H}J$.
    (Each step derives its conclusion from its premises taken as hypotheses at its cost; the
    steps are joined by the chain rule.) -/)]
theorem sound {H : List (FJudgement V)} {t : List (FStep V)} (h : check H t = true) :
    ∀ J ∈ t.map FStep.concl, FDerives {J | J ∈ H} (depth t) (cost t) J := by
  intro J hJ
  have key := sound_aux t [] h (by simp) le_rfl J hJ
  have hset : {J | J ∈ H ∨ J ∈ ([] : List (FJudgement V))} = {J | J ∈ H} := by
    ext J
    simp
  rwa [hset] at key

/-- Soundness for the certified calculus of the library: the translations of the conclusions
are derivable from the translated hypotheses with the depth and the cost of the certificate. -/
theorem sound_derives {H : List (FJudgement V)} {t : List (FStep V)} (h : check H t = true) :
    ∀ J ∈ t.map FStep.concl,
      Cert.Derives (FJudgement.toJ '' {J | J ∈ H}) (depth t) (cost t) J.toJ :=
  fun J hJ => (sound h J hJ).toDerives

end Sound

/-- **The compile theorem for flat certificates**: the statement of `FProof.compile` for an
accepted flat certificate, for each of its conclusions. -/
@[blueprint "uni:certfo-fcert-compile"
  (statement := /-- \textbf{From a flat certificate to a threshold proof.} For an arithmetic
    package and $c\in\mathbb N$, with the constant $K$ of Lemma \texttt{lem:arith}: if the
    flat certificate $t$ is accepted for $\mathcal H$ and $\mathrm{od}(t)\le c$, then the
    sequent of every conclusion of $t$ has a PTK derivation from the sequents of
    $\mathcal H$ of depth $(c+2)(d_0+2)+8$ and size $K\,\mathrm{cost}(t)^K$. -/)]
theorem compile (A : ArithPackage) (c : ℕ) :
    ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (H : List (FJudgement V)) (t : List (FStep V)),
      check H t = true → depth t ≤ c → ∀ J ∈ t.map FStep.concl,
        PTK.Derives (encJ A.toArithTemplates '' (FJudgement.toJ '' {J | J ∈ H}))
          (compileDepth A.d₀ c) (K * cost t ^ K) (encJ A.toArithTemplates J.toJ) := by
  obtain ⟨K, hK⟩ := FDerives.compile A c
  exact ⟨K, fun V _ H t ht hc J hJ => hK V _ _ _ ((sound ht J hJ).mono hc le_rfl)⟩

/-- An accepted flat certificate from the clauses of a CNF that contains the empty judgement
is a certified refutation of the CNF, of the depth and the cost of the certificate. -/
@[blueprint "uni:certfo-fcert-cnf-refutation"
  (statement := /-- \emph{Refutations.} If the flat certificate $t$ is accepted for the
    judgements of the clauses of a CNF $F$ and the empty judgement is a conclusion of a step of
    $t$, then $\mathsf{Cert}[\mathrm{od}(t),\mathrm{cost}(t)]\vdash_{\mathcal H_F}\
    \Rightarrow$. -/)]
theorem cnf_refutation {n : ℕ} {F : CNF n} {t : List (FStep (Fin n))}
    (ht : check (F.map clauseFJ) t = true) (hcl : (⟨[], []⟩ : FJudgement (Fin n)) ∈
      t.map FStep.concl) :
    Cert.Derives (Certified.cnfHyps F) (depth t) (cost t) ([] ⟹ᶜ []) := by
  have h := sound_derives ht _ hcl
  have hH : FJudgement.toJ '' {J | J ∈ F.map clauseFJ} = Certified.cnfHyps F := by
    ext J
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, Certified.cnfHyps]
    constructor
    · rintro ⟨J', ⟨C, hC, rfl⟩, rfl⟩
      exact ⟨C, hC, toJ_clauseFJ C⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨clauseFJ C, ⟨C, hC, rfl⟩, toJ_clauseFJ C⟩
  rw [hH] at h
  exact h

end FCert

/-! ### From trees to flat certificates -/

namespace FProof

variable {V : Type u}

/-- Every table term written in the tree is full. -/
def full : FProof V → Bool
  | hyp J => J.full
  | ax a => a.full
  | struct t Γ' Δ' => full t && (⟨Γ', Δ'⟩ : FJudgement V).full
  | cut _ t₁ t₂ => full t₁ && full t₂
  | chain t₁ t₂ => full t₁ && full t₂

theorem concl_depth_le (t : FProof V) : t.concl.depth ≤ t.depth := by
  induction t with
  | hyp J => exact le_rfl
  | ax a => exact le_rfl
  | struct t Γ' Δ' _ => exact le_max_right _ _
  | cut P t₁ t₂ ih₁ _ =>
    refine le_trans ?_ (ih₁.trans (le_max_left _ _))
    simp only [concl, FJudgement.depth]
    refine max_le_max le_rfl ?_
    cases (concl t₁).succ with
    | nil => exact le_rfl
    | cons Q Δ => exact le_max_right _ _
  | chain t₁ t₂ _ ih₂ => exact ih₂.trans (le_max_right _ _)

theorem concl_full {t : FProof V} (h : t.full = true) : t.concl.full = true := by
  induction t with
  | hyp J => exact h
  | ax a => exact h
  | struct t Γ' Δ' _ =>
    simp only [full, Bool.and_eq_true] at h
    exact h.2
  | cut P t₁ t₂ ih₁ _ =>
    simp only [full, Bool.and_eq_true] at h
    have h1 := ih₁ h.1
    simp only [FJudgement.full, Bool.and_eq_true, List.all_eq_true] at h1 ⊢
    refine ⟨h1.1, fun Q hQ => h1.2 Q (List.mem_of_mem_tail hQ)⟩
  | chain t₁ t₂ _ ih₂ =>
    simp only [full, Bool.and_eq_true] at h
    exact ih₂ h.2

end FProof

namespace FAxiom

variable {V : Type u}

theorem weight_le_cost (a : FAxiom V) : a.judgement.weight ≤ a.cost := by
  cases a with
  | tt X Γ Δ =>
    simp only [cost, judgement]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  | _ => exact le_rfl

end FAxiom

namespace FCert

variable {V : Type u}

/-- The post-order flattening of a tree certificate: the steps of the subtrees, then the step
of the node; a chain leaves no step. -/
@[blueprint "uni:certfo-fcert-ofproof"
  (statement := /-- The \emph{flattening} of a first-order certificate (a tree): the steps of
    the subtrees in post-order, then the step of the node (a hypothesis, an axiom, the
    structural step from the conclusion of the subtree, the cut with the conclusion of the
    node); a chain node writes the steps of its two subtrees. -/)]
def ofProof : FProof V → List (FStep V)
  | .hyp J => [.hyp J]
  | .ax a => [.ax a]
  | .struct t Γ' Δ' => ofProof t ++ [.struct t.concl ⟨Γ', Δ'⟩]
  | .cut P t₁ t₂ =>
    ofProof t₁ ++ ofProof t₂ ++ [.cut P ⟨t₁.concl.ante, t₁.concl.succ.tail⟩]
  | .chain t₁ t₂ => ofProof t₁ ++ ofProof t₂

theorem concl_mem_ofProof (t : FProof V) : t.concl ∈ (ofProof t).map FStep.concl := by
  cases t <;> simp [ofProof, FProof.concl, FStep.concl, concl_mem_ofProof]

theorem cost_singleton (s : FStep V) : cost [s] = s.cost := by simp [cost]

theorem depth_singleton (s : FStep V) : depth [s] = s.depth := by
  simp [depth, listMax]

section OfProof

variable [DecidableEq V]

theorem ofProof_aux (H : List (FJudgement V)) (t : FProof V) :
    ∀ (H' E : List (FJudgement V)), t.check H' = true → t.full = true →
      (∀ J ∈ H', J ∈ H ∨ J ∈ E) →
        checkFrom H E (ofProof t) = true ∧ depth (ofProof t) ≤ t.depth ∧
          cost (ofProof t) + t.concl.weight ≤ 2 * t.cost := by
  induction t with
  | hyp J =>
    intro H' E h hf hH
    have hJ : J ∈ H' := by simpa [FProof.check] using h
    refine ⟨?_, ?_, ?_⟩
    · rcases hH J hJ with hJ' | hJ'
      · simp [ofProof, checkFrom, FStep.ok, FStep.full, hJ']
        simpa [FProof.full] using hf
      · simp [ofProof, checkFrom, FStep.ok, FStep.full, hJ']
        simpa [FProof.full] using hf
    · simp [ofProof, depth_singleton, FStep.depth, FProof.depth]
    · simp only [ofProof, cost_singleton, FStep.cost, FProof.concl, FProof.cost]
      omega
  | ax a =>
    intro H' E h hf hH
    refine ⟨?_, ?_, ?_⟩
    · simp only [FProof.check] at h
      simp only [FProof.full] at hf
      simp [ofProof, checkFrom, FStep.ok, FStep.full, h, hf]
    · simp [ofProof, depth_singleton, FStep.depth, FProof.depth]
    · simp only [ofProof, cost_singleton, FStep.cost, FProof.concl, FProof.cost]
      have := FAxiom.weight_le_cost a
      omega
  | struct t Γ' Δ' ih =>
    intro H' E h hf hH
    simp only [FProof.check, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [FProof.full, Bool.and_eq_true] at hf
    obtain ⟨h1, d1, c1⟩ := ih H' E h.1 hf.1 hH
    refine ⟨?_, ?_, ?_⟩
    · rw [ofProof, checkFrom_append, h1, Bool.true_and]
      have hmem : t.concl ∈ ((ofProof t).map FStep.concl).reverse ++ E :=
        List.mem_append_left _ (List.mem_reverse.2 (concl_mem_ofProof t))
      simp [checkFrom, FStep.ok, FStep.full, hmem, h.2.1, h.2.2, FProof.concl_full hf.1, hf.2]
    · rw [ofProof, depth_append, depth_singleton]
      simp only [FStep.depth, FProof.depth]
      have := FProof.concl_depth_le t
      omega
    · rw [ofProof, cost_append, cost_singleton]
      simp only [FStep.cost, FProof.concl, FProof.cost]
      omega
  | cut P t₁ t₂ ih₁ ih₂ =>
    intro H' E h hf hH
    simp only [FProof.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, hhead, hconcl⟩ := h
    simp only [FProof.full, Bool.and_eq_true] at hf
    have hsucc : t₁.concl.succ = P :: t₁.concl.succ.tail := by
      cases hs : t₁.concl.succ with
      | nil => simp [hs] at hhead
      | cons Q Δ =>
        rw [hs] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp [hhead]
    obtain ⟨J, hJ⟩ : ∃ J : FJudgement V, J = ⟨t₁.concl.ante, t₁.concl.succ.tail⟩ := ⟨_, rfl⟩
    have hL : FStep.cutLeft P J = t₁.concl := by
      simp only [FStep.cutLeft, hJ]
      rw [← hsucc]
    have hR : FStep.cutRight P J = t₂.concl := by
      rw [hconcl, hJ]
      rfl
    obtain ⟨k1, d1, c1⟩ := ih₁ H' E h1 hf.1 hH
    obtain ⟨k2, d2, c2⟩ := ih₂ H' (((ofProof t₁).map FStep.concl).reverse ++ E) h2 hf.2
      (fun J hJ' => (hH J hJ').imp id (List.mem_append_right _))
    have f1 := FProof.concl_full hf.1
    have fJ : J.full = true ∧ P.full = true := by
      rw [← hL] at f1
      simp only [FStep.cutLeft, FJudgement.full, Bool.and_eq_true, List.all_eq_true,
        List.mem_cons, forall_eq_or_imp] at f1
      exact ⟨by simpa [FJudgement.full, List.all_eq_true] using ⟨f1.1, f1.2.2⟩, f1.2.1⟩
    have hcl : (FProof.cut P t₁ t₂).concl = J := hJ.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [ofProof, ← hJ, checkFrom_append, checkFrom_append, k1, k2, Bool.true_and,
        Bool.true_and]
      simp [checkFrom, FStep.ok, FStep.full, fJ.1, fJ.2, hL, hR, concl_mem_ofProof]
    · rw [ofProof, ← hJ, depth_append, depth_append, depth_singleton]
      simp only [FStep.depth, FProof.depth]
      have e1 := FProof.concl_depth_le t₁
      have hd : max P.depth J.depth ≤ t₁.concl.depth := by
        rw [← hL]
        simp only [FStep.cutLeft, FJudgement.depth, FAtom.depthList]
        omega
      omega
    · rw [ofProof, ← hJ, cost_append, cost_append, cost_singleton, hcl]
      simp only [FStep.cost, FProof.cost, hL, hR, ← hJ]
      omega
  | chain t₁ t₂ ih₁ ih₂ =>
    intro H' E h hf hH
    simp only [FProof.check, Bool.and_eq_true] at h
    simp only [FProof.full, Bool.and_eq_true] at hf
    obtain ⟨k1, d1, c1⟩ := ih₁ H' E h.1 hf.1 hH
    obtain ⟨k2, d2, c2⟩ := ih₂ (t₁.concl :: H') (((ofProof t₁).map FStep.concl).reverse ++ E)
      h.2 hf.2 (by
        intro J hJ'
        rcases List.mem_cons.1 hJ' with rfl | hJ'
        · exact Or.inr (List.mem_append_left _ (List.mem_reverse.2 (concl_mem_ofProof t₁)))
        · exact (hH J hJ').imp id (List.mem_append_right _))
    refine ⟨?_, ?_, ?_⟩
    · rw [ofProof, checkFrom_append, k1, k2]
      rfl
    · rw [ofProof, depth_append]
      simp only [FProof.depth]
      omega
    · rw [ofProof, cost_append]
      simp only [FProof.concl, FProof.cost]
      omega

/-- **Flattening preserves acceptance**: the flattening of an accepted full tree is accepted, has
the conclusion of the tree among its conclusions, at most its depth and at most twice its
cost. -/
@[blueprint "uni:certfo-fcert-check-ofproof"
  (statement := /-- If the checker accepts the first-order certificate $t$ (a tree) for
    $\mathcal H$ and every table term of $t$ is full, then its flattening is accepted for
    $\mathcal H$, the conclusion of $t$ is a conclusion of one of its steps, its depth is at
    most the depth of $t$ and its cost at most $2\,\mathrm{cost}(t)$ (each premise is charged
    once more, at its weight, which is at most the cost of the step that wrote it). -/)]
theorem check_ofProof {H : List (FJudgement V)} {t : FProof V} (h : t.check H = true)
    (hf : t.full = true) :
    check H (ofProof t) = true ∧ t.concl ∈ (ofProof t).map FStep.concl ∧
      depth (ofProof t) ≤ t.depth ∧ cost (ofProof t) ≤ 2 * t.cost := by
  obtain ⟨k, d, c⟩ := ofProof_aux H t H [] h hf fun J hJ => Or.inl hJ
  exact ⟨k, concl_mem_ofProof t, d, by omega⟩

end OfProof

end FCert

end CertFO

end TC0SubExp
