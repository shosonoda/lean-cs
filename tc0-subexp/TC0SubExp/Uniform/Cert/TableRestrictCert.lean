import TC0SubExp.Uniform.Cert.TableRestrict
import TC0SubExp.Uniform.Cert.RepAlgebraACert

/-!
# Certificates of the generators of the restrictions of explicit tables (stage U5, parts M4)

The generators of `Uniform/Cert/TableRestrict.lean` are polynomial-time functions of
first-order data in every `PolyTimeCertFOModel`.

* `restrict_eq_cert`: over the variables `ℕ`, for every constant depth bound `k` (expressions
  of operation depth at most `k`), in the first-order image of the expression, the view
  `r : PView` of the partial assignment (`ρ v = r.get v`) and the list of pairs; through the
  bounded-depth certificate `Cert.L.restrictEq.gen_polyTime` (`LiteralsCert.lean`).
* `tablerestrict_cert`, `tablerestrict_syn_cert`: erased (variables `Fin n` read as numbers),
  as functions of the layout view `ℓ`, the views of the terms (`TermIs`, over `Fin m`), the
  view `r` of the partial assignment and the erased list of pairs; through the certificates of
  `toExpr_restrict_lits` and `toExpr_restrict` (`RepAlgebraACert.lean`). The end certificates
  (`_view`) are at the representation `ofView ℓ h t` of a well-formed view and at the partial
  assignment read from `r`: no hypothesis on terms is left.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO BlockProduct

@[blueprint "uni:tr-map-ofatom-pairs"
  (statement := /-- The first-order images of the literals of a list of pairs of numbers. -/)]
theorem map_ofAtom_pairs (ps : List (ℕ × Bool)) :
    (ps.map fun p => Atom.lit p.1 p.2).map ofAtom = ps.map fun p => FAtom.lit p.1 p.2 := by
  simp [List.map_map, Function.comp_def, ofAtom]

@[blueprint "uni:tr-map-ofatom-pairs-erase"
  (statement := /-- The erased first-order images of the literals of a list of pairs of
    variables $\{0,\dots,n-1\}$ are the literals of the erased pairs. -/)]
theorem map_ofAtom_pairs_erase {n : ℕ} (ps : List (Fin n × Bool)) :
    (ps.map fun p => Atom.lit p.1 p.2).map (fun P => (ofAtom P).map Fin.val) =
      (ps.map fun p => (p.1.val, p.2)).map fun p => FAtom.lit p.1 p.2 := by
  simp [List.map_map, Function.comp_def, ofAtom, FAtom.map]

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:tr-restrict-eq-cert-gen-poly-time"
  (statement := /-- \textbf{Certificate of \texttt{restrict\_eq\_cert}.} Over the variables
    $\mathbb N$, for every constant $k$: on expressions of operation depth at most $k$, the
    generator of \texttt{restrict\_eq\_cert} is polynomial-time in the first-order image of the
    expression, the view $r$ of the partial assignment ($\rho(v)=r(v)$) and the list of
    pairs. -/)]
theorem P.restrictEqCert.gen_polyTime (k : ℕ) {e : α → Expr ℕ} {ρ : α → ℕ → Option Bool}
    {r : α → PView} {ps : α → List (ℕ × Bool)} (hρ : ∀ x v, ρ x v = (r x).get v)
    (he : PolyTime fun x => ofExpr (e x)) (hr : PolyTime r) (hps : PolyTime ps)
    (hk : ∀ x, (e x).opDepth ≤ k) :
    PolyTime fun x => P.restrictEqCert.gen (e x) (ρ x) (ps x) :=
  (Cert.L.restrictEq.gen_polyTime k
    ((show PolyTime fun x => (ps x).map fun p => FAtom.lit p.1 p.2 by fun_prop).congr
      fun x => (map_ofAtom_pairs (ps x)).symm) hr hρ he hk).congr
    fun x => by rw [P.restrictEqCert.gen_eq]

@[blueprint "uni:tr-tablerestrict-cert-gen-poly-time"
  (statement := /-- \textbf{Certificate of \texttt{tablerestrict\_cert}.} The erased generator
    of \texttt{tablerestrict\_cert} is polynomial-time in the layout view, the views of the
    terms (as a function of their positions), the view $r$ of the partial assignment and the
    erased list of pairs, given that every term has its view (\texttt{TermIs}). -/)]
theorem P.tablerestrictCert.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ρ : (x : α) → Fin (ℓ x).2.length → Option Bool} {r : α → PView}
    (hr : ∀ x v, ρ x v = (r x).get v.1)
    {ps : (x : α) → List (Fin (ℓ x).2.length × Bool)} {psN : α → List (ℕ × Bool)}
    (hps : ∀ x, (ps x).map (fun p => (p.1.val, p.2)) = psN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hvp : PolyTime fun q : α × ℕ => v q.1 q.2)
    (hrp : PolyTime r) (hpsp : PolyTime psN) :
    PolyTime fun x => (P.tablerestrictCert.gen (F x) (ρ x) (ps x)).map (FStep.map Fin.val) :=
  (P.toExprRestrictLits.gen_polyTime hℓ hF hr
    (Γ := fun x => (ps x).map fun p => Atom.lit p.1 p.2)
    (ΓN := fun x => (psN x).map fun p => FAtom.lit p.1 p.2)
    (fun x => by rw [map_ofAtom_pairs_erase, hps]) hℓp hmp hvp hrp (by fun_prop)).congr
    fun x => by rw [P.tablerestrictCert.gen_eq]

@[blueprint "uni:tr-tablerestrict-syn-cert-gen-poly-time"
  (statement := /-- \textbf{Certificate of \texttt{tablerestrict\_syn\_cert}.} The erased
    generator of \texttt{tablerestrict\_syn\_cert} is polynomial-time in the layout view, the
    views of the terms (as a function of their positions) and the view $r$ of the partial
    assignment, given that every term has its view (\texttt{TermIs}). -/)]
theorem P.tablerestrictSynCert.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ρ : (x : α) → Fin (ℓ x).2.length → Option Bool} {r : α → PView}
    (hr : ∀ x v, ρ x v = (r x).get v.1)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hvp : PolyTime fun q : α × ℕ => v q.1 q.2)
    (hrp : PolyTime r) :
    PolyTime fun x => (P.tablerestrictSynCert.gen (F x) (ρ x)).map (FStep.map Fin.val) :=
  (P.toExprRestrict.gen_polyTime hℓ hF hr (Γ := fun _ => []) (ΓN := fun _ => [])
    (fun _ => rfl) hℓp hmp hvp hrp (by fun_prop)).congr
    fun x => by rw [P.tablerestrictSynCert.gen_eq]

/-! ### The end certificates: representations of views -/

@[blueprint "uni:tr-tablerestrict-cert-gen-poly-time-view"
  (statement := /-- \textbf{The end certificate of \texttt{lem:tablerestrict}.} For a
    well-formed view $(\ell,t)$, a view $r$ of a partial assignment and a list of pairs, the
    erased generator of \texttt{tablerestrict\_cert} at the representation of the view and at
    the partial assignment $v\mapsto r(v)$ is a polynomial-time function of $(\ell,t)$, $r$ and
    the erased list of pairs. -/)]
theorem P.tablerestrictCert.gen_polyTime_view {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK)
    {t : α → TView} (ht : ∀ x, TView.WF (ℓ x) (t x)) {r : α → PView}
    {ps : (x : α) → List (Fin (ℓ x).2.length × Bool)} {psN : α → List (ℕ × Bool)}
    (hps : ∀ x, (ps x).map (fun p => (p.1.val, p.2)) = psN x)
    (hℓp : PolyTime ℓ) (htp : PolyTime t) (hrp : PolyTime r) (hpsp : PolyTime psN) :
    PolyTime fun x => (P.tablerestrictCert.gen (ofView (ℓ x) (hℓ x) (t x))
      (fun w => (r x).get w.1) (ps x)).map (FStep.map Fin.val) :=
  P.tablerestrictCert.gen_polyTime hℓ (m := fun x => (t x).length)
    (v := fun x i => (t x).getD i (0, []))
    (fun x i => by rw [← TView.getElem_eq_getD]; exact termIs_ofView (ht x) i)
    (fun _ _ => rfl) hps hℓp (by fun_prop) (by fun_prop) hrp hpsp

@[blueprint "uni:tr-tablerestrict-syn-cert-gen-poly-time-view"
  (statement := /-- \textbf{The end certificate of \texttt{tablerestrict\_syn\_cert}.} For a
    well-formed view $(\ell,t)$ and a view $r$ of a partial assignment, the erased generator of
    \texttt{tablerestrict\_syn\_cert} at the representation of the view and at the partial
    assignment $v\mapsto r(v)$ is a polynomial-time function of $(\ell,t)$ and $r$. -/)]
theorem P.tablerestrictSynCert.gen_polyTime_view {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK)
    {t : α → TView} (ht : ∀ x, TView.WF (ℓ x) (t x)) {r : α → PView}
    (hℓp : PolyTime ℓ) (htp : PolyTime t) (hrp : PolyTime r) :
    PolyTime fun x => (P.tablerestrictSynCert.gen (ofView (ℓ x) (hℓ x) (t x))
      (fun w => (r x).get w.1)).map (FStep.map Fin.val) :=
  P.tablerestrictSynCert.gen_polyTime hℓ (m := fun x => (t x).length)
    (v := fun x i => (t x).getD i (0, []))
    (fun x i => by rw [← TView.getElem_eq_getD]; exact termIs_ofView (ht x) i)
    (fun _ _ => rfl) hℓp (by fun_prop) (by fun_prop) hrp

end Certs

end Certified

end TC0SubExp
