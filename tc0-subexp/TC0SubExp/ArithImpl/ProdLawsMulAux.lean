import TC0SubExp.ArithImpl.MulLaws
import TC0SubExp.ArithImpl.LawCalcInd
import TC0SubExp.ArithImpl.ProdMulValid
import TC0SubExp.ArithImpl.ModLaws

/-!
# The iterated product and multiplication: the empty product, reading widths, signs

Theorem module: the derivability in PTK of four laws of
`TC0SubExp.ArithImpl.ProdMulLawDefs`. Every law is tested on all assignments
(`TC0SubExp.ArithImpl.ProdMulTest`) or proved valid under exactly the side conditions of its
statement here (`TC0SubExp.ArithImpl.ProdMulValid`). The ten
statements of that stage are divided among three files: `ProdLawsMulRes` (the residue of a
product), `ProdLawsMulAux` (this file) and `ProdLawsMul` (the chain of the iterated product in
one basis and in two bases), which imports the other two.

## Contents

* `prodMagNilLaw_derivable`: the empty product in a basis is the number `1`. The bits are
  closed formulas (`prodMagNil_vars`) with the truth values of the binary digits of `1`
  (`prodMagNil_eval`): `Derives.count_of_closed`.
* `prodMagWidthLaw_derivable`: the iterated product does not depend on the number of bits read
  from the factors, once the bits in between are false. The residue indicators of every factor
  are equivalent (`resHighLaw_derivable` of `TC0SubExp.ArithImpl.ModLaws`, used as stated), and
  the product of residues and the reconstruction are congruences
  (`DerivesEach.prodRes_congr`, `DerivesEach.reconSeq_congr`). No induction over the factors.
* `parityConsLaw_derivable`: the parity of the number of true formulas of a list under a new
  head. A flat case distinction over the exact count of the list and two cases of the new
  formula; one state is `parityCons_case_derivesEach` (both sides are decided, with the same
  truth value: `parityCons_testBit_iff`).
* `mulNzLeftLaw_derivable`: a signed product is nonzero only if its first factor is. A case
  distinction on the disjunction of the magnitude bits of the first factor; if it is false,
  the unsigned product vanishes (`umulZeroLeftLaw_derivable`).
* Helpers: `prodMagWidth_prodRes_bdd`, `prodMagWidth_prodMagW_bdd` (the bits of `prodMagW` and
  of its residues are bounded by the size functions of `TC0SubExp.ArithImpl.LawCalcInd`, in a
  form that `poly_bdd` closes), `Derives.parityCons_decSeq_bxor` (an exclusive or of two
  decided formulas is decided), `prodMagNil_eval_of_val` (the bits of a value).

Seven small lemmas were proved by the fill pipeline (`-- HINT:` comments with the class tags
`[A]`, `[B]`, `[C]`): `prodMagWidth_prodMagW_bdd`, `prodMagNil_vars`, `prodMagNil_eval_of_val`,
`prodMagWidth_length_resHighLaw_hyps`, `parityCons_testBit_iff`, `parityCons_list_bdd`,
`parityCons_bxor_bdd`.

## Form of the statements

Factors `Y` whose formulas have size `≤ M` and depth `≤ e`; a law is derivable with depth
`e + K` and size `c · ((N + 1)(M + 1))^c`, where `N` is the sum of the parameters named in the
statement (`reconParam qs` for a basis: its horizon, the sum of its primes and the number of
multiples of `Q`).

## Depth (operands of depth `e`; the statement has `e + K`)

| Statement | deepest step | needed | `K` |
| --- | --- | ---: | ---: |
| `prodMagNilLaw_derivable` | closed formulas of depth `≤ 32` | 32 (absolute) | 36 |
| `prodMagWidthLaw_derivable` | `reconSeq_congr` at families of depth `e + 10` | `e + 32` | 36 |
| `parityConsLaw_derivable` | `tallyValLaw` | `e + 8` | 12 |
| `mulNzLeftLaw_derivable` | `umulZeroLeftLaw` at operands of depth `e + 1` | `e + 43` | 48 |
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### The iterated product: sizes and depths -/

section ProdMagBounds

variable {V : Type u}

@[blueprint "aux:arithimpl-pma-prodres-bdd"
  (statement := /-- For $1\le q\le m$, $W\le m$ and a list of at most $m$ bit sequences $Y$
    whose first $W$ bits have size $\le M$ and depth $\le e$: the formulas $\pi_r$ of the
    residue of the product modulo $q$ of the residue indicators $[Y]^W_q$ have size
    $\le\mathrm{indProdResSize}(m,\mathrm{indResIsSize}(m,M))$ and depth $\le e+10$. -/)]
theorem prodMagWidth_prodRes_bdd {q W m M e : ℕ} {Zs : List (BitSeq V)} (hq : 0 < q)
    (hZ : ∀ Y ∈ Zs, BitSeq.Bounded Y W M e) (hl : Zs.length ≤ m) (hW : W ≤ m) (hqm : q ≤ m)
    (r : ℕ) :
    (prodRes q (Zs.map fun Y => resIs q Y W) r).size ≤ indProdResSize m (indResIsSize m M) ∧
      (prodRes q (Zs.map fun Y => resIs q Y W) r).depth ≤ e + 10 :=
  size_depth_prodRes_le (e := e + 4) hq
    (fun ρ hρ a _ => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hρ
      exact size_depth_resIs_le hq (hZ Y hY) hW hqm a)
    (by rwa [List.length_map]) hqm r

-- GENERAL: (suggested name `size_depth_prodMagW_le`) the bits of the iterated product in the
-- form of the toolkit (one budget `m` for all parameters; closed by `poly_bdd`).
-- HINT: [A] same shape as `prodMagWidth_prodRes_bdd` above (the bound of the outer construction
-- HINT: is applied to the bound of the families that it reads). Here the outer construction is
-- HINT: the reconstruction: `prodMagW qs W Zs` is by definition
-- HINT: `reconSeq qs fun q => prodRes q (Zs.map fun Z => resIs q Z W)` (`unfold prodMagW`), and
-- HINT: `size_depth_reconSeq_le {qs : List ℕ} {ρ : ℕ → ℕ → Formula V} {m M e : ℕ}
-- HINT:   (hpos : ∀ q ∈ qs, 0 < q) (hm : reconParam qs ≤ m)
-- HINT:   (hρ : ∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M ∧ (ρ q r).depth ≤ e) :
-- HINT:   BitSeq.Bounded (reconSum qs ρ) (reconBits qs) (indReconSumSize m M) (e + 12) ∧
-- HINT:     ∀ j, (reconSeq qs ρ j).size ≤ indReconSeqSize m M ∧ (reconSeq qs ρ j).depth ≤ e + 22`
-- HINT: (`LawCalcInd.lean`) is used in its second part at `j`, with the size
-- HINT: `indProdResSize m (indResIsSize m M)` and the depth `e + 10` of the families, which are
-- HINT: bounded by `prodMagWidth_prodRes_bdd`. That lemma wants `q ≤ m`: the third part of
-- HINT: `reconParam_bounds {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q) : reconBits qs ≤ reconParam qs ∧
-- HINT:   qs.length ≤ reconParam qs ∧ (∀ q ∈ qs, q ≤ reconParam qs) ∧
-- HINT:   2 ^ reconBits qs / qs.prod ≤ reconParam qs`, followed by `hm`. Count: the depth is
-- HINT: `e + 10 + 22`.
@[blueprint "aux:arithimpl-pma-prodmagw-bdd"
  (statement := /-- For a list $\mathbf q$ of positive numbers with $N_{\mathbf q}\le m$,
    $W\le m$ and a list $\mathbf Z$ of at most $m$ bit sequences whose first $W$ bits have size
    $\le M$ and depth $\le e$: every bit of $\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$ has size
    $\le\mathrm{indReconSeqSize}(m,\mathrm{indProdResSize}(m,\mathrm{indResIsSize}(m,M)))$ and
    depth $\le e+32$. -/)]
theorem prodMagWidth_prodMagW_bdd {qs : List ℕ} {W m M e : ℕ} {Zs : List (BitSeq V)}
    (hpos : ∀ q ∈ qs, 0 < q) (hZ : ∀ Y ∈ Zs, BitSeq.Bounded Y W M e)
    (hm : reconParam qs ≤ m) (hl : Zs.length ≤ m) (hW : W ≤ m) (j : ℕ) :
    (prodMagW qs W Zs j).size ≤ indReconSeqSize m (indProdResSize m (indResIsSize m M)) ∧
      (prodMagW qs W Zs j).depth ≤ e + 32 := by
  obtain ⟨hbits, hlen, hle, -⟩ := reconParam_bounds hpos
  have hρ : ∀ q ∈ qs, ∀ r < q,
      (prodRes q (Zs.map fun Y => resIs q Y W) r).size ≤
        indProdResSize m (indResIsSize m M) ∧
      (prodRes q (Zs.map fun Y => resIs q Y W) r).depth ≤ e + 10 := by
    intro q hq r _
    exact prodMagWidth_prodRes_bdd (hpos q hq) hZ hl hW (le_trans (hle q hq) hm) r
  have h := (size_depth_reconSeq_le (qs := qs)
    (ρ := fun q => prodRes q (Zs.map fun Y => resIs q Y W)) (m := m)
    (M := indProdResSize m (indResIsSize m M)) (e := e + 10) hpos hm hρ).2 j
  unfold prodMagW
  exact ⟨h.1, by omega⟩

end ProdMagBounds

/-! ### The empty product -/

section ProdMagNil

variable {V : Type u}

-- HINT: [B] same shape as `ofNatAdd_vars_uadd` of `TC0SubExp/ArithImpl/SumLawsCount.lean`:
-- HINT: `theorem ofNatAdd_vars_uadd (a c i : ℕ) :
-- HINT:   (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) i).vars = []`, proved from
-- HINT: `ofNatAdd_vars_of_subst (C₀ : Formula PEmpty.{u + 1}) (θ : PEmpty.{u + 1} → Formula V) :
-- HINT:   (C₀.subst θ).vars = []` at the same bit over the empty type and `θ := PEmpty.elim`: the
-- HINT: substituted bit is the bit of the substituted sequence by definition (an equation
-- HINT: `(X i).subst θ = BitSeq.subst θ X i` that holds by `rfl`, stated with `have e : … := rfl`),
-- HINT: and the substitution is then rewritten into the construction. Here the construction is
-- HINT: `prodMagW qs W ([] : List (BitSeq PEmpty.{u + 1})) i`, and the rewriting uses
-- HINT: `prodMagW_subst (θ : V → Formula W) (qs : List ℕ) (n : ℕ) (Zs : List (BitSeq V)) :
-- HINT:   BitSeq.subst θ (prodMagW qs n Zs) = prodMagW qs n (Zs.map (BitSeq.subst θ))`
-- HINT: (`ProdSem.lean`) and `List.map_nil : List.map f [] = []`.
@[blueprint "aux:arithimpl-pma-prodmagnil-vars"
  (statement := /-- The bits of the empty product $\mathrm{PROD}_{\mathbf q,W}()$ are closed
    formulas. -/)]
theorem prodMagNil_vars (qs : List ℕ) (W i : ℕ) :
    (prodMagW qs W ([] : List (BitSeq V)) i).vars = [] := by
  have e : (prodMagW qs W ([] : List (BitSeq PEmpty.{u + 1})) i).subst
      (PEmpty.elim : PEmpty.{u + 1} → Formula V) =
      prodMagW qs W ([] : List (BitSeq V)) i := by
    change BitSeq.subst (PEmpty.elim : PEmpty.{u + 1} → Formula V)
      (prodMagW qs W ([] : List (BitSeq PEmpty.{u + 1}))) i = _
    rw [prodMagW_subst, List.map_nil]
  rw [← e]
  exact ofNatAdd_vars_of_subst _ _

-- GENERAL: (suggested name `BitSeq.eval_eq_testBit_of_val_eq`) the converse of
-- `BitSeq.val_eq_of_testBit`.
-- HINT: [C] the bits of a value; no induction. Use
-- HINT: `BitSeq.testBit_val (σ : V → Bool) (X : BitSeq V) (n i : ℕ) :
-- HINT:   (BitSeq.val σ X n).testBit i = (decide (i < n) && (X i).eval σ)` (`AddSem.lean`) at `n`
-- HINT: and `i`, rewrite the value with `h`, and remove `decide (i < n)` with `hi`
-- HINT: (`decide_eq_true : p → decide p = true`, `Bool.true_and (b : Bool) : (true && b) = b`); the
-- HINT: resulting equation has to be turned around.
@[blueprint "aux:arithimpl-pma-eval-of-val"
  (statement := /-- If $\mathrm{val}^n_\sigma(X)=c$, then for $i<n$ the bit $X_i$ has under
    $\sigma$ the truth value of the $i$-th binary digit of $c$. -/)]
theorem prodMagNil_eval_of_val {σ : V → Bool} {X : BitSeq V} {n c i : ℕ}
    (h : BitSeq.val σ X n = c) (hi : i < n) : (X i).eval σ = c.testBit i := by
  have h1 := BitSeq.testBit_val σ X n i
  rw [h] at h1
  rw [h1, decide_eq_true hi, Bool.true_and]

@[blueprint "aux:arithimpl-pma-prodmagnil-eval"
  (statement := /-- For a basis $\mathbf q$ with $Q\ge2$ and $i<n_{\mathbf q}$, the bit $i$ of
    the empty product $\mathrm{PROD}_{\mathbf q,W}()$ has the truth value of the $i$-th binary
    digit of $1$, under every assignment (its value is $1\bmod Q=1$). -/)]
theorem prodMagNil_eval (σ : V → Bool) {qs : List ℕ} (hqs : CRT.IsBasis qs)
    (hQ : 2 ≤ qs.prod) (W : ℕ) {i : ℕ} (hi : i < reconBits qs) :
    (prodMagW qs W ([] : List (BitSeq V)) i).eval σ = Nat.testBit 1 i := by
  refine prodMagNil_eval_of_val ?_ hi
  rw [val_prodMagW σ hqs W [] le_rfl, CRT.crtProdWith_eq_prod_mod hqs, List.map_nil,
    List.prod_nil, Nat.mod_eq_of_lt (by omega)]

end ProdMagNil

-- PLAN (carried out). The bits of `prodMagW qs W []` are closed formulas (`prodMagNil_vars`:
-- `prodMagW_subst` with the empty list, `ofNatAdd_vars_of_subst`): `Derives.count_of_closed`
-- for each bit, with the truth value `prodMagNil_eval` (the value is `1`: `val_prodMagW`,
-- `CRT.crtProdWith_eq_prod_mod`); then `DerivesEach.count_iff_ofNat` for the equivalences with
-- the bits of `BitSeq.ofNat 1`. Sizes: `prodMagWidth_prodMagW_bdd` at the empty list (the empty
-- product does not depend on `W`, by definition), a polynomial in `reconParam qs`. The
-- formulas have depth `≤ 32`.
@[blueprint "lem:arith-prod-prodmagnil-derivable"
  (statement := /-- \emph{The empty product, in PTK:} for a basis $\mathbf q$ with $Q\ge2$,
    the law $\vdash\mathrm{PROD}_{\mathbf q,W}()\equiv_n\underline1$ is derivable with depth
    $36$ and size $c\,(N_{\mathbf q}+1)^c$ (evaluation of closed formulas). -/)]
theorem prodMagNilLaw_derivable : ∃ c : ℕ, ∀ (V : Type u) (qs : List ℕ) (W : ℕ),
    CRT.IsBasis qs → 2 ≤ qs.prod →
      (prodMagNilLaw V qs W).Derivable 36 (c * (reconParam qs + 1) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun V qs W hqs hQ => ?main⟩
  case main =>
    /-- The horizon of the sizes is $m=N_{\mathbf q}$; the size is a function of $m$ alone (the
    second argument of the size function is a dummy variable $M=0$). -/
    obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 0 := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl
      ((hc m M).trans (le_of_eq (by rw [hM, Nat.zero_add, Nat.mul_one])))
    let H : Set (Sequent V) := {H | H ∈ (prodMagNilLaw V qs W).hyps}
    have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
    /-- The bits of the empty product are bounded (the product of the empty list does not
    depend on $W$: the bound is taken at $W=0$). -/
    have bF : ∀ j, (prodMagW qs W ([] : List (BitSeq V)) j).size ≤
          indReconSeqSize m (indProdResSize m (indResIsSize m 1)) ∧
        (prodMagW qs W ([] : List (BitSeq V)) j).depth ≤ 0 + 32 := fun j =>
      prodMagWidth_prodMagW_bdd (Zs := []) (W := 0) (M := 1) (e := 0) hpos
        (fun Y hY => absurd hY List.not_mem_nil) hm.ge (Nat.zero_le _) (Nat.zero_le _) j
    /-- The bit $i<n$ is a closed formula with the truth value of the digit $i$ of $1$:
    evaluation, then the equivalence with the constant bit. -/
    have fin : DerivesEach H 36 _
        (BitSeq.eqSeqs (prodMagW qs W ([] : List (BitSeq V))) (BitSeq.ofNat 1)
          (reconBits qs)) :=
      DerivesEach.eqSeqs fun i hi =>
        DerivesEach.count_iff_ofNat
          (M := indReconSeqSize m (indProdResSize m (indResIsSize m 1)) + 1)
          (Derives.count_of_closed
            (M := indReconSeqSize m (indProdResSize m (indResIsSize m 1)) + 1)
            (prodMagNil_vars qs W i) (fun _ => false)
            (by rw [prodMagNil_eval _ hqs hQ W hi]) ((bF i).1.trans (Nat.le_succ _))
            ((bF i).2.trans (by omega)) (by omega))
          ⟨(bF i).1.trans (Nat.le_succ _), (bF i).2.trans (by omega)⟩ (by omega) (by omega)
    exact fin
  case hf => poly_bdd

/-! ### Two reading widths -/

section ProdMagWidth

variable {V : Type u}

-- HINT: [B] same shape as `length_uaddCongrLaw_hyps` of
-- HINT: `TC0SubExp/ArithImpl/AddLawsUnsigned.lean`:
-- HINT: `theorem length_uaddCongrLaw_hyps (X X' Y Y' : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
-- HINT:   (uaddCongrLaw X X' Y Y' n).hyps.length ≤ 4 * m`, proved by unfolding the law and the
-- HINT: lengths with `simp only [uaddCongrLaw, List.length_append, BitSeq.length_eqSeqs]`, then
-- HINT: `omega`. Here the hypotheses of `resHighLaw q X W W'` are the list
-- HINT: `BitSeq.zeroSeqs X W W'` (unfold `resHighLaw`), and
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
-- HINT: Count: `W' - W ≤ W'`.
@[blueprint "aux:arithimpl-pma-length-reshigh-hyps"
  (statement := /-- The law of the false high bits for the widths $W,W'$ has at most $W'$
    hypothesis sequents. -/)]
theorem prodMagWidth_length_resHighLaw_hyps (q : ℕ) (X : BitSeq V) (W W' : ℕ) :
    (resHighLaw q X W W').hyps.length ≤ W' := by
  simp only [resHighLaw, BitSeq.length_zeroSeqs]
  omega

end ProdMagWidth

-- PLAN (carried out). For every factor `Y ∈ Zs` and every `q ∈ qs`:
-- `resIs q Y W' r ⟺ resIs q Y W r` (`resHighLaw_derivable q Y W W'`; its hypotheses are among
-- the given ones). `DerivesEach.prodRes_congr Zs (fun Y => resIs q Y W') (fun Y => resIs q Y
-- W)`: the residues of the product are equivalent; `DerivesEach.reconSeq_congr qs`: the
-- reconstructions are `≡ₙ`. No induction over the factors, no bound.
-- Depth: `e + 10`; `prodRes_congr` at families of depth `e + 4` (`e + 10`);
-- `reconSeq_congr` at families of depth `e + 10` (`e + 32`).
@[blueprint "lem:arith-prod-prodmagwidth-derivable"
  (statement := /-- \emph{Independence of the reading width, in PTK:} for a basis
    $\mathbf q$, $W\le W'$ and $j$ factors whose first $W'$ bits have size $\le M$ and depth
    $\le e$, the law $\mathrm{Fac}_{W,W'}(\mathbf Z)\vdash
    \mathrm{PROD}_{\mathbf q,W'}(\mathbf Z)\equiv_n\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$ is
    derivable with depth $e+36$ and size $c\,((N_{\mathbf q}+W'+j+1)(M+1))^c$. -/)]
theorem prodMagWidthLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs : List ℕ) (W W' : ℕ)
    (Zs : List (BitSeq V)) (M e : ℕ), CRT.IsBasis qs → W ≤ W' →
      (∀ Y ∈ Zs, BitSeq.Bounded Y W' M e) →
      (prodMagWidthLaw qs W W' Zs).Derivable (e + 36)
        (c * ((reconParam qs + W' + Zs.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := resHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs W W' Zs M e hqs hWW' hZ =>
    ?main⟩
  case main =>
    /-- The horizon of the sizes is $m=N_{\mathbf q}+W'+j$: it bounds the primes of the basis,
    the two widths and the number of factors. -/
    obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W' + Zs.length := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
    obtain ⟨-, -, hmem, -⟩ := reconParam_bounds hpos
    have hRm : reconParam qs ≤ m := by omega
    have hW'm : W' ≤ m := by omega
    have hWm : W ≤ m := by omega
    have hlm : Zs.length ≤ m := by omega
    have hqm : ∀ q ∈ qs, q ≤ m := fun q hq => (hmem q hq).trans hRm
    let H : Set (Sequent V) := {H | H ∈ (prodMagWidthLaw qs W W' Zs).hyps}
    have hZ₀ : ∀ Y ∈ Zs, BitSeq.Bounded Y W M e := fun Y hY =>
      (hZ Y hY).mono hWW' le_rfl le_rfl
    /-- The hypotheses of the law: no factor has a bit in $[W,W')$. -/
    have hz : ∀ Y ∈ Zs, DerivesEach H (e + 36) (M + 1) (BitSeq.zeroSeqs Y W W') := fun Y hY =>
      (DerivesEach.zeroSeqs_of_hyps (fun P hP => List.mem_flatMap.2 ⟨Y, hY, hP⟩)
        (fun i _ hi => hZ Y hY i hi)).mono_depth
    /-- For every factor $Y$ and every prime $q$ of the basis the residue indicators of the
    first $W'$ and of the first $W$ bits are equivalent (false high bits). -/
    have hres : ∀ q ∈ qs, ∀ Y ∈ Zs, ∀ a < q, DerivesEach H (e + 36) _
        (Formula.iffSeqs (resIs q Y W' a) (resIs q Y W a)) := fun q hq Y hY a ha =>
      DerivesEach.eqSeqs_bit (X := resIs q Y W') (Y := resIs q Y W)
        (((h₁ q Y W W' M e (hpos q hq) hWW' (hZ Y hY)).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (by have := hqm q hq; omega) le_rfl)).apply (r := m)
          (by omega) ((prodMagWidth_length_resHighLaw_hyps q Y W W').trans hW'm) (hz Y hY)) ha
    /-- Congruence of the product of residues modulo $q$ (families of depth $e+4$). -/
    have hprod : ∀ q ∈ qs, ∀ r < q, DerivesEach H (e + 36) _
        (Formula.iffSeqs (prodRes q (Zs.map fun Y => resIs q Y W') r)
          (prodRes q (Zs.map fun Y => resIs q Y W) r)) := fun q hq r _ =>
      DerivesEach.prodRes_congr Zs (fun Y => resIs q Y W') (fun Y => resIs q Y W) (m := m)
        (hpos q hq) r (hres q hq)
        (fun Y hY a _ => size_depth_resIs_le (hpos q hq) (hZ Y hY) hW'm (hqm q hq) a)
        (fun Y hY a _ => size_depth_resIs_le (hpos q hq) (hZ₀ Y hY) hWm (hqm q hq) a) hlm
        (hqm q hq) (by omega)
    /-- Congruence of the reconstruction (families of depth $e+10$: depth $e+32$). -/
    have fin : DerivesEach H (e + 36) _
        (BitSeq.eqSeqs (prodMagW qs W' Zs) (prodMagW qs W Zs) (reconBits qs)) :=
      DerivesEach.reconSeq_congr qs (m := m) hprod
        (fun q hq r _ => prodMagWidth_prodRes_bdd (hpos q hq) hZ hlm hW'm (hqm q hq) r)
        (fun q hq r _ => prodMagWidth_prodRes_bdd (hpos q hq) hZ₀ hlm hWm (hqm q hq) r) hpos
        hRm (by omega)
    exact fin
  case hf => poly_bdd

/-! ### Signs -/

section ParityCons

variable {V : Type u}

/-! #### An exclusive or in a decided state -/

-- GENERAL: (suggested name `Derives.decSeq_bxor`) an exclusive or of two decided formulas is
-- decided.
@[blueprint "aux:arithimpl-pma-decseq-bxor"
  (statement := /-- \emph{An exclusive or in a decided state.} From $\mathrm{dec}_p(a)$ and
    $\mathrm{dec}_q(b)$ (sizes $t_1,t_2$), for formulas of size $\le M$ and depth $\le e$:
    $\mathrm{dec}_{\neg(p\leftrightarrow q)}(a\oplus b)$ with depth $d\ge e+3$ and size
    $9(t_1+t_2)+200\cdot9^6(M+1)$ (evaluation in a decided state). -/)]
theorem _root_.TC0SubExp.PTK.Derives.parityCons_decSeq_bxor {hyps : Set (Sequent V)}
    {a b : Formula V} {p q : Prop} [Decidable p] [Decidable q] {M e d t₁ t₂ : ℕ}
    (ha : Derives hyps d t₁ (decSeq p a)) (hb : Derives hyps d t₂ (decSeq q b))
    (ba : a.size ≤ M ∧ a.depth ≤ e) (bb : b.size ≤ M ∧ b.depth ≤ e) (hd : e + 3 ≤ d) :
    Derives hyps d (9 * (t₁ + t₂) + 200 * 9 ^ 6 * (M + 1)) (decSeq (¬(p ↔ q)) (bxor a b)) := by
  have table : ∀ x y : Bool,
      (bxor (var 0) (var 1) : Formula (Fin 2)).eval ![x, y] = xor x y := by decide
  have atoms : ∀ v, (![a, b] v).size ≤ M ∧ (![a, b] v).depth ≤ e :=
    bdd_vecCons ba <| bdd_vecCons bb bdd_vecEmpty
  have key := Derives.decSeq_subst_bool ![decide p, decide q] ![a, b] (bxor (var 0) (var 1))
    (t := t₁ + t₂) (N := 9) (k := 3)
    (fun v _ => by
      fin_cases v
      · exact (ha.mono_bounds le_rfl (by omega)).decSeq_congr (by simp)
      · exact (hb.mono_bounds le_rfl (by omega)).decSeq_congr (by simp))
    (fun v _ => atoms v) (by decide) (by omega)
  exact key.decSeq_congr (by
    rw [table]
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq])

/-! #### The arithmetic of the parity -/

-- HINT: [C] a fact about the lowest binary digit. Split on `p` (`by_cases hp : p`, then
-- HINT: `simp only [hp, ↓reduceIte]`, which leaves `v + 1` resp. `v + 0`). Both digits become
-- HINT: statements about remainders modulo `2` by
-- HINT: `Nat.testBit_zero (x : ℕ) : x.testBit 0 = decide (x % 2 = 1)` and
-- HINT: `decide_eq_true_eq : (decide p = true) = p`. In the case `p` the goal says
-- HINT: "`(v + 1) % 2 = 1` iff not (`True` iff `v % 2 = 1`)" (`true_iff (p : Prop) :
-- HINT: (True ↔ p) = p`), in the case `¬p` it says "`(v + 0) % 2 = 1` iff not (`False` iff
-- HINT: `v % 2 = 1`)" (`false_iff (p : Prop) : (False ↔ p) = ¬p`, `not_not : ¬¬a ↔ a`,
-- HINT: `Nat.add_zero`); `omega` knows the remainders modulo the literal `2`.
@[blueprint "aux:arithimpl-pma-parity-testbit"
  (statement := /-- For a number $v$ and a proposition $p$: the lowest binary digit of
    $v+[p]$ is $1$ iff the propositions $p$ and "the lowest binary digit of $v$ is $1$" are
    not equivalent. -/)]
theorem parityCons_testBit_iff (v : ℕ) (p : Prop) [Decidable p] :
    (v + if p then 1 else 0).testBit 0 = true ↔ ¬(p ↔ v.testBit 0 = true) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Nat.testBit_zero, decide_eq_true_eq, true_iff]
    omega
  · simp only [hp, ↓reduceIte, Nat.testBit_zero, decide_eq_true_eq, false_iff, not_not,
      Nat.add_zero]

/-! #### (ii) Sizes and depths -/

-- HINT: [B] same shape as `wblockCount_list_bdd` of `TC0SubExp/ArithImpl/SumLawsCount.lean`:
-- HINT: `theorem wblockCount_list_bdd {X : BitSeq V} {a b : ℕ} {As : List (Formula V)} {M e : ℕ}
-- HINT:   (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e)
-- HINT:   (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) :
-- HINT:   ∀ A ∈ wblock X a b ++ As, A.size ≤ M ∧ A.depth ≤ e` (introduce the formula and its
-- HINT: membership, split the membership into the two parts of the list, apply the hypothesis
-- HINT: of each part). Here the list is `A :: As` and the membership is split by
-- HINT: `List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l`: the head is the formula `A` itself (bounded
-- HINT: by `hA`), and a member of the tail is bounded by `hAs`.
@[blueprint "aux:arithimpl-pma-parity-list-bdd"
  (statement := /-- If $A$ and the formulas of $\mathbf A$ have size $\le M$ and depth
    $\le e$, so have the formulas of the list $A,\mathbf A$. -/)]
theorem parityCons_list_bdd {A : Formula V} {As : List (Formula V)} {M e : ℕ}
    (hA : A.size ≤ M ∧ A.depth ≤ e) (hAs : ∀ A' ∈ As, A'.size ≤ M ∧ A'.depth ≤ e) :
    ∀ A' ∈ A :: As, A'.size ≤ M ∧ A'.depth ≤ e := by
  intro A' hA'
  rcases List.mem_cons.1 hA' with rfl | hA'
  · exact hA
  · exact hAs A' hA'

-- HINT: [B] same shape as `exactCover_thr_bdd` of `TC0SubExp/ArithImpl/SumLawsCount.lean`:
-- HINT: `theorem exactCover_thr_bdd {As : List (Formula V)} {n M e : ℕ}
-- HINT:   (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) (j : ℕ) :
-- HINT:   (thr j As).size ≤ n * M + 1 ∧ (thr j As).depth ≤ e + 1`, proved by rewriting the size
-- HINT: and the depth of the connective and linear arithmetic (`omega`, which knows `max`).
-- HINT: Here the connective is the exclusive or, with (`TC0SubExp/ArithImpl/MulSem.lean`)
-- HINT: `size_bxor (a b : Formula V) : (bxor a b).size = 2 * (a.size + b.size) + 5` and
-- HINT: `depth_bxor (a b : Formula V) : (bxor a b).depth = max a.depth b.depth + 3`; no list is
-- HINT: involved, the bounds of `a` and `b` are the hypotheses. Count: `2 * (M + R) + 5` and
-- HINT: `max e (e + 4) + 3 = e + 7`.
@[blueprint "aux:arithimpl-pma-parity-bxor-bdd"
  (statement := /-- If $a$ has size $\le M$ and depth $\le e$ and $b$ has size $\le R$ and
    depth $\le e+4$, then $a\oplus b$ has size $\le2M+2R+5$ and depth $\le e+7$. -/)]
theorem parityCons_bxor_bdd {a b : Formula V} {M R e : ℕ} (ha : a.size ≤ M ∧ a.depth ≤ e)
    (hb : b.size ≤ R ∧ b.depth ≤ e + 4) :
    (bxor a b).size ≤ 2 * M + 2 * R + 5 ∧ (bxor a b).depth ≤ e + 7 := by
  rw [size_bxor, depth_bxor]
  omega

end ParityCons

/-! #### One state -/

@[blueprint "aux:arithimpl-pma-parity-case"
  (statement := /-- \emph{The parity of one more formula in one state.} There is a constant
    $c$ such that for a formula $A$ and a list $\mathbf A$ of $\ell$ formulas of size $\le M$
    and depth $\le e$, $\ell+2\le m$, a count $v$ and a proposition $p$: if the set
    $\mathcal H$ contains the sequents $\Rightarrow C_v(\mathbf A)$ ("exactly $v$ formulas of
    $\mathbf A$ are true") and $\mathrm{dec}_p(A)$, then the two sequents of
    $\mathrm{tb}_0(A,\mathbf A)\Leftrightarrow A\oplus\mathrm{tb}_0(\mathbf A)$ are derivable
    from $\mathcal H$ with depth $e+12$ and size $c\,((m+1)(M+1))^c$. In this state the list
    $A,\mathbf A$ has exactly $v+[p]$ true formulas, so both sides are decided, with the same
    truth value. -/)]
theorem parityCons_case_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (A : Formula V) (As : List (Formula V)) (v m M e : ℕ) (p : Prop) [Decidable p],
    As.length + 2 ≤ m → A.size ≤ M ∧ A.depth ≤ e → (∀ A' ∈ As, A'.size ≤ M ∧ A'.depth ≤ e) →
    ([] ⟹ [Formula.exact v As]) ∈ hyps → decSeq p A ∈ hyps →
    DerivesEach hyps (e + 12) (c * ((m + 1) * (M + 1)) ^ c)
      (Formula.iffSeqs (tallyBit (A :: As) 0) (bxor A (tallyBit As 0))) := by
  obtain ⟨c₂, h₂⟩ := tallyValLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} H A As v m M e p _ hm hA hAs hE hP =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    /-- Notation: $\mathbf A'=A,\mathbf A$. Both lists have at most $m$ formulas of size
    $\le M$ and depth $\le e$; their tally bits have depth $\le e+4$. -/
    have hℓ : As.length ≤ m := by omega
    have hℓ' : (A :: As).length ≤ m := by
      rw [List.length_cons]
      omega
    have hAA := parityCons_list_bdd hA hAs
    have bL := exactCover_list_bdd hAs hℓ
    have bL' := exactCover_list_bdd hAA hℓ'
    have bE := exactCover_exact_bdd hAs hℓ v
    have bT := tallyVal_tallyBit_bdd hAs hℓ 0
    have bT' := tallyVal_tallyBit_bdd hAA hℓ' 0
    /-- The state: the exact count of $\mathbf A$, hence its two thresholds, and the decided
    formula $A$. -/
    have hEx : Derives H (e + 12) (2 * (m * M) + 4 + 1) ([] ⟹ [Formula.exact v As]) :=
      Derives.hyp_le hE (by seq_arith) (by seq_arith)
    have hF : Derives H (e + 12) (M + 1) (decSeq p A) :=
      Derives.hyp_le hP
        (by
          rw [(size_depth_decSeq p A).2]
          omega)
        (by
          rw [(size_depth_decSeq p A).1]
          omega)
    have hcnt := Derives.count_of_exact hEx bL.1
    /-- The count of $\mathbf A'$: the one copy of the decided formula $A$ adds $[p]$. -/
    have hcnt' := Derives.count_thr_replicate_decSeq A 1 As hF hcnt.1 hcnt.2 (S := m * M)
      (le_trans (Nat.succ_le_succ bL'.2) (by omega)) bL'.1
    /-- The two tally bits are decided by the counts (the tally of a known count at the
    horizon $1$). -/
    have hT : Derives H (e + 12) _ (decSeq (v.testBit 0 = true) (tallyBit As 0)) :=
      Derives.count_of_iff_ofNat
        ((((h₂ As v 1 M e hAs).of_le le_rfl
          (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := 2) (by omega)
          (length_tallyValLaw_hyps As v 1)
          (DerivesEach.cons hcnt.1 (DerivesEach.single hcnt.2))).eqSeqs_bit
            (i := 0) (by omega)) (by omega)
    have hT' : Derives H (e + 12) _
        (decSeq ((v + if p then 1 else 0).testBit 0 = true) (tallyBit (A :: As) 0)) :=
      Derives.count_of_iff_ofNat
        ((((h₂ (A :: As) (v + if p then 1 else 0) 1 M e hAA).of_le le_rfl
          (polyBound_mono (n' := m) (by rw [List.length_cons]; omega) le_rfl)).apply (r := 2)
          (by omega) (length_tallyValLaw_hyps (A :: As) _ 1)
          (DerivesEach.cons hcnt'.1 (DerivesEach.single hcnt'.2))).eqSeqs_bit
            (i := 0) (by omega)) (by omega)
    /-- The exclusive or is decided by evaluation, and the truth values agree (the parity of
    $v+[p]$). -/
    have hX := Derives.parityCons_decSeq_bxor hF hT (M := M + (m * (2 * (m * M) + 4) + 1))
      (e := e + 4) (bdd_mono hA) (bdd_mono bT) (by omega)
    have fin := DerivesEach.iffSeqs_of_decSeq hT' hX (parityCons_testBit_iff v p)
      (M := 2 * M + 2 * (m * (2 * (m * M) + 4) + 1) + 5) (bdd_mono bT')
      (bdd_mono (parityCons_bxor_bdd hA bT))
    exact fin
  case hf => poly_bdd

-- PLAN (carried out). A flat case distinction over the exact count `v ≤ ℓ` of `As`
-- (`DerivesEach.by_cases_range` with the cover `exactCoverLaw_derivable`) and two cases on the
-- formula `A` (`DerivesEach.by_cases_hyp_le`). One state is `parityCons_case_derivesEach`:
-- `Derives.count_of_exact` gives `⟹ thr v As`, `thr (v + 1) As ⟹`;
-- `Derives.count_thr_replicate_decSeq` with the one copy of `A`: the count of `A :: As` is
-- `v + τ`; `tallyValLaw_derivable` (horizon `1`) for both lists: `tallyBit As 0` and
-- `tallyBit (A :: As) 0` are equivalent to the constants `v.testBit 0` and
-- `(v + τ).testBit 0`, i.e. decided (`Derives.count_of_iff_ofNat`); `bxor A (tallyBit As 0)` is
-- decided by evaluation (`Derives.parityCons_decSeq_bxor`); `DerivesEach.iffSeqs_of_decSeq`
-- with `parityCons_testBit_iff`. Depth: the tally bits have depth `e + 4`, the exclusive or
-- `e + 7`; the derivation `e + 8`.
@[blueprint "lem:arith-prod-paritycons-derivable"
  (statement := /-- \emph{The parity of one more sign bit, in PTK:} for a formula $A$ and a
    list $\mathbf A$ of $\ell$ formulas of size $\le M$ and depth $\le e$, the law
    $\vdash\mathrm{tb}_0(A,\mathbf A)\Leftrightarrow A\oplus\mathrm{tb}_0(\mathbf A)$ is
    derivable with depth $e+12$ and size $c\,((\ell+1)(M+1))^c$. -/)]
theorem parityConsLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (A : Formula V)
    (As : List (Formula V)) (M e : ℕ), A.size ≤ M → A.depth ≤ e →
      (∀ A' ∈ As, A'.size ≤ M ∧ A'.depth ≤ e) →
      (parityConsLaw A As).Derivable (e + 12) (c * ((As.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := exactCoverLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := parityCons_case_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} A As M e hA hAd hAs => ?main⟩
  case main =>
    /-- The horizon of the sizes is the length $m=\ell$ of the list. -/
    obtain ⟨m, hm⟩ : ∃ m, m = As.length := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    let H : Set (Sequent V) := {H | H ∈ (parityConsLaw A As).hyps}
    have bE := fun j => exactCover_exact_bdd hAs hm.ge j
    /-- The cover: some count of $\mathbf A$ is exact. -/
    have cover : Derives H (e + 12) (c₁ * ((m + 1) * (M + 1)) ^ c₁)
        ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As) :=
      ((h₁ As M e hAs).apply_nil rfl).head.mono_bounds (by omega)
        (polyBound_mono hm.ge le_rfl)
    /-- The flat case distinction over the exact count $v$ of $\mathbf A$, and the two cases
    of the formula $A$; each state is the lemma above. -/
    have fin : DerivesEach H (e + 12) _
        (Formula.iffSeqs (tallyBit (A :: As) 0) (bxor A (tallyBit As 0))) :=
      DerivesEach.by_cases_range (fun v => Formula.exact v As) cover
        (fun v _ => DerivesEach.by_cases_hyp_le A (M := M)
          (h₂ _ A As v (m + 2) M e True (by omega) ⟨hA, hAd⟩ hAs
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
          (h₂ _ A As v (m + 2) M e False (by omega) ⟨hA, hAd⟩ hAs
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
          ⟨hA, by omega⟩)
        (Nat.succ_pos _) (m := m + 1) (by omega) (fun j _ => (bE j).1)
    exact fin
  case hf => poly_bdd

-- PLAN (carried out). `N := Formula.or x.mags`, `N' := Formula.or (mulI x y).mags`. Case
-- distinction on `N` (`DerivesEach.by_cases_hyp_le`). If `⟹ N`: weakening. If `N ⟹`:
-- `mulPkg_magSeq_zero_of_or`: `magSeq x` has no bits below `B`;
-- `umulZeroLeftLaw_derivable (sumBlock B) B (magSeq x) (magSeq y) (2 B)`: the product
-- `umul B |x| |y|` has no bits below `2 B`; these are the magnitude bits of `mulI x y` by
-- definition (`magSeq_of_lt`; `mulSigned_magSeq_derivesEach` is not needed);
-- `mulPkg_or_mags_zero`: `N' ⟹`; weakening.
-- Depth: `umulZeroLeftLaw` at operands of depth `e + 1` (`e + 43`); `e + 16`.
@[blueprint "lem:arith-prod-mulnzleft-derivable"
  (statement := /-- \emph{A nonzero product has a nonzero first factor, in PTK:} for
    $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, the sequent
    $\bigvee_i\mathsf{Mul}(x,y)_i\Rightarrow\bigvee_ix_i$ is derivable with depth $e+48$ and
    size $c\,((B+1)(M+1))^c$. -/)]
theorem mulNzLeftLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (x y : Interface V B)
    (M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
      (mulNzLeftLaw x y).Derivable (e + 48) (c * ((B + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := umulZeroLeftLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} x y M e hx hy hxd hyd =>
    Law.Derivable.of_le ?core le_rfl (hc B M)⟩
  case core =>
    /-- Notation: $N=\bigvee_ix_i$, $N'=\bigvee_i\mathsf{Mul}(x,y)_i$; the block length is
    $b=b(B)$ with $2^b\le2B+2$. -/
    let H : Set (Sequent V) := {H | H ∈ (mulNzLeftLaw x y).hyps}
    have hb1 := one_le_sumBlock B
    have hb2 := le_two_pow_sumBlock B
    have hb3 := two_pow_sumBlock_le B
    have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
    have hN := size_depth_or_mags x
    have hN' := size_depth_or_mags (mulI x y)
    have bN : (Formula.or x.mags).size ≤ M ∧ (Formula.or x.mags).depth ≤ e + 48 :=
      ⟨by omega, by omega⟩
    /-- Case $\Rightarrow N$: weakening. -/
    have caseT : DerivesEach (insert ([] ⟹ [Formula.or x.mags]) H) (e + 48) _
        [[Formula.or (mulI x y).mags] ⟹ [Formula.or x.mags]] :=
      DerivesEach.single ((Derives.hyp_le (S := [] ⟹ [Formula.or x.mags]) (L := M + 1)
        (Set.mem_insert _ _) (by seq_arith) (by seq_arith)).weaken_le
        (L := mulPkgISize B M + M + 1)
        (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith))
    /-- Case $N\Rightarrow$: every bit of $|x|$ is false, so the unsigned product vanishes
    below $2B$ (zero on the left); these are the magnitude bits of $\mathsf{Mul}(x,y)$, hence
    $N'\Rightarrow$; weakening. -/
    have caseF : DerivesEach (insert ([Formula.or x.mags] ⟹ []) H) (e + 48) _
        [[Formula.or (mulI x y).mags] ⟹ [Formula.or x.mags]] :=
      have nu := derives_zero_of_hyp (hyps := insert ([Formula.or x.mags] ⟹ []) H)
        (Set.mem_insert _ _) bN
      have xz := mulPkg_magSeq_zero_of_or hx hxd (D := e + 48) (by omega) nu 0 B
      have Pz := ((h₁ (sumBlock B) B (magSeq x) (magSeq y) (2 * B) (M + 1) (e + 1) hb1 hb2
          (magSeq_bounded hx hxd B) (magSeq_bounded hy hyd _)).of_le le_rfl
          (polyBound_mono (n' := 5 * B + 2) (by omega) le_rfl)).apply (D := e + 48) (r := B)
          (by omega) (mulAssoc_length_umulZeroLaw_hyps _ _ _ _ _).1 xz
      have N0 := mulPkg_or_mags_zero hu.1 hu.2 (n := 2 * B) le_rfl (D := e + 48) (by omega)
        (DerivesEach.zeroSeqs fun i _ hi => (Pz.zeroSeqs_bit (Nat.zero_le i) hi).zero_congr
          (magSeq_of_lt (mulI x y) hi).symm)
      DerivesEach.single (N0.weaken_le (L := mulPkgISize B M + M + 1) (List.Subset.refl _)
        (List.nil_subset _) (by seq_arith) (by seq_arith))
    have fin := DerivesEach.by_cases_hyp_le (M := M) (Formula.or x.mags) caseT caseF bN
    exact fin
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
