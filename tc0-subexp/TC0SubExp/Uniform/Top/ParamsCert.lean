import TC0SubExp.Uniform.Side.FoldTools
import TC0SubExp.Uniform.Top.Params

/-!
# The certificate of `alphaN`

`alphaN p ℓ` (`Top/Params.lean`) is the least `a ∈ [2, L + 2]` with `L ≤ a ^ min (p + 1) L`,
where `L = ℓ * muN ℓ`. The test needs a power with a variable base; it is computed capped,
`L ≤ min L (a ^ e)`, by the capped power `PolyTime.minPow` of `Side/FoldTools.lean` (a capped
iteration, i.e. a fold with a numeric state below `L`).

The exponent `p` of the top level is `2 ^ (k₀ - 2)`, too large for unary; `alphaN` depends on
`p` only through `min L p` (`alphaN_eq_search`, using `min (p + 1) L = min L (min L p + 1)`),
so the certificate takes the **capped exponent** `min (ℓ x * muN (ℓ x)) (p x)` as its
hypothesis (`alphaN_polyTime_of_cap`). For `p = 2 ^ k` it is supplied by the capped power of
two of the model (`alphaN_two_pow_polyTime`).

## Junk values

`headOr 2` is the `getD 2` of `alphaN`: its default is the value of an empty search, which does
not happen (`Params.lean`); `alphaN_eq_search` is an identity of functions, for all `p`, `ℓ`.
-/

namespace TC0SubExp

open FoldTools

/-- The candidates `a ∈ [2, L + 2]` that pass the capped test `L ≤ min L (a ^ e)`. -/
@[blueprint "uni:params-alpha-search"
  (statement := /-- The list of the $a\in[2,L+2]$, in increasing order, with
    $L\le\min(L,a^e)$. -/)]
def alphaSearch (e L : ℕ) : List ℕ :=
  ((List.range (L + 1)).map (· + 2)).filter fun a => decide (L ≤ min L (a ^ e))

/-- The first element of a list of numbers, `d` for the empty list. -/
@[blueprint "uni:params-head-or"
  (statement := /-- The first element of a list of numbers, $d$ for the empty list. -/)]
def headOr (d : ℕ) : List ℕ → ℕ
  | [] => d
  | a :: _ => a

@[blueprint "uni:params-alpha-n-eq-search"
  (statement := /-- For all $p,\ell$, with $L=\ell\mu^{\mathbb N}(\ell)$: $\alpha^{\mathbb
    N}(p,\ell)$ is the first element of the search with the exponent
    $\min(L,\min(L,p)+1)$ (and $2$ if the search is empty). -/)]
theorem alphaN_eq_search (p ℓ : ℕ) :
    alphaN p ℓ = headOr 2 (alphaSearch (min (ℓ * muN ℓ) (min (ℓ * muN ℓ) p + 1)) (ℓ * muN ℓ)) := by
  unfold alphaN alphaSearch
  rw [← List.head?_filter]
  set L := ℓ * muN ℓ
  have he : min (p + 1) L = min L (min L p + 1) := by omega
  have hf : ∀ a : ℕ, decide (L ≤ a ^ min (p + 1) L) =
      decide (L ≤ min L (a ^ min L (min L p + 1))) := fun a => by
    rw [he]; simp
  rw [List.filter_congr fun a _ => hf a]
  cases ((List.range (L + 1)).map (· + 2)).filter
    (fun a => decide (L ≤ min L (a ^ min L (min L p + 1)))) <;> rfl

section

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α : Type} [HasCode α]

omit [PolyTimeBoundedFold] in
/-- `muN` of a polynomial-time number (`fun_prop` form of `muN_polyTime`). -/
@[fun_prop, blueprint "uni:params-mu-n-poly-time-fn"
  (statement := /-- $x\mapsto\mu^{\mathbb N}(\ell(x))$ is polynomial-time for a polynomial-time
    $\ell$ (in unary). -/)]
theorem PolyTime.muN' {ℓ : α → ℕ} (hℓ : PolyTime ℓ) : PolyTime fun x => muN (ℓ x) :=
  PolyTime.comp muN_polyTime hℓ

/-- The capped search (`fun_prop`). -/
@[fun_prop, blueprint "uni:params-alpha-search-poly-time"
  (statement := /-- In a model with bounded folds, $x\mapsto\mathrm{alphaSearch}(e(x),L(x))$ is
    polynomial-time if $e$ and $L$ are (in unary). -/)]
theorem alphaSearch_polyTime {e L : α → ℕ} (he : PolyTime e) (hL : PolyTime L) :
    PolyTime fun x => alphaSearch (e x) (L x) := by
  unfold alphaSearch
  fun_prop

/-- **Certificate of `alphaN` with the capped exponent** (explicit call): the hypothesis is the
certificate of `min (ℓ x * muN (ℓ x)) (p x)`. -/
@[blueprint "uni:params-alpha-n-poly-time-cap"
  (statement := /-- In a model with bounded folds: if $\ell(x)$ and
    $\min(\ell(x)\mu^{\mathbb N}(\ell(x)),p(x))$ are polynomial-time (in unary), then so is
    $x\mapsto\alpha^{\mathbb N}(p(x),\ell(x))$. -/)]
theorem alphaN_polyTime_of_cap {p ℓ : α → ℕ} (hℓ : PolyTime ℓ)
    (hp : PolyTime fun x => min (ℓ x * muN (ℓ x)) (p x)) :
    PolyTime fun x => alphaN (p x) (ℓ x) := by
  have hL : PolyTime fun x => ℓ x * muN (ℓ x) :=
    ArithImpl.SumLawsCountCert.mul_polyTime hℓ (PolyTime.comp muN_polyTime hℓ)
  have hS := alphaSearch_polyTime
    (e := fun x => min (ℓ x * muN (ℓ x)) (min (ℓ x * muN (ℓ x)) (p x) + 1)) (by fun_prop) hL
  have h := PolyTime.listCases (F := fun (_ : α) l => headOr 2 l) (d := fun _ => 2)
    (f := fun _ a _ => a) (fun _ => rfl) (fun _ _ _ => rfl) hS (by fun_prop) (by fun_prop)
  exact h.congr fun x => (alphaN_eq_search _ _).symm

/-- **Certificate of `alphaN` with the exponent a power of two** (explicit call): the form of
the top level, `p = 2 ^ k` with `k` in unary. -/
@[blueprint "uni:params-alpha-n-two-pow-poly-time"
  (statement := /-- In a model with bounded folds: if $k(x)$ and $\ell(x)$ are polynomial-time
    (in unary), then so is $x\mapsto\alpha^{\mathbb N}(2^{k(x)},\ell(x))$. -/)]
theorem alphaN_two_pow_polyTime {k ℓ : α → ℕ} (hk : PolyTime k) (hℓ : PolyTime ℓ) :
    PolyTime fun x => alphaN (2 ^ k x) (ℓ x) := by
  have hL : PolyTime fun x => ℓ x * muN (ℓ x) :=
    ArithImpl.SumLawsCountCert.mul_polyTime hℓ (PolyTime.comp muN_polyTime hℓ)
  exact alphaN_polyTime_of_cap hℓ (PolyTime.minPow2 hL hk)

/-- **Certificate of `alphaN` in unary** (both arguments in unary). -/
@[blueprint "uni:params-alpha-n-poly-time"
  (statement := /-- In a model with bounded folds, $(p,\ell)\mapsto\alpha^{\mathbb N}(p,\ell)$ is
    polynomial-time (both in unary). -/)]
theorem alphaN_polyTime : PolyTime fun q : ℕ × ℕ => alphaN q.1 q.2 := by
  have hL : PolyTime fun q : ℕ × ℕ => q.2 * muN q.2 :=
    ArithImpl.SumLawsCountCert.mul_polyTime (by fun_prop)
      (PolyTime.comp muN_polyTime (by fun_prop))
  exact alphaN_polyTime_of_cap (p := fun q : ℕ × ℕ => q.1) (ℓ := fun q => q.2) (by fun_prop)
    (by fun_prop)

/-- **Certificate of `denseAlpha`** with the capped exponent (through
`denseAlpha_eq_alphaN`). -/
@[blueprint "uni:params-dense-alpha-poly-time-cap"
  (statement := /-- In a model with bounded folds: if $\ell(x)$ and
    $\min(\ell(x)\mu(\ell(x)),p(x))$ are polynomial-time (in unary), then so is
    $x\mapsto\alpha(p(x),\ell(x))$. -/)]
theorem denseAlpha_polyTime_of_cap {p ℓ : α → ℕ} (hℓ : PolyTime ℓ)
    (hp : PolyTime fun x => min (ℓ x * muN (ℓ x)) (p x)) :
    PolyTime fun x => Sparsification.denseAlpha (p x) (ℓ x) :=
  (alphaN_polyTime_of_cap hℓ hp).congr fun _ => (denseAlpha_eq_alphaN _ _).symm

end

end TC0SubExp
