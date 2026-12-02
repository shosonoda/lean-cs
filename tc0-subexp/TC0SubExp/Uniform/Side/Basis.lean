import Architect
import TC0SubExp.Uniform.Side.LinAlg
import TC0SubExp.BlockProduct.Basis

/-!
# Computed prefix bases

The computable replacement of `Classical.choice (BlockProduct.exists_prefixBasis F j)`
(`Certified/Common.lean`, `Certified/TwoLayout.lean`) for a block product over finite types
with enumerations (`FinEnum`): the nested extension of `BlockProduct.exists_extension`, with the
basis selection `basisSel` of `Uniform/Side/LinAlg.lean` in place of the existence lemma
`FractionFree.exists_basis`.

* Level `0`: the basis selection of the single candidate `x = 0` (every reachable vector of
  length `0` is the all-ones vector).
* Level `j + 1` from a basis `B` of level `j`: the candidates are the prefixes
  `mix blk j (B.pre k) x_S`, for `k < r_j` and every sublist `S` of the variables of the block
  `j` (`x_S` is the indicator of `S`): `r_j · 2^{|X_j|}` candidates, the columns of the
  matrices `D_j(a) B_j`.

Main statements: `prefixBasisOf F j : F.PrefixBasis j` (the library's type; the consumers take
any family of prefix bases), `prefixBasisOf_nested` (nestedness as the library states it), and
`prefix_bases_computed` (the conclusion of the library's `prefix_bases` for this family).
-/

namespace TC0SubExp.Uniform.Side

open Finset Matrix BlockProduct Layout

variable {X : Type*} {L : ℕ} {blk : X → Fin L} {ι : Type*}

/-! ## Candidates -/

@[blueprint "uni:side-block-vars"
  (statement := /-- The variables of the block $j$, in the order of the enumeration of $X$. -/)]
def blockVars [FinEnum X] (blk : X → Fin L) (j : ℕ) : List X :=
  (FinEnum.toList X).filter fun v => (blk v : ℕ) = j

@[blueprint "uni:side-set-asg"
  (statement := /-- The assignment $x_S$ that is $1$ exactly on the elements of a list
    $S$. -/)]
def setAsg [DecidableEq X] (S : List X) : X → Bool := fun v => decide (v ∈ S)

@[blueprint "uni:side-ext-cands"
  (statement := /-- The candidates of the extension of prefixes $p_0,\dots,p_{r-1}$ of length
    $j$: the prefixes $(p_{k,<j},(x_S)_{\ge j})$ for $k<r$ and every sublist $S$ of the
    variables of the block $j$. -/)]
def extCands [FinEnum X] (blk : X → Fin L) (j : ℕ) {r : ℕ} (pre : Fin r → X → Bool) :
    List (X → Bool) :=
  (List.finRange r).flatMap fun k =>
    (blockVars blk j).sublists.map fun S => mix blk j (pre k) (setAsg S)

@[blueprint "uni:side-mem-ext-cands"
  (statement := /-- Every candidate of the extension is of the form
    $(p_{k,<j},x_{\ge j})$. -/)]
theorem exists_of_mem_extCands [FinEnum X] (j : ℕ) {r : ℕ} (pre : Fin r → X → Bool)
    {y : X → Bool} (hy : y ∈ extCands blk j pre) :
    ∃ (k : Fin r) (x : X → Bool), y = mix blk j (pre k) x := by
  simp only [extCands, List.mem_flatMap, List.mem_map] at hy
  obtain ⟨k, -, S, -, rfl⟩ := hy
  exact ⟨k, setAsg S, rfl⟩

@[blueprint "uni:side-ext-cands-complete"
  (statement := /-- For every prefix $p$ of the list and every assignment $x$ there is a
    candidate $y$ with $v_{j+1}(y)=v_{j+1}(p_{<j},x_{\ge j})$: take $S$ the variables of the
    block $j$ on which $x$ is $1$. -/)]
theorem exists_mem_extCands [FinEnum X] (F : BlockProduct blk ι) (j : ℕ) {r : ℕ}
    (pre : Fin r → X → Bool) (k : Fin r) (x : X → Bool) :
    ∃ y ∈ extCands blk j pre, F.vec (j + 1) y = F.vec (j + 1) (mix blk j (pre k) x) := by
  set S := (blockVars blk j).filter fun v => x v
  refine ⟨mix blk j (pre k) (setAsg S), ?_, ?_⟩
  · simp only [extCands, List.mem_flatMap, List.mem_map]
    exact ⟨k, List.mem_finRange k, S, List.mem_sublists.mpr List.filter_sublist, rfl⟩
  · have hd : F.diag j (setAsg S) = F.diag j x := F.diag_congr fun v hv => by
      simp [setAsg, S, blockVars, FinEnum.mem_toList, hv]
    funext i
    rw [F.vec_succ_mix, F.vec_succ_mix, hd]

/-! ## A prefix basis from a complete list of candidates -/

@[blueprint "uni:side-basis-of-cands"
  (statement := /-- Given a list of prefixes $y_0,\dots,y_{c-1}$ whose vectors $v_j(y_a)$ span
    every reachable vector of length $j$ over $\mathbb Q$: the prefix basis formed by the basis
    selection of the family $(v_j(y_a))_a$. -/)]
def basisOfCands [FinEnum ι] (F : BlockProduct blk ι) (j : ℕ) (cands : List (X → Bool))
    (hc : ∀ x : X → Bool, (fun i => (F.vec j x i : ℚ)) ∈ Submodule.span ℚ
      (Set.range fun (a : Fin cands.length) (i : ι) => (F.vec j cands[a] i : ℚ))) :
    F.PrefixBasis j :=
  let bs := basisSelEnum fun (a : Fin cands.length) => F.vec j cands[a]
  { rank := bs.rank
    pre := fun h => cands[bs.sel h]
    row := bs.row
    det_ne_zero := bs.det_ne_zero
    mem_span := fun x => by
      refine Submodule.span_le.mpr ?_ (hc x)
      rintro _ ⟨a, rfl⟩
      exact bs.mem_span a }

@[blueprint "uni:side-basis-of-cands-pre"
  (statement := /-- The basis prefixes of \texttt{basisOfCands} are candidates. -/)]
theorem basisOfCands_pre_mem [FinEnum ι] (F : BlockProduct blk ι) (j : ℕ)
    (cands : List (X → Bool)) (hc) (h : Fin (basisOfCands F j cands hc).rank) :
    (basisOfCands F j cands hc).pre h ∈ cands :=
  List.getElem_mem _

/-! ## The levels -/

@[blueprint "uni:side-basis-zero"
  (statement := /-- The prefix basis of length $0$: the basis selection of the single
    candidate $x=0$. -/)]
def basisZero [FinEnum ι] (F : BlockProduct blk ι) : F.PrefixBasis 0 :=
  basisOfCands F 0 [fun _ => false] fun _ =>
    Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩

@[blueprint "uni:side-ext-cands-span"
  (statement := /-- The vectors $v_{j+1}(y)$ of the candidates of the extension of a prefix
    basis of length $j$ span every reachable vector of length $j+1$ over $\mathbb Q$:
    $v_{j+1}(x)=D_j(x)v_j(x)$ and $v_j(x)=\sum_kc_kv_j(p_k)$, so
    $v_{j+1}(x)=\sum_kc_kv_{j+1}(p_{k,<j},x_{\ge j})$. -/)]
theorem extCands_span [FinEnum X] (F : BlockProduct blk ι) {j : ℕ} (B : F.PrefixBasis j)
    (x : X → Bool) : (fun i => (F.vec (j + 1) x i : ℚ)) ∈ Submodule.span ℚ
      (Set.range fun (a : Fin (extCands blk j B.pre).length) (i : ι) =>
        (F.vec (j + 1) (extCands blk j B.pre)[a] i : ℚ)) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (B.mem_span x)
  have hx : (fun i => (F.vec (j + 1) x i : ℚ))
      = ∑ k, c k • fun i => (F.vec (j + 1) (mix blk j (B.pre k) x) i : ℚ) := by
    funext i
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢
    rw [F.vec_succ, Int.cast_mul, ← hci, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [F.vec_succ_mix, Int.cast_mul]
    ring
  rw [hx]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  obtain ⟨y, hy, hyv⟩ := exists_mem_extCands F j B.pre k x
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hy
  refine Submodule.subset_span ⟨⟨a, ha⟩, ?_⟩
  funext i
  simp only
  rw [← hyv]
  rfl

@[blueprint "uni:side-extend-basis"
  (statement := /-- \textbf{Extension of a prefix basis, computed.} From a prefix basis of
    length $j$: the basis selection of the candidates $(p_{j,k,<j},(x_S)_{\ge j})$. -/)]
def extendBasis [FinEnum X] [FinEnum ι] {F : BlockProduct blk ι} {j : ℕ}
    (B : F.PrefixBasis j) : F.PrefixBasis (j + 1) :=
  basisOfCands F (j + 1) (extCands blk j B.pre) (extCands_span F B)

@[blueprint "uni:side-extend-basis-pre"
  (statement := /-- Every basis prefix of the extension extends a basis prefix of $B$:
    $p_{j+1,h}=(p_{j,k,<j},x_{\ge j})$ for some $k$ and $x$ (the conclusion of
    \texttt{exists\_extension}). -/)]
theorem extendBasis_pre [FinEnum X] [FinEnum ι] {F : BlockProduct blk ι} {j : ℕ}
    (B : F.PrefixBasis j) (h : Fin (extendBasis B).rank) :
    ∃ (k : Fin B.rank) (x : X → Bool), (extendBasis B).pre h = mix blk j (B.pre k) x :=
  exists_of_mem_extCands j B.pre (basisOfCands_pre_mem F (j + 1) _ _ h)

@[blueprint "uni:side-prefix-basis-of"
  (statement := /-- \textbf{The computed prefix bases.} For a block-product representation
    over finite types with enumerations: $B_0$ is the basis of length $0$ and
    $B_{j+1}$ the computed extension of $B_j$. -/)]
def prefixBasisOf [FinEnum X] [FinEnum ι] (F : BlockProduct blk ι) : (j : ℕ) → F.PrefixBasis j
  | 0 => basisZero F
  | j + 1 => extendBasis (prefixBasisOf F j)

@[blueprint "uni:side-prefix-basis-of-nested"
  (statement := /-- The computed prefix bases are nested. -/)]
theorem prefixBasisOf_nested [FinEnum X] [FinEnum ι] (F : BlockProduct blk ι) :
    F.Nested (prefixBasisOf F) :=
  fun j h => extendBasis_pre (prefixBasisOf F j) h

@[blueprint "uni:side-prefix-bases-computed"
  (statement := /-- \textbf{Lemma \texttt{lem:basis}, semantic part, for the computed family.}
    The conclusion of \texttt{prefix\_bases} holds for the family $B_j=\mathrm{prefixBasisOf}
    (F,j)$. -/)]
theorem prefix_bases_computed [Fintype ι] [FinEnum X] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) :
    let B := prefixBasisOf F
    F.Nested B ∧ ∀ j : ℕ,
      (B j).rank ≤ Fintype.card ι ∧
      LinearIndependent ℚ (fun (h : Fin (B j).rank) (i : ι) => (F.vec j ((B j).pre h) i : ℚ)) ∧
      Submodule.span ℚ
          (Set.range fun (h : Fin (B j).rank) (i : ι) => (F.vec j ((B j).pre h) i : ℚ))
        = Submodule.span ℚ (Set.range fun (x : X → Bool) (i : ι) => (F.vec j x i : ℚ)) ∧
      (B j).den ≠ 0 ∧
      (B j).inv * (B j).mat = (B j).den • (1 : Matrix (Fin (B j).rank) (Fin (B j).rank) ℤ) ∧
      (∀ x : X → Bool, (B j).den • F.vec j x = (B j).mat *ᵥ ((B j).inv *ᵥ F.vec j x)) ∧
      (∀ x : X → Bool, (B (j + 1)).den • (Matrix.diagonal (F.diag j x) * (B j).mat)
        = (B (j + 1)).mat
          * ((B (j + 1)).inv * (Matrix.diagonal (F.diag j x) * (B j).mat))) ∧
      ∀ T : ℤ, F.TabBound T →
        |(B j).den| ≤ (B j).rank.factorial * (T ^ min j L) ^ (B j).rank ∧
        ∀ (h : Fin (B j).rank) (i : ι),
          |(B j).inv h i| ≤ ((B j).rank - 1).factorial * (T ^ min j L) ^ ((B j).rank - 1) := by
  intro B
  /-- Step: nestedness by construction; every other item holds for every prefix basis. -/
  refine ⟨prefixBasisOf_nested F, fun j => ⟨(B j).rank_le_card, (B j).linearIndependent,
    (B j).span_eq, (B j).den_ne_zero, (B j).inv_mul_mat, (B j).den_smul_vec,
    fun x => (B j).step (B (j + 1)) x,
    fun T hT => ⟨(B j).abs_den_le hT, fun h i => (B j).abs_inv_le hT h i⟩⟩⟩

end TC0SubExp.Uniform.Side
