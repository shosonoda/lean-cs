import TC0SubExp.Uniform.Side.PermList
import TC0SubExp.Uniform.Side.Budget

/-!
# The certificate of the tagged coefficients (one pass over the permutations)

The coefficients `A_β(x, y) = [t^k z^α] det M(t, z)` of the tagged determinant of one orbit
(`Kernel.tagCoeff`, computed by `tagCoeffC` of `PolyDet.lean`) as a **table**, computed in one
pass over the permutations of the positions, and its certificate of polynomial time relative to
a pad.

* **First-order data.** The positions of the cube are the indices `a < 2^D`, the position of
  `a` being the set of its binary digits (`posOf`). An input is a tuple
  `(D, xs, ys, K, E) : DetIn`: the labels as lists of Booleans indexed by positions, the
  largest degree `K` in `t`, and the table `E` of the coefficient lists of the entry
  polynomials `e_m(t)` (`entryTab D` on a well-formed input). The number of positions is the
  length of `xs`, so every bound of the computation is a bound in the input.
* **One pass.** The permutations are the decoded codes of `PermList.lean`, produced by the
  odometer over a unary pad. A permutation `σ` contributes, if the labels match along it, the
  coefficient list of `sgn σ · ∏_p e_{|σ p △ p|}(t)` (truncated at degree `K`) at the key
  `α(σ)` (the exponent of `z`); the table `detTable` is an association list from keys to
  coefficient lists, read by `lookupV`. A stop flag ends the pass after the last code.
* `detTable_eq`: if the pad is at least `(2^D)!`, the entry of the table at `(k, α)` is
  `tagCoeff D x y (k, α)`, for every `k ≤ K` and every `α` (a regrouping of the Leibniz sum);
  `detTable_eq_of_block`: the pad `2^b` of the network level suffices.
* `natAbs_coeffL_prodTrunc_le`, `natAbs_coeffL_vecC_le`, `tabInv_foldl`: the norm lemma (every
  intermediate integer is at most `j · ((K+1) A)^n` after `j` codes, `A` a bound of the entries
  of `E`), and `detTable_prefix_codeLen_le`, its form in words.
* `prodTrunc_polyTime`, `detTable_polyTime`, `detCoeff_polyTime`: the table (and a coefficient
  read from it) is polynomial-time in `(input, pad)`, on every input and every pad (a short pad
  gives a truncated table, which no statement uses).
-/

namespace TC0SubExp.Uniform.Side

open Kernel PermList

/-! ## Positions as numbers -/

/-- The position of the number `a`: the set of its binary digits below `D`. -/
@[blueprint "uni:pdc-pos-of"
  (statement := /-- The position $p_a\subseteq[D]$ of a number $a$: the set of the indices of
    its binary digits equal to $1$, below $D$. -/)]
def posOf (D a : ℕ) : Pos D := Finset.univ.filter fun s : Fin D => a.testBit s

@[blueprint "uni:pdc-pos-of-inj"
  (statement := /-- The map $a\mapsto p_a$ is injective on $[0,2^D)$. -/)]
theorem posOf_inj {D a b : ℕ} (ha : a < 2 ^ D) (hb : b < 2 ^ D) (h : posOf D a = posOf D b) :
    a = b := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < D
  · have := congrArg (fun S : Pos D => (⟨k, hk⟩ : Fin D) ∈ S) h
    simpa [posOf] using this
  · have hD : 2 ^ D ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

@[blueprint "uni:pdc-card-pos"
  (statement := /-- There are $2^D$ positions. -/)]
theorem card_pos_two_pow (D : ℕ) : Fintype.card (Pos D) = 2 ^ D := by
  rw [Fintype.card_finset, Fintype.card_fin]

/-- The two positions of `a` and `b` differ at the direction `s`. -/
@[blueprint "uni:pdc-bit-diff"
  (statement := /-- The binary digits of index $s$ of $a$ and $b$ differ. -/)]
def bitDiff (a b s : ℕ) : Bool := !decide (a.testBit s = b.testBit s)

@[blueprint "uni:pdc-mem-symm-diff-pos-of"
  (statement := /-- $s\in p_a\triangle p_b$ iff the digits of index $s$ of $a$ and $b$
    differ. -/)]
theorem mem_symmDiff_posOf (D a b : ℕ) (s : Fin D) :
    s ∈ symmDiff (posOf D a) (posOf D b) ↔ bitDiff a b s = true := by
  simp only [Finset.mem_symmDiff, posOf, Finset.mem_filter, Finset.mem_univ, true_and, bitDiff,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  cases a.testBit s <;> cases b.testBit s <;> simp

/-- The number of directions in which `a` and `b` differ (below `D`). -/
@[blueprint "uni:pdc-popc"
  (statement := /-- The number of indices $s<D$ at which the binary digits of $a$ and $b$
    differ. -/)]
def popc (D a b : ℕ) : ℕ := ((List.range D).map fun s => if bitDiff a b s then 1 else 0).sum

@[blueprint "uni:pdc-sum-fin-eq-list"
  (statement := /-- A sum over $\mathrm{Fin}\,D$ of a function of the value is the sum of the list
    over $0,\dots,D-1$. -/)]
theorem sum_fin_eq_list {M : Type*} [AddCommMonoid M] (D : ℕ) (g : ℕ → M) :
    ∑ s : Fin D, g s = ((List.range D).map g).sum := by
  rw [Fin.sum_univ_eq_sum_range g D, sum_range_eq_list]

@[blueprint "uni:pdc-card-symm-diff-pos-of"
  (statement := /-- $|p_a\triangle p_b|$ is the number of directions $s<D$ in which $a$ and $b$
    differ. -/)]
theorem card_symmDiff_posOf (D a b : ℕ) :
    (symmDiff (posOf D a) (posOf D b)).card = popc D a b := by
  rw [popc, ← sum_fin_eq_list D (fun s => if bitDiff a b s then 1 else 0)]
  simp_rw [← mem_symmDiff_posOf]
  rw [Finset.sum_boole]
  simp

@[blueprint "uni:pdc-popc-le"
  (statement := /-- At most $D$ directions differ. -/)]
theorem popc_le (D a b : ℕ) : popc D a b ≤ D := by
  have := List.sum_le_length_nsmul ((List.range D).map fun s => if bitDiff a b s then 1 else 0) 1
    fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
      split_ifs <;> omega
  simpa [popc] using this

/-- The list of the positions in the order of their numbers. -/
@[blueprint "uni:pdc-pos-list"
  (statement := /-- The list $(p_0,\dots,p_{2^D-1})$ of the positions. -/)]
def posListN (D : ℕ) : List (Pos D) := (List.range (2 ^ D)).map (posOf D)

@[blueprint "uni:pdc-pos-list-enum"
  (statement := /-- The list $(p_0,\dots,p_{2^D-1})$ enumerates the positions. -/)]
theorem isEnum_posListN (D : ℕ) : IsEnum (posListN D) := by
  have hnd : (posListN D).Nodup := List.Nodup.map_on (fun a ha b hb h =>
    posOf_inj (List.mem_range.1 ha) (List.mem_range.1 hb) h) List.nodup_range
  refine ⟨hnd, fun p => ?_⟩
  have : (posListN D).toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup hnd, posListN, List.length_map, List.length_range,
      card_pos_two_pow]
  rw [← List.mem_toFinset, this]
  exact Finset.mem_univ p

@[blueprint "uni:pdc-pos-labels"
  (statement := /-- The labels $x$ as the list $(x_{p_0},\dots,x_{p_{2^D-1}})$. -/)]
def posLabels (D : ℕ) (x : Pos D → Bool) : List Bool :=
  (List.range (2 ^ D)).map fun a => x (posOf D a)

@[blueprint "uni:pdc-entry-tab"
  (statement := /-- The table of the coefficient lists of the entry polynomials
    $e_0(t),\dots,e_D(t)$. -/)]
def entryTab (D : ℕ) : List (List ℤ) := (List.range (D + 1)).map (entryList D)

/-! ## Truncated products -/

@[blueprint "uni:pdc-coeff-l-mul-trunc-eq"
  (statement := /-- For $n\le k$ the $n$-th coefficient of the truncated product is
    $\sum_{i\le n}a_ib_{n-i}$. -/)]
theorem coeffL_mulTrunc_eq {k n : ℕ} (hn : n ≤ k) (a b : List ℤ) :
    coeffL (mulTrunc k a b) n =
      ((List.range (n + 1)).map fun i => coeffL a i * coeffL b (n - i)).sum := by
  rw [mulTrunc, coeffL, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
    List.getElem_range]

@[blueprint "uni:pdc-coeff-l-prod-trunc-mono"
  (statement := /-- The coefficients up to degree $k$ of a product truncated at degree $K\ge k$
    are those of the product truncated at degree $k$. -/)]
theorem coeffL_prodTrunc_mono {k K : ℕ} (hk : k ≤ K) :
    ∀ (l : List (List ℤ)) (n : ℕ), n ≤ k → coeffL (prodTrunc K l) n = coeffL (prodTrunc k l) n
  | [], _, _ => rfl
  | a :: l, n, hn => by
    simp only [prodTrunc, List.foldr_cons] at *
    rw [coeffL_mulTrunc_eq (hn.trans hk), coeffL_mulTrunc_eq hn]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    rw [List.mem_range] at hi
    rw [show (List.foldr (mulTrunc K) [1] l) = prodTrunc K l from rfl,
      show (List.foldr (mulTrunc k) [1] l) = prodTrunc k l from rfl,
      coeffL_prodTrunc_mono hk l (n - i) (by omega)]

@[blueprint "uni:pdc-coeff-l-map-mul"
  (statement := /-- Multiplying the coefficient list by $s$ multiplies every coefficient by
    $s$. -/)]
theorem coeffL_map_mul (s : ℤ) (l : List ℤ) (n : ℕ) :
    coeffL (l.map (s * ·)) n = s * coeffL l n := by
  rw [coeffL, coeffL, show (0 : ℤ) = s * 0 by ring, List.getD_map, mul_zero]

/-! ## The Leibniz term does not depend on the enumeration -/

@[blueprint "uni:pdc-leibniz-term-congr"
  (statement := /-- The contribution of a permutation to the Leibniz expansion is the same for
    any two enumerations of the index type. -/)]
theorem leibnizTerm_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {l l' : List ι}
    (hl : IsEnum l) (hl' : IsEnum l') (D : ℕ) (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D))
    (m : ι → ι → ℕ) (k : ℕ) (α : Fin D → ℕ) (σ : Equiv.Perm ι) :
    leibnizTerm D l ok T m k α σ = leibnizTerm D l' ok T m k α σ := by
  have hall : (l.all fun i => ok (σ i) i) = (l'.all fun i => ok (σ i) i) := by
    rw [Bool.eq_iff_iff]
    simp [List.all_eq_true, hl.2, hl'.2]
  have hexp : tagExp l T σ = tagExp l' T σ := by
    funext s
    simp only [tagExp]
    rw [← hl.sum_eq, ← hl'.sum_eq]
  have hP : ∀ i, ∀ n ≤ k, coeffL ((fun i => entryList D (m (σ i) i)) i) n =
      ((fun i => entryPoly D (m (σ i) i)) i).coeff n := fun i n _ => coeffL_entryList D _ n
  have hc : coeffL (prodTrunc k (l.map fun i => entryList D (m (σ i) i))) k =
      coeffL (prodTrunc k (l'.map fun i => entryList D (m (σ i) i))) k := by
    rw [coeffL_prodTrunc k _ _ hP l k le_rfl, coeffL_prodTrunc k _ _ hP l' k le_rfl,
      ← hl.prod_eq, ← hl'.prod_eq]
  simp only [leibnizTerm, hall, hexp, hc]

/-! ## The contribution of a code -/

/-- The input of the table: `(D, xs, ys, K, E)`. -/
@[blueprint "uni:pdc-det-in"
  (statement := /-- The first-order input of the table: $(D,\mathit{xs},\mathit{ys},K,E)$, the
    number of directions, the row and column labels indexed by positions, the largest degree
    in $t$, and the coefficient lists of the entry polynomials. -/)]
abbrev DetIn : Type := ℕ × List Bool × List Bool × ℕ × List (List ℤ)

/-- The well-formed input of an orbit with labels `x`, `y`. -/
@[blueprint "uni:pdc-det-in-of"
  (statement := /-- The input of the orbit with $D$ directions and labels $x,y$, up to the degree
    $K$: $(D,(x_{p_a})_a,(y_{p_a})_a,K,\mathrm{entryTab}(D))$. -/)]
def detIn (D : ℕ) (x y : Pos D → Bool) (K : ℕ) : DetIn :=
  (D, posLabels D x, posLabels D y, K, entryTab D)

/-- The labels match along the permutation of the code. -/
@[blueprint "uni:pdc-ok-c"
  (statement := /-- The labels match along the permutation $\sigma$ of the code $c$:
    $x_{\sigma(a)}=y_a$ for every position $a$. -/)]
def okC (xs ys : List Bool) (c : List ℕ) : Bool :=
  (List.range xs.length).all fun j => decide (xs.getD (decN 0 c j) false = ys.getD j false)

/-- The exponent of `z` of the term of the permutation of the code. -/
@[blueprint "uni:pdc-key-c"
  (statement := /-- The exponent $\alpha(\sigma)$ of $z$ of the term of the permutation $\sigma$
    of the code $c$: for every direction $s<D$, the number of positions $a<n$ with
    $s\in p_{\sigma(a)}\triangle p_a$. -/)]
def keyC (D n : ℕ) (c : List ℕ) : List ℕ :=
  (List.range D).map fun s =>
    ((List.range n).map fun j => if bitDiff (decN 0 c j) j s then 1 else 0).sum

/-- The coefficient list of the term of the permutation of the code. -/
@[blueprint "uni:pdc-vec-c"
  (statement := /-- The coefficient list of the term of the permutation $\sigma$ of the code $c$:
    $\operatorname{sgn}(c)\prod_{a<n}e_{|p_{\sigma(a)}\triangle p_a|}(t)$, truncated at degree
    $K$, the entry polynomials read from $E$. -/)]
def vecC (D n K : ℕ) (E : List (List ℤ)) (c : List ℕ) : List ℤ :=
  (prodTrunc K ((List.range n).map fun j => E.getD (popc D (decN 0 c j) j) [])).map
    (sgnCode c * ·)

@[blueprint "uni:pdc-of-fn-eq-map-range"
  (statement := /-- $(g(0),\dots,g(D-1))$ as a function on $\mathrm{Fin}\,D$ and as a map over
    the range. -/)]
theorem ofFn_eq_map_range {β : Type*} (D : ℕ) (g : ℕ → β) :
    List.ofFn (fun s : Fin D => g s) = (List.range D).map g := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

@[blueprint "uni:pdc-get-d-pos-labels"
  (statement := /-- The label list at a position $a<2^D$ is the label of $p_a$. -/)]
theorem getD_posLabels (D : ℕ) (x : Pos D → Bool) {a : ℕ} (ha : a < 2 ^ D) :
    (posLabels D x).getD a false = x (posOf D a) := by
  rw [posLabels, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map,
    List.getElem_range]

@[blueprint "uni:pdc-get-d-entry-tab"
  (statement := /-- The entry table at $m\le D$ is the coefficient list of $e_m(t)$. -/)]
theorem getD_entryTab (D : ℕ) {m : ℕ} (hm : m ≤ D) : (entryTab D).getD m [] = entryList D m := by
  rw [entryTab, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

@[blueprint "uni:pdc-leibniz-term-dec"
  (statement := /-- \textbf{The contribution of a code.} For a code $c$ of length $2^D$, the
    term of the permutation decoded from $c$ in the Leibniz expansion of the tagged coefficient
    of index $(k,\alpha)$, $k\le K$, is the $k$-th coefficient of the coefficient list of $c$ if
    the labels match along $c$ and the key of $c$ is $\alpha$, and $0$ otherwise. -/)]
theorem leibnizTerm_decPerm (D : ℕ) (x y : Pos D → Bool) {K k : ℕ} (hk : k ≤ K)
    (α : Fin D → ℕ) {c : List ℕ} (hc : CodeOK c) (hcl : c.length = 2 ^ D) :
    leibnizTerm D (posEnum D) (fun p p' => x p == y p') (fun p p' => symmDiff p p')
      (fun p p' => (symmDiff p p').card) k α (decPerm (posOf D) 0 c) =
    if okC (posLabels D x) (posLabels D y) c = true ∧ keyC D (2 ^ D) c = List.ofFn α then
      coeffL (vecC D (2 ^ D) K (entryTab D) c) k else 0 := by
  set σ := decPerm (posOf D) 0 c
  have hP : ∀ a < 2 ^ D, ∀ b < 2 ^ D, posOf D a = posOf D b → a = b :=
    fun a ha b hb h => posOf_inj ha hb h
  have hσ : ∀ a < 2 ^ D, σ (posOf D a) = posOf D (decN 0 c a) :=
    decPerm_apply hP c 0 hc (by omega)
  have hlt : ∀ a < 2 ^ D, decN 0 c a < 2 ^ D := fun a ha => decN_lt c 0 _ a hc (by omega) ha
  rw [leibnizTerm_congr (isEnum_posEnum D) (isEnum_posListN D), leibnizTerm]
  /- Step 1: the label test. -/
  have h1 : ((posListN D).all fun i => x (σ i) == y i) =
      okC (posLabels D x) (posLabels D y) c := by
    rw [posListN, List.all_map, okC, posLabels, List.length_map, List.length_range, ← posLabels]
    refine CertFO.all_congr_mem fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [Function.comp, hσ a ha, getD_posLabels D x (hlt a ha), getD_posLabels D y ha]
    cases x (posOf D (decN 0 c a)) <;> cases y (posOf D a) <;> rfl
  /- Step 2: the exponent of `z`. -/
  have hkey : keyC D (2 ^ D) c = List.ofFn (tagExp (posListN D) (fun p p' => symmDiff p p') σ) := by
    rw [keyC, ← ofFn_eq_map_range]
    congr 1
    funext s
    rw [tagExp, posListN, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    rw [List.mem_range] at ha
    simp only [Function.comp, hσ a ha, mem_symmDiff_posOf]
  have h2 : tagExp (posListN D) (fun p p' => symmDiff p p') σ = α ↔
      keyC D (2 ^ D) c = List.ofFn α := by
    rw [hkey, List.ofFn_inj]
  /- Step 3: the sign and the product of the entry polynomials. -/
  have h3 : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * coeffL (prodTrunc k ((posListN D).map fun i =>
      entryList D (symmDiff (σ i) i).card)) k = coeffL (vecC D (2 ^ D) K (entryTab D) c) k := by
    rw [vecC, coeffL_map_mul, coeffL_prodTrunc_mono hk _ k le_rfl,
      sign_decPerm hP c 0 hc (by omega), posListN, List.map_map]
    congr 3
    refine List.map_congr_left fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [Function.comp, hσ a ha, card_symmDiff_posOf,
      getD_entryTab D (popc_le D _ _)]
  by_cases hc1 : okC (posLabels D x) (posLabels D y) c = true ∧ keyC D (2 ^ D) c = List.ofFn α
  · rw [ite_eq_left hc1, ite_eq_left ⟨h1.trans hc1.1, h2.2 hc1.2⟩, h3]
  · rw [ite_eq_right hc1, ite_eq_right fun h => hc1 ⟨h1.symm.trans h.1, h2.1 h.2⟩]

/-! ## The table: an association list from keys to coefficient lists -/

/-- The sum of two coefficient lists up to the degree `K`. -/
@[blueprint "uni:pdc-add-vec"
  (statement := /-- The sum of two coefficient lists, as the list of its coefficients of degree
    $0,\dots,K$. -/)]
def addVec (K : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range (K + 1)).map fun i => coeffL a i + coeffL b i

/-- Add a coefficient list at a key of the table (a new entry if the key is absent). -/
@[blueprint "uni:pdc-add-at"
  (statement := /-- Adding the coefficient list $v$ at the key $\kappa$ of a table: to every
    entry with the key $\kappa$ if there is one, as a new last entry otherwise. -/)]
def addAt (K : ℕ) (acc : List (List ℕ × List ℤ)) (key : List ℕ) (v : List ℤ) :
    List (List ℕ × List ℤ) :=
  if acc.any (fun e => decide (e.1 = key)) then
    acc.map fun e => if e.1 = key then (e.1, addVec K e.2 v) else e
  else acc ++ [(key, addVec K [] v)]

/-- The coefficient list of a key in a table (the first entry with the key; the empty list,
i.e. the zero polynomial, if there is none). -/
@[blueprint "uni:pdc-lookup-v"
  (statement := /-- The coefficient list at the key $\kappa$ of a table: that of the first entry
    with the key $\kappa$, the zero polynomial if there is none. -/)]
def lookupV (acc : List (List ℕ × List ℤ)) (key : List ℕ) : List ℤ :=
  ((acc.filter fun e => decide (e.1 = key)).headD (key, [])).2

@[blueprint "uni:pdc-coeff-l-add-vec"
  (statement := /-- The coefficients of degree at most $K$ of the sum are the sums of the
    coefficients. -/)]
theorem coeffL_addVec {K i : ℕ} (hi : i ≤ K) (a b : List ℤ) :
    coeffL (addVec K a b) i = coeffL a i + coeffL b i := by
  rw [addVec, coeffL, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
    List.getElem_range]

@[blueprint "uni:pdc-coeff-l-lookup-add-at"
  (statement := /-- Adding $v$ at the key $\kappa$ adds the coefficients of $v$ (of degree at most
    $K$) to the entry of $\kappa$ and changes no other entry. -/)]
theorem coeffL_lookupV_addAt {K i : ℕ} (hi : i ≤ K) (acc : List (List ℕ × List ℤ))
    (key : List ℕ) (v : List ℤ) (key' : List ℕ) :
    coeffL (lookupV (addAt K acc key v) key') i =
      coeffL (lookupV acc key') i + if key = key' then coeffL v i else 0 := by
  set f : List ℕ × List ℤ → List ℕ × List ℤ :=
    fun e => if e.1 = key then (e.1, addVec K e.2 v) else e with hf
  have hf1 : ∀ e, (f e).1 = e.1 := fun e => by by_cases h : e.1 = key <;> simp [hf, h]
  unfold addAt lookupV
  split_ifs with hany hk hk
  · subst hk
    have hfil : (acc.map f).filter (fun e => decide (e.1 = key)) =
        (acc.filter fun e => decide (e.1 = key)).map f := by
      rw [List.filter_map]
      exact congrArg (List.map f) (List.filter_congr fun e _ => by simp only [Function.comp, hf1])
    rw [hfil]
    obtain ⟨e, he, hek⟩ := List.any_eq_true.1 hany
    have hne : acc.filter (fun e => decide (e.1 = key)) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.2 ⟨he, hek⟩)
    obtain ⟨e0, r, hl⟩ := List.exists_cons_of_ne_nil hne
    have hm : e0 ∈ acc.filter (fun e => decide (e.1 = key)) := by rw [hl]; exact List.mem_cons_self
    have he0 : e0.1 = key := of_decide_eq_true (List.mem_filter.1 hm).2
    rw [hl, List.map_cons, List.headD_cons, List.headD_cons, hf]
    simp only [he0, ite_true]
    rw [coeffL_addVec hi]
  · have hfil : (acc.map f).filter (fun e => decide (e.1 = key')) =
        acc.filter fun e => decide (e.1 = key') := by
      rw [List.filter_map]
      rw [List.filter_congr (q := fun e => decide (e.1 = key')) fun e _ => by
        simp only [Function.comp, hf1]]
      refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
      have : e.1 = key' := decide_eq_true_iff.1 (List.mem_filter.1 he).2
      have hne : e.1 ≠ key := by rw [this]; exact Ne.symm hk
      simp [hf, hne]
    rw [hfil, add_zero]
  · subst hk
    have hnil : acc.filter (fun e => decide (e.1 = key)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he h
      exact hany (List.any_eq_true.2 ⟨e, he, h⟩)
    rw [List.filter_append, hnil, List.nil_append]
    simp only [List.filter_cons, decide_true, ite_true, List.filter_nil, List.headD_cons,
      List.headD_nil]
    rw [coeffL_addVec hi]
  · rw [List.filter_append]
    simp only [List.filter_cons, List.filter_nil]
    rw [ite_eq_right (by simpa using hk), List.append_nil, add_zero]

/-! ## One pass over the codes -/

/-- The step of the pass: add the contribution of a code. -/
@[blueprint "uni:pdc-tab-step"
  (statement := /-- The step of the pass over the codes: if the labels match along the code $c$,
    add its coefficient list at its key. -/)]
def tabStep (x : DetIn) (acc : List (List ℕ × List ℤ)) (c : List ℕ) : List (List ℕ × List ℤ) :=
  if okC x.2.1 x.2.2.1 c then
    addAt x.2.2.2.1 acc (keyC x.1 x.2.1.length c) (vecC x.1 x.2.1.length x.2.2.2.1 x.2.2.2.2 c)
  else acc

/-- The step with the stop flag: after the last code (whose successor is the zero code) the
table is not changed any more. -/
@[blueprint "uni:pdc-tab-step-s"
  (statement := /-- The step of the pass with a stop flag: nothing changes once the flag is set;
    otherwise the step of the pass, and the flag is set if the code is the last one (its
    successor is the zero code). -/)]
def tabStepS (x : DetIn) (st : List (List ℕ × List ℤ) × Bool) (c : List ℕ) :
    List (List ℕ × List ℤ) × Bool :=
  if st.2 then st else (tabStep x st.1 c, decide (codeInc c = List.replicate c.length 0))

/-- The table of the tagged coefficients, by one pass over the first `pad` codes. -/
@[blueprint "uni:pdc-det-table"
  (statement := /-- \textbf{The table of the tagged coefficients}: the pass with the stop flag
    over the first $\mathit{pad}$ codes of length $n=|\mathit{xs}|$ (the odometer), from the
    empty table. -/)]
def detTable (x : DetIn) (pad : ℕ) : List (List ℕ × List ℤ) :=
  ((codeList x.2.1.length pad).foldl (tabStepS x) ([], false)).1

@[blueprint "uni:pdc-coeff-l-lookup-foldl"
  (statement := /-- \textbf{The regrouping.} After the pass over a list of codes, the coefficient
    of degree $i\le K$ at the key $\kappa$ is its value before plus the sum, over the codes of
    the list whose labels match and whose key is $\kappa$, of their coefficients of degree
    $i$. -/)]
theorem coeffL_lookupV_foldl (x : DetIn) {i : ℕ} (hi : i ≤ x.2.2.2.1) :
    ∀ (cs : List (List ℕ)) (acc : List (List ℕ × List ℤ)) (key : List ℕ),
      coeffL (lookupV (cs.foldl (tabStep x) acc) key) i = coeffL (lookupV acc key) i +
        (cs.map fun c => if okC x.2.1 x.2.2.1 c = true ∧ keyC x.1 x.2.1.length c = key then
          coeffL (vecC x.1 x.2.1.length x.2.2.2.1 x.2.2.2.2 c) i else 0).sum
  | [], acc, key => by simp
  | c :: r, acc, key => by
    rw [List.foldl_cons, coeffL_lookupV_foldl x hi r, List.map_cons, List.sum_cons, tabStep]
    by_cases hok : okC x.2.1 x.2.2.1 c = true
    · rw [ite_eq_left hok, coeffL_lookupV_addAt hi]
      by_cases hk : keyC x.1 x.2.1.length c = key
      · rw [ite_eq_left hk, ite_eq_left ⟨hok, hk⟩]; ring
      · rw [ite_eq_right hk, ite_eq_right fun h => hk h.2]; ring
    · rw [ite_eq_right hok, ite_eq_right fun h => hok h.1]; ring

@[blueprint "uni:pdc-foldl-tab-step-s-true"
  (statement := /-- Once the stop flag is set, the pass changes nothing. -/)]
theorem foldl_tabStepS_true (x : DetIn) : ∀ (l : List (List ℕ)) (A : List (List ℕ × List ℤ)),
    l.foldl (tabStepS x) (A, true) = (A, true)
  | [], _ => rfl
  | c :: r, A => by rw [List.foldl_cons, tabStepS]; exact foldl_tabStepS_true x r A

@[blueprint "uni:pdc-code-list-succ"
  (statement := /-- The first $j+1$ codes are the first $j$ codes followed by the $j$-th
    iterate. -/)]
theorem codeList_succ (n j : ℕ) :
    codeList n (j + 1) = codeList n j ++ [codeInc^[j] (List.replicate n 0)] := by
  simp [codeList, FoldTools.iterList, List.range_succ]

@[blueprint "uni:pdc-code-list-add"
  (statement := /-- The first $a+b$ codes are the first $a$ codes followed by $b$ further
    iterates. -/)]
theorem codeList_add (n a b : ℕ) : codeList n (a + b) =
    codeList n a ++ (List.range b).map fun i => codeInc^[a + i] (List.replicate n 0) := by
  simp [codeList, FoldTools.iterList, List.range_add, List.map_map, Function.comp_def]

@[blueprint "uni:pdc-iterate-eq-zero-iff"
  (statement := /-- For $0<j\le n!$, the $j$-th iterate of the successor from the zero code is
    the zero code iff $j=n!$. -/)]
theorem iterate_codeInc_eq_zero_iff {n j : ℕ} (h0 : 0 < j) (hj : j ≤ n.factorial) :
    codeInc^[j] (List.replicate n 0) = List.replicate n 0 ↔ j = n.factorial := by
  obtain ⟨h1, h2, h3⟩ := iterate_codeInc n j
  obtain ⟨hz1, hz2⟩ := codeOK_zero n
  constructor
  · intro h
    rw [h, hz2] at h3
    rcases Nat.lt_or_ge j n.factorial with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h3; omega
    · omega
  · intro h
    refine codeVal_inj _ _ h2 hz1 (by rw [h1, List.length_replicate]) ?_
    rw [h3, hz2, h, Nat.mod_self]

@[blueprint "uni:pdc-foldl-tab-step-s-code-list"
  (statement := /-- For $j\le n!$, the pass with the stop flag over the first $j$ codes of
    length $n$ is the pass without the flag, and the flag is set iff $j=n!$. -/)]
theorem foldl_tabStepS_codeList (x : DetIn) (n : ℕ) : ∀ j ≤ n.factorial,
    (codeList n j).foldl (tabStepS x) ([], false) =
      ((codeList n j).foldl (tabStep x) [], decide (j = n.factorial))
  | 0, _ => by
    simp only [codeList, FoldTools.iterList, List.range_zero, List.map_nil, List.foldl_nil]
    have := Nat.factorial_pos n
    simp only [Prod.mk.injEq, true_and]
    exact (decide_eq_false (by omega)).symm
  | j + 1, hj => by
    rw [codeList_succ, List.foldl_append, List.foldl_append,
      foldl_tabStepS_codeList x n j (by omega), decide_eq_false (by omega : ¬ j = n.factorial)]
    simp only [List.foldl_cons, List.foldl_nil, tabStepS, Bool.false_eq_true, ite_false]
    congr 1
    rw [(iterate_codeInc n j).1, ← Function.iterate_succ_apply' codeInc j]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact iterate_codeInc_eq_zero_iff (by omega) hj

@[blueprint "uni:pdc-det-table-eq-foldl"
  (statement := /-- If $\mathit{pad}\ge n!$ ($n=|\mathit{xs}|$), the table is the pass without the
    flag over the $n!$ codes of length $n$. -/)]
theorem detTable_eq_foldl (x : DetIn) {pad : ℕ} (hpad : x.2.1.length.factorial ≤ pad) :
    detTable x pad = (codeList x.2.1.length x.2.1.length.factorial).foldl (tabStep x) [] := by
  rw [detTable, ← Nat.add_sub_cancel' hpad, codeList_add, List.foldl_append,
    foldl_tabStepS_codeList x _ _ le_rfl, decide_eq_true rfl, foldl_tabStepS_true]

@[blueprint "uni:pdc-det-table-eq"
  (statement := /-- \textbf{The table computes the tagged coefficients.} For all $D$, labels
    $x,y$, degrees $k\le K$, exponents $\alpha$ and every pad $\mathit{pad}\ge(2^D)!$: the
    coefficient of degree $k$ at the key $\alpha$ of the table of the input
    $\mathrm{detIn}(D,x,y,K)$ is $A_{(k,\alpha)}(x,y)=[t^kz^\alpha]\det M(t,z)$. -/)]
theorem detTable_eq (D : ℕ) (x y : Pos D → Bool) (K : ℕ) {pad : ℕ}
    (hpad : (2 ^ D).factorial ≤ pad) {k : ℕ} (hk : k ≤ K) (α : Fin D → ℕ) :
    coeffL (lookupV (detTable (detIn D x y K) pad) (List.ofFn α)) k = tagCoeff D x y (k, α) := by
  have hn : (detIn D x y K).2.1.length = 2 ^ D := by simp [detIn, posLabels]
  rw [detTable_eq_foldl _ (by rw [hn]; exact hpad), coeffL_lookupV_foldl _ hk, hn]
  simp only [lookupV, List.filter_nil, List.headD_nil, coeffL, List.getD_nil, zero_add]
  rw [← tagCoeffC_eq, tagCoeffC, leibnizCoeff, ← (isEnum_posEnum D).sum_perm_eq]
  have hP : ∀ a < Fintype.card (Pos D), ∀ b < Fintype.card (Pos D),
      posOf D a = posOf D b → a = b := fun a ha b hb h =>
    posOf_inj (by rwa [card_pos_two_pow] at ha) (by rwa [card_pos_two_pow] at hb) h
  rw [sum_perm_eq_codes hP, card_pos_two_pow]
  refine (congrArg List.sum (List.map_congr_left fun c hc => ?_)).symm
  obtain ⟨hc1, hc2⟩ := codeOK_of_mem_codeList hc
  exact leibnizTerm_decPerm D x y hk α hc1 hc2

@[blueprint "uni:pdc-det-table-eq-block"
  (statement := /-- \textbf{The pad of the network level suffices}: for admissible parameters
    $(M,\ell,d,r)$, every $b$ with $2M\le rb$, $D\le d$ and every pad
    $\mathit{pad}\ge2^b$, the table of $\mathrm{detIn}(D,x,y,K)$ computes the tagged
    coefficients of every degree $k\le K$. -/)]
theorem detTable_eq_of_block {M ℓ d r b D : ℕ} (h : NetAdmissible M ℓ d r) (hb : 2 * M ≤ r * b)
    (hD : D ≤ d) (x y : Pos D → Bool) (K : ℕ) {pad : ℕ} (hpad : 2 ^ b ≤ pad) {k : ℕ}
    (hk : k ≤ K) (α : Fin D → ℕ) :
    coeffL (lookupV (detTable (detIn D x y K) pad) (List.ofFn α)) k = tagCoeff D x y (k, α) := by
  refine detTable_eq D x y K (le_trans ?_ hpad) hk α
  refine le_trans ?_ (orbitBound_le_two_pow_block h hb hD)
  exact Nat.le_mul_of_pos_right _ (pow_pos (one_le_entryNorm D) _)

/-! ## The norm lemma: bounds of the intermediate integers -/

@[blueprint "uni:pdc-nat-abs-coeff-l-le"
  (statement := /-- If every entry of a list has absolute value at most $M$, so has every
    coefficient read from it. -/)]
theorem natAbs_coeffL_le {l : List ℤ} {M : ℕ} (h : ∀ z ∈ l, z.natAbs ≤ M) (i : ℕ) :
    (coeffL l i).natAbs ≤ M := by
  rw [coeffL]
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

@[blueprint "uni:pdc-nat-abs-le-of-coeff-l"
  (statement := /-- If every coefficient read from a list has absolute value at most $M$, so has
    every entry. -/)]
theorem natAbs_le_of_coeffL {l : List ℤ} {M : ℕ} (h : ∀ i, (coeffL l i).natAbs ≤ M) :
    ∀ z ∈ l, z.natAbs ≤ M := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have := h i
  rwa [coeffL, List.getD_eq_getElem _ _ hi] at this

@[blueprint "uni:pdc-nat-abs-mul-trunc-le"
  (statement := /-- If the coefficients of $a$ and $b$ are at most $A$ and $B$ in absolute value,
    those of the product truncated at degree $K$ are at most $(K+1)AB$. -/)]
theorem natAbs_coeffL_mulTrunc_le {K A B : ℕ} {a b : List ℤ} (ha : ∀ i, (coeffL a i).natAbs ≤ A)
    (hb : ∀ i, (coeffL b i).natAbs ≤ B) (n : ℕ) :
    (coeffL (mulTrunc K a b) n).natAbs ≤ (K + 1) * A * B := by
  by_cases hn : n ≤ K
  · rw [coeffL_mulTrunc_eq hn]
    refine (FoldTools.natAbs_sum_le _).trans ?_
    have := List.sum_le_length_nsmul
      (((List.range (n + 1)).map fun i => coeffL a i * coeffL b (n - i)).map Int.natAbs) (A * B)
      fun z hz => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hw
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ha i) (hb _)
    simp only [List.length_map, List.length_range, smul_eq_mul] at this
    refine this.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [coeffL, List.getD_eq_default _ _ (by simp [mulTrunc]; omega)]
    simp

@[blueprint "uni:pdc-length-prod-trunc-le"
  (statement := /-- A product truncated at degree $K$ has at most $K+1$ coefficients. -/)]
theorem length_prodTrunc_le (K : ℕ) : ∀ L : List (List ℤ), (prodTrunc K L).length ≤ K + 1
  | [] => by simp [prodTrunc]
  | a :: L => by simp [prodTrunc, mulTrunc]

@[blueprint "uni:pdc-nat-abs-prod-trunc-le"
  (statement := /-- \textbf{The norm lemma.} If every coefficient of every list of $L$ is at most
    $A$ in absolute value, every coefficient of the product of $L$ truncated at degree $K$ is
    at most $((K+1)A)^{|L|}$. -/)]
theorem natAbs_coeffL_prodTrunc_le {K A : ℕ} : ∀ (L : List (List ℤ)),
    (∀ a ∈ L, ∀ i, (coeffL a i).natAbs ≤ A) →
      ∀ i, (coeffL (prodTrunc K L) i).natAbs ≤ ((K + 1) * A) ^ L.length
  | [], _, i => by
    rw [List.length_nil, pow_zero]
    refine natAbs_coeffL_le (fun z hz => ?_) i
    simp only [prodTrunc, List.foldr_nil, List.mem_singleton] at hz
    simp [hz]
  | a :: L, h, i => by
    have ih := natAbs_coeffL_prodTrunc_le (K := K) L fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := natAbs_coeffL_mulTrunc_le (K := K) (h a List.mem_cons_self) ih i
    rw [List.length_cons, pow_succ]
    refine this.trans (le_of_eq ?_)
    ring

@[blueprint "uni:pdc-nat-abs-sgn-code"
  (statement := /-- The sign of a code is $\pm1$. -/)]
theorem natAbs_sgnCode (c : List ℕ) : (sgnCode c).natAbs = 1 := by
  rw [sgnCode, FoldTools.natAbs_prod, List.map_map]
  refine (List.prod_eq_one fun z hz => ?_)
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hz
  simp only [Function.comp]
  split_ifs <;> rfl

@[blueprint "uni:pdc-nat-abs-vec-c-le"
  (statement := /-- If every entry of the table $E$ is at most $A$ in absolute value, every
    coefficient of the coefficient list of a code is at most $((K+1)A)^n$. -/)]
theorem natAbs_coeffL_vecC_le {D n K A : ℕ} {E : List (List ℤ)}
    (hE : ∀ r ∈ E, ∀ z ∈ r, z.natAbs ≤ A) (c : List ℕ) (i : ℕ) :
    (coeffL (vecC D n K E c) i).natAbs ≤ ((K + 1) * A) ^ n := by
  rw [vecC, coeffL_map_mul, Int.natAbs_mul, natAbs_sgnCode, one_mul]
  have := natAbs_coeffL_prodTrunc_le (K := K) (A := A)
    ((List.range n).map fun j => E.getD (popc D (decN 0 c j) j) []) (fun a ha i => ?_) i
  · simpa using this
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    refine natAbs_coeffL_le (fun z hz => ?_) i
    by_cases hj : popc D (decN 0 c j) j < E.length
    · rw [List.getD_eq_getElem _ _ hj] at hz
      exact hE _ (List.getElem_mem hj) z hz
    · rw [List.getD_eq_default _ _ (by omega)] at hz; simp at hz

@[blueprint "uni:pdc-key-c-spec"
  (statement := /-- The key of a code has $D$ entries, each at most $n$. -/)]
theorem keyC_spec (D n : ℕ) (c : List ℕ) :
    (keyC D n c).length = D ∧ ∀ a ∈ keyC D n c, a ≤ n := by
  refine ⟨by simp [keyC], fun a ha => ?_⟩
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 ha
  have := List.sum_le_length_nsmul
    ((List.range n).map fun j => if bitDiff (decN 0 c j) j s then 1 else 0) 1 fun z hz => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz
      split_ifs <;> omega
  simpa using this

/-- The size invariant of the pass: after `j` codes, at most `j` entries, keys of `D` entries at
most `n`, coefficient lists of length `K + 1` with entries at most `j B`. -/
@[blueprint "uni:pdc-tab-inv"
  (statement := /-- The invariant of the pass after $j$ codes: at most $j$ entries; every key has
    $D$ entries, each at most $n$; every coefficient list has $K+1$ entries, each at most $jB$ in
    absolute value. -/)]
def TabInv (D n K j B : ℕ) (acc : List (List ℕ × List ℤ)) : Prop :=
  acc.length ≤ j ∧ ∀ e ∈ acc, e.1.length = D ∧ (∀ a ∈ e.1, a ≤ n) ∧ e.2.length = K + 1 ∧
    ∀ z ∈ e.2, z.natAbs ≤ j * B

@[blueprint "uni:pdc-tab-inv-mono"
  (statement := /-- The invariant after $j$ codes implies the invariant after $j+1$ codes. -/)]
theorem TabInv.succ {D n K j B : ℕ} {acc : List (List ℕ × List ℤ)} (h : TabInv D n K j B acc) :
    TabInv D n K (j + 1) B acc := by
  refine ⟨by have := h.1; omega, fun e he => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2 e he
  exact ⟨h1, h2, h3, fun z hz => (h4 z hz).trans (Nat.mul_le_mul_right _ (by omega))⟩

@[blueprint "uni:pdc-tab-inv-add-at"
  (statement := /-- Adding at a key with $D$ entries at most $n$ a coefficient list with
    coefficients at most $B$ turns the invariant after $j$ codes into the invariant after $j+1$
    codes. -/)]
theorem TabInv.addAt {D n K j B : ℕ} {acc : List (List ℕ × List ℤ)} (h : TabInv D n K j B acc)
    {key : List ℕ} (hk : key.length = D ∧ ∀ a ∈ key, a ≤ n) {v : List ℤ}
    (hv : ∀ i, (coeffL v i).natAbs ≤ B) : TabInv D n K (j + 1) B (Side.addAt K acc key v) := by
  have hadd : ∀ a : List ℤ, (∀ z ∈ a, z.natAbs ≤ j * B) →
      (addVec K a v).length = K + 1 ∧ ∀ z ∈ addVec K a v, z.natAbs ≤ (j + 1) * B := by
    intro a ha
    refine ⟨by simp [addVec], fun z hz => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hz
    refine (Int.natAbs_add_le _ _).trans ?_
    have := natAbs_coeffL_le ha i
    have := hv i
    rw [add_mul, one_mul]
    omega
  unfold Side.addAt
  split_ifs
  · refine ⟨by rw [List.length_map]; have := h.1; omega, fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨h1, h2, h3, h4⟩ := h.2 e' he'
    split_ifs
    · exact ⟨h1, h2, hadd _ h4⟩
    · exact ⟨h1, h2, h3, fun z hz => (h4 z hz).trans (Nat.mul_le_mul_right _ (by omega))⟩
  · refine ⟨by rw [List.length_append]; have := h.1; simp; omega, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2, h3, h4⟩ := h.2 e he
      exact ⟨h1, h2, h3, fun z hz => (h4 z hz).trans (Nat.mul_le_mul_right _ (by omega))⟩
    · rw [List.mem_singleton] at he
      subst he
      exact ⟨hk.1, hk.2, hadd [] (by simp)⟩

@[blueprint "uni:pdc-tab-inv-foldl"
  (statement := /-- \textbf{The size invariant of the pass.} If every entry of $E$ is at most $A$
    in absolute value, then after the pass with the stop flag over $t$ codes the table satisfies
    the invariant after $|t|$ codes, with $B=((K+1)A)^n$. -/)]
theorem tabInv_foldl (x : DetIn) {A : ℕ} (hE : ∀ r ∈ x.2.2.2.2, ∀ z ∈ r, z.natAbs ≤ A) :
    ∀ (t : List (List ℕ)) (st : List (List ℕ × List ℤ) × Bool) (j : ℕ),
      TabInv x.1 x.2.1.length x.2.2.2.1 j (((x.2.2.2.1 + 1) * A) ^ x.2.1.length) st.1 →
      TabInv x.1 x.2.1.length x.2.2.2.1 (j + t.length)
        (((x.2.2.2.1 + 1) * A) ^ x.2.1.length)
        (t.foldl (tabStepS x) st).1
  | [], _, _, h => h
  | c :: r, st, j, h => by
    rw [List.foldl_cons, List.length_cons, show j + (r.length + 1) = j + 1 + r.length by omega]
    refine tabInv_foldl x hE r _ (j + 1) ?_
    unfold tabStepS
    split_ifs
    · exact h.succ
    · simp only [tabStep]
      split_ifs
      · exact h.addAt (keyC_spec _ _ c) (natAbs_coeffL_vecC_le hE c)
      · exact h.succ

/-! ## Arithmetic of the word bounds -/

@[blueprint "uni:pdc-size-le-of-le-pow"
  (statement := /-- If $|z|\le2^S$ then $|z|$ has at most $S+1$ binary digits. -/)]
theorem size_le_of_natAbs_le_pow {z : ℤ} {S : ℕ} (h : z.natAbs ≤ 2 ^ S) :
    z.natAbs.size ≤ S + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))

@[blueprint "uni:pdc-pow-bound-two"
  (statement := /-- For $K,m\le L$: $((K+1)2^L)^m\le2^{2L^2}$. -/)]
theorem pow_bound {L K m : ℕ} (hK : K ≤ L) (hm : m ≤ L) :
    ((K + 1) * 2 ^ L) ^ m ≤ 2 ^ (2 * L * L) := by
  have hL : L < 2 ^ L := Nat.lt_two_pow_self
  have h1 : (K + 1) * 2 ^ L ≤ 2 ^ (2 * L) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (by omega)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h1 m).trans (Nat.pow_le_pow_right (by positivity) hm)

@[blueprint "uni:pdc-pow-bound"
  (statement := /-- For $j,K,n\le L$: $j\,((K+1)2^L)^n\le2^{L+2L^2}$. -/)]
theorem mul_pow_bound {L j K n : ℕ} (hj : j ≤ L) (hK : K ≤ L) (hn : n ≤ L) :
    j * ((K + 1) * 2 ^ L) ^ n ≤ 2 ^ (L + 2 * L * L) := by
  have hL : L < 2 ^ L := Nat.lt_two_pow_self
  rw [pow_add]
  exact Nat.mul_le_mul (by omega) (pow_bound hK hn)

end TC0SubExp.Uniform.Side

namespace TC0SubExp

open Uniform.Side Uniform.Side.PermList

/-! ## The certificates -/

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc-poly-time-test-bit"
  (statement := /-- The binary digit of index $s$ of a number (both in unary) is
    polynomial-time. -/)]
theorem natTestBit {a s : α → ℕ} (ha : PolyTime a) (hs : PolyTime s) :
    PolyTime fun x => (a x).testBit (s x) :=
  (intTestBit (intCast ha) hs).congr fun x => by simp

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc-poly-time-bit-diff"
  (statement := /-- The comparison of two binary digits is polynomial-time. -/)]
theorem bitDiff' {a b s : α → ℕ} (ha : PolyTime a) (hb : PolyTime b) (hs : PolyTime s) :
    PolyTime fun x => bitDiff (a x) (b x) (s x) := by
  unfold bitDiff; fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:pdc-poly-time-dec-n"
  (statement := /-- The decoding of codes is polynomial-time. -/)]
theorem decN' {i v : α → ℕ} {c : α → List ℕ} (hi : PolyTime i) (hc : PolyTime c)
    (hv : PolyTime v) : PolyTime fun x => decN (i x) (c x) (v x) :=
  comp decN_polyTime (prodMk (prodMk hi hc) hv)

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:pdc-poly-time-code-inc"
  (statement := /-- The successor of codes is polynomial-time. -/)]
theorem codeInc' {c : α → List ℕ} (hc : PolyTime c) : PolyTime fun x => codeInc (c x) :=
  comp codeInc_polyTime hc

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc-poly-time-popc"
  (statement := /-- The number of differing directions is polynomial-time. -/)]
theorem popc' {D a b : α → ℕ} (hD : PolyTime D) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => popc (D x) (a x) (b x) := by
  unfold popc; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc-poly-time-coeff-l"
  (statement := /-- Reading a coefficient of a coefficient list is polynomial-time. -/)]
theorem coeffL' {a : α → List ℤ} {i : α → ℕ} (ha : PolyTime a) (hi : PolyTime i) :
    PolyTime fun x => coeffL (a x) (i x) := by
  unfold coeffL; fun_prop

@[fun_prop, blueprint "uni:pdc-poly-time-mul-trunc"
  (statement := /-- The truncated product of two coefficient lists is polynomial-time. -/)]
theorem mulTrunc' {k : α → ℕ} {a b : α → List ℤ} (hk : PolyTime k) (ha : PolyTime a)
    (hb : PolyTime b) : PolyTime fun x => mulTrunc (k x) (a x) (b x) := by
  unfold mulTrunc; fun_prop

end PolyTime

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:pdc-prod-trunc-eq-foldl"
  (statement := /-- The truncated product of a list is the left fold over the reversed list. -/)]
theorem prodTrunc_eq_foldl (K : ℕ) (l : List (List ℤ)) :
    prodTrunc K l = l.reverse.foldl (fun acc a => mulTrunc K a acc) [1] := by
  rw [prodTrunc, List.foldl_reverse]

omit [HasCode α] in
@[blueprint "uni:pdc-nat-abs-le-two-pow-code-len"
  (statement := /-- An entry of a table of integers is at most $2^{|w|}$ in absolute value, for the
    word $w$ of the table. -/)]
theorem natAbs_le_two_pow_codeLen {rows : List (List ℤ)} {r : List ℤ} {z : ℤ} (hr : r ∈ rows)
    (hz : z ∈ r) {L : ℕ} (hL : codeLen rows ≤ L) : z.natAbs ≤ 2 ^ L :=
  (Nat.lt_size_self _).le.trans
    (Nat.pow_le_pow_right (by norm_num) ((size_le_codeLen_of_mem₂ hr hz).trans hL))

@[blueprint "uni:pdc-prod-trunc-poly-time"
  (statement := /-- \textbf{The truncated product is polynomial-time.} In a model with integer
    division and bounded folds, $(K,L)\mapsto$ the product of the coefficient lists $L$ truncated
    at degree $K$ is polynomial-time ($K$ in unary; a fold whose integers stay below
    $2^{2|x|^2}$ by the norm lemma). -/)]
theorem prodTrunc_polyTime : PolyTime fun p : ℕ × List (List ℤ) => prodTrunc p.1 p.2 := by
  obtain ⟨cI, hI⟩ := codeLen_intList_le
  have h := PolyTime.foldlPoly (l := fun p : ℕ × List (List ℤ) => p.2.reverse)
    (s := fun _ => [(1 : ℤ)]) (g := fun p acc a => mulTrunc p.1 a acc) (by fun_prop)
    (by fun_prop) (by fun_prop) ⟨4 * cI, 3, fun p j => by
      set L := codeLen p
      have hfold : (p.2.reverse.take j).foldl (fun acc a => mulTrunc p.1 a acc) [1] =
          prodTrunc p.1 (p.2.reverse.take j).reverse := by
        rw [prodTrunc_eq_foldl, List.reverse_reverse]
      rw [hfold]
      have hK : p.1 ≤ L := (le_codeLen_nat _).trans (codeLen_fst_le _ _)
      have hl : codeLen p.2 ≤ L := codeLen_snd_le _ _
      have hA : ∀ a ∈ (p.2.reverse.take j).reverse, ∀ i, (coeffL a i).natAbs ≤ 2 ^ L :=
        fun a ha i => natAbs_coeffL_le (fun z hz => natAbs_le_two_pow_codeLen
          (List.mem_reverse.1 (List.mem_of_mem_take (List.mem_reverse.1 ha))) hz hl) i
      have hlen : (p.2.reverse.take j).reverse.length ≤ L := by
        rw [List.length_reverse]
        exact (List.length_take_le' _ _).trans (by
          rw [List.length_reverse]; exact (length_le_codeLen _).trans hl)
      have hc := natAbs_coeffL_prodTrunc_le (K := p.1) _ hA
      have hz : ∀ z ∈ prodTrunc p.1 (p.2.reverse.take j).reverse,
          z.natAbs.size ≤ 2 * L * L + 1 := fun z hz =>
        size_le_of_natAbs_le_pow ((natAbs_le_of_coeffL hc z hz).trans (pow_bound hK hlen))
      refine (hI _ (p.1 + 1) (2 * L * L + 1) (length_prodTrunc_le _ _) hz).trans ?_
      have : (p.1 + 1 + 1) * (2 * L * L + 1 + 1) ≤ 4 * (L + 1) ^ 3 := by
        have h1 : (p.1 + 1 + 1) * (2 * L * L + 1 + 1) ≤ (L + 2) * (2 * L * L + 2) :=
          Nat.mul_le_mul (by omega) le_rfl
        have h2 : (L + 2) * (2 * L * L + 2) ≤ 4 * (L + 1) ^ 3 := by
          ring_nf; nlinarith [Nat.zero_le (L * L * L), Nat.zero_le (L * L)]
        exact h1.trans h2
      calc _ ≤ cI * (4 * (L + 1) ^ 3) := Nat.mul_le_mul_left _ this
        _ = 4 * cI * (L + 1) ^ 3 := by ring⟩
  exact h.congr fun p => (prodTrunc_eq_foldl _ _).symm

namespace PolyTime

@[fun_prop, blueprint "uni:pdc-poly-time-prod-trunc"
  (statement := /-- The truncated product of a polynomial-time list of coefficient lists is
    polynomial-time. -/)]
theorem prodTrunc' {k : α → ℕ} {l : α → List (List ℤ)} (hk : PolyTime k) (hl : PolyTime l) :
    PolyTime fun x => prodTrunc (k x) (l x) :=
  comp prodTrunc_polyTime (prodMk hk hl)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc-poly-time-replicate-nat"
  (statement := /-- The list of $n(x)$ copies of a number $b(x)$ is polynomial-time. -/)]
theorem replicateNat' {n b : α → ℕ} (hn : PolyTime n) (hb : PolyTime b) :
    PolyTime fun x => List.replicate (n x) (b x) :=
  (map (f := fun x _ => b x) (by fun_prop) (range hn)).congr fun x => by
    simp [List.map_const']

@[fun_prop, blueprint "uni:pdc-poly-time-sgn-code"
  (statement := /-- The sign of a code is polynomial-time. -/)]
theorem sgnCode' {c : α → List ℕ} (hc : PolyTime c) : PolyTime fun x => sgnCode (c x) := by
  unfold sgnCode; fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:pdc-poly-time-ok-c"
  (statement := /-- The test that the labels match along a code is polynomial-time. -/)]
theorem okC' {xs ys : α → List Bool} {c : α → List ℕ} (hxs : PolyTime xs) (hys : PolyTime ys)
    (hc : PolyTime c) : PolyTime fun x => okC (xs x) (ys x) (c x) := by
  unfold okC; fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:pdc-poly-time-key-c"
  (statement := /-- The key of a code is polynomial-time. -/)]
theorem keyC' {D n : α → ℕ} {c : α → List ℕ} (hD : PolyTime D) (hn : PolyTime n)
    (hc : PolyTime c) : PolyTime fun x => keyC (D x) (n x) (c x) := by
  unfold keyC; fun_prop

@[fun_prop, blueprint "uni:pdc-poly-time-vec-c"
  (statement := /-- The coefficient list of a code is polynomial-time. -/)]
theorem vecC' {D n K : α → ℕ} {E : α → List (List ℤ)} {c : α → List ℕ} (hD : PolyTime D)
    (hn : PolyTime n) (hK : PolyTime K) (hE : PolyTime E) (hc : PolyTime c) :
    PolyTime fun x => vecC (D x) (n x) (K x) (E x) (c x) := by
  unfold vecC; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc-poly-time-add-at"
  (statement := /-- Adding a coefficient list at a key of a table is polynomial-time. -/)]
theorem addAt' {K : α → ℕ} {acc : α → List (List ℕ × List ℤ)} {key : α → List ℕ}
    {v : α → List ℤ} (hK : PolyTime K) (hacc : PolyTime acc) (hkey : PolyTime key)
    (hv : PolyTime v) : PolyTime fun x => addAt (K x) (acc x) (key x) (v x) := by
  unfold addAt addVec; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc-poly-time-lookup-v"
  (statement := /-- Reading the coefficient list of a key of a table is polynomial-time. -/)]
theorem lookupV' {acc : α → List (List ℕ × List ℤ)} {key : α → List ℕ} (hacc : PolyTime acc)
    (hkey : PolyTime key) : PolyTime fun x => lookupV (acc x) (key x) := by
  unfold lookupV; fun_prop

end PolyTime

@[blueprint "uni:pdc-tab-step-s-poly-time"
  (statement := /-- The step of the pass (with the stop flag) is polynomial-time. -/)]
theorem tabStepS_polyTime :
    PolyTime fun p : DetIn × (List (List ℕ × List ℤ) × Bool) × List ℕ =>
      tabStepS p.1 p.2.1 p.2.2 := by
  unfold tabStepS tabStep; fun_prop

@[blueprint "uni:pdc-det-table-code-len"
  (statement := /-- \textbf{The size invariant in words.} In a model with integer division and
    bounded folds there are constants $c,a$ such that for every input $y=(x,\mathit{pad})$ and
    every $j$, the state of the pass after the first $j$ codes has a word of length at most
    $c(|y|+1)^a$. -/)]
theorem detTable_prefix_codeLen_le : ∃ c a : ℕ, ∀ (y : DetIn × ℕ) (j : ℕ),
    codeLen (((codeList y.1.2.1.length y.2).take j).foldl (tabStepS y.1) ([], false)) ≤
      c * (codeLen y + 1) ^ a := by
  obtain ⟨cB, hB⟩ := codeLen_bool_le
  obtain ⟨cN, hN⟩ := codeLen_natList_le
  obtain ⟨cI, hI⟩ := codeLen_intList_le
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  obtain ⟨cP, hP⟩ := polyLe_pair
  refine ⟨cB + (cN + 6 * cI + cP + cL) + cP, 4, fun y j => ?_⟩
  obtain ⟨⟨D, xs, ys, K, E⟩, pad⟩ := y
  set L := codeLen ((D, xs, ys, K, E), pad)
  set Q := L + 1
  have hQ : 1 ≤ Q := by omega
  /- Step 1: the components of the input are bounded by its word. -/
  have hx : codeLen (D, xs, ys, K, E) ≤ L := codeLen_fst_le _ _
  have hD : D ≤ L := (le_codeLen_nat _).trans ((codeLen_fst_le _ _).trans hx)
  have h1 : codeLen (xs, ys, K, E) ≤ L := (codeLen_snd_le _ _).trans hx
  have hn : xs.length ≤ L := (length_le_codeLen _).trans ((codeLen_fst_le _ _).trans h1)
  have h2 : codeLen (K, E) ≤ L :=
    (codeLen_snd_le _ _).trans ((codeLen_snd_le _ _).trans h1)
  have hK : K ≤ L := (le_codeLen_nat _).trans ((codeLen_fst_le _ _).trans h2)
  have hE : ∀ r ∈ E, ∀ z ∈ r, z.natAbs ≤ 2 ^ L := fun r hr z hz =>
    natAbs_le_two_pow_codeLen hr hz ((codeLen_snd_le _ _).trans h2)
  have hpad : pad ≤ L := (le_codeLen_nat _).trans (codeLen_snd_le _ _)
  /- Step 2: the semantic invariant of the pass. -/
  set t := (codeList xs.length pad).take j
  have ht : t.length ≤ L := (List.length_take_le' _ _).trans (by rw [length_codeList]; exact hpad)
  have hinv := tabInv_foldl (D, xs, ys, K, E) (A := 2 ^ L) hE t ([], false) 0 ⟨by simp, by simp⟩
  rw [zero_add] at hinv
  set st := t.foldl (tabStepS (D, xs, ys, K, E)) ([], false)
  obtain ⟨hlen, hent⟩ := hinv
  /- Step 3: the words of the entries. -/
  have hEnt : ∀ e ∈ st.1, codeLen e ≤ (cN + 6 * cI + cP) * Q ^ 3 := fun e he => by
    obtain ⟨e1, e2, e3, e4⟩ := hent e he
    have hk : codeLen e.1 ≤ cN * Q ^ 2 := by
      refine (hN e.1 D xs.length (by simp [e1]) e2).trans (Nat.mul_le_mul_left _ ?_)
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hz : ∀ z ∈ e.2, z.natAbs.size ≤ L + 2 * L * L + 1 := fun z hz =>
      size_le_of_natAbs_le_pow ((e4 z hz).trans (mul_pow_bound ht hK hn))
    have hv : codeLen e.2 ≤ (6 * cI) * Q ^ 3 := by
      refine (hI e.2 (K + 1) _ e3.le hz).trans ?_
      have h3 : (K + 1 + 1) * (L + 2 * L * L + 1 + 1) ≤ 6 * Q ^ 3 := by
        have h4 : (K + 1 + 1) * (L + 2 * L * L + 1 + 1) ≤ (L + 2) * (L + 2 * L * L + 2) :=
          Nat.mul_le_mul (by omega) le_rfl
        have h5 : (L + 2) * (L + 2 * L * L + 2) ≤ 6 * Q ^ 3 := by
          simp only [Q]; ring_nf; nlinarith [Nat.zero_le (L * L * L), Nat.zero_le (L * L)]
        exact h4.trans h5
      calc _ ≤ cI * (6 * Q ^ 3) := Nat.mul_le_mul_left _ h3
        _ = 6 * cI * Q ^ 3 := by ring
    have := hP e.1 e.2 hQ hk hv
    rwa [show max 2 3 = 3 from rfl] at this
  /- Step 4: the word of the table and of the state. -/
  have hTab : codeLen st.1 ≤ (cN + 6 * cI + cP + cL) * Q ^ 4 := by
    refine (hL st.1 L _ (hlen.trans ht) hEnt).trans ?_
    have hq : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ (by norm_num)
    have hq1 : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ hQ
    calc (L + 1) * ((cN + 6 * cI + cP) * Q ^ 3 + cL)
        ≤ Q * ((cN + 6 * cI + cP) * Q ^ 3 + cL * Q ^ 3) :=
          Nat.mul_le_mul le_rfl (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hq1) _)
      _ = (cN + 6 * cI + cP + cL) * Q ^ 4 := by ring
  have := hP st.1 st.2 hQ hTab ((hB _).trans (FoldTools.polyLe_one cB Q))
  rw [show max 4 0 = 4 from rfl] at this
  refine this.trans (le_of_eq ?_)
  ring

@[blueprint "uni:pdc-det-table-poly-time"
  (statement := /-- \textbf{The table of the tagged coefficients is polynomial-time in the pad.}
    In a model for first-order certificates with integer division and bounded folds, the map
    $(x,\mathit{pad})\mapsto\mathrm{detTable}(x,\mathit{pad})$ is polynomial-time, on every input
    and every pad ($\mathit{pad}$ in unary). With $x=\mathrm{detIn}(D,x,y,K)$ and
    $\mathit{pad}\ge(2^D)!$ its entries are the tagged coefficients (`uni:pdc-det-table-eq`). -/)]
theorem detTable_polyTime : PolyTime fun y : DetIn × ℕ => detTable y.1 y.2 := by
  have h := PolyTime.foldlPoly (l := fun y : DetIn × ℕ => codeList y.1.2.1.length y.2)
    (s := fun _ => (([] : List (List ℕ × List ℤ)), false)) (g := fun y => tabStepS y.1)
    (PolyTime.comp (g := fun y : DetIn × ℕ => (y.1.2.1.length, y.2)) codeList_polyTime
      (by fun_prop)) (by fun_prop)
    (PolyTime.comp
      (g := fun p : (DetIn × ℕ) × (List (List ℕ × List ℤ) × Bool) × List ℕ =>
        (p.1.1, p.2.1, p.2.2)) tabStepS_polyTime (by fun_prop)) detTable_prefix_codeLen_le
  exact (PolyTime.fst h).congr fun y => rfl

@[blueprint "uni:pdc-det-coeff-poly-time"
  (statement := /-- \textbf{The tagged coefficients are polynomial-time in the pad.} In a model
    for first-order certificates with integer division and bounded folds, the coefficient of
    degree $k$ at the key $\kappa$ of the table, $((x,\mathit{pad}),\kappa,k)\mapsto$
    $[\mathrm{detTable}(x,\mathit{pad})]_{\kappa,k}$, is polynomial-time. On
    $x=\mathrm{detIn}(D,x,y,K)$, $\kappa=\alpha$, $k\le K$ and $\mathit{pad}\ge(2^D)!$ it is
    $A_{(k,\alpha)}(x,y)$. -/)]
theorem detCoeff_polyTime :
    PolyTime fun y : (DetIn × ℕ) × List ℕ × ℕ =>
      coeffL (lookupV (detTable y.1.1 y.1.2) y.2.1) y.2.2 :=
  PolyTime.coeffL' (PolyTime.lookupV' (PolyTime.comp
    (f := fun y : DetIn × ℕ => detTable y.1 y.2) (g := fun y : (DetIn × ℕ) × List ℕ × ℕ => y.1)
    detTable_polyTime (by fun_prop)) (by fun_prop)) (by fun_prop)

end Cert

end TC0SubExp
