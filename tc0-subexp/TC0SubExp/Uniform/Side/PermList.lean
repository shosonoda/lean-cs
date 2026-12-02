import TC0SubExp.Uniform.Side.FoldTools
import TC0SubExp.Uniform.Side.PolyDet

/-!
# Permutations as index lists, enumerated by an odometer

The exhaustive Leibniz expansions of `PolyDet.lean` run over all permutations of a finite
type. On a machine, the permutations of `{0, …, n-1}` are produced one after the other by a
successor function and a pad (`PolyTime.odometer` of `FoldTools.lean`). This file gives the
enumeration and its certificate.

* **Codes.** A *code* of length `n` is a list `(c_0, …, c_{n-1})` with `c_k ≤ n-1-k`
  (`CodeOK`). The successor `codeInc` is the increment in the mixed radix `(n, n-1, …, 1)`
  (little-endian), with the value `codeVal`; from the zero code its `i`-th iterate has the value
  `i mod n!` (`iterate_codeInc`). The list `codeList n N` of the first `N` iterates is, for
  `N = n!`, the list of all codes without repetition (`codeList_nodup`, `mem_codeList`).
* **Decoding.** A code is decoded into the product of transpositions
  `τ_0 τ_1 ⋯ τ_{n-1}` with `τ_k = (k, k + c_k)` (the decoding of Fisher and Yates):
  `decN` on numbers (the index list of the permutation is `(range n).map (decN 0 c)`),
  `decPerm P` on any type with a map `P : ℕ → ι` injective on `[0, n)`. The decoding is
  injective on codes (`decN_inj`), its sign is the product of `-1` over the nonzero digits
  (`sign_decPerm`), so the decoded codes enumerate the permutations (`isEnum_decPerm`) and a
  sum over all permutations is a sum over the codes (`sum_perm_eq_codes`).
* **Certificates.** `codeInc_polyTime` (a fold with a carry), `decN_polyTime` (a fold whose
  numeric state is bounded), `codeList_polyTime` (the odometer: the first `pad` codes,
  polynomial-time in `(n, pad)`).
-/

namespace TC0SubExp.Uniform.Side

namespace PermList

/-! ## Codes and their successor -/

/-- The successor of a code: the increment in the mixed radix whose digit `k` has the radix
`n - k` (the number of digits from it to the end). -/
@[blueprint "uni:pl-code-inc"
  (statement := /-- The successor of a code $(c_0,\dots,c_{n-1})$: the increment in the mixed
    radix $(n,n-1,\dots,1)$, little-endian (the digit $c_k$ has the radix $n-k$; the last code
    wraps to the zero code). -/)]
def codeInc : List ℕ → List ℕ
  | [] => []
  | c :: cs => if c < cs.length then (c + 1) :: cs else 0 :: codeInc cs

/-- The value of a code in the mixed radix. -/
@[blueprint "uni:pl-code-val"
  (statement := /-- The value of a code in the mixed radix:
    $\mathrm{val}(c::cs)=c+(|cs|+1)\,\mathrm{val}(cs)$, $\mathrm{val}([])=0$. -/)]
def codeVal : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + (cs.length + 1) * codeVal cs

/-- A code: every digit is below its radix. -/
@[blueprint "uni:pl-code-ok"
  (statement := /-- A list $(c_0,\dots,c_{n-1})$ is a code if $c_k\le n-1-k$ for every $k$. -/)]
def CodeOK : List ℕ → Prop
  | [] => True
  | c :: cs => c ≤ cs.length ∧ CodeOK cs

@[blueprint "uni:pl-length-code-inc"
  (statement := /-- The successor keeps the length. -/)]
theorem length_codeInc : ∀ l : List ℕ, (codeInc l).length = l.length
  | [] => rfl
  | c :: cs => by
    unfold codeInc
    split_ifs
    · rfl
    · simp [length_codeInc cs]

@[blueprint "uni:pl-code-ok-code-inc"
  (statement := /-- The successor of a code is a code. -/)]
theorem codeOK_codeInc : ∀ l : List ℕ, CodeOK l → CodeOK (codeInc l)
  | [], _ => trivial
  | c :: cs, h => by
    unfold codeInc
    split_ifs with hc
    · exact ⟨hc, h.2⟩
    · exact ⟨Nat.zero_le _, codeOK_codeInc cs h.2⟩

@[blueprint "uni:pl-code-val-lt"
  (statement := /-- The value of a code of length $n$ is below $n!$. -/)]
theorem codeVal_lt : ∀ l : List ℕ, CodeOK l → codeVal l < l.length.factorial
  | [], _ => by simp [codeVal]
  | c :: cs, h => by
    have ih := codeVal_lt cs h.2
    have hc := h.1
    rw [codeVal, List.length_cons, Nat.factorial_succ]
    have : (cs.length + 1) * (codeVal cs + 1) ≤ (cs.length + 1) * cs.length.factorial :=
      Nat.mul_le_mul_left _ ih
    nlinarith

@[blueprint "uni:pl-code-val-code-inc"
  (statement := /-- The value of the successor of a code of length $n$ is the value plus one,
    modulo $n!$. -/)]
theorem codeVal_codeInc : ∀ l : List ℕ, CodeOK l →
    codeVal (codeInc l) = (codeVal l + 1) % l.length.factorial
  | [], _ => rfl
  | c :: cs, h => by
    have hv := codeVal_lt cs h.2
    unfold codeInc
    split_ifs with hc
    · rw [codeVal, codeVal, List.length_cons, Nat.mod_eq_of_lt]
      · ring
      · rw [Nat.factorial_succ]
        have : (cs.length + 1) * (codeVal cs + 1) ≤ (cs.length + 1) * cs.length.factorial :=
          Nat.mul_le_mul_left _ hv
        nlinarith
    · have hc' : c = cs.length := by have := h.1; omega
      rw [codeVal, codeVal, length_codeInc, codeVal_codeInc cs h.2, List.length_cons,
        Nat.factorial_succ, hc', zero_add, ← Nat.mul_mod_mul_left]
      congr 1
      ring

@[blueprint "uni:pl-code-val-inj"
  (statement := /-- Two codes of the same length with the same value are equal. -/)]
theorem codeVal_inj : ∀ a b : List ℕ, CodeOK a → CodeOK b → a.length = b.length →
    codeVal a = codeVal b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | c :: cs, d :: ds, ha, hb, hl, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [codeVal, hl] at hv
    have h1 : c < ds.length + 1 := by have := ha.1; omega
    have h2 : d < ds.length + 1 := by have := hb.1; omega
    have hm := congrArg (· % (ds.length + 1)) hv
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    subst hm
    have hv' : codeVal cs = codeVal ds := by
      have := Nat.add_left_cancel hv
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rw [codeVal_inj cs ds ha.2 hb.2 hl hv']

@[blueprint "uni:pl-code-zero"
  (statement := /-- The zero code of length $n$ is a code of value $0$. -/)]
theorem codeOK_zero (n : ℕ) : CodeOK (List.replicate n 0) ∧ codeVal (List.replicate n 0) = 0 := by
  induction n with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨⟨Nat.zero_le _, ih.1⟩, by rw [codeVal, ih.2]; ring⟩

@[blueprint "uni:pl-iterate-code-inc"
  (statement := /-- The $i$-th iterate of the successor from the zero code of length $n$ is a
    code of length $n$ and value $i\bmod n!$. -/)]
theorem iterate_codeInc (n i : ℕ) :
    (codeInc^[i] (List.replicate n 0)).length = n ∧ CodeOK (codeInc^[i] (List.replicate n 0)) ∧
      codeVal (codeInc^[i] (List.replicate n 0)) = i % n.factorial := by
  induction i with
  | zero =>
    have := codeOK_zero n
    exact ⟨List.length_replicate, this.1, by simp [this.2]⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [length_codeInc, h1], codeOK_codeInc _ h2, ?_⟩
    rw [codeVal_codeInc _ h2, h3, h1, Nat.mod_add_mod]

/-- The first `N` codes of length `n` (the odometer from the zero code). -/
@[blueprint "uni:pl-code-list"
  (statement := /-- The list of the first $N$ codes of length $n$: the iterates of the successor
    from the zero code. -/)]
def codeList (n N : ℕ) : List (List ℕ) := FoldTools.iterList codeInc (List.replicate n 0) N

@[blueprint "uni:pl-length-code-list"
  (statement := /-- The list of the first $N$ codes has length $N$. -/)]
theorem length_codeList (n N : ℕ) : (codeList n N).length = N := by
  simp [codeList, FoldTools.iterList]

@[blueprint "uni:pl-mem-code-list-of"
  (statement := /-- Every element of the list of the first $N$ codes of length $n$ is a code of
    length $n$. -/)]
theorem codeOK_of_mem_codeList {n N : ℕ} {c : List ℕ} (h : c ∈ codeList n N) :
    CodeOK c ∧ c.length = n := by
  simp only [codeList, FoldTools.iterList, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h
  exact ⟨(iterate_codeInc n i).2.1, (iterate_codeInc n i).1⟩

@[blueprint "uni:pl-code-list-nodup"
  (statement := /-- The list of the first $n!$ codes of length $n$ has no repetition. -/)]
theorem codeList_nodup (n : ℕ) : (codeList n n.factorial).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
  have h1 := (iterate_codeInc n i).2.2
  have h2 := (iterate_codeInc n j).2.2
  rw [List.mem_range] at hi hj
  rw [hij, h2, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
  exact h1.symm

@[blueprint "uni:pl-mem-code-list"
  (statement := /-- The list of the first $n!$ codes of length $n$ contains exactly the codes of
    length $n$. -/)]
theorem mem_codeList (n : ℕ) (c : List ℕ) :
    c ∈ codeList n n.factorial ↔ CodeOK c ∧ c.length = n := by
  refine ⟨codeOK_of_mem_codeList, fun ⟨hc, hl⟩ => ?_⟩
  simp only [codeList, FoldTools.iterList, List.mem_map, List.mem_range]
  have hv := codeVal_lt c hc
  rw [hl] at hv
  refine ⟨codeVal c, hv, ?_⟩
  obtain ⟨h1, h2, h3⟩ := iterate_codeInc n (codeVal c)
  exact codeVal_inj _ _ h2 hc (by rw [h1, hl]) (by rw [h3, Nat.mod_eq_of_lt hv])

/-! ## Decoding a code into a permutation -/

/-- The transposition of two numbers, applied to a number. -/
@[blueprint "uni:pl-swap-n"
  (statement := /-- The transposition $(a\,b)$ of $\mathbb N$ applied to $v$. -/)]
def swapN (a b v : ℕ) : ℕ := if v = a then b else if v = b then a else v

/-- The decoding of a code at the offset `i` on numbers: `τ_i τ_{i+1} ⋯` applied to `v`. -/
@[blueprint "uni:pl-dec-n"
  (statement := /-- The decoding of a code at the offset $i$, applied to $v$:
    $\mathrm{dec}_i(c::cs)(v)=(i\;\,i{+}c)\bigl(\mathrm{dec}_{i+1}(cs)(v)\bigr)$,
    $\mathrm{dec}_i([])(v)=v$. The index list of the permutation of a code $c$ of length $n$ is
    $(\mathrm{dec}_0(c)(0),\dots,\mathrm{dec}_0(c)(n-1))$. -/)]
def decN : ℕ → List ℕ → ℕ → ℕ
  | _, [], v => v
  | i, c :: cs, v => swapN i (i + c) (decN (i + 1) cs v)

/-- The decoding of a code at the offset `i` into a permutation of `ι`, through `P : ℕ → ι`. -/
@[blueprint "uni:pl-dec-perm"
  (statement := /-- The decoding of a code into a permutation of a type $\iota$ through a map
    $P:\mathbb N\to\iota$: the product $\prod_k(P(i{+}k)\;\,P(i{+}k{+}c_k))$ of
    transpositions. -/)]
def decPerm {ι : Type*} [DecidableEq ι] (P : ℕ → ι) : ℕ → List ℕ → Equiv.Perm ι
  | _, [] => 1
  | i, c :: cs => Equiv.swap (P i) (P (i + c)) * decPerm P (i + 1) cs

@[blueprint "uni:pl-swap-n-swap-n"
  (statement := /-- A transposition is an involution. -/)]
theorem swapN_swapN (a b v : ℕ) : swapN a b (swapN a b v) = v := by
  unfold swapN
  split_ifs <;> omega

@[blueprint "uni:pl-dec-n-lt"
  (statement := /-- The decoding of a code of length $n-i$ at the offset $i$ maps $[0,n)$ into
    itself. -/)]
theorem decN_lt : ∀ (c : List ℕ) (i n v : ℕ), CodeOK c → i + c.length = n → v < n →
    decN i c v < n
  | [], _, _, _, _, _, hv => hv
  | c :: cs, i, n, v, hc, hn, hv => by
    have h := decN_lt cs (i + 1) n v hc.2 (by simp at hn; omega) hv
    have := hc.1
    simp only [List.length_cons] at hn
    simp only [decN, swapN]
    split_ifs <;> omega

@[blueprint "uni:pl-dec-n-of-lt"
  (statement := /-- The decoding at the offset $i$ fixes every $v<i$. -/)]
theorem decN_of_lt : ∀ (c : List ℕ) (i v : ℕ), v < i → decN i c v = v
  | [], _, _, _ => rfl
  | c :: cs, i, v, hv => by
    rw [decN, decN_of_lt cs (i + 1) v (by omega), swapN, ite_eq_right (by omega),
      ite_eq_right (by omega)]

@[blueprint "uni:pl-dec-n-self"
  (statement := /-- The decoding of $c::cs$ at the offset $i$ maps $i$ to $i+c$. -/)]
theorem decN_self (c : ℕ) (cs : List ℕ) (i : ℕ) : decN i (c :: cs) i = i + c := by
  rw [decN, decN_of_lt cs (i + 1) i (by omega), swapN, ite_eq_left rfl]

@[blueprint "uni:pl-dec-n-inj"
  (statement := /-- \textbf{The decoding is injective on codes}: two codes of the same length
    whose decodings at the offset $i$ agree on $[0,i+n)$ are equal. -/)]
theorem decN_inj : ∀ (c c' : List ℕ) (i : ℕ), CodeOK c → CodeOK c' → c.length = c'.length →
    (∀ v < i + c.length, decN i c v = decN i c' v) → c = c'
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | c :: cs, d :: ds, i, hc, hd, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have h0 := h i (by simp)
    rw [decN_self, decN_self] at h0
    have hcd : c = d := by omega
    subst hcd
    refine congrArg _ (decN_inj cs ds (i + 1) hc.2 hd.2 hl fun v hv => ?_)
    have := h v (by simp; omega)
    rw [decN, decN] at this
    have := congrArg (swapN i (i + c)) this
    rwa [swapN_swapN, swapN_swapN] at this

section Perm

variable {ι : Type*} [DecidableEq ι]

@[blueprint "uni:pl-dec-perm-apply"
  (statement := /-- If $P$ is injective on $[0,n)$, the permutation decoded from a code of
    length $n-i$ at the offset $i$ maps $P(v)$ to $P(\mathrm{dec}_i(c)(v))$ for every
    $v<n$. -/)]
theorem decPerm_apply {P : ℕ → ι} {n : ℕ} (hP : ∀ a < n, ∀ b < n, P a = P b → a = b) :
    ∀ (c : List ℕ) (i : ℕ), CodeOK c → i + c.length = n → ∀ v < n,
      decPerm P i c (P v) = P (decN i c v)
  | [], _, _, _, _, _ => rfl
  | c :: cs, i, hc, hn, v, hv => by
    simp only [List.length_cons] at hn
    have hw := decN_lt cs (i + 1) n v hc.2 (by omega) hv
    have hc1 := hc.1
    rw [decPerm, Equiv.Perm.mul_apply, decPerm_apply hP cs (i + 1) hc.2 (by omega) v hv, decN,
      Equiv.swap_apply_def, swapN]
    have hi : i < n := by omega
    have hic : i + c < n := by omega
    by_cases h1 : decN (i + 1) cs v = i
    · rw [ite_eq_left (by rw [h1]), ite_eq_left h1]
    · rw [ite_eq_right fun h => h1 (hP _ hw _ hi h), ite_eq_right h1]
      by_cases h2 : decN (i + 1) cs v = i + c
      · rw [ite_eq_left (by rw [h2]), ite_eq_left h2]
      · rw [ite_eq_right fun h => h2 (hP _ hw _ hic h), ite_eq_right h2]

/-- The sign of a code: the product of `-1` over its nonzero digits. -/
@[blueprint "uni:pl-sgn-code"
  (statement := /-- The sign of a code: $\prod_k(-1)^{[c_k\ne0]}$. -/)]
def sgnCode (c : List ℕ) : ℤ := (c.map fun d => if d = 0 then 1 else -1).prod

@[blueprint "uni:pl-sign-dec-perm"
  (statement := /-- If $P$ is injective on $[0,n)$, the sign of the permutation decoded from a
    code of length $n-i$ at the offset $i$ is the sign of the code. -/)]
theorem sign_decPerm [Fintype ι] {P : ℕ → ι} {n : ℕ}
    (hP : ∀ a < n, ∀ b < n, P a = P b → a = b) :
    ∀ (c : List ℕ) (i : ℕ), CodeOK c → i + c.length = n →
      ((Equiv.Perm.sign (decPerm P i c) : ℤˣ) : ℤ) = sgnCode c
  | [], _, _, _ => by simp [decPerm, sgnCode]
  | c :: cs, i, hc, hn => by
    simp only [List.length_cons] at hn
    have hc1 := hc.1
    have ih := sign_decPerm hP cs (i + 1) hc.2 (by omega)
    rw [decPerm, Equiv.Perm.sign_mul, Units.val_mul, ih, Equiv.Perm.sign_swap']
    simp only [sgnCode, List.map_cons, List.prod_cons]
    by_cases h : c = 0
    · subst h; simp
    · rw [ite_eq_right (fun e => h (by have := hP _ (by omega) _ (by omega) e; omega)),
        ite_eq_right h]
      simp

@[blueprint "uni:pl-is-enum-dec-perm"
  (statement := /-- \textbf{The codes enumerate the permutations.} If $\iota$ has $n$ elements
    and $P:\mathbb N\to\iota$ is injective on $[0,n)$, the permutations decoded from the first
    $n!$ codes of length $n$ enumerate the permutations of $\iota$ (no repetition, every
    permutation). -/)]
theorem isEnum_decPerm [Fintype ι] {P : ℕ → ι}
    (hP : ∀ a < Fintype.card ι, ∀ b < Fintype.card ι, P a = P b → a = b) :
    IsEnum ((codeList (Fintype.card ι) (Fintype.card ι).factorial).map (decPerm P 0)) := by
  set n := Fintype.card ι
  have hnd : ((codeList n n.factorial).map (decPerm P 0)).Nodup := by
    refine List.Nodup.map_on (fun c hc c' hc' hcc => ?_) (codeList_nodup n)
    obtain ⟨hc1, hc2⟩ := codeOK_of_mem_codeList hc
    obtain ⟨hc1', hc2'⟩ := codeOK_of_mem_codeList hc'
    refine decN_inj c c' 0 hc1 hc1' (by rw [hc2, hc2']) fun v hv => ?_
    rw [zero_add, hc2] at hv
    have e := congrArg (fun σ : Equiv.Perm ι => σ (P v)) hcc
    rw [decPerm_apply hP c 0 hc1 (by omega) v hv, decPerm_apply hP c' 0 hc1' (by omega) v hv] at e
    exact hP _ (decN_lt c 0 n v hc1 (by omega) hv) _ (decN_lt c' 0 n v hc1' (by omega) hv) e
  refine ⟨hnd, fun σ => ?_⟩
  have hcard : ((codeList n n.factorial).map (decPerm P 0)).toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup hnd, List.length_map, length_codeList, Fintype.card_perm]
  rw [← List.mem_toFinset, hcard]
  exact Finset.mem_univ σ

@[blueprint "uni:pl-sum-perm-eq-codes"
  (statement := /-- \textbf{A sum over the permutations is a sum over the codes}: if $\iota$ has
    $n$ elements and $P$ is injective on $[0,n)$, then
    $\sum_\sigma f(\sigma)=\sum_{c}f(\mathrm{decPerm}_P(c))$ over the first $n!$ codes of length
    $n$. -/)]
theorem sum_perm_eq_codes [Fintype ι] {M : Type*} [AddCommMonoid M] {P : ℕ → ι}
    (hP : ∀ a < Fintype.card ι, ∀ b < Fintype.card ι, P a = P b → a = b)
    (f : Equiv.Perm ι → M) :
    ∑ σ, f σ = ((codeList (Fintype.card ι) (Fintype.card ι).factorial).map
      fun c => f (decPerm P 0 c)).sum := by
  rw [(isEnum_decPerm hP).sum_eq, List.map_map]
  rfl

end Perm

/-! ## Folds for the certificates -/

@[blueprint "uni:pl-lt-length-of-code-ok"
  (statement := /-- Every digit of a code of length $n$ is below $n$. -/)]
theorem lt_length_of_codeOK : ∀ (l : List ℕ), CodeOK l → ∀ e ∈ l, e < l.length
  | [], _, _, h => by simp at h
  | c :: cs, hc, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · have := hc.1; simp; omega
    · have := lt_length_of_codeOK cs hc.2 e he; simp; omega

/-- The step of the successor as a left fold: the carry and the digits written so far; `n` is
the length of the code. -/
@[blueprint "uni:pl-inc-step"
  (statement := /-- The step of the successor as a left fold over the digits of a code of
    length $n$: with the carry set, the digit $c$ at the position $k$ (the number of digits
    written) becomes $c+1$ (carry cleared) if $c+1<n-k$ and $0$ (carry kept) otherwise; without
    the carry it is copied. -/)]
def incStep (n : ℕ) (st : Bool × List ℕ) (c : ℕ) : Bool × List ℕ :=
  if st.1 then
    (if c + 1 < n - st.2.length then (false, st.2 ++ [c + 1]) else (true, st.2 ++ [0]))
  else (false, st.2 ++ [c])

@[blueprint "uni:pl-foldl-inc-step"
  (statement := /-- The fold of the step over the digits $l$, from the carry $b$ and the digits
    $o$ written, with $n=|o|+|l|$, ends with $o$ followed by the successor of $l$ if $b$ and by
    $l$ otherwise. -/)]
theorem foldl_incStep : ∀ (l : List ℕ) (b : Bool) (o : List ℕ),
    (l.foldl (incStep (o.length + l.length)) (b, o)).2 = o ++ (if b then codeInc l else l)
  | [], b, o => by cases b <;> simp [codeInc]
  | c :: r, b, o => by
    have hn : ∀ x : ℕ, o.length + (c :: r).length = (o ++ [x]).length + r.length := by
      intro x; simp; omega
    rw [List.foldl_cons]
    cases b
    · rw [incStep, hn c]
      simp only [Bool.false_eq_true, ite_false]
      rw [foldl_incStep r false (o ++ [c])]
      simp
    · simp only [incStep, ite_true]
      have hr : o.length + (c :: r).length - o.length = r.length + 1 := by simp
      rw [hr]
      by_cases hc : c + 1 < r.length + 1
      · rw [ite_eq_left hc, hn (c + 1), foldl_incStep r false (o ++ [c + 1])]
        simp [codeInc, show c < r.length by omega]
      · rw [ite_eq_right hc, hn 0, foldl_incStep r true (o ++ [0])]
        simp [codeInc, show ¬ c < r.length by omega]

@[blueprint "uni:pl-code-inc-eq-foldl"
  (statement := /-- The successor is the fold of its step from the carry $1$. -/)]
theorem codeInc_eq_foldl (l : List ℕ) : codeInc l = (l.foldl (incStep l.length) (true, [])).2 := by
  have := foldl_incStep l true []
  simp only [List.length_nil, zero_add, List.nil_append, ite_true] at this
  exact this.symm

@[blueprint "uni:pl-foldl-inc-step-bound"
  (statement := /-- The fold of the step keeps the digits written at most $B$ if the digits read
    are below $B$, and writes one digit per digit read. -/)]
theorem foldl_incStep_bound (n B : ℕ) : ∀ (t : List ℕ) (st : Bool × List ℕ),
    (∀ e ∈ st.2, e ≤ B) → (∀ e ∈ t, e + 1 ≤ B) →
      (∀ e ∈ (t.foldl (incStep n) st).2, e ≤ B) ∧
        (t.foldl (incStep n) st).2.length = st.2.length + t.length
  | [], st, h, _ => ⟨h, by simp⟩
  | c :: r, st, h, ht => by
    rw [List.foldl_cons]
    have hc : c + 1 ≤ B := ht c (by simp)
    have h' : ∀ e ∈ (incStep n st c).2, e ≤ B := by
      intro e he
      unfold incStep at he
      split_ifs at he <;> simp only [List.mem_append, List.mem_singleton] at he <;>
        rcases he with he | he <;> first | exact h e he | omega
    have hl : (incStep n st c).2.length = st.2.length + 1 := by
      unfold incStep; split_ifs <;> simp
    obtain ⟨h1, h2⟩ := foldl_incStep_bound n B r _ h' fun e he => ht e (by simp [he])
    exact ⟨h1, by rw [h2, hl]; simp; omega⟩

@[blueprint "uni:pl-swap-n-le"
  (statement := /-- $(a\,b)(w)\le w+a+b$. -/)]
theorem swapN_le (a b w : ℕ) : swapN a b w ≤ w + (a + b) := by
  unfold swapN; split_ifs <;> omega

/-- The pairs `(i + k, c_k)` of a code at the offset `i`. -/
@[blueprint "uni:pl-idx-code"
  (statement := /-- The pairs $(i+k,c_k)$ of the digits of a code at the offset $i$. -/)]
def idxCode (i : ℕ) (c : List ℕ) : List (ℕ × ℕ) :=
  ((List.range c.length).map (i + ·)).zip c

@[blueprint "uni:pl-dec-n-eq-foldr"
  (statement := /-- The decoding is the right fold of the transpositions
    $(i{+}k\;\,i{+}k{+}c_k)$ over the digits. -/)]
theorem decN_eq_foldr : ∀ (c : List ℕ) (i v : ℕ),
    decN i c v = (idxCode i c).foldr (fun ab w => swapN ab.1 (ab.1 + ab.2) w) v
  | [], _, _ => rfl
  | c :: cs, i, v => by
    have h : idxCode i (c :: cs) = (i, c) :: idxCode (i + 1) cs := by
      simp only [idxCode, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map, add_zero, List.zip_cons_cons]
      congr 2
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one]
      omega
    rw [h, List.foldr_cons, decN, decN_eq_foldr cs (i + 1) v]

@[blueprint "uni:pl-foldl-swap-n-le"
  (statement := /-- A left fold of transpositions $(a\,a{+}b)$ from $w$ stays at most $w$ plus
    the sum of the $a+(a+b)$. -/)]
theorem foldl_swapN_le : ∀ (t : List (ℕ × ℕ)) (w : ℕ),
    t.foldl (fun w ab => swapN ab.1 (ab.1 + ab.2) w) w ≤
      w + (t.map fun ab => ab.1 + (ab.1 + ab.2)).sum
  | [], w => by simp
  | ab :: r, w => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    have := foldl_swapN_le r (swapN ab.1 (ab.1 + ab.2) w)
    have := swapN_le ab.1 (ab.1 + ab.2) w
    omega

section Cert

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold]

@[blueprint "uni:pl-code-inc-poly-time"
  (statement := /-- In a model with bounded folds, the successor of codes is
    polynomial-time. -/)]
theorem codeInc_polyTime : PolyTime codeInc := by
  obtain ⟨cB, hB⟩ := codeLen_bool_le
  obtain ⟨cN, hN⟩ := codeLen_natList_le
  obtain ⟨cP, hP⟩ := polyLe_pair
  have h := PolyTime.foldlPoly (l := fun l : List ℕ => l) (s := fun _ => (true, ([] : List ℕ)))
    (g := fun l => incStep l.length) PolyTime.id' (by fun_prop)
    (by unfold incStep; fun_prop)
    ⟨_, _, fun l j => by
      set t := (l.take j).foldl (incStep l.length) (true, [])
      set Q := codeLen l + 1
      have hQ : 1 ≤ Q := by omega
      obtain ⟨h1, h2⟩ := foldl_incStep_bound l.length (codeLen l + 1) (l.take j) (true, [])
        (by simp) fun e he => by
          have := le_codeLen_of_mem (List.mem_of_mem_take he); omega
      have hlen : t.2.length ≤ codeLen l := by
        change ((l.take j).foldl (incStep l.length) (true, [])).2.length ≤ _
        rw [h2]; simp only [List.length_nil, zero_add]
        exact (List.length_take_le' _ _).trans (length_le_codeLen l)
      have h3 : codeLen t.2 ≤ (2 * cN) * Q ^ 2 := by
        refine (hN t.2 (codeLen l) (codeLen l + 1) hlen h1).trans ?_
        have : (codeLen l + 1) * (codeLen l + 1 + 1) ≤ 2 * Q ^ 2 := by
          rw [show Q = codeLen l + 1 from rfl]; nlinarith
        nlinarith
      exact hP t.1 t.2 hQ ((hB _).trans (FoldTools.polyLe_one cB _)) h3⟩
  exact (PolyTime.snd h).congr fun l => (codeInc_eq_foldl l).symm

@[blueprint "uni:pl-dec-n-poly-time"
  (statement := /-- In a model with bounded folds, the decoding $(i,c,v)\mapsto
    \mathrm{dec}_i(c)(v)$ is polynomial-time (all numbers in unary). -/)]
theorem decN_polyTime : PolyTime fun p : (ℕ × List ℕ) × ℕ => decN p.1.1 p.1.2 p.2 := by
  have hidx : PolyTime fun p : (ℕ × List ℕ) × ℕ => idxCode p.1.1 p.1.2 := by
    unfold idxCode
    exact PolyTime.zipWithFO (f := fun _ (a b : ℕ) => (a, b)) (by fun_prop) (by fun_prop)
      (by fun_prop)
  have h := PolyTime.foldlNatLe
    (l := fun p : (ℕ × List ℕ) × ℕ => (idxCode p.1.1 p.1.2).reverse) (s := fun p => p.2)
    (g := fun _ w ab => swapN ab.1 (ab.1 + ab.2) w)
    (B := fun p => p.2 + ((idxCode p.1.1 p.1.2).map fun ab => ab.1 + (ab.1 + ab.2)).sum)
    (by fun_prop) (by fun_prop) (by unfold swapN; fun_prop) (by fun_prop)
    fun p j => by
      have h1 := foldl_swapN_le (((idxCode p.1.1 p.1.2).reverse).take j) p.2
      have h2 : ((((idxCode p.1.1 p.1.2).reverse).take j).map
          fun ab => ab.1 + (ab.1 + ab.2)).sum ≤
          ((idxCode p.1.1 p.1.2).map fun ab => ab.1 + (ab.1 + ab.2)).sum := by
        have e := congrArg (fun t : List (ℕ × ℕ) => (t.map fun ab => ab.1 + (ab.1 + ab.2)).sum)
          (List.take_append_drop j (idxCode p.1.1 p.1.2).reverse)
        simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse] at e
        omega
      omega
  exact h.congr fun p => by rw [decN_eq_foldr, List.foldl_reverse]

@[blueprint "uni:pl-code-list-poly-time"
  (statement := /-- \textbf{The odometer of the codes.} In a model with bounded folds, the map from
    $(n,\mathit{pad})$ (in unary) to the list of the first $\mathit{pad}$ codes of length $n$ is
    polynomial-time. For $\mathit{pad}\ge n!$ its first $n!$ entries are all the codes. -/)]
theorem codeList_polyTime : PolyTime fun y : ℕ × ℕ => codeList y.1 y.2 := by
  obtain ⟨cN, hN⟩ := codeLen_natList_le
  have hrep : PolyTime fun y : ℕ × ℕ => List.replicate y.1 (0 : ℕ) :=
    (PolyTime.map (f := fun (_ : ℕ × ℕ) (_ : ℕ) => (0 : ℕ)) (by fun_prop)
      (PolyTime.range (n := fun y : ℕ × ℕ => y.1) (by fun_prop))).congr fun y => by
        simp [List.map_const']
  refine PolyTime.iterList' (f := fun _ => codeInc) (s := fun y : ℕ × ℕ => List.replicate y.1 0)
    (n := fun y => y.2)
    (PolyTime.comp (g := fun p : (ℕ × ℕ) × List ℕ => p.2) codeInc_polyTime
      (PolyTime.snd PolyTime.id')) hrep (by fun_prop) ⟨cN, 2, fun y i _ => ?_⟩
    ⟨1, 1, fun y => ?_⟩
  · obtain ⟨h1, h2, _⟩ := iterate_codeInc y.1 i
    have hy : y.1 ≤ codeLen y := (le_codeLen_nat y.1).trans (codeLen_fst_le y.1 y.2)
    refine (hN _ y.1 y.1 h1.le fun e he => ?_).trans (Nat.mul_le_mul_left _ ?_)
    · have := lt_length_of_codeOK _ h2 e he; omega
    · rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  · have : y.2 ≤ codeLen y := (le_codeLen_nat y.2).trans (codeLen_snd_le y.1 y.2)
    simp only [pow_one, one_mul]
    omega

end Cert

end PermList

end TC0SubExp.Uniform.Side
