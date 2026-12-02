import TC0SubExp.Uniform.Cert.RestrictCert

/-!
# The enumeration of the assignments of a set of variables (stage U5, part VT2)

The library writes the sums over the assignments of a finite set `S` of variables in the order
of the instance `FinEnum (S → Bool)`: `Certified.sqSumExpr` (and through it
`Certified.descentHyps`) and `BlockProduct.sumRestrict` (the index set `Σ _ : S → Bool, ι`).
This module proves what that list is, and gives the first-order images of these definitions.

* **The order of Mathlib's instance** (`map_enum_pi_bool`, `enum_pi_bool`): for every type `α`
  with an enumeration `a_0, …, a_{k-1}`, `enum (α → Bool)` is the list over `m < 2 ^ k` of the
  functions `a_j ↦ bit (k - 1 - j) of m`: the binary expansion of `m`, the first element of
  `α` most significant, `false = 0` (`List.pi` puts the first factor outside, and
  `enum Bool = [false, true]`). Against `Cert.assignments`, which puts `true` first, the order
  is reversed (`map_piBits_range`): `piBits k m = (asgIdx k m).map not`.
* **The enumeration of a finite set** (`map_val_enum_finset`): `enum S` lists the elements of
  `S` in the order of the enumeration of the ambient type; over `Fin n` the first-order datum of
  `S` is the increasing list `s` of its elements (`finsetView`).
* **The partial assignments** `Layout.fix S a` of the enumeration have the views `fixPV n s m`
  (`fix_enum_get`), first-order in `n`, `s` and `m`.
* **Images**: `img_sqSumExpr` (`sqSumF`), `img_descentHyps` (`descentHypsF`),
  `img_toExpr_sumRestrict` and `img_toExpr_sumRestrict_ofView` (`sumRestrictView`). The number
  `2 ^ |S|` of terms is an argument `N` with the hypothesis `N = 2 ^ |s|` (naturals are unary in
  the model: `2 ^ |S|` must come from a bound of the input). The restrictions are taken by
  `restrictN k` (`Uniform/Cert/RestrictCert.lean`) under `opDepth e ≤ k`.
* Certificates: `fixPV_polyTime`, `sqSumF_polyTime`, `descentHypsF_polyTime`,
  `sumRestrictView_polyTime` (polynomial in the size of the input and `N`).
-/

namespace TC0SubExp

namespace CertFO

open Cert Certified

universe u w

/-! ### Binary expansions -/

/-- The binary expansion of `m` on `k` digits, the most significant digit first. -/
@[blueprint "uni:viewenum-pibits"
  (statement := /-- For $k,m\in\mathbb N$: the list $(m_{k-1},\dots,m_1,m_0)$ of the binary
    digits of $m$ (as truth values, $1=\mathrm{true}$), the most significant first. -/)]
def piBits (k m : ℕ) : List Bool := (List.range k).map fun j => m.testBit (k - 1 - j)

@[blueprint "uni:viewenum-pibits-succ"
  (statement := /-- The expansion on $k+1$ digits is the digit of weight $2^k$ followed by the
    expansion on $k$ digits. -/)]
theorem piBits_succ (k m : ℕ) : piBits (k + 1) m = m.testBit k :: piBits k m := by
  simp only [piBits, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_sub_cancel,
    Nat.sub_zero]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  simp only [Function.comp_apply]
  congr 1
  have := List.mem_range.1 hj
  omega

@[blueprint "uni:viewenum-pibits-two-pow-add"
  (statement := /-- Adding $2^k$ does not change the expansion on $k$ digits. -/)]
theorem piBits_two_pow_add (k m : ℕ) : piBits k (2 ^ k + m) = piBits k m := by
  unfold piBits
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [Nat.testBit_two_pow_add_gt (by omega)]

@[simp] theorem length_piBits (k m : ℕ) : (piBits k m).length = k := by simp [piBits]

@[blueprint "uni:viewenum-pibits-asgidx"
  (statement := /-- The binary expansion of $m$ is the negation of the $m$-th assignment
    $a^{(m)}$ of the enumeration of the encoding. -/)]
theorem piBits_eq_map_not (k m : ℕ) : piBits k m = (asgIdx k m).map not := by
  simp [piBits, asgIdx]

/-- The expansions of `0, …, 2 ^ (k + 1) - 1`: those of `0, …, 2 ^ k - 1` behind `false`, then
behind `true`. -/
@[blueprint "uni:viewenum-map-pibits-range-succ"
  (statement := /-- The expansions of $0,\dots,2^{k+1}-1$ are those of $0,\dots,2^k-1$ behind $0$,
    then behind $1$. -/)]
theorem map_piBits_range_succ (k : ℕ) :
    (List.range (2 ^ (k + 1))).map (piBits (k + 1)) =
      ((List.range (2 ^ k)).map (piBits k)).map (false :: ·) ++
        ((List.range (2 ^ k)).map (piBits k)).map (true :: ·) := by
  rw [pow_succ, Nat.mul_two, List.range_add, List.map_append, List.map_map, List.map_map,
    List.map_map]
  congr 1
  · refine List.map_congr_left fun m hm => ?_
    have hm := List.mem_range.1 hm
    simp [piBits_succ, Nat.testBit_eq_false_of_lt hm]
  · refine List.map_congr_left fun m hm => ?_
    have hm := List.mem_range.1 hm
    simp [piBits_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hm,
      piBits_two_pow_add]

/-- **The permutation against `Cert.assignments`**: the expansions of `0, …, 2 ^ k - 1` are the
assignments of the encoding in the reverse order. -/
@[blueprint "uni:viewenum-pibits-reverse"
  (statement := /-- The list of the binary expansions of $0,\dots,2^k-1$ (most significant
    digit first) is the enumeration of $\{0,1\}^k$ of the encoding in the reverse order. -/)]
theorem map_piBits_range : ∀ k : ℕ,
    (List.range (2 ^ k)).map (piBits k) = (Cert.assignments k).reverse
  | 0 => rfl
  | k + 1 => by
    rw [map_piBits_range_succ, map_piBits_range k, Cert.assignments, List.reverse_append,
      List.map_reverse, List.map_reverse]

@[blueprint "uni:viewenum-pibits-inj"
  (statement := /-- Two numbers $<2^k$ with the same expansion on $k$ digits are equal. -/)]
theorem piBits_injOn {k m m' : ℕ} (hm : m < 2 ^ k) (hm' : m' < 2 ^ k)
    (h : piBits k m = piBits k m') : m = m' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < k
  · have := congrArg (fun l => l[k - 1 - i]?) h
    simp only [piBits, List.getElem?_map, List.getElem?_range (show k - 1 - i < k by omega),
      Option.map_some, Option.some.injEq] at this
    rwa [show k - 1 - (k - 1 - i) = i by omega] at this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm' (Nat.pow_le_pow_right two_pos (by omega)))]

@[blueprint "uni:viewenum-nodup-pibits"
  (statement := /-- The expansions of $0,\dots,2^k-1$ are distinct. -/)]
theorem nodup_map_piBits (k : ℕ) : ((List.range (2 ^ k)).map (piBits k)).Nodup :=
  (List.nodup_range).map_on fun _ hm _ hm' h =>
    piBits_injOn (List.mem_range.1 hm) (List.mem_range.1 hm') h

/-! ### The order of `FinEnum (α → Bool)` -/

@[simp, blueprint "uni:viewenum-enum-bool"
  (statement := /-- The enumeration of the truth values is $(0,1)$. -/)]
theorem enum_bool : enum Bool = [false, true] := by
  rw [enum, instFinEnumBool, toList_ofList]
  decide

/-- The functions on the members of a list without repetition, as the lists of their values,
in the order of `List.pi`. -/
@[blueprint "uni:viewenum-map-pi-bool"
  (statement := /-- For a list $l$ without repetitions, the functions $l\to\{0,1\}$ in the order of
    \texttt{List.pi} (first element outside, $0$ first), written as lists of values, are the
    expansions of $0,\dots,2^{|l|}-1$. -/)]
theorem map_pi_bool {α : Type u} [DecidableEq α] : ∀ l : List α, l.Nodup →
    (l.pi fun _ => [false, true]).map
        (fun f => l.map fun x => if h : x ∈ l then f x h else false) =
      (List.range (2 ^ l.length)).map (piBits l.length)
  | [], _ => rfl
  | i :: l, hl => by
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    have ih := map_pi_bool l (List.nodup_cons.1 hl).2
    rw [List.length_cons, map_piBits_range_succ, ← ih, List.pi_cons]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.map_map]
    congr 1 <;> refine List.map_congr_left fun f _ => ?_ <;>
      simp only [Function.comp_apply, List.map_cons, List.mem_cons, true_or, dite_true,
        List.Pi.cons_def] <;>
      refine congrArg _ (List.map_congr_left fun x hx => ?_) <;>
      simp [hx, show x ≠ i from fun e => hi (e ▸ hx)]

/-- **What Mathlib's instance gives for `α → Bool`**, read on the enumeration of `α`: the
functions in the order of the binary expansions of `0, …, 2 ^ k - 1`. -/
@[blueprint "uni:viewenum-map-enum-pi-bool"
  (statement := /-- For a type $\alpha$ with the enumeration $a_0,\dots,a_{k-1}$: the
    enumeration of $\{0,1\}^\alpha$ given by the instance, each function written as the list
    $(f(a_0),\dots,f(a_{k-1}))$, is the list of the binary expansions of $0,1,\dots,2^k-1$ (the
    most significant digit first, $1=\mathrm{true}$). -/)]
theorem map_enum_pi_bool (α : Type u) [FinEnum α] :
    (enum (α → Bool)).map (fun g => (enum α).map g) =
      (List.range (2 ^ (enum α).length)).map (piBits (enum α).length) := by
  have hpi : (List.Pi.enum fun _ : α => Bool).map (fun g => (enum α).map g) =
      (List.range (2 ^ (enum α).length)).map (piBits (enum α).length) := by
    rw [← map_pi_bool (enum α) (nodup_enum α), List.Pi.enum, List.map_map]
    simp only [enum, enum_bool.symm]
    refine List.map_congr_left fun f _ => ?_
    simp [FinEnum.mem_toList]
  have hnd : (List.Pi.enum fun _ : α => Bool).Nodup :=
    List.Nodup.of_map _ (hpi ▸ nodup_map_piBits _)
  rw [← hpi]
  congr 1
  rw [enum, List.Pi.finEnum, toList_ofList, hnd.dedup]

/-- The function of `α → Bool` at the position `m` of the enumeration. -/
@[blueprint "uni:viewenum-fun-at"
  (statement := /-- For a type $\alpha$ with the enumeration $a_0,\dots,a_{k-1}$ and $m<2^k$:
    the function $a_j\mapsto m_{k-1-j}$ (the binary digit of $m$ of weight $2^{k-1-j}$). -/)]
def funAt (α : Type u) [FinEnum α] (m : ℕ) (a : α) : Bool :=
  m.testBit ((enum α).length - 1 - (enum α).idxOf a)

@[blueprint "uni:viewenum-map-fun-at"
  (statement := /-- The function at position $m$, read on the enumeration of $\alpha$, is the
    expansion of $m$. -/)]
theorem map_funAt (α : Type u) [FinEnum α] (m : ℕ) :
    (enum α).map (funAt α m) = piBits (enum α).length m := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, funAt, piBits, List.getElem_range]
  rw [List.Nodup.idxOf_getElem (nodup_enum α) j (by simpa using h₁)]

/-- **The enumeration of `α → Bool` in closed form.** -/
@[blueprint "uni:viewenum-enum-pi-bool"
  (statement := /-- The enumeration of $\{0,1\}^\alpha$ given by the instance is
    $(f_0,f_1,\dots,f_{2^k-1})$ with $f_m(a_j)=m_{k-1-j}$. -/)]
theorem enum_pi_bool (α : Type u) [FinEnum α] :
    enum (α → Bool) = (List.range (2 ^ (enum α).length)).map (funAt α) := by
  have hinj : Function.Injective fun g : α → Bool => (enum α).map g := by
    intro g g' h
    funext a
    have := congrArg (fun l => l[(enum α).idxOf a]?) h
    simp only [List.getElem?_map] at this
    have hm : a ∈ enum α := FinEnum.mem_toList a
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hm)] at this
    simpa [List.getElem_idxOf] using this
  apply (List.map_injective_iff.2 hinj)
  rw [map_enum_pi_bool, List.map_map]
  exact List.map_congr_left fun m _ => (map_funAt α m).symm

/-! ### The enumeration of a finite set and the partial assignments of the enumeration -/

@[blueprint "uni:viewenum-tolist-oflist-inst"
  (statement := /-- The enumeration given by an exhaustive list is the list without repetitions, for
    every decision procedure of equality. -/)]
theorem toList_ofList_inst {α : Type u} (inst : DecidableEq α) (xs : List α)
    (h : ∀ x : α, x ∈ xs) : @FinEnum.toList α (@FinEnum.ofList α inst xs h) =
      @List.dedup α inst xs := by
  let := inst
  exact toList_ofList xs h

@[blueprint "uni:viewenum-dedup-inst"
  (statement := /-- Removing the repetitions of a list without repetitions changes nothing, for
    every decision procedure of equality. -/)]
theorem dedup_inst {α : Type u} (inst : DecidableEq α) {l : List α} (h : l.Nodup) :
    @List.dedup α inst l = l := by
  let := inst
  exact h.dedup

@[blueprint "uni:viewenum-enum-finset"
  (statement := /-- The enumeration of a finite subset $S$ of a type with an enumeration lists
    the elements of $S$ in the order of the enumeration of the type. -/)]
theorem map_val_enum_finset {X : Type u} [FinEnum X] [DecidableEq X] (S : Finset X) :
    (enum S).map Subtype.val = (enum X).filter (· ∈ S) := by
  have hnd := FinEnum.nodup_toList (α := S)
  rw [enum, FinEnum.Subtype.finEnum, toList_ofList_inst, dedup_inst]
  · simp only [enum]
    induction FinEnum.toList X with
    | nil => rfl
    | cons x l ih => by_cases hx : x ∈ S <;> simp [hx, ih]
  · refine (FinEnum.nodup_toList (α := X)).filterMap fun a a' b hb hb' => ?_
    by_cases ha : a ∈ S <;> by_cases ha' : a' ∈ S <;> simp [ha, ha'] at hb hb'
    exact congrArg Subtype.val (hb.trans hb'.symm)

/-- The first-order datum of a set of variables `S ⊆ {0, …, n - 1}`: its elements in increasing
order. -/
@[blueprint "uni:viewenum-finset-view"
  (statement := /-- The \emph{view} of a set $S\subseteq\{0,\dots,n-1\}$: the increasing list
    of its elements. -/)]
def finsetView (n : ℕ) (S : Finset (Fin n)) : List ℕ :=
  ((List.finRange n).filter (· ∈ S)).map Fin.val

@[blueprint "uni:viewenum-enum-finset-view"
  (statement := /-- The enumeration of $S\subseteq\{0,\dots,n-1\}$, as numbers, is the view
    of $S$. -/)]
theorem map_enum_finset_val {n : ℕ} (S : Finset (Fin n)) :
    (enum S).map (fun v => (v.1 : ℕ)) = finsetView n S := by
  rw [finsetView, ← enum_fin, ← map_val_enum_finset, List.map_map]
  rfl

@[blueprint "uni:viewenum-idxof-map"
  (statement := /-- The position of $f(x)$ in the image of a list under an injective $f$ is the
    position of $x$. -/)]
theorem idxOf_map_of_injective {β : Type u} {γ : Type w} {iβ : BEq β}
    (hβ : ∀ a b : β, (a == b) = true ↔ a = b) [BEq γ] [LawfulBEq γ] {f : β → γ}
    (hf : Function.Injective f) (x : β) :
    ∀ l : List β, (l.map f).idxOf (f x) = @List.idxOf β iβ x l
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_of_injective hβ hf x l]
    have : (f b == f x) = (b == x) := by rw [Bool.eq_iff_iff, beq_iff_eq, hβ, hf.eq_iff]
    rw [this]

/-- The number of entries of `s` below `v`: the position of `v` in an increasing list. -/
@[blueprint "uni:viewenum-pos-in"
  (statement := /-- The number of entries of a list $s$ of numbers that are $<v$. -/)]
def posIn (s : List ℕ) (v : ℕ) : ℕ := (s.map fun x => if x < v then 1 else 0).sum

@[blueprint "uni:viewenum-pos-in-eq"
  (statement := /-- In an increasing list the number of entries below an entry $v$ is the
    position of $v$. -/)]
theorem posIn_eq_idxOf : ∀ {s : List ℕ}, s.Pairwise (· < ·) → ∀ {v : ℕ}, v ∈ s →
    posIn s v = s.idxOf v
  | [], _, _, hv => absurd hv List.not_mem_nil
  | a :: s, hs, v, hv => by
    obtain ⟨ha, hs⟩ := List.pairwise_cons.1 hs
    by_cases e : a = v
    · subst e
      have h0 : posIn s a = 0 := by
        simp only [posIn]
        rw [List.sum_eq_zero]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        simp [Nat.not_lt.2 (ha y hy).le]
      have h1 : posIn (a :: s) a = posIn s a := by simp [posIn]
      rw [h1, h0, List.idxOf_cons_self]
    · have hv' : v ∈ s := (List.mem_cons.1 hv).resolve_left (Ne.symm e)
      have hav : a < v := ha v hv'
      have ih := posIn_eq_idxOf hs hv'
      simp only [posIn, List.map_cons, List.sum_cons, hav, ite_true] at ih ⊢
      rw [List.idxOf_cons_ne _ e, ih]
      omega

@[blueprint "uni:viewenum-pairwise-finset-view"
  (statement := /-- The view of a set is strictly increasing. -/)]
theorem pairwise_finsetView (n : ℕ) (S : Finset (Fin n)) :
    (finsetView n S).Pairwise (· < ·) := by
  unfold finsetView
  rw [List.pairwise_map]
  exact (List.pairwise_lt_finRange n).filter _

/-- The view of the partial assignment at position `m` of the enumeration of `S → Bool`: the
variable `v < n` is fixed iff `v ∈ s`, to the binary digit of `m` of weight
`2 ^ (|s| - 1 - (position of v in s))`. -/
@[blueprint "uni:viewenum-fixpv"
  (statement := /-- For $n$, the view $s=(s_0,\dots,s_{k-1})$ of a set $S$ and $m<2^k$: the view
    of the partial assignment that fixes $s_j$ to the digit $m_{k-1-j}$ and leaves the other
    variables $<n$ free. -/)]
def fixPV (n : ℕ) (s : List ℕ) (m : ℕ) : PView :=
  (List.range n).map fun v =>
    bif s.any (fun x => decide (x = v)) then (true, m.testBit (s.length - 1 - posIn s v))
    else (false, false)

/-- The view of the partial assignment `Layout.fix S a` (in the proofs only). -/
@[blueprint "uni:viewenum-pvof"
  (statement := /-- The view of the partial assignment $S\mapsto a$ of $\{0,\dots,n-1\}$: $v$ fixed
    to $a(v)$ for $v\in S$, free otherwise. -/)]
def pvOf {n : ℕ} (S : Finset (Fin n)) (a : S → Bool) : PView :=
  (List.finRange n).map fun v => if h : v ∈ S then (true, a ⟨v, h⟩) else (false, false)

@[blueprint "uni:viewenum-fix-get-pvof"
  (statement := /-- The partial assignment $S\mapsto a$ is the one of its view. -/)]
theorem fix_get_pvOf {n : ℕ} (S : Finset (Fin n)) (a : S → Bool) (v : Fin n) :
    Layout.fix S a v = (pvOf S a).get v.1 := by
  have hv : v.1 < (pvOf S a).length := by simp [pvOf]
  rw [PView.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
  by_cases h : v ∈ S <;> simp [pvOf, Layout.fix, h]

@[blueprint "uni:viewenum-pvof-fun-at"
  (statement := /-- The view of $S\mapsto f_m$ is $\mathrm{fixPV}(n,s,m)$. -/)]
theorem pvOf_funAt {n : ℕ} (S : Finset (Fin n)) {s : List ℕ} (hs : finsetView n S = s)
    (m : ℕ) :
    pvOf S (funAt S m) = fixPV n s m := by
  have hs' : (enum S).map (fun v => (v.1 : ℕ)) = s := (map_enum_finset_val S).trans hs
  have hinj : Function.Injective fun v : S => (v.1 : ℕ) :=
    fun a b h => Subtype.ext (Fin.ext h)
  apply List.ext_getElem (by simp [pvOf, fixPV])
  intro v h₁ h₂
  have hv : v < n := by simpa [pvOf] using h₁
  simp only [pvOf, fixPV, List.getElem_map, List.getElem_finRange, List.getElem_range]
  have hmem : (⟨v, hv⟩ : Fin n) ∈ S ↔ v ∈ s := by
    rw [← hs, finsetView]
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
    constructor
    · exact fun h => ⟨_, h, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  by_cases h : (⟨v, hv⟩ : Fin n) ∈ S
  · have h' := hmem.1 h
    have hl : s.length = (enum S).length := by rw [← hs', List.length_map]
    have hany : (s.any fun x => decide (x = v)) = true := by simpa using h'
    rw [hany, Bool.cond_true, posIn_eq_idxOf (hs ▸ pairwise_finsetView n S) h']
    split_ifs with hc
    · simp only [funAt, hl, Prod.mk.injEq, true_and]
      congr 2
      rw [← hs']
      refine (idxOf_map_of_injective ?_ hinj _ (enum S)).symm
      exact fun a b => decide_eq_true_iff
    · exact absurd (by simpa using h) hc
  · have h' : v ∉ s := fun e => h (hmem.2 e)
    have hany : (s.any fun x => decide (x = v)) = false := by
      simpa using fun x (hx : x ∈ s) (e : x = v) => h' (e ▸ hx)
    rw [hany, Bool.cond_false]
    simp [h]

/-- **The partial assignments of the enumeration of `S → Bool`**: the `m`-th has the view
`fixPV n s m`. -/
@[blueprint "uni:viewenum-fix-enum-get"
  (statement := /-- For the view $s$ of $S\subseteq\{0,\dots,n-1\}$ and every $m$, the
    partial assignment $S\mapsto f_m$ of the $m$-th function of the enumeration of
    $\{0,1\}^S$ has the view $\mathrm{fixPV}(n,s,m)$. -/)]
theorem fix_enum_get {n : ℕ} (S : Finset (Fin n)) {s : List ℕ} (hs : finsetView n S = s)
    (m : ℕ) (v : Fin n) : Layout.fix S (funAt S m) v = (fixPV n s m).get v.1 := by
  rw [fix_get_pvOf, pvOf_funAt S hs]

@[blueprint "uni:viewenum-length-enum-finset"
  (statement := /-- The enumeration of $S$ has the length of its view. -/)]
theorem length_enum_finset {n : ℕ} (S : Finset (Fin n)) {s : List ℕ} (hs : finsetView n S = s) :
    (enum S).length = s.length := by
  rw [← hs, ← map_enum_finset_val, List.length_map]

/-! ### The images of the square sums, the descent hypotheses and the sums over restrictions -/

/-- The first-order image of `sqSumExpr S e`, from the image `E` of `e`, the view `s` of `S`,
the number `N = 2 ^ |s|` of terms and a bound `k` of the operation depth of `e`. -/
@[blueprint "uni:viewenum-sqsumf"
  (statement := /-- For $n$, $N$, the view $s$ of a set $S$, a bound $k$ and a first-order
    expression $E$: $\sum\bigl(E^{r_m}_k\cdot E^{r_m}_k\bigr)_{m<N}$ with
    $r_m=\mathrm{fixPV}(n,s,m)$ (restrictions at depth $k$). -/)]
def sqSumF (n N : ℕ) (s : List ℕ) (k : ℕ) (E : FExpr ℕ) : FExpr ℕ :=
  .sum ((List.range N).map fun m =>
    .mul (restrictN k (fixPV n s m) E) (restrictN k (fixPV n s m) E))

/-- **The image of a square sum.** -/
@[blueprint "uni:viewenum-img-sqsum"
  (statement := /-- For $S\subseteq\{0,\dots,n-1\}$ with the view $s$, $N=2^{|s|}$ and an
    expression $e$ over $\{0,\dots,n-1\}$ with $\mathrm{od}(e)\le k$: the erased first-order
    form of $\mathrm{SqSum}_S(e)$ is $\mathrm{sqSumF}(n,N,s,k,E)$, $E$ the erased first-order
    form of $e$. -/)]
theorem img_sqSumExpr {n : ℕ} (S : Finset (Fin n)) {s : List ℕ} (hs : finsetView n S = s)
    {N : ℕ} (hN : N = 2 ^ s.length) (e : Expr (Fin n)) {k : ℕ} (hk : e.opDepth ≤ k) :
    (ofExpr (sqSumExpr S e)).map Fin.val = sqSumF n N s k ((ofExpr e).map Fin.val) := by
  rw [sqSumExpr, enum_pi_bool, length_enum_finset S hs, ← hN]
  simp only [ofExpr, ofExprList_eq_map, List.map_map, FExpr.map, FExpr.mapList_eq_map, sqSumF]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, ofExpr, FExpr.map,
    restrictN_ofExpr (fun v => fix_enum_get S hs m v) e k hk]

/-- The first-order image of `descentHyps`: the data `(s_i, N_i)` of the blocks and the images
`E_0, …, E_r` of the level expressions. -/
@[blueprint "uni:viewenum-descent-hyps-f"
  (statement := /-- For the data $(s_i,N_i)_{i}$ of descent blocks and first-order expressions
    $E_0,\dots,E_r$: the judgements
    $\Rightarrow E_i=\mathrm{sqSumF}(n,N_{i+1},s_{i+1},k,E_{i+1})$, as far as both lists
    reach. -/)]
def descentHypsF (n k : ℕ) (Ds : List (List ℕ × ℕ)) (Es : List (FExpr ℕ)) :
    List (FJudgement ℕ) :=
  List.zipWith (fun d p => ⟨[], [.eq p.1 (sqSumF n d.2 d.1 k p.2)]⟩) Ds (Es.zip Es.tail)

/-- **The image of the descent hypotheses.** -/
@[blueprint "uni:viewenum-img-descent-hyps"
  (statement := /-- For descent blocks $B_1,\dots$ over $\{0,\dots,n-1\}$ with the views $s_i$
    and $N_i=2^{|s_i|}$, and expressions $h_0,\dots,h_r$ of operation depth $\le k$: the
    erased first-order forms of the adjacent-level judgements are
    $\mathrm{descentHypsF}(n,k,(s_i,N_i)_i,(H_j)_j)$, $H_j$ the erased form of $h_j$. -/)]
theorem img_descentHyps {n k : ℕ} :
    ∀ {Ss : List (Finset (Fin n))} {Ds : List (List ℕ × ℕ)},
      List.Forall₂ (fun S d => finsetView n S = d.1 ∧ d.2 = 2 ^ d.1.length) Ss Ds →
      ∀ {hs : List (Expr (Fin n))}, (∀ h ∈ hs, h.opDepth ≤ k) →
        (descentHyps Ss hs).map (fun J => (ofJ J).map Fin.val) =
          descentHypsF n k Ds (hs.map fun h => (ofExpr h).map Fin.val)
  | _, _, .nil, hs, _ => by
    match hs with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl
  | S :: Ss, d :: Ds, .cons hSd hrest, hs, hk => by
    match hs with
    | [] => rfl
    | [_] => rfl
    | h :: h' :: hs =>
      have ih := img_descentHyps hrest (hs := h' :: hs) fun x hx => hk x (List.mem_cons_of_mem _ hx)
      simp only [descentHyps, List.map_cons, descentHypsF, List.tail_cons, List.zip_cons_cons,
        List.zipWith_cons_cons, ofJ, FJudgement.map, ofAtom, FAtom.map, List.map_nil] at ih ⊢
      rw [ih, img_sqSumExpr S hSd.1 hSd.2 h' (hk h' (by simp))]

variable {ℓ : LView} {h : ℓ.OK}

/-- **The image of a sum over restrictions**, for a representation whose terms have views. -/
@[blueprint "uni:viewenum-img-sum-restrict"
  (statement := /-- If the term $i$ of $F$ has the view $v(i)$, $S$ has the view $s$ and
    $N=2^{|s|}$: the erased first-order form of $[\![\sum_{a\in\{0,1\}^S}F^{S\mapsto a}]\!]$
    is the expression of the view $\bigl(v(i)^{r_m}\bigr)_{m<N,\,i}$, $r_m=\mathrm{fixPV}(n,s,m)$,
    in the order of the enumeration of the instance. -/)]
theorem img_toExpr_sumRestrict {ι : Type w} [Fintype ι] [FinEnum ι]
    {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)}
    (hF : ∀ i, TermIs ℓ h F i (v i))
    (S : Finset (Fin ℓ.2.length)) {s : List ℕ} (hs : finsetView ℓ.2.length S = s) {N : ℕ}
    (hN : N = 2 ^ s.length) :
    (ofExpr (F.sumRestrict S).toExpr).map Fin.val =
      toF ℓ ((List.range N).flatMap fun m =>
        (enum ι).map fun i => TView.restrictTerm ℓ (fixPV ℓ.2.length s m) (v i)) := by
  rw [img_toExpr_termIs (v := fun p => TView.restrictTerm ℓ (pvOf S p.1) (v p.2))
    fun p => termIs_sumRestrict (hF p.2) S p.1 fun x => fix_get_pvOf S p.1 x,
    enum_sigma, enum_pi_bool, length_enum_finset S hs, ← hN, List.flatMap_map,
    List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun m _ => ?_
  simp only [List.map_map, Function.comp_def, pvOf_funAt S hs]

/-- The view of the sum over restrictions of the representation of a view. -/
@[blueprint "uni:viewenum-sum-restrict-view"
  (statement := /-- The view of $\sum_{a\in\{0,1\}^S}F^{S\mapsto a}$ for the representation
    $F$ of a view $t$: the concatenation over $m<N$ of the restrictions of $t$ by
    $\mathrm{fixPV}(n,s,m)$. -/)]
def sumRestrictView (ℓ : LView) (N : ℕ) (s : List ℕ) (t : TView) : TView :=
  (List.range N).flatMap fun m => TView.restrict ℓ (fixPV ℓ.2.length s m) t

@[blueprint "uni:viewenum-img-sum-restrict-of-view"
  (statement := /-- For a well-formed view $t$: the erased first-order form of the sum over the
    restrictions of its representation is the expression of
    $\mathrm{sumRestrictView}(\ell,N,s,t)$. -/)]
theorem img_toExpr_sumRestrict_ofView {t : TView} (ht : TView.WF ℓ t)
    (S : Finset (Fin ℓ.2.length)) {s : List ℕ} (hs : finsetView ℓ.2.length S = s) {N : ℕ}
    (hN : N = 2 ^ s.length) :
    (ofExpr ((ofView ℓ h t).sumRestrict S).toExpr).map Fin.val =
      toF ℓ (sumRestrictView ℓ N s t) := by
  rw [img_toExpr_sumRestrict (v := fun i => t[i]) (termIs_ofView ht) S hs hN, enum_fin]
  simp only [sumRestrictView, TView.restrict]
  congr 1
  refine List.flatMap_congr fun m _ => ?_
  exact map_finRange_getElem t _

/-! ### Certificates -/

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:viewenum-pibits-polytime"
  (statement := /-- The binary expansion of $m$ on $k$ digits is polynomial-time ($k$ in unary);
    so is the list of the expansions of $m<N$, the enumeration of $\{0,1\}^S$ read on the
    enumeration of $S$, for $N=2^{|S|}$ given in unary. -/)]
theorem piBits_polyTime {k m : α → ℕ} (hk : PolyTime k) (hm : PolyTime m) :
    PolyTime fun x => piBits (k x) (m x) := by
  unfold piBits
  fun_prop

@[fun_prop, blueprint "uni:viewenum-pos-in-polytime"
  (statement := /-- The number of entries below $v$ is polynomial-time. -/)]
theorem posIn_polyTime {s : α → List ℕ} {v : α → ℕ} (hs : PolyTime s) (hv : PolyTime v) :
    PolyTime fun x => posIn (s x) (v x) := by
  unfold posIn
  fun_prop

@[blueprint "uni:viewenum-tail-polytime"
  (statement := /-- The tail of a list is polynomial-time. -/)]
theorem tail_polyTime {β : Type} [HasCode β] {l : α → List β} (hl : PolyTime l) :
    PolyTime fun x => (l x).tail :=
  PolyTime.listCases (F := fun _ l => l.tail) (d := fun _ => []) (f := fun _ _ r => r)
    (fun _ => rfl) (fun _ _ _ => rfl) hl (by fun_prop) (by fun_prop)

@[fun_prop, blueprint "uni:viewenum-fixpv-polytime"
  (statement := /-- The view $\mathrm{fixPV}(n,s,m)$ is polynomial-time ($n$ in unary). -/)]
theorem fixPV_polyTime {n : α → ℕ} {s : α → List ℕ} {m : α → ℕ} (hn : PolyTime n)
    (hs : PolyTime s) (hm : PolyTime m) : PolyTime fun x => fixPV (n x) (s x) (m x) := by
  unfold fixPV
  fun_prop

@[fun_prop, blueprint "uni:viewenum-sqsumf-polytime"
  (statement := /-- For a constant $k$, $\mathrm{sqSumF}(n,N,s,k,E)$ is polynomial-time ($n$ and
    $N$ in unary: polynomial in $2^{|S|}$). -/)]
theorem sqSumF_polyTime (k : ℕ) {n N : α → ℕ} {s : α → List ℕ} {E : α → FExpr ℕ}
    (hn : PolyTime n) (hN : PolyTime N) (hs : PolyTime s) (hE : PolyTime E) :
    PolyTime fun x => sqSumF (n x) (N x) (s x) k (E x) := by
  unfold sqSumF
  fun_prop

@[fun_prop, blueprint "uni:viewenum-descent-hyps-f-polytime"
  (statement := /-- For a constant $k$, $\mathrm{descentHypsF}$ is polynomial-time. -/)]
theorem descentHypsF_polyTime (k : ℕ) {n : α → ℕ} {Ds : α → List (List ℕ × ℕ)}
    {Es : α → List (FExpr ℕ)} (hn : PolyTime n) (hD : PolyTime Ds) (hE : PolyTime Es) :
    PolyTime fun x => descentHypsF (n x) k (Ds x) (Es x) := by
  unfold descentHypsF
  have hz : PolyTime fun x => (Es x).zip (Es x).tail := by
    have ht := tail_polyTime hE
    exact PolyTime.zipWithFO (f := fun _ (a b : FExpr ℕ) => (a, b)) (by fun_prop) hE ht
  exact PolyTime.zipWithFO
    (f := fun x (d : List ℕ × ℕ) (p : FExpr ℕ × FExpr ℕ) =>
      (⟨[], [.eq p.1 (sqSumF (n x) d.2 d.1 k p.2)]⟩ : FJudgement ℕ)) (by fun_prop) hD hz

@[fun_prop, blueprint "uni:viewenum-sum-restrict-view-polytime"
  (statement := /-- The view of a sum over restrictions is polynomial-time ($N$ in unary). -/)]
theorem sumRestrictView_polyTime {ℓ : α → LView} {N : α → ℕ} {s : α → List ℕ}
    {t : α → TView}
    (hℓ : PolyTime ℓ) (hN : PolyTime N) (hs : PolyTime s) (ht : PolyTime t) :
    PolyTime fun x => sumRestrictView (ℓ x) (N x) (s x) (t x) := by
  unfold sumRestrictView
  fun_prop

end Certs

end CertFO

end TC0SubExp
