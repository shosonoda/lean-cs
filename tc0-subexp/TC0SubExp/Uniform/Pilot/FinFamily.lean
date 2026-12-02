import TC0SubExp.Uniform.Pilot.CopyUniformCert
import TC0SubExp.Cert.Encoding

/-!
# Families indexed by `Fin m` as first-order data (stage U4, part F)

A generator of the compile layer takes families `x : (t : Fin m) → Interface V (Bs t)`,
`P : Fin m → Sequent V`, … whose index type depends on the datum `m`. Such a family has no code,
but the list of its values (`List.ofFn`) has one. The convention of this file:

* a **certificate** assumes `PolyTime fun ξ => List.ofFn (f ξ)` for a family `f` of coded values,
  and `PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign` and `… (x ξ t).mags` for a family of
  interfaces (the form of `Arith/SumLawsCert.lean`); a family of premise realizers is indexed
  by numbers, `σ : ℕ → Derivation V`, used at `σ t` for `t : Fin m`;
* a **generator** reads a family under an index that is a number through `finExt m f d n`
  (the value at `n < m`, the default `d` above): `finExt_polyTime` turns the list hypothesis
  into a certificate of `finExt` at any polynomial-time index, so a family read at a bound
  index (`fun p : α × ℕ => finExt (m p.1) (f p.1) d p.2`) is a coded function of the pair;
* the reindexing lemmas (`ofFn_eq_map_finExt`, `map_finRange_eq`, `flatMap_finRange_eq`) rewrite
  a list over `Fin m` to a list over `List.range m`, which `fun_prop` certifies;
* a family of interfaces of different widths is read as a family of pairs `⟨Bs t, x t⟩`
  (`famN`); its sign bits and magnitude bits are `finExt` of the families of sign bits and of
  magnitude bits (`famN_sign`, `famN_mags`), and the padding to a common width (`resize`) is
  certified from the magnitude bits (`resize_mags_polyTime`).

The default value of `finExt` is never seen by a statement: every lemma that evaluates it
assumes `n < m` (`finExt_of_lt`, `finExt_val`), or rewrites a list over `Fin m`.
-/

namespace TC0SubExp

universe u v

/-! ### Extension of a family over `Fin m` to the natural numbers -/

section FinExt

variable {β : Type u} {γ : Type v}

/-- A family over `Fin m`, read at a natural number: its value at `n < m`, the default `d`
above. -/
@[blueprint "uni:fin-ext"
  (statement := /-- For a family $f\colon\{0,\dots,m-1\}\to\beta$ and a default $d\in\beta$,
    the extension $\bar f(n):=f(n)$ for $n<m$ and $\bar f(n):=d$ for $n\ge m$. -/)]
def finExt (m : ℕ) (f : Fin m → β) (d : β) (n : ℕ) : β :=
  if h : n < m then f ⟨n, h⟩ else d

@[blueprint "uni:fin-ext-of-lt"
  (statement := /-- For $n<m$: $\bar f(n)=f(n)$. -/)]
theorem finExt_of_lt {m : ℕ} (f : Fin m → β) (d : β) {n : ℕ} (h : n < m) :
    finExt m f d n = f ⟨n, h⟩ := by
  simp [finExt, h]

@[simp, blueprint "uni:fin-ext-val"
  (statement := /-- At an index $t<m$ the extension is the family: $\bar f(t)=f(t)$. -/)]
theorem finExt_val {m : ℕ} (f : Fin m → β) (d : β) (t : Fin m) : finExt m f d t = f t :=
  finExt_of_lt f d t.2

@[blueprint "uni:fin-ext-eq-getd"
  (statement := /-- The extension is the access to the list $(f(0),\dots,f(m-1))$ with the
    default $d$. -/)]
theorem finExt_eq_getD {m : ℕ} (f : Fin m → β) (d : β) (n : ℕ) :
    finExt m f d n = (List.ofFn f).getD n d := by
  unfold finExt
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

@[blueprint "uni:fin-ext-comp"
  (statement := /-- A function applied to the extension is the extension of the composite,
    with the image of the default. -/)]
theorem finExt_comp {m : ℕ} (g : β → γ) (f : Fin m → β) (d : β) (n : ℕ) :
    g (finExt m f d n) = finExt m (fun t => g (f t)) (g d) n := by
  unfold finExt
  split_ifs <;> rfl

@[blueprint "uni:ofFn-eq-map-fin-ext"
  (statement := /-- The list $(f(0),\dots,f(m-1))$ is the map of the extension over
    $(0,\dots,m-1)$. -/)]
theorem ofFn_eq_map_finExt {m : ℕ} (f : Fin m → β) (d : β) :
    List.ofFn f = (List.range m).map (finExt m f d) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_ofFn] at h₁
  simp [finExt_of_lt f d h₁]

@[blueprint "uni:map-fin-range-eq"
  (statement := /-- A map over $(0,\dots,m-1)$ as elements of $\mathrm{Fin}\,m$ is the map of
    the extension over $(0,\dots,m-1)$ as numbers. -/)]
theorem map_finRange_eq {m : ℕ} (g : Fin m → β) (d : β) :
    (List.finRange m).map g = (List.range m).map (finExt m g d) := by
  rw [← List.ofFn_eq_map, ofFn_eq_map_finExt g d]

@[blueprint "uni:flat-map-fin-range-eq"
  (statement := /-- A concatenation over $(0,\dots,m-1)$ as elements of $\mathrm{Fin}\,m$ is the
    concatenation of the extension (default the empty list) over $(0,\dots,m-1)$. -/)]
theorem flatMap_finRange_eq {m : ℕ} (g : Fin m → List β) :
    (List.finRange m).flatMap g = (List.range m).flatMap (finExt m g []) := by
  rw [List.flatMap, List.flatMap, map_finRange_eq g []]

end FinExt

/-! ### Families of interfaces of different widths -/

section Fam

variable {V : Type u}

/-- The interface of width `0` with the sign bit `⊥`: the default value of `famN`. -/
@[blueprint "uni:fam-n-default"
  (statement := /-- The $0$-interface with the sign bit $\bot$. -/)]
def famDefault : Σ B : ℕ, Interface V B := ⟨0, ⟨Formula.bot, Fin.elim0⟩⟩

/-- A family of interfaces of widths `Bs t` read at a natural number, as a pair (width,
interface). -/
@[blueprint "uni:fam-n"
  (statement := /-- For interfaces $x_0,\dots,x_{m-1}$ of widths $B_0,\dots,B_{m-1}$, the
    extension of the family of pairs $(B_t,x_t)$, with the default the $0$-interface with the
    sign bit $\bot$. -/)]
def famN {m : ℕ} {Bs : Fin m → ℕ} (x : (t : Fin m) → Interface V (Bs t)) (n : ℕ) :
    Σ B : ℕ, Interface V B :=
  finExt m (fun t => ⟨Bs t, x t⟩) famDefault n

@[simp, blueprint "uni:fam-n-val"
  (statement := /-- At an index $t<m$ the extension is $(B_t,x_t)$. -/)]
theorem famN_val {m : ℕ} {Bs : Fin m → ℕ} (x : (t : Fin m) → Interface V (Bs t)) (t : Fin m) :
    famN x t = ⟨Bs t, x t⟩ :=
  finExt_val _ _ t

@[blueprint "uni:fam-n-sign"
  (statement := /-- The sign bit of the extension is the extension of the sign bits. -/)]
theorem famN_sign {m : ℕ} {Bs : Fin m → ℕ} (x : (t : Fin m) → Interface V (Bs t)) (n : ℕ) :
    (famN x n).2.sign = finExt m (fun t => (x t).sign) Formula.bot n :=
  finExt_comp (fun p : Σ B : ℕ, Interface V B => p.2.sign) _ _ n

@[blueprint "uni:fam-n-mags"
  (statement := /-- The list of magnitude bits of the extension is the extension of the lists
    of magnitude bits (default the empty list). -/)]
theorem famN_mags {m : ℕ} {Bs : Fin m → ℕ} (x : (t : Fin m) → Interface V (Bs t)) (n : ℕ) :
    (famN x n).2.mags = finExt m (fun t => (x t).mags) [] n := by
  rw [famN, finExt_comp (fun p : Σ B : ℕ, Interface V B => p.2.mags)]
  rfl

/-- The `B`-interface all of whose bits are `⊥`: the default value of a family of
`B`-interfaces read through `finExt`. -/
@[blueprint "uni:iface-bot"
  (statement := /-- The $B$-interface whose sign bit and magnitude bits are all $\bot$. -/)]
def ifaceBot (B : ℕ) : Interface V B := ⟨Formula.bot, fun _ => Formula.bot⟩

@[blueprint "uni:iface-bot-mags"
  (statement := /-- The magnitude bits of the $\bot$-interface: $B$ times $\bot$. -/)]
theorem ifaceBot_mags (B : ℕ) :
    (ifaceBot B : Interface V B).mags = (List.range B).map fun _ => Formula.bot := by
  apply List.ext_getElem (by simp [Interface.mags])
  intro i h₁ h₂
  simp [Interface.mags, ifaceBot]

end Fam

/-! ### Padding to a common width, through the magnitude bits -/

section Resize

variable {V : Type u}

@[simp, blueprint "uni:resize-sign"
  (statement := /-- The sign bit of $\mathrm{resize}_U(x)$ is the sign bit of $x$. -/)]
theorem resize_sign {B : ℕ} (x : Interface V B) (U : ℕ) : (Cert.resize x U).sign = x.sign :=
  rfl

@[blueprint "uni:resize-mags"
  (statement := /-- The magnitude bits of $\mathrm{resize}_U(x)$ are the first $U$ entries of
    the list of magnitude bits of $x$, padded by $\bot$. -/)]
theorem resize_mags {B : ℕ} (x : Interface V B) (U : ℕ) :
    (Cert.resize x U).mags = (List.range U).map fun i => x.mags.getD i Formula.bot := by
  apply List.ext_getElem (by simp [Interface.mags])
  intro i h₁ h₂
  simp only [Interface.mags, List.length_ofFn] at h₁
  by_cases hi : i < B
  · simp [Interface.mags, Cert.resize, hi, List.getD_eq_getElem?_getD]
  · simp [Interface.mags, Cert.resize, hi, List.getD_eq_getElem?_getD]

/-- A family of interfaces of different widths read at a number and padded to the width `U`. -/
@[blueprint "uni:fam-r"
  (statement := /-- For interfaces $x_0,\dots,x_{m-1}$ of widths $B_t$, a width $U$ and $n$: the
    extension at $n$, padded to the width $U$. -/)]
def famR {m : ℕ} {Bs : Fin m → ℕ} (x : (t : Fin m) → Interface V (Bs t)) (U n : ℕ) :
    Interface V U :=
  Cert.resize (famN x n).2 U

@[simp, blueprint "uni:fam-r-val"
  (statement := /-- At an index $t<m$: $\mathrm{resize}_U(x_t)$. -/)]
theorem famR_val {m : ℕ} {Bs : Fin m → ℕ} (x : (t : Fin m) → Interface V (Bs t)) (U : ℕ)
    (t : Fin m) : famR x U t = Cert.resize (x t) U := by
  rw [famR, famN_val]

end Resize

/-- A family applied at an index (a name for the application, so that a certificate can read a
family given by an uncurried hypothesis at a computed index: numbers, sequents, …). -/
@[blueprint "uni:fam-app"
  (statement := /-- The application $\sigma(i)$ of a family $\sigma$ at an index $i$. -/)]
def famApp {ι : Type v} {β : Type u} (σ : ι → β) (i : ι) : β := σ i

/-! ### Certificates

Every reader lemma is stated for a family `xs (g y)` read at an index `n y`, where `g` is a
polynomial-time map into the input type of the list hypothesis on `xs`: `fun_prop` then applies
it under any number of bound indices (`g := Prod.fst`, `g := fun q => q.1.1`, …) with the
hypothesis on `xs` as it is, while it cannot compose a list hypothesis over `Fin (m ξ)` with a
projection itself (the index type depends on the input). -/

section Cert

variable [PolyTimeListModel] {α β γ : Type} [HasCode α] [HasCode β] [HasCode γ]

/-- **The extension of a family given by its list of values.** -/
@[fun_prop, blueprint "uni:fin-ext-poly-time"
  (statement := /-- In a model with lists: if the list $(f_x(0),\dots,f_x(m_x-1))$ is a
    polynomial-time function of $x$, and $y\mapsto g(y)$, the default $d_y$ and the index $n_y$
    (in unary) are polynomial-time, then so is $y\mapsto\bar f_{g(y)}(n_y)$. -/)]
theorem finExt_polyTime {m : α → ℕ} {f : (x : α) → Fin (m x) → β} {g : γ → α} {d : γ → β}
    {n : γ → ℕ} (hf : PolyTime fun x => List.ofFn (f x)) (hg : PolyTime g) (hd : PolyTime d)
    (hn : PolyTime n) : PolyTime fun y => finExt (m (g y)) (f (g y)) (d y) (n y) :=
  (PolyTime.getD (hf.comp hg) hn hd).congr fun _ => (finExt_eq_getD _ _ _).symm

/-- A list over `Fin m` given by its extension read at a bound index. -/
@[blueprint "uni:ofFn-poly-time-of-pair"
  (statement := /-- Conversely, if the extension is a polynomial-time function of the pair
    (input, index) and $m_x$ is polynomial-time, so is the list of values. -/)]
theorem ofFn_polyTime_of_pair {m : α → ℕ} {f : (x : α) → Fin (m x) → β} {d : α → β}
    (hf : PolyTime fun p : α × ℕ => finExt (m p.1) (f p.1) (d p.1) p.2) (hm : PolyTime m) :
    PolyTime fun x => List.ofFn (f x) := by
  have h : PolyTime fun x => (List.range (m x)).map (finExt (m x) (f x) (d x)) :=
    PolyTime.map hf (PolyTime.range hm)
  exact h.congr fun x => (ofFn_eq_map_finExt _ _).symm

/-- The values of a family read through a list (`l.get`): the map of the list. -/
@[blueprint "uni:ofFn-get-poly-time"
  (statement := /-- The list of values of the family $t\mapsto g(l_t)$ over the indices of a
    list $l$ is the map of $g$ over $l$. -/)]
theorem ofFn_get_polyTime {l : α → List γ} {g : α → γ → β}
    (hl : PolyTime l) (hg : PolyTime fun p : α × γ => g p.1 p.2) :
    PolyTime fun x => List.ofFn fun t : Fin (l x).length => g x ((l x).get t) := by
  have h : PolyTime fun x => (l x).map (g x) := PolyTime.map hg hl
  refine h.congr fun x => ?_
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

/-- A family given by an uncurried hypothesis, read at any polynomial-time index. -/
@[fun_prop, blueprint "uni:fam-app-poly-time"
  (statement := /-- If $(x,i)\mapsto\sigma_x(i)$, $y\mapsto g(y)$ and $y\mapsto n_y$ are
    polynomial-time, then so is $y\mapsto\sigma_{g(y)}(n_y)$. -/)]
theorem famApp_polyTime {ι : Type} [HasCode ι] {σ : α → ι → β} {g : γ → α} {n : γ → ι}
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hg : PolyTime g) (hn : PolyTime n) :
    PolyTime fun y => famApp (σ (g y)) (n y) :=
  hσ.comp (PolyTime.prodMk hg hn)

variable {V : Type} [HasCode V]

/-- The sign bits of a family of interfaces of different widths, read at a number. -/
@[fun_prop, blueprint "uni:fam-n-sign-poly-time"
  (statement := /-- If the list of the sign bits of $x_0,\dots,x_{m-1}$ (a function of the
    input), the map $g$ and the index $n$ are polynomial-time, then so is the sign bit of the
    extension of the family at $g(y)$, read at $n_y$. -/)]
theorem famN_sign_polyTime {m : α → ℕ} {Bs : (x : α) → Fin (m x) → ℕ}
    {xs : (ξ : α) → (t : Fin (m ξ)) → Interface V (Bs ξ t)} {g : γ → α} {n : γ → ℕ}
    (hs : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign) (hg : PolyTime g)
    (hn : PolyTime n) : PolyTime fun y => (famN (xs (g y)) (n y)).2.sign := by
  have h := finExt_polyTime (f := fun ξ t => (xs ξ t).sign) hs hg (PolyTime.const Formula.bot) hn
  exact h.congr fun y => (famN_sign _ _).symm

/-- The magnitude bits of a family of interfaces of different widths, read at a number. -/
@[fun_prop, blueprint "uni:fam-n-mags-poly-time"
  (statement := /-- The same for the list of magnitude bits. -/)]
theorem famN_mags_polyTime {m : α → ℕ} {Bs : (x : α) → Fin (m x) → ℕ}
    {xs : (ξ : α) → (t : Fin (m ξ)) → Interface V (Bs ξ t)} {g : γ → α} {n : γ → ℕ}
    (hm : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) (hg : PolyTime g)
    (hn : PolyTime n) : PolyTime fun y => (famN (xs (g y)) (n y)).2.mags := by
  have h := finExt_polyTime (f := fun ξ t => (xs ξ t).mags) hm hg (PolyTime.const []) hn
  exact h.congr fun y => (famN_mags _ _).symm

/-- The sign bits of a family of `B`-interfaces read through `finExt`. -/
@[fun_prop, blueprint "uni:fin-ext-sign-poly-time"
  (statement := /-- If the list of the sign bits of the $B$-interfaces $x_0,\dots,x_{m-1}$, the
    map $g$ and the index $n$ are polynomial-time, then so is the sign bit of the extension
    (default the $\bot$-interface) of the family at $g(y)$, read at $n_y$. -/)]
theorem finExt_sign_polyTime {m B : α → ℕ} {xs : (ξ : α) → Fin (m ξ) → Interface V (B ξ)}
    {g : γ → α} {n : γ → ℕ} (hs : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hg : PolyTime g) (hn : PolyTime n) :
    PolyTime fun y => (finExt (m (g y)) (xs (g y)) (ifaceBot (B (g y))) (n y)).sign := by
  have h := finExt_polyTime (f := fun ξ t => (xs ξ t).sign) hs hg
    (PolyTime.const (Formula.bot : Formula V)) hn
  exact h.congr fun y =>
    (finExt_comp (fun z : Interface V (B (g y)) => z.sign) (xs (g y)) (ifaceBot _) (n y)).symm

/-- The magnitude bits of a family of `B`-interfaces read through `finExt`. -/
@[fun_prop, blueprint "uni:fin-ext-mags-poly-time"
  (statement := /-- The same for the list of magnitude bits, if $B$ (in unary) is
    polynomial-time. -/)]
theorem finExt_mags_polyTime {m B : α → ℕ} {xs : (ξ : α) → Fin (m ξ) → Interface V (B ξ)}
    {g : γ → α} {n : γ → ℕ} (hm : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags)
    (hB : PolyTime B) (hg : PolyTime g) (hn : PolyTime n) :
    PolyTime fun y => (finExt (m (g y)) (xs (g y)) (ifaceBot (B (g y))) (n y)).mags := by
  have hd : PolyTime fun y => (List.range (B (g y))).map fun _ => (Formula.bot : Formula V) :=
    PolyTime.map (PolyTime.const _) (PolyTime.range (hB.comp hg))
  have h := finExt_polyTime (f := fun ξ t => (xs ξ t).mags) hm hg hd hn
  refine h.congr fun y => ?_
  rw [finExt_comp (fun z : Interface V (B (g y)) => z.mags), ifaceBot_mags]

/-- The sign bit of a padded interface. Not a `fun_prop` lemma: its conclusion unifies with every
sign bit (`(resize x U).sign` is `x.sign` by definition), and `fun_prop` would loop on it. -/
@[blueprint "uni:resize-sign-poly-time"
  (statement := /-- The sign bit of $\mathrm{resize}_U(x)$ is polynomial-time if that of $x$
    is. -/)]
theorem resize_sign_polyTime {B U : α → ℕ} {x : (ξ : α) → Interface V (B ξ)}
    (hs : PolyTime fun ξ => (x ξ).sign) : PolyTime fun ξ => (Cert.resize (x ξ) (U ξ)).sign :=
  hs

/-- The magnitude bits of a padded interface. -/
@[fun_prop, blueprint "uni:resize-mags-poly-time"
  (statement := /-- The list of magnitude bits of $\mathrm{resize}_U(x)$ is polynomial-time if
    that of $x$ and the width $U$ (in unary) are. -/)]
theorem resize_mags_polyTime {B U : α → ℕ} {x : (ξ : α) → Interface V (B ξ)}
    (hm : PolyTime fun ξ => (x ξ).mags) (hU : PolyTime U) :
    PolyTime fun ξ => (Cert.resize (x ξ) (U ξ)).mags := by
  have h : PolyTime fun ξ => (List.range (U ξ)).map fun i => (x ξ).mags.getD i Formula.bot :=
    PolyTime.map (PolyTime.getD (hm.comp (PolyTime.fst PolyTime.id')) (PolyTime.snd PolyTime.id')
      (PolyTime.const _)) (PolyTime.range hU)
  exact h.congr fun ξ => (resize_mags _ _).symm

/-- The sign bits of a padded family. -/
@[fun_prop, blueprint "uni:fam-r-sign-poly-time"
  (statement := /-- The sign bit of the padded extension of the family at $g(y)$, read at
    $n_y$, is polynomial-time under the hypotheses on the sign bits. -/)]
theorem famR_sign_polyTime {m : α → ℕ} {Bs : (x : α) → Fin (m x) → ℕ}
    {xs : (ξ : α) → (t : Fin (m ξ)) → Interface V (Bs ξ t)} {g : γ → α} {U n : γ → ℕ}
    (hs : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign) (hg : PolyTime g)
    (hn : PolyTime n) : PolyTime fun y => (famR (xs (g y)) (U y) (n y)).sign :=
  famN_sign_polyTime hs hg hn

/-- The magnitude bits of a padded family. -/
@[fun_prop, blueprint "uni:fam-r-mags-poly-time"
  (statement := /-- The list of magnitude bits of the padded extension of the family at
    $g(y)$, read at $n_y$, is polynomial-time under the hypotheses on the magnitude bits, if the
    width $U_y$ (in unary) is polynomial-time. -/)]
theorem famR_mags_polyTime {m : α → ℕ} {Bs : (x : α) → Fin (m x) → ℕ}
    {xs : (ξ : α) → (t : Fin (m ξ)) → Interface V (Bs ξ t)} {g : γ → α} {U n : γ → ℕ}
    (hm : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) (hg : PolyTime g)
    (hU : PolyTime U) (hn : PolyTime n) : PolyTime fun y => (famR (xs (g y)) (U y) (n y)).mags :=
  resize_mags_polyTime (famN_mags_polyTime hm hg hn) hU

end Cert

end TC0SubExp
