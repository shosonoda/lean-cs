import TC0SubExp.ArithImpl.MainUnconditional
import TC0SubExp.Main.Split

/-!
# The main theorem, strengthened

Theorem module (no definitions). The earlier form of the main theorem, `mainTheorem_explicit`
(`TC0SubExp.ArithImpl.MainUnconditional`), with weaker hypotheses and stronger conclusions:

* **`mainTheorem_size`** (size form, `thm:size`): there are absolute constants `D`, `C` such
  that *every* unsatisfiable CNF `F` (no bound on the width, no bound on the occurrences) has a
  PTK refutation of depth at most `D` and size at most
  `2^(C · m / log₂ log₂ (m+4)) (|F|+2)^C`, where `m` is the number of literal occurrences of
  `F`.
* **`mainTheorem_width`** (width form, `thm:width`): there is an absolute depth `D` such that
  for *every* `k` (also `k < 2`) there is `C` such that every unsatisfiable CNF of width at
  most `k` on `n` declared variables has a PTK refutation of depth at most `D` and size at most
  `2^(C g_k(n)) (|F|+2)^C`. The depth does not depend on `k`.
* **`mainTheorem_strong`** (the headline, `thm:main`): one absolute depth `D`, one absolute
  constant `C₀` and constants `C k`; every unsatisfiable CNF has *one* refutation of depth at
  most `D` that satisfies the bound of the size form and, for every `k` that bounds its width,
  the bound of the width form.
* **`mainTheorem_strong_depth`**, `mainTheorem_size_depth`, `mainTheorem_width_depth`: the same
  with explicit depths: `4546` for the size form and the headline, `4544` for the width form.
* `mainTheorem_explicit_of_strong` (`cor:occ`): the headline implies the statement of
  `mainTheorem_explicit` (with the depth `4546` for every `k`): for a CNF of width at most `k`
  in which every variable occurs in at most `Δ` clauses, `m ≤ k Δ n`.

## Where the depth comes from

The bounded-occurrence refutations are compiled from certified derivations of operation depth
`certDepth = 16` with the arithmetic package `ArithImpl.arithPackage`, whose formulas and law
derivations have depth at most `d₀ = 250`: the compile theorem gives the depth
`compileDepth d₀ certDepth = (16 + 2)(250 + 2) + 8 = 4544`, for every width
(`boundedOccRefutable_of_arithPackage`). The occurrence-copy reduction does not change the depth,
the sparsification tree gives `max 4544 2 = 4544` (width form), and clause splitting adds `2`
(size form): `4546`.

## Proofs

* Size form: clause splitting (`TC0SubExp.Main.Split`) reduces every CNF to a CNF of width at
  most three with at most three times as many literal occurrences;
  `exists_refutation_of_sparse_split` with the bounded-occurrence case at width three. The
  constant is `C = 16c + 19`, `c` the constant of the bounded-occurrence case at width three.
* Width form: for `k ≥ 2`, `exists_refutation_dense` (`TC0SubExp.Main.Transfer`) with the
  bounded-occurrence case at width `k` and the depth `4544`, which does not depend on `k`; for
  `k < 2`, `g_k = g_2` (`p_k = 2^(k-2)` with truncated subtraction) and a CNF of width at most
  `k` has width at most `2`.
* Headline: a refutation of minimal size among the refutations of depth at most `4546`
  (`PTK.exists_min_refutation`); it is at most as large as the refutation of the size form and
  as the refutation of the width form for each `k`.
-/

namespace TC0SubExp

/-! ### The bounded-occurrence case with a depth that does not depend on the width -/

open Certified Cert in
@[blueprint "thm:sparsecase-uniform-depth"
  (statement := /-- \emph{The bounded-occurrence case, with a depth independent of the width.}
    For every arithmetic package $\mathcal A$ with template depth $d_0$ and every width bound
    $k\ge0$ there is $c$ such that every unsatisfiable CNF $H$ of width at most $k$ in which
    every variable occurs in at most five clauses, on $m$ declared variables, has a PTK
    refutation of depth at most
    $$(c_\ast+2)(d_0+2)+8=18\,(d_0+2)+8$$
    and size at most $2^{c\,m/\log_2\log_2(m+4)}(|H|+2)^c$. Only $c$ depends on $k$. (The
    statement $\mathrm{SparseCase}$ with the depth written out: the compiled certified
    refutation has the depth of the compile theorem for the operation depth $c_\ast=16$,
    whatever the width.) -/)]
theorem boundedOccRefutable_of_arithPackage (A : ArithPackage) (k : ℕ) :
    ∃ c : ℕ, BoundedOccRefutable k 5 (compileDepth A.d₀ certDepth)
      fun m L => (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((L : ℝ) + 2) ^ c := by
  obtain ⟨Ke, Kq, hK⟩ := cnf_cert k
  obtain ⟨K₁, hK₁⟩ := Cert.compile.{0} A certDepth
  refine ⟨(Ke * K₁) * (k * 5) + (Kq * K₁ + K₁), fun m H hw hocc hunsat => ?_⟩
  /-- Step 1: the certified refutation of $H$, compiled: a PTK refutation of depth
  $(c_\ast+2)(d_0+2)+8$. -/
  obtain ⟨s, hs, hsb⟩ := hK m H hw hocc hunsat
  have h := (hK₁ (Fin m) (cnfHyps H) s _ hs).mono_hyps
    (image_encJ_cnfHyps_subset A.toArithTemplates H)
  obtain ⟨π, hπ, hlast, hdepth, hsize⟩ := h
  refine ⟨⟨π, hπ, hlast⟩, hdepth, ?_⟩
  /-- Step 2: its size is at most $2^{K_eK_1\,M/\log_2\log_2(M+4)}(|H|+2)^{K_qK_1+K_1}$, $M$
  the number of literal occurrences. -/
  have hQ : (2 : ℝ) ≤ (H.encLength : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (H.encLength : ℝ) := Nat.cast_nonneg _
    linarith
  have h1 := compile_arith (K₁ := K₁) hQ (Nat.cast_nonneg s) hsb
  have h2 : ((PTK.Derivation.size π : ℕ) : ℝ) ≤ ((K₁ * s ^ K₁ : ℕ) : ℝ) := Nat.cast_le.2 hsize
  push_cast at h2
  /-- Step 3: $M\le5km$, hence $M/\log_2\log_2(M+4)\le5k\cdot m/\log_2\log_2(m+4)$. -/
  have h3 : sparseExponent H.numLits ≤ ((k * 5 : ℕ) : ℝ) * sparseExponent m :=
    sparseExponent_le_mul (by
      rw [mul_assoc]
      exact CNF.numLits_le_mul H k 5 hw hocc)
  have h4 : (2 : ℝ) ^ (((Ke * K₁ : ℕ) : ℝ) * sparseExponent H.numLits) ≤
      (2 : ℝ) ^ (((Ke * K₁ * (k * 5) : ℕ) : ℝ) * sparseExponent m) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    calc ((Ke * K₁ : ℕ) : ℝ) * sparseExponent H.numLits
        ≤ ((Ke * K₁ : ℕ) : ℝ) * (((k * 5 : ℕ) : ℝ) * sparseExponent m) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((Ke * K₁ * (k * 5) : ℕ) : ℝ) * sparseExponent m := by
          push_cast
          ring
  exact (h2.trans h1).trans ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans
    (mainBound_le (Nat.le_add_right _ _) (Nat.le_add_left _ _) (sparseExponent_nonneg m)
      (by linarith)))

@[blueprint "lem:compile-depth-constructed"
  (statement := /-- For the constructed arithmetic package ($d_0=250$) and the operation depth
    $c_\ast=16$ of the certified layer, the depth of the compile theorem is
    $(16+2)(250+2)+8=4544$. -/)]
theorem compileDepth_arithPackage :
    Cert.compileDepth ArithImpl.arithPackage.d₀ Certified.certDepth = 4544 := rfl

/-! ### Refutations of minimal size -/

@[blueprint "lem:min-refutation"
  (statement := /-- If a CNF $F$ has a PTK refutation of depth at most $D$, then it has one of
    depth at most $D$ whose size is minimal among all refutations of $F$ of depth at most $D$.
    Such a refutation satisfies every size bound that some refutation of depth at most $D$
    satisfies. -/)]
theorem PTK.exists_min_refutation {n : ℕ} {F : CNF n} {D : ℕ}
    (h : ∃ π : PTK.Refutation F, π.depth ≤ D) :
    ∃ π : PTK.Refutation F, π.depth ≤ D ∧
      ∀ π' : PTK.Refutation F, π'.depth ≤ D → π.size ≤ π'.size := by
  classical
  have hex : ∃ s : ℕ, ∃ π : PTK.Refutation F, π.depth ≤ D ∧ π.size = s := by
    obtain ⟨π, hπ⟩ := h
    exact ⟨π.size, π, hπ, rfl⟩
  obtain ⟨π, hd, hs⟩ := Nat.find_spec hex
  refine ⟨π, hd, fun π' hd' => ?_⟩
  rw [hs]
  exact Nat.find_min' hex ⟨π', hd', rfl⟩

/-! ### The size form -/

/-- **The main theorem, size form, with its depth.** Every unsatisfiable CNF, of any width,
has a PTK refutation of depth at most `4546` and size at most
`2^(C · m / log₂ log₂ (m+4)) (|F|+2)^C`, `m` the number of literal occurrences. -/
@[blueprint "thm:main-size-depth"
  (statement := /-- \textbf{Main theorem, size form, explicit depth.} There is $C\in\mathbb N$
    such that for every $n\ge0$, every unsatisfiable CNF $F$ on $n$ declared variables (no bound
    on the width, no bound on the occurrences) has a PTK refutation $\pi$ with
    \[ \mathrm{depth}(\pi)\le4546,\qquad
       |\pi|\le2^{C\,m/\log_2\log_2(m+4)}\,(|F|+2)^{C}, \]
    where $m$ is the number of literal occurrences of $F$. Here $4546=18\,(250+2)+8+2$: the
    depth of the compiled bounded-occurrence refutation, plus $2$ for clause splitting; and
    $C=16c+19$, where $c$ is the constant of the bounded-occurrence case at width $3$. -/)]
theorem mainTheorem_size_depth :
    ∃ C : ℕ, ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C := by
  /-- Step 1: the bounded-occurrence case at width $3$, with the depth $4544$. -/
  obtain ⟨c, hc⟩ := boundedOccRefutable_of_arithPackage ArithImpl.arithPackage 3
  rw [compileDepth_arithPackage] at hc
  refine ⟨16 * c + 19, fun n F hF => ?_⟩
  /-- Step 2: clause splitting and the occurrence reduction. -/
  obtain ⟨π, hd, hs⟩ := exists_refutation_of_sparse_split hc le_rfl le_rfl F hF
  have hx1 : (1 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  exact ⟨π, hd, hs.trans (mainBound_le (by omega) le_rfl (sparseExponent_nonneg _) hx1)⟩

/-- **(A) The main theorem, size form**: no width bound, no occurrence bound, absolute
constants. -/
@[blueprint "thm:main-size"
  (statement := /-- \textbf{Main theorem, size form.} There are absolute constants
    $D,C\in\mathbb N$ such that for every $n\ge0$, every unsatisfiable CNF $F$ on $n$ declared
    variables has a PTK refutation $\pi$ with $\mathrm{depth}(\pi)\le D$ and
    \[ |\pi|\le2^{C\,m/\log_2\log_2(m+4)}\,(|F|+2)^{C}, \]
    where $m$ is the number of literal occurrences of $F$ and $|F|$ its encoding length. No
    bound on the width and no bound on the number of occurrences of a variable is assumed. -/)]
theorem mainTheorem_size :
    ∃ D C : ℕ, ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ D ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C := by
  obtain ⟨C, hC⟩ := mainTheorem_size_depth
  exact ⟨4546, C, hC⟩

/-! ### The width form -/

@[blueprint "lem:g-small-width"
  (statement := /-- For $k\le2$: $g_k(n)=g_2(n)$ for every $n$ (in Lean $p_k=2^{k-2}$ with the
    truncated difference, so $p_0=p_1=p_2=1$). -/)]
theorem g_of_le_two {k : ℕ} (hk : k ≤ 2) (n : ℕ) : g k n = g 2 n := by
  have h : pk k = pk 2 := by
    unfold pk
    congr 1
    omega
  unfold g
  rw [h]

@[blueprint "aux:main-width-two-le"
  (statement := /-- For every $k\ge2$ there is $C$ such that every unsatisfiable CNF $F$ of
    width at most $k$ on $n$ declared variables has a PTK refutation of depth at most $4544$
    and size at most $2^{C\,g_k(n)}(|F|+2)^C$. (The general case of the occurrence reduction,
    with the bounded-occurrence case of depth $4544$ at width $k$.) -/)]
theorem mainTheorem_width_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℕ, ∀ (n : ℕ) (F : CNF n), F.width ≤ k → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4544 ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C := by
  obtain ⟨c, hc⟩ := boundedOccRefutable_of_arithPackage ArithImpl.arithPackage k
  rw [compileDepth_arithPackage] at hc
  refine ⟨denseConst k c, fun n F hw hF => ?_⟩
  obtain ⟨π, hd, hs⟩ := exists_refutation_dense hk hc (max_le le_rfl hk) le_rfl F hw hF
  have hx1 : (1 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  exact ⟨π, hd, hs.trans (mainBound_le (le_max_left _ _) (le_max_right _ _) (g_nonneg k n) hx1)⟩

/-- **The main theorem, width form, with its depth.** For every `k` there is `C` such that
every unsatisfiable CNF of width at most `k` has a PTK refutation of depth at most `4544` and
size at most `2^(C g_k(n)) (|F|+2)^C`. -/
@[blueprint "thm:main-width-depth"
  (statement := /-- \textbf{Main theorem, width form, explicit depth.} For every $k\ge0$ there
    is $C\in\mathbb N$ such that for every $n\ge0$, every unsatisfiable CNF $F$ of width at most
    $k$ on $n$ declared variables has a PTK refutation $\pi$ with
    \[ \mathrm{depth}(\pi)\le4544,\qquad |\pi|\le2^{C\,g_k(n)}\,(|F|+2)^{C}. \]
    The depth $4544=18\,(250+2)+8$ does not depend on $k$; for $k<2$ the bound is the one for
    $k=2$. -/)]
theorem mainTheorem_width_depth :
    ∀ k : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (F : CNF n), F.width ≤ k → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4544 ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C := by
  intro k
  rcases Nat.lt_or_ge k 2 with hk | hk
  · /-- Step 1 ($k<2$): a CNF of width at most $k$ has width at most $2$, and
    $g_k=g_2$. -/
    obtain ⟨C, hC⟩ := mainTheorem_width_of_two_le (k := 2) le_rfl
    refine ⟨C, fun n F hw hF => ?_⟩
    rw [g_of_le_two hk.le]
    exact hC n F (hw.trans hk.le) hF
  · /-- Step 2 ($k\ge2$): the general case of the occurrence reduction. -/
    exact mainTheorem_width_of_two_le hk

/-- **(B) The main theorem, width form**: every `k` (also `k < 2`), and a depth that does not
depend on `k`. -/
@[blueprint "thm:main-width"
  (statement := /-- \textbf{Main theorem, width form.} There is an absolute constant
    $D\in\mathbb N$ such that for every $k\ge0$ there is $C\in\mathbb N$ such that for every
    $n\ge0$, every unsatisfiable CNF $F$ of width at most $k$ on $n$ declared variables has a
    PTK refutation $\pi$ with $\mathrm{depth}(\pi)\le D$ and
    $|\pi|\le2^{C\,g_k(n)}\,(|F|+2)^{C}$. The depth does not depend on the width bound $k$, and
    $k<2$ is allowed. -/)]
theorem mainTheorem_width :
    ∃ D : ℕ, ∀ k : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (F : CNF n), F.width ≤ k → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ D ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C :=
  ⟨4544, mainTheorem_width_depth⟩

/-! ### The headline -/

/-- **(D) The strengthened main theorem with its depth.** Every unsatisfiable CNF has one PTK
refutation of depth at most `4546` whose size is at most
`2^(C₀ · m / log₂ log₂ (m+4)) (|F|+2)^(C₀)` (`m` literal occurrences) and at most
`2^(C k · g_k(n)) (|F|+2)^(C k)` for every `k` that bounds the width of `F`. -/
@[blueprint "thm:main-strong-depth"
  (statement := /-- \textbf{Main theorem, strengthened, explicit depth.} There are
    $C_0\in\mathbb N$ and a function $C\colon\mathbb N\to\mathbb N$ such that for every $n\ge0$
    and every unsatisfiable CNF $F$ on $n$ declared variables there is \emph{one} PTK
    refutation $\pi$ of $F$ with
    \begin{enumerate}
    \item $\mathrm{depth}(\pi)\le4546$;
    \item $|\pi|\le2^{C_0\,m/\log_2\log_2(m+4)}\,(|F|+2)^{C_0}$, where $m$ is the number of
      literal occurrences of $F$;
    \item $|\pi|\le2^{C(k)\,g_k(n)}\,(|F|+2)^{C(k)}$ for every $k\ge0$ such that $F$ has width
      at most $k$.
    \end{enumerate}
    No bound on the width or on the occurrences is assumed; the depth is absolute. Here
    $4546=18\,(250+2)+8+2$ ($d_0=250$ the depth of the arithmetic package, $16+2=18$ from the
    operation depth of the certified layer, $+2$ from clause splitting). -/)]
theorem mainTheorem_strong_depth :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k := by
  obtain ⟨C₀, hA⟩ := mainTheorem_size_depth
  choose C hB using mainTheorem_width_depth
  refine ⟨C₀, C, fun n F hF => ?_⟩
  /-- Step 1: the refutation $\pi_A$ of the size form has depth at most $4546$; let $\pi$ be
  a refutation of minimal size among the refutations of $F$ of depth at most $4546$. -/
  obtain ⟨πA, hdA, hsA⟩ := hA n F hF
  obtain ⟨π, hd, hmin⟩ := PTK.exists_min_refutation ⟨πA, hdA⟩
  refine ⟨π, hd, ?_, fun k hk => ?_⟩
  · /-- Step 2: $|\pi|\le|\pi_A|$. -/
    exact le_trans (Nat.cast_le.2 (hmin πA hdA)) hsA
  · /-- Step 3: for every $k$ that bounds the width, the refutation $\pi_B$ of the width form
    has depth at most $4544\le4546$, so $|\pi|\le|\pi_B|$. -/
    obtain ⟨πB, hdB, hsB⟩ := hB k n F hk hF
    exact le_trans (Nat.cast_le.2 (hmin πB (hdB.trans (by norm_num)))) hsB

/-- **(C) The strengthened main theorem**: one refutation, one absolute depth, both bounds. -/
@[blueprint "thm:main-strong"
  (statement := /-- \textbf{Main theorem, strengthened.} There are absolute constants
    $D,C_0\in\mathbb N$ and a function $C\colon\mathbb N\to\mathbb N$ such that for every
    $n\ge0$ and every unsatisfiable CNF $F$ on $n$ declared variables there is one PTK
    refutation $\pi$ of $F$ with $\mathrm{depth}(\pi)\le D$,
    \[ |\pi|\le2^{C_0\,m/\log_2\log_2(m+4)}\,(|F|+2)^{C_0} \]
    ($m$ the number of literal occurrences of $F$), and
    $|\pi|\le2^{C(k)\,g_k(n)}\,(|F|+2)^{C(k)}$ for every $k\ge0$ such that $F$ has width at
    most $k$. Compared with the earlier form of the main theorem (width $k\ge2$, with an
    occurrence bound): no width bound is needed for the first
    bound, the exponent of the first bound is in the number of literal occurrences (at most
    $k\Delta n$ under an occurrence bound $\Delta$), $k<2$ is allowed, and the depth $D$ does
    not depend on $k$. -/)]
theorem mainTheorem_strong :
    ∃ (D C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ D ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k := by
  obtain ⟨C₀, C, h⟩ := mainTheorem_strong_depth
  exact ⟨4546, C₀, C, h⟩

/-! ### The strengthened theorem implies the earlier form of the main theorem -/

@[blueprint "thm:main-explicit-of-strong"
  (statement := /-- \emph{The strengthened theorem implies the earlier form of the main theorem
    (Corollary \texttt{cor:occ}).} For every $k\ge2$ there
    are $C$ and a function $C'$ such that every unsatisfiable CNF $F$ of width at most $k$ on
    $n$ declared variables has a PTK refutation $\pi$ of depth at most $4546$ with
    $|\pi|\le2^{C\,g_k(n)}(|F|+2)^C$ and
    $|\pi|\le2^{C'(\Delta)\,n/\log_2\log_2(n+4)}(|F|+2)^{C'(\Delta)}$ whenever every variable
    occurs in at most $\Delta$ clauses of $F$: the earlier form of the main theorem with the depth
    $4546$ for every $k$, and $C'(\Delta)=C_0\,k\,\Delta+C_0$. (Under the occurrence bound,
    $m\le k\Delta n$.) -/)]
theorem mainTheorem_explicit_of_strong :
    ∀ k : ℕ, ∃ (C : ℕ) (Cs : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n),
      F.width ≤ k → ¬ F.Satisfiable →
        ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C ∧
          ∀ Δ : ℕ, F.maxOcc ≤ Δ →
            (π.size : ℝ) ≤
              (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent n) * ((F.encLength : ℝ) + 2) ^ Cs Δ := by
  obtain ⟨C₀, C, h⟩ := mainTheorem_strong_depth
  intro k
  refine ⟨C k, fun Δ => C₀ * (k * Δ) + C₀, fun n F hw hF => ?_⟩
  obtain ⟨π, hd, hs, hk⟩ := h n F hF
  refine ⟨π, hd, hk k hw, fun Δ hΔ => hs.trans ?_⟩
  have hx1 : (1 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  /-- $m\le k\Delta n$, hence $m/\log_2\log_2(m+4)\le k\Delta\cdot n/\log_2\log_2(n+4)$. -/
  have h1 : sparseExponent F.numLits ≤ ((k * Δ : ℕ) : ℝ) * sparseExponent n :=
    sparseExponent_le_mul (by
      rw [mul_assoc]
      exact CNF.numLits_le_mul F k Δ hw hΔ)
  have h2 : (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) ≤
      (2 : ℝ) ^ (((C₀ * (k * Δ) : ℕ) : ℝ) * sparseExponent n) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    calc (C₀ : ℝ) * sparseExponent F.numLits
        ≤ (C₀ : ℝ) * (((k * Δ : ℕ) : ℝ) * sparseExponent n) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((C₀ * (k * Δ) : ℕ) : ℝ) * sparseExponent n := by
          push_cast
          ring
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans
    (mainBound_le (Nat.le_add_right _ _) (Nat.le_add_left _ _) (sparseExponent_nonneg n) hx1)

end TC0SubExp
