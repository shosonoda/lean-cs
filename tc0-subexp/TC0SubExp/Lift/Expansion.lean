import TC0SubExp.Lift.Values

/-!
# Coefficient tuple lifting, semantic identity (`lem:lift`)

For a finite family `B : Λ → (X → Bool) → ℤ` and descent blocks `Bs = [D_1, …, D_k]`:

* `Leaf.card`, `Tuple.card`: there are `2 ^ k` leaves and `|Λ| ^ 2 ^ k` tuples;
* `Tuple.sum_mul_sum`: the rectangular distributive identity over the tuple index sets,
  `(∑_μ f μ) (∑_ν g ν) = ∑_λ f λ_L * g λ_R`;
* `tupleFn_cons` (`eq:parent`), `tupleFn_congr` (locality);
* `sum_tupleFn_cons`: the adjacent-level identity
  `∑_λ G_{S :: Bs, λ}(ξ) = ∑_a (∑_μ G_{Bs, μ}(ξ, a))²`, for every family `B` (no `P`);
* `sqLift_eq_sum_tupleFn`: if `P = ∑_λ B_λ` then `sqLift P Bs = ∑_λ G_{Bs, λ}`;
* `lift_sem` (`lem:lift-sem`): the statement of the paper in its indexing.
-/

namespace TC0SubExp

namespace Lift

open Finset

universe u

/-! ## Leaves and tuples -/

section Tuples

variable {Λ : Type*} {k : ℕ}

@[blueprint "aux:lift-leaf-card"
  (statement := /-- The squaring tree of depth $k$ has $T=2^k$ leaves. -/)]
theorem Leaf.card (k : ℕ) : Fintype.card (Leaf k) = 2 ^ k := by
  induction k with
  | zero => exact Fintype.card_unique
  | succ k ih =>
    have h : Fintype.card (Leaf (k + 1)) = Fintype.card (Leaf k ⊕ Leaf k) := rfl
    rw [h, Fintype.card_sum, ih, pow_succ]
    ring

@[blueprint "aux:lift-tuple-card"
  (statement := /-- \textbf{The number of tuples.} $|\Lambda^{T}|=|\Lambda|^{2^k}$ for
    $T=2^k$; at level $i$ of $r$ blocks, $|\Lambda^{T_i}|=|\Lambda|^{2^{r-i}}$.
    (Tested: T2.3.) -/)]
theorem Tuple.card (Λ : Type*) [Fintype Λ] (k : ℕ) :
    Fintype.card (Tuple Λ k) = Fintype.card Λ ^ 2 ^ k := by
  rw [Fintype.card_fun, Leaf.card]

@[blueprint "aux:lift-tuple-left-pair"
  (statement := /-- $(\boldsymbol\mu,\boldsymbol\nu)_L=\boldsymbol\mu$. -/)]
theorem Tuple.left_pair (mu nu : Tuple Λ k) : Tuple.left (Tuple.pair mu nu) = mu := rfl

@[blueprint "aux:lift-tuple-right-pair"
  (statement := /-- $(\boldsymbol\mu,\boldsymbol\nu)_R=\boldsymbol\nu$. -/)]
theorem Tuple.right_pair (mu nu : Tuple Λ k) : Tuple.right (Tuple.pair mu nu) = nu := rfl

@[blueprint "aux:lift-tuple-pair-left-right"
  (statement := /-- $(\boldsymbol\lambda_L,\boldsymbol\lambda_R)=\boldsymbol\lambda$. -/)]
theorem Tuple.pair_left_right (lam : Tuple Λ (k + 1)) :
    Tuple.pair (Tuple.left lam) (Tuple.right lam) = lam :=
  (Tuple.splitEquiv Λ k).left_inv lam

@[blueprint "aux:lift-rectangular"
  (statement := /-- \textbf{Rectangular distributivity over the tuple index sets.} For
    $f,g:\Lambda^{T}\to R$ ($R$ a semiring, $T=2^k$):
    $$\Big(\sum_{\boldsymbol\mu\in\Lambda^T}f(\boldsymbol\mu)\Big)
      \Big(\sum_{\boldsymbol\nu\in\Lambda^T}g(\boldsymbol\nu)\Big)
      =\sum_{\boldsymbol\lambda\in\Lambda^{2T}}f(\boldsymbol\lambda_L)\,g(\boldsymbol\lambda_R).$$
    (Tested: T2.3.) -/)]
theorem Tuple.sum_mul_sum {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype Λ]
    (f g : Tuple Λ k → R) :
    (∑ mu, f mu) * (∑ nu, g nu)
      = ∑ lam : Tuple Λ (k + 1), f (Tuple.left lam) * g (Tuple.right lam) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type' (fun mu nu => f mu * g nu)]
  exact (Fintype.sum_equiv (Tuple.splitEquiv Λ k) _ _ fun _ => rfl).symm

@[blueprint "aux:lift-sum-tuple-zero"
  (statement := /-- A sum over the tuples of length one is a sum over $\Lambda$:
    $\sum_{\boldsymbol\lambda\in\Lambda^1}f(\boldsymbol\lambda)
      =\sum_{\lambda\in\Lambda}f((\lambda))$. -/)]
theorem Tuple.sum_zero {M : Type*} [AddCommMonoid M] [Fintype Λ] (f : Tuple Λ 0 → M) :
    ∑ lam : Tuple Λ 0, f lam = ∑ l : Λ, f (Tuple.single l) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Leaf 0) Λ) _ _ fun lam => ?_
  congr 1

end Tuples

/-! ## The tuple functions -/

section TupleFn

variable {X : Type u} [DecidableEq X] {Λ : Type*}

@[blueprint "aux:lift-tuple-fn-nil"
  (statement := /-- $G_{[\,],(\lambda)}=B_\lambda$ (the paper's $G_{r,\lambda}$, semantically;
    on the proof side $G_{r,\lambda}$ is a block-product representation of $B_\lambda$). -/)]
theorem tupleFn_nil (B : Λ → (X → Bool) → ℤ) (lam : Tuple Λ 0) :
    tupleFn B ([] : List (Finset X)) lam = B (lam ()) := rfl

@[blueprint "aux:lift-tuple-fn-single"
  (statement := /-- $G_{[\,],(\lambda)}=B_\lambda$ for the tuple $(\lambda)$ of length one. -/)]
theorem tupleFn_single (B : Λ → (X → Bool) → ℤ) (l : Λ) :
    tupleFn B ([] : List (Finset X)) (Tuple.single l) = B l := rfl

@[blueprint "aux:lift-parent"
  (statement := /-- \textbf{The parent identity} (\texttt{eq:parent}). For a tuple
    $\boldsymbol\lambda\in\Lambda^{2T}$ over the blocks $S,D_2,\dots,D_k$:
    $$G_{[S,D_2,\dots],\boldsymbol\lambda}(\xi)=\sum_{a\in\{0,1\}^{S}}
      G_{[D_2,\dots],\boldsymbol\lambda_L}(\xi,a)\,G_{[D_2,\dots],\boldsymbol\lambda_R}(\xi,a).$$
    The root assignment is summed once and the two branches are independent conditional on
    it. -/)]
theorem tupleFn_cons (B : Λ → (X → Bool) → ℤ) (S : Finset X) (Bs : List (Finset X))
    (lam : Tuple Λ (Bs.length + 1)) (x : X → Bool) :
    tupleFn B (S :: Bs) lam x = ∑ a : S → Bool,
      tupleFn B Bs (Tuple.left lam) (extendBy S x a) *
        tupleFn B Bs (Tuple.right lam) (extendBy S x a) := rfl

@[blueprint "aux:lift-parent-pair"
  (statement := /-- The parent identity for a pair of tuples:
    $G_{[S,D_2,\dots],(\boldsymbol\mu,\boldsymbol\nu)}(\xi)=\sum_{a\in\{0,1\}^{S}}
      G_{[D_2,\dots],\boldsymbol\mu}(\xi,a)\,G_{[D_2,\dots],\boldsymbol\nu}(\xi,a)$. -/)]
theorem tupleFn_pair (B : Λ → (X → Bool) → ℤ) (S : Finset X) (Bs : List (Finset X))
    (mu nu : Tuple Λ Bs.length) (x : X → Bool) :
    tupleFn B (S :: Bs) (Tuple.pair mu nu) x = ∑ a : S → Bool,
      tupleFn B Bs mu (extendBy S x a) * tupleFn B Bs nu (extendBy S x a) := rfl

@[blueprint "aux:lift-tuple-fn-congr"
  (statement := /-- \textbf{Locality.} $G_{[D_1,\dots,D_k],\boldsymbol\lambda}(x)$ depends
    only on the values of $x$ outside $D_1\cup\dots\cup D_k$ (it is a function of the retained
    prefix). (Tested: T3.3.) -/)]
theorem tupleFn_congr (B : Λ → (X → Bool) → ℤ) (Bs : List (Finset X))
    (lam : Tuple Λ Bs.length) {x y : X → Bool} (h : AgreeOff Bs x y) :
    tupleFn B Bs lam x = tupleFn B Bs lam y := by
  induction Bs generalizing x y with
  | nil => rw [(agreeOff_nil x y).mp h]
  | cons S Bs ih =>
    rw [tupleFn_cons, tupleFn_cons]
    exact Finset.sum_congr rfl fun a _ => by
      rw [ih (Tuple.left lam) (h.extendBy a), ih (Tuple.right lam) (h.extendBy a)]

variable [Fintype Λ]

@[blueprint "aux:lift-terminal"
  (statement := /-- The terminal flat sum: $\sum_{\boldsymbol\lambda\in\Lambda^1}
    G_{[\,],\boldsymbol\lambda}=\sum_{\lambda\in\Lambda}B_\lambda$. -/)]
theorem sum_tupleFn_nil (B : Λ → (X → Bool) → ℤ) (x : X → Bool) :
    ∑ lam : Tuple Λ 0, tupleFn B ([] : List (Finset X)) lam x = ∑ l : Λ, B l x :=
  Tuple.sum_zero fun lam => tupleFn B ([] : List (Finset X)) lam x

@[blueprint "aux:lift-adjacent"
  (statement := /-- \textbf{The adjacent-level identity} (the identity that defines $H_i$
    and that the certificates prove). For \emph{every} family
    $(B_\lambda)_{\lambda\in\Lambda}$, blocks $S,D_2,\dots,D_k$ and every $\xi$:
    $$\sum_{\boldsymbol\lambda\in\Lambda^{2T}}G_{[S,D_2,\dots],\boldsymbol\lambda}(\xi)
      =\sum_{a\in\{0,1\}^{S}}\Big(\sum_{\boldsymbol\mu\in\Lambda^{T}}
      G_{[D_2,\dots],\boldsymbol\mu}(\xi,a)\Big)^2 .$$
    It is the sum of the parent identities over the parent tuples, followed by the rectangular
    distributive identity; no decomposition of a function $P$ is involved.
    (Tested: T2.2.) -/)]
theorem sum_tupleFn_cons (B : Λ → (X → Bool) → ℤ) (S : Finset X) (Bs : List (Finset X))
    (x : X → Bool) :
    ∑ lam : Tuple Λ (Bs.length + 1), tupleFn B (S :: Bs) lam x
      = ∑ a : S → Bool, (∑ mu : Tuple Λ Bs.length, tupleFn B Bs mu (extendBy S x a)) ^ 2 := by
  /-- Step 1: sum the parent identities over the parent tuples and exchange the sums. -/
  simp only [tupleFn_cons]
  rw [Finset.sum_comm]
  /-- Step 2: for each root assignment $a$, the rectangular distributive identity. -/
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, Tuple.sum_mul_sum]

@[blueprint "aux:lift-sum-expansion"
  (statement := /-- The square lift of a sum is the flat sum of the tuple functions:
    for $P:=\sum_{\lambda\in\Lambda}B_\lambda$ and blocks $D_1,\dots,D_k$,
    $H_{[D_1,\dots,D_k]}=\sum_{\boldsymbol\lambda\in\Lambda^{2^k}}
      G_{[D_1,\dots,D_k],\boldsymbol\lambda}$. (Tested: T2.1.) -/)]
theorem sqLift_eq_sum_tupleFn {P : (X → Bool) → ℤ} {B : Λ → (X → Bool) → ℤ}
    (hP : ∀ x, P x = ∑ l, B l x) (Bs : List (Finset X)) (x : X → Bool) :
    sqLift P Bs x = ∑ lam : Tuple Λ Bs.length, tupleFn B Bs lam x := by
  induction Bs generalizing x with
  | nil => exact (hP x).trans (sum_tupleFn_nil B x).symm
  | cons S Bs ih =>
    rw [sqLift_cons]
    exact (Finset.sum_congr rfl fun a _ => by rw [ih]).trans (sum_tupleFn_cons B S Bs x).symm

@[blueprint "aux:lift-flat-sum-nil"
  (statement := /-- The terminal identity: $F_{[\,]}=\sum_{\lambda\in\Lambda}B_\lambda$. -/)]
theorem flatSum_nil (B : Λ → (X → Bool) → ℤ) (x : X → Bool) :
    flatSum B ([] : List (Finset X)) x = ∑ l : Λ, B l x :=
  sum_tupleFn_nil B x

@[blueprint "aux:lift-flat-sum-cons"
  (statement := /-- The adjacent-level identity for the flat sums:
    $F_{[S,D_2,\dots,D_k]}(\xi)=\sum_{a\in\{0,1\}^S}F_{[D_2,\dots,D_k]}(\xi,a)^2$, for every
    family $(B_\lambda)$. -/)]
theorem flatSum_cons (B : Λ → (X → Bool) → ℤ) (S : Finset X) (Bs : List (Finset X))
    (x : X → Bool) :
    flatSum B (S :: Bs) x = ∑ a : S → Bool, flatSum B Bs (extendBy S x a) ^ 2 :=
  sum_tupleFn_cons B S Bs x

@[blueprint "aux:lift-flat-sum-eq-sq-lift"
  (statement := /-- The flat sum is the square lift of $\sum_\lambda B_\lambda$: for every
    family $(B_\lambda)$ and all blocks,
    $F_{[D_1,\dots,D_k]}=H_{[D_1,\dots,D_k]}$ computed from $P:=\sum_\lambda B_\lambda$. -/)]
theorem flatSum_eq_sqLift (B : Λ → (X → Bool) → ℤ) (Bs : List (Finset X)) (x : X → Bool) :
    flatSum B Bs x = sqLift (fun y => ∑ l, B l y) Bs x :=
  (sqLift_eq_sum_tupleFn (fun _ => rfl) Bs x).symm

@[blueprint "aux:lift-flat-sum-drop"
  (statement := /-- The adjacent-level identity for the flat sums in the indexing of the
    paper: for blocks $B_1,\dots,B_r$ and $i<r$, with $F_i:=F_{[B_{i+1},\dots,B_r]}$,
    $F_i(\xi)=\sum_{a\in\{0,1\}^{B_{i+1}}}F_{i+1}(\xi,a)^2$. -/)]
theorem flatSum_drop (B : Λ → (X → Bool) → ℤ) (Bs : List (Finset X)) {i : ℕ}
    (h : i < Bs.length) (x : X → Bool) :
    flatSum B (Bs.drop i) x
      = ∑ a : (Bs[i] : Finset X) → Bool, flatSum B (Bs.drop (i + 1)) (extendBy Bs[i] x a) ^ 2 := by
  rw [List.drop_eq_getElem_cons h]
  exact flatSum_cons B Bs[i] (Bs.drop (i + 1)) x

omit [Fintype Λ] in
@[blueprint "aux:lift-abs-tuple-fn-le"
  (statement := /-- \textbf{Values of the signed summands.} If $|B_\lambda|\le M$ for every
    $\lambda$, then for $k$ blocks and every tuple
    $$|G_{[D_1,\dots,D_k],\boldsymbol\lambda}(x)|\le 2^{e}M^{2^k},\qquad
      e=\sum_{j=1}^k2^{j-1}|D_j| :$$
    the tuple functions obey the same bound as the lifted values (the bound of
    \texttt{lem:liftvaluebounds} is for $M=1$ and nonnegative values). -/)]
theorem abs_tupleFn_le {B : Λ → (X → Bool) → ℤ} {M : ℤ} (hB : ∀ l y, |B l y| ≤ M)
    (Bs : List (Finset X)) (lam : Tuple Λ Bs.length) (x : X → Bool) :
    |tupleFn B Bs lam x| ≤ 2 ^ liftExp Bs * M ^ 2 ^ Bs.length := by
  induction Bs generalizing x with
  | nil => simpa [tupleFn_nil, liftExp] using hB (lam ()) x
  | cons S Bs ih =>
    have hbd : (0 : ℤ) ≤ 2 ^ liftExp Bs * M ^ 2 ^ Bs.length :=
      le_trans (abs_nonneg _) (ih (Tuple.left lam) x)
    have hterm : ∀ a : S → Bool,
        |tupleFn B Bs (Tuple.left lam) (extendBy S x a) *
          tupleFn B Bs (Tuple.right lam) (extendBy S x a)|
        ≤ (2 ^ liftExp Bs * M ^ 2 ^ Bs.length) ^ 2 := by
      intro a
      rw [abs_mul, sq]
      exact mul_le_mul (ih _ _) (ih _ _) (abs_nonneg _) hbd
    calc |tupleFn B (S :: Bs) lam x|
        ≤ ∑ a : S → Bool, |tupleFn B Bs (Tuple.left lam) (extendBy S x a) *
            tupleFn B Bs (Tuple.right lam) (extendBy S x a)| := by
          rw [tupleFn_cons]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : S → Bool, (2 ^ liftExp Bs * M ^ 2 ^ Bs.length) ^ 2 :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = 2 ^ S.card * (2 ^ liftExp Bs * M ^ 2 ^ Bs.length) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_blockAssign, nsmul_eq_mul]
          push_cast
          ring
      _ = 2 ^ liftExp (S :: Bs) * M ^ 2 ^ (S :: Bs).length := by
          simp only [liftExp, List.length_cons]
          ring

@[blueprint "aux:lift-adjacent-drop"
  (statement := /-- The adjacent-level identity in the indexing of the paper: for blocks
    $B_1,\dots,B_r$, a level $i<r$ and every $\xi$,
    $\sum_{\boldsymbol\lambda\in\Lambda^{T_i}}G_{i,\boldsymbol\lambda}(\xi)
      =\sum_{a\in\{0,1\}^{B_{i+1}}}\big(\sum_{\boldsymbol\mu\in\Lambda^{T_{i+1}}}
      G_{i+1,\boldsymbol\mu}(\xi,a)\big)^2$. -/)]
theorem sum_tupleFn_drop (B : Λ → (X → Bool) → ℤ) (Bs : List (Finset X)) {i : ℕ}
    (h : i < Bs.length) (x : X → Bool) :
    ∑ lam : Tuple Λ (Bs.drop i).length, tupleFn B (Bs.drop i) lam x
      = ∑ a : (Bs[i] : Finset X) → Bool,
          (∑ mu : Tuple Λ (Bs.drop (i + 1)).length,
            tupleFn B (Bs.drop (i + 1)) mu (extendBy Bs[i] x a)) ^ 2 := by
  have key : ∀ L : List (Finset X), L = Bs[i] :: Bs.drop (i + 1) →
      ∑ lam : Tuple Λ L.length, tupleFn B L lam x
        = ∑ a : (Bs[i] : Finset X) → Bool,
            (∑ mu : Tuple Λ (Bs.drop (i + 1)).length,
              tupleFn B (Bs.drop (i + 1)) mu (extendBy Bs[i] x a)) ^ 2 := by
    rintro L rfl
    exact sum_tupleFn_cons B Bs[i] (Bs.drop (i + 1)) x
  exact key _ (List.drop_eq_getElem_cons h)

@[blueprint "lem:lift-sem"
  (statement := /-- \textbf{Coefficient tuple lifting, semantic identity.} Let
    $P=\sum_{\lambda\in\Lambda}B_\lambda$ with integer-valued $B_\lambda$ on $\{0,1\}^X$, let
    $B_1,\dots,B_r$ be finite sets of variables, $T_i:=2^{r-i}$, and let
    $G_{i,\boldsymbol\lambda}$ ($\boldsymbol\lambda\in\Lambda^{T_i}$) be defined by
    $G_{r,(\lambda)}:=B_\lambda$ and the parent identity \texttt{eq:parent}. Then for every
    level $i$:
    \begin{enumerate}
    \item $H_i=\sum_{\boldsymbol\lambda\in\Lambda^{T_i}}G_{i,\boldsymbol\lambda}$;
    \item $|\Lambda^{T_i}|=|\Lambda|^{2^{r-i}}$;
    \item if $i<r$, the flat sums satisfy the identity defining $H_i$:
      $\sum_{\boldsymbol\lambda\in\Lambda^{T_i}}G_{i,\boldsymbol\lambda}(\xi)
      =\sum_{a\in\{0,1\}^{B_{i+1}}}\big(\sum_{\boldsymbol\mu\in\Lambda^{T_{i+1}}}
      G_{i+1,\boldsymbol\mu}(\xi,a)\big)^2$.
    \end{enumerate}
    Part 3 holds for every family $(B_\lambda)$, with no reference to $P$. In Lean,
    $G_{i,\boldsymbol\lambda}$ is \texttt{tupleFn B (Bs.drop i)}. (Tested: T2.1--T2.3.) -/)]
theorem lift_sem {P : (X → Bool) → ℤ} {B : Λ → (X → Bool) → ℤ}
    (hP : ∀ x, P x = ∑ l, B l x) (Bs : List (Finset X)) (i : ℕ) :
    (∀ x, liftLevel P Bs i x
      = ∑ lam : Tuple Λ (Bs.drop i).length, tupleFn B (Bs.drop i) lam x) ∧
    Fintype.card (Tuple Λ (Bs.drop i).length) = Fintype.card Λ ^ 2 ^ (Bs.length - i) ∧
    ∀ (h : i < Bs.length) (x : X → Bool),
      ∑ lam : Tuple Λ (Bs.drop i).length, tupleFn B (Bs.drop i) lam x
        = ∑ a : (Bs[i] : Finset X) → Bool,
            (∑ mu : Tuple Λ (Bs.drop (i + 1)).length,
              tupleFn B (Bs.drop (i + 1)) mu (extendBy Bs[i] x a)) ^ 2 := by
  refine ⟨fun x => ?_, ?_, fun h x => ?_⟩
  · /-- Step 1: expand the squaring tree with $P=\sum_\lambda B_\lambda$, by induction on the
    number of blocks; the induction step is the adjacent-level identity. -/
    exact sqLift_eq_sum_tupleFn hP (Bs.drop i) x
  · /-- Step 2: a tuple labels the $2^{r-i}$ leaves. -/
    rw [Tuple.card, List.length_drop]
  · /-- Step 3: sum the parent identities and distribute. -/
    exact sum_tupleFn_drop B Bs h x

end TupleFn

end Lift

end TC0SubExp
