module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Formal Statement: JSP-000990 / Erdős Problem #1185

Self-contained Mathlib-only formal statement matching
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/1185.lean`
at commit `9c07ad104a66d835e6318480010d5c17f940adec`.
-/

@[expose] public section

namespace Erdos1185

/-- `HasAPWithStepInDiff k A B` says that `A` contains a non-trivial $k$-term arithmetic
progression $a, a+d, \ldots, a+(k-1)d$ whose common difference $d>0$ lies in $B-B$, that is,
$d=b_1-b_2$ with $b_1,b_2\in B$. Subtraction on `ℕ` is truncated, but $d>0$ forces $b_2<b_1$. -/
def HasAPWithStepInDiff (k : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ (∀ j : ℕ, j < k → a + j * d ∈ A) ∧ ∃ b₁ ∈ B, ∃ b₂ ∈ B, d = b₁ - b₂

/-- A set `B` with a single element has `B - B = {0}`, so it never gives a common difference
$d>0$. This is why the thresholds $m$ below are taken with $m\geq 1$ and matter only for
$m\geq 2$. -/
theorem not_hasAPWithStepInDiff_singleton (k : ℕ) (A : Finset ℕ) (b : ℕ) :
    ¬ HasAPWithStepInDiff k A {b} := by
  sorry

/--
Let $\delta>0$ and $k\geq 3$. Is it true that there exists $m\geq 1$ (depending only on $\delta$
and $k$) such that, for all large $N$, if $A,B\subseteq \{1,\ldots,N\}$ with
$\lvert A\rvert \geq \delta N$ and $\lvert B\rvert \geq m$ then there is a non-trivial $k$-term
arithmetic progression in $A$ whose common difference is in $B-B$?

A problem of Erdős and Mauldin [Er80, p. 92]. The answer is no, already for $k=3$.
-/
theorem erdos_1185 :
    ¬ (∀ δ : ℝ, 0 < δ → ∀ k : ℕ, 3 ≤ k →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ A B : Finset ℕ, A ⊆ Finset.Icc 1 N → B ⊆ Finset.Icc 1 N →
          δ * (N : ℝ) ≤ (A.card : ℝ) → m ≤ B.card → HasAPWithStepInDiff k A B) := by
  sorry

/--
The answer is already negative for $k=3$: there is a density $\delta>0$ such that for every
$m\geq 1$ and every $N_0$ there are $N\geq N_0$ and $A,B\subseteq\{1,\ldots,N\}$ with
$\lvert A\rvert\geq\delta N$, $\lvert B\rvert\geq m$, and no non-trivial $3$-term arithmetic
progression in $A$ whose common difference is in $B-B$.
-/
theorem erdos_1185.variants.k_three :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 1 ≤ m → ∀ N₀ : ℕ, ∃ N : ℕ, ∃ A B : Finset ℕ,
      N₀ ≤ N ∧ A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
        δ * (N : ℝ) ≤ (A.card : ℝ) ∧ m ≤ B.card ∧ ¬ HasAPWithStepInDiff 3 A B := by
  sorry

end Erdos1185
