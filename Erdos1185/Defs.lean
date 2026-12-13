module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Definitions for Erdős Problem #1185 (JSP-000990)

Defines `Erdos1185.HasAPWithStepInDiff` matching `Challenge.lean` and proves the
singleton API lemma `Erdos1185.not_hasAPWithStepInDiff_singleton`.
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
  rintro ⟨a, d, hd, -, b₁, hb₁, b₂, hb₂, rfl⟩
  simp only [Finset.mem_singleton] at hb₁ hb₂
  omega

end Erdos1185
