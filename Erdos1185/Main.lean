module

public import Erdos1185.ShiftAveraging
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Main Theorems for Erdős Problem #1185 (JSP-000990)

Proves both `Erdos1185.erdos_1185.variants.k_three` (negative answer already for $k = 3$
with explicit universal density $\delta = 1/8$) and `Erdos1185.erdos_1185`, matching
`Challenge.lean` and `FormalConjectures/ErdosProblems/1185.lean` verbatim.
-/

@[expose] public section

namespace Erdos1185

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
  refine ⟨(1 : ℝ) / 8, by norm_num, ?_⟩
  intro m _hm N₀
  let N := max N₀ (8 ^ (exp3 m))
  obtain ⟨r, _hr, hcard⟩ := exists_dense_shift m N
  refine ⟨N, Aset m N r, Bset m, le_max_left _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.filter_subset _ _
  · exact Bset_subset_Icc (le_max_right _ _)
  · have hcast : (N : ℝ) ≤ 8 * ((Aset m N r).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  · rw [Bset_card]
  · exact not_hasAP_Aset_Bset m N r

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
  intro h
  obtain ⟨δ, hδ, hcounter⟩ := erdos_1185.variants.k_three
  obtain ⟨m, hm, N₀, hN₀⟩ := h δ hδ 3 (le_refl 3)
  obtain ⟨N, A, B, hN, hA, hB, hAcard, hBcard, hnoAP⟩ := hcounter m hm N₀
  exact hnoAP (hN₀ N hN A B hA hB hAcard hBcard)

end Erdos1185
