# JSP-000990 / Erdős Problem #1185 — Complete Lean 4 Formalization

A complete, clean-room, zero-`sorry`, zero-`native_decide`, zero-warning Lean 4 (`v4.35.0-rc2` + Mathlib `v4.35.0-rc2`) formalization of **Erdős Problem #1185 (`JSP-000990`)**, proving **all three theorems** from `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/1185.lean` (commit `9c07ad104a66d835e6318480010d5c17f940adec`):

1. **Main Theorem (`Erdos1185.erdos_1185`):** Disproves the Erdős–Mauldin conjecture (1980): it is **not** true that for every $\delta > 0$ and $k \ge 3$, there exist $m \ge 1$ and $N_0$ such that every pair of subsets $A, B \subseteq \{1, \ldots, N\}$ ($N \ge N_0$) with $|A| \ge \delta N$ and $|B| \ge m$ yields a non-trivial $k$-term arithmetic progression in $A$ whose common difference lies in $B - B$.
2. **Quantitative $k = 3$ Counterexample (`Erdos1185.erdos_1185.variants.k_three`):** Proves the negative answer already for $k = 3$ with explicit universal density $\delta = \frac{1}{8}$: for every $m \ge 1$ and $N_0 \in \mathbb{N}$, there exist $N \ge N_0$ and $A, B \subseteq \{1, \ldots, N\}$ with $|A| \ge \frac{1}{8} N$, $|B| \ge m$, and no non-trivial $3$-term arithmetic progression in $A$ with common difference in $B - B$.
3. **Singleton Lemma (`Erdos1185.not_hasAPWithStepInDiff_singleton`):** No set $A$ contains a non-trivial $k$-term AP with common difference in $\{b\} - \{b\} = \{0\}$.

- **Lean formalization author:** Ryan Bethencourt (`@rbethencourt`), developed with **Open Recursion Lean (Gen 11)** AI assistance under human direction and paranoid 6-kernel verification.
- **Mathematical solver:** Hillel Furstenberg (1981), resolving the question of Paul Erdős and R. Daniel Mauldin (1980) *(no mathematical solver claim is made by the formalization author)*.

## Target Statements (`Challenge.lean`)

Matching `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/1185.lean` word-for-word:

```lean
def HasAPWithStepInDiff (k : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ (∀ j : ℕ, j < k → a + j * d ∈ A) ∧ ∃ b₁ ∈ B, ∃ b₂ ∈ B, d = b₁ - b₂

theorem not_hasAPWithStepInDiff_singleton (k : ℕ) (A : Finset ℕ) (b : ℕ) :
    ¬ HasAPWithStepInDiff k A {b}

theorem erdos_1185 :
    ¬ (∀ δ : ℝ, 0 < δ → ∀ k : ℕ, 3 ≤ k →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ A B : Finset ℕ, A ⊆ Finset.Icc 1 N → B ⊆ Finset.Icc 1 N →
          δ * (N : ℝ) ≤ (A.card : ℝ) → m ≤ B.card → HasAPWithStepInDiff k A B)

theorem erdos_1185.variants.k_three :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 1 ≤ m → ∀ N₀ : ℕ, ∃ N : ℕ, ∃ A B : Finset ℕ,
      N₀ ≤ N ∧ A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
        δ * (N : ℝ) ≤ (A.card : ℝ) ∧ m ≤ B.card ∧ ¬ HasAPWithStepInDiff 3 A B
```

## Proof Architecture (100% Elementary, Pure Modular Arithmetic + Shift Averaging)

1. **`Erdos1185/Defs.lean`**: Defines `HasAPWithStepInDiff` and proves `not_hasAPWithStepInDiff_singleton`.
2. **`Erdos1185/SidonExponents.lean`**:
   - Sets $e_j = 3^j$ and proves that all pairwise sums $e_u + e_v$ ($u < v$) are pairwise distinct (`exp3_add_inj`) and disjoint from all doubled exponents $2 e_j$ (`exp3_add_ne_two_mul`).
   - Proves the exact base-8 geometric identity $7 \sum_{r=0}^{M-1} 8^r + 1 = 8^M$ and deduces the pure natural-number tail bound $7 \sum_{s \in S,\, E < s} 8^{M - (s - E)} < 8^M$ (`tail_sum_bound`).
3. **`Erdos1185/QuadraticPhase.lean`**:
   - Sets $E_{\max}(m) = 2 \cdot 3^m$, $L(m) = 8^{E_{\max}(m)}$, $Q(m) = 8 L(m)$, $R(m) = \sum_{0 \le u < v < m} 8^{E_{\max}(m) - (3^u + 3^v)}$, and $B(m) = \{8^{3^j} : 0 \le j < m\}$.
   - For any $0 \le i < j < m$ with $d = 8^{e_j} - 8^{e_i}$, expands $2 R(m) d^2 = 2 R(m) 8^{2 e_j} - 4 R(m) 8^{e_i + e_j} + 2 R(m) 8^{2 e_i}$ modulo $Q(m)$: low-exponent terms vanish modulo $Q(m)$, the unique diagonal term $-4 L(m) \equiv 4 L(m) \pmod{Q(m)}$ isolates the half-turn, and the three tail sums are strictly bounded in magnitude by $L(m)$, proving `phase_of_diff_in_middle`:
     $$3 L(m) < (2 R(m) d^2) \bmod Q(m) < 5 L(m).$$
4. **`Erdos1185/ShiftAveraging.lean`**:
   - Defines $A(m, N, r) = \{n \in \{1, \ldots, N\} : (R(m) n^2 + r) \bmod Q(m) < L(m)\}$.
   - **Second-difference obstruction (`three_ap_phase_near_zero`, `not_hasAP_Aset_Bset`):** For any 3-AP $a, a + d, a + 2d \in A(m, N, r)$, the shift $r$ cancels in $(R(a+2d)^2 + r) - 2(R(a+d)^2 + r) + (Ra^2 + r) = 2 R d^2$, forcing $(2 R(m) d^2) \bmod Q(m) \in [0, 2 L(m)) \cup (6 L(m), 8 L(m))$, disjoint from $(3 L(m), 5 L(m))$.
   - **Shift averaging (`card_good_shifts`, `exists_dense_shift`):** Double counting over $r \in \{0, \ldots, Q(m)-1\}$ yields $\sum_r |A(m, N, r)| = N \cdot L(m)$, producing a shift $r < Q(m)$ with $8 |A(m, N, r)| \ge N$.
5. **`Erdos1185/Main.lean`**: Assembles `erdos_1185.variants.k_three` with $\delta = 1/8$ and $N = \max(N_0, 8^{3^m})$, and deduces `erdos_1185` directly.

## Reproduction & Verification

```bash
lake build
lake env lean --stdin <<'EOF'
import Erdos1185
#print axioms Erdos1185.not_hasAPWithStepInDiff_singleton
#print axioms Erdos1185.erdos_1185
#print axioms Erdos1185.erdos_1185.variants.k_three
EOF
# Expected for all theorems: [propext, Classical.choice, Quot.sound] (or subset thereof)

python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake comparator --inadvisably-no-sandbox --paranoid
```
