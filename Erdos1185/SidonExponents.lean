module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Sidon Exponents and Pure-`ℕ` Geometric Tail Bounds for Erdős #1185

Defines the lacunary exponent sequence `exp3 j = 3 ^ j` and establishes:
- Pairwise sums `3 ^ u + 3 ^ v` (`u < v`) are pairwise distinct and never equal `2 * 3 ^ j`.
- The base-8 geometric tail bound `7 * ∑_{s ∈ S, E < s} 8 ^ (Emax - (s - E)) < 8 ^ Emax`.
-/

@[expose] public section

namespace Erdos1185

/-- The lacunary exponent sequence $e_j = 3^j$. -/
def exp3 (j : ℕ) : ℕ := 3 ^ j

lemma exp3_pos (j : ℕ) : 0 < exp3 j :=
  Nat.pow_pos (by decide : 0 < 3)

lemma exp3_strictMono : StrictMono exp3 :=
  fun _ _ h => Nat.pow_lt_pow_right (by decide : 1 < 3) h

lemma exp3_succ (j : ℕ) : exp3 (j + 1) = 3 * exp3 j := by
  unfold exp3
  rw [Nat.pow_succ']

/-- No pairwise sum $3^u + 3^v$ ($u < v$) equals a doubled exponent $2 \cdot 3^j$. -/
lemma exp3_add_ne_two_mul {u v j : ℕ} (huv : u < v) :
    exp3 u + exp3 v ≠ 2 * exp3 j := by
  intro h
  rcases le_or_gt v j with hvj | hjv
  · have h1 : exp3 u < exp3 v := exp3_strictMono huv
    have h2 : exp3 v ≤ exp3 j := exp3_strictMono.monotone hvj
    omega
  · have h1 : j + 1 ≤ v := hjv
    have h2 : exp3 (j + 1) ≤ exp3 v := exp3_strictMono.monotone h1
    have h3 : exp3 (j + 1) = 3 * exp3 j := exp3_succ j
    have h4 : 0 < exp3 u := exp3_pos u
    omega

/-- Pairwise sums $3^u + 3^v$ ($u < v$) uniquely determine the ordered pair $(u, v)$. -/
lemma exp3_add_inj {u v i j : ℕ} (huv : u < v) (hij : i < j)
    (h : exp3 u + exp3 v = exp3 i + exp3 j) : u = i ∧ v = j := by
  have hvj : v = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : exp3 u < exp3 v := exp3_strictMono huv
      have h2 : exp3 (v + 1) ≤ exp3 j := exp3_strictMono.monotone hlt
      have h3 : exp3 (v + 1) = 3 * exp3 v := exp3_succ v
      omega
    · have h1 : exp3 i < exp3 j := exp3_strictMono hij
      have h2 : exp3 (j + 1) ≤ exp3 v := exp3_strictMono.monotone hgt
      have h3 : exp3 (j + 1) = 3 * exp3 j := exp3_succ j
      omega
  subst hvj
  have hui : exp3 u = exp3 i := by omega
  exact ⟨exp3_strictMono.injective hui, rfl⟩

/-- The finite set of all pairwise exponent sums $\{3^u + 3^v : 0 \le u < v < m\}$. -/
def pairExps (m : ℕ) : Finset ℕ :=
  (((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 < p.2)).image
    (fun p => exp3 p.1 + exp3 p.2)

lemma mem_pairExps_iff {m s : ℕ} :
    s ∈ pairExps m ↔ ∃ u < m, ∃ v < m, u < v ∧ exp3 u + exp3 v = s := by
  simp only [pairExps, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩

lemma two_mul_exp3_not_mem_pairExps (m j : ℕ) : 2 * exp3 j ∉ pairExps m := by
  rw [mem_pairExps_iff]
  rintro ⟨u, -, v, -, huv, h⟩
  exact exp3_add_ne_two_mul huv h

lemma exp3_add_mem_pairExps {m i j : ℕ} (hi : i < m) (hj : j < m) (hij : i < j) :
    exp3 i + exp3 j ∈ pairExps m :=
  mem_pairExps_iff.mpr ⟨i, hi, j, hj, hij, rfl⟩

/-- Upper envelope exponent $E_{\max}(m) = 2 \cdot 3^m$. -/
def Emax (m : ℕ) : ℕ := 2 * 3 ^ m

lemma pairExps_lt_Emax {m s : ℕ} (hs : s ∈ pairExps m) : s < Emax m := by
  rw [mem_pairExps_iff] at hs
  rcases hs with ⟨u, hu, v, hv, -, rfl⟩
  have h1 : exp3 u < exp3 m := exp3_strictMono hu
  have h2 : exp3 v < exp3 m := exp3_strictMono hv
  unfold Emax exp3 at *
  omega

lemma two_mul_exp3_lt_Emax {m j : ℕ} (hj : j < m) : 2 * exp3 j < Emax m := by
  have h1 : exp3 j < exp3 m := exp3_strictMono hj
  unfold Emax exp3 at *
  omega

/-- Exact base-8 geometric series identity in `ℕ`: $7 \sum_{r=0}^{M-1} 8^r + 1 = 8^M$. -/
lemma geom_sum_eight (M : ℕ) : 7 * (∑ r ∈ Finset.range M, 8 ^ r) + 1 = 8 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.pow_succ']
    omega

/-- Pure natural-number tail bound for any set `S` of exponents bounded by `Emax`:
$$7 \sum_{\substack{s \in S \\ E < s}} 8^{E_{\max} - (s - E)} < 8^{E_{\max}}.$$ -/
lemma tail_sum_bound (M E : ℕ) (S : Finset ℕ) (hS : ∀ s ∈ S, s ≤ M) :
    7 * (∑ s ∈ S.filter (fun s => E < s), 8 ^ (M - (s - E))) < 8 ^ M := by
  let S' := S.filter (fun s => E < s)
  let f : ℕ → ℕ := fun s => M - (s - E)
  have hf_inj : Set.InjOn f S' := by
    intro s₁ hs₁ s₂ hs₂ hEq
    simp only [S', Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
    have hm₁ : s₁ ≤ M := hS s₁ hs₁.1
    have hm₂ : s₂ ≤ M := hS s₂ hs₂.1
    dsimp [f] at hEq
    omega
  have hf_sub : S'.image f ⊆ Finset.range M := by
    intro r hr
    rw [Finset.mem_image] at hr
    rcases hr with ⟨s, hs, rfl⟩
    simp only [S', Finset.mem_filter] at hs
    have hm : s ≤ M := hS s hs.1
    rw [Finset.mem_range]
    dsimp [f]
    omega
  have hsum_eq : ∑ s ∈ S', 8 ^ (f s) = ∑ r ∈ S'.image f, 8 ^ r :=
    (Finset.sum_image (f := fun r => 8 ^ r) (g := f) hf_inj).symm
  have hsum_le : ∑ r ∈ S'.image f, 8 ^ r ≤ ∑ r ∈ Finset.range M, 8 ^ r :=
    Finset.sum_le_sum_of_subset hf_sub
  have hgeom := geom_sum_eight M
  calc
    7 * (∑ s ∈ S', 8 ^ (f s)) = 7 * (∑ r ∈ S'.image f, 8 ^ r) := by rw [hsum_eq]
    _ ≤ 7 * (∑ r ∈ Finset.range M, 8 ^ r) := Nat.mul_le_mul_left 7 hsum_le
    _ < 8 ^ M := by omega

end Erdos1185
