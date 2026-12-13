module

public import Erdos1185.Defs
public import Erdos1185.QuadraticPhase
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Shift Averaging and 3-AP Obstruction for Erdős #1185

For fixed parameters `m, N`, defines the quadratic-phase shifted set
`Aset m N r = {n ∈ Icc 1 N | (R m * n ^ 2 + r) % Q m < L m}`.

Establishes two key properties:
1. **3-AP second-difference obstruction**: every 3-term arithmetic progression
   `a, a + d, a + 2 * d` in `Aset m N r` satisfies
   `(2 * R m * d ^ 2) % Q m < 2 * L m ∨ 6 * L m < (2 * R m * d ^ 2) % Q m`,
   so `Aset m N r` contains no 3-AP with step in `Bset m - Bset m`.
2. **Shift averaging**: double counting over `r ∈ Finset.range (Q m)` yields a shift `r`
   with `N ≤ 8 * (Aset m N r).card`.
-/

@[expose] public section

namespace Erdos1185

/-- The shifted quadratic-phase subset of `{1, ..., N}` with shift `r`. -/
def Aset (m N r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (R m * n ^ 2 + r) % Q m < L m)

/-- Every 3-term arithmetic progression in `Aset m N r` has second-difference residue
in `[0, 2 L(m)) ∪ (6 L(m), 8 L(m))`. -/
lemma three_ap_phase_near_zero {m N r a d : ℕ}
    (h0 : a ∈ Aset m N r) (h1 : a + d ∈ Aset m N r) (h2 : a + 2 * d ∈ Aset m N r) :
    (2 * R m * d ^ 2) % Q m < 2 * L m ∨ 6 * L m < (2 * R m * d ^ 2) % Q m := by
  simp only [Aset, Finset.mem_filter] at h0 h1 h2
  set u := (R m * a ^ 2 + r) % Q m
  set v := (R m * (a + d) ^ 2 + r) % Q m
  set w := (R m * (a + 2 * d) ^ 2 + r) % Q m
  have hu : (u : ℤ) < (L m : ℤ) := by exact_mod_cast h0.2
  have hv : (v : ℤ) < (L m : ℤ) := by exact_mod_cast h1.2
  have hw : (w : ℤ) < (L m : ℤ) := by exact_mod_cast h2.2
  have hdiff : ((2 * R m * d ^ 2 : ℕ) : ℤ) =
      ((R m * (a + 2 * d) ^ 2 + r : ℕ) : ℤ) -
      2 * ((R m * (a + d) ^ 2 + r : ℕ) : ℤ) +
      ((R m * a ^ 2 + r : ℕ) : ℤ) := by
    push_cast
    ring
  have hmod0 : ((R m * a ^ 2 + r : ℕ) : ℤ) ≡ (u : ℤ) [ZMOD (Q m : ℤ)] := by
    dsimp [u]
    exact (Int.mod_modEq _ _).symm
  have hmod1 : ((R m * (a + d) ^ 2 + r : ℕ) : ℤ) ≡ (v : ℤ) [ZMOD (Q m : ℤ)] := by
    dsimp [v]
    exact (Int.mod_modEq _ _).symm
  have hmod2 : ((R m * (a + 2 * d) ^ 2 + r : ℕ) : ℤ) ≡ (w : ℤ) [ZMOD (Q m : ℤ)] := by
    dsimp [w]
    exact (Int.mod_modEq _ _).symm
  have hrem_mod : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) ≡
      (w : ℤ) - 2 * (v : ℤ) + (u : ℤ) [ZMOD (Q m : ℤ)] := by
    have hA : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) ≡
        ((2 * R m * d ^ 2 : ℕ) : ℤ) [ZMOD (Q m : ℤ)] := by
      rw [Int.natCast_mod]
      exact Int.mod_modEq _ _
    have hB : ((2 * R m * d ^ 2 : ℕ) : ℤ) ≡ (w : ℤ) - 2 * (v : ℤ) + (u : ℤ) [ZMOD (Q m : ℤ)] := by
      rw [hdiff]
      exact (hmod2.sub (hmod1.mul_left 2)).add hmod0
    exact hA.trans hB
  rw [Int.modEq_iff_dvd] at hrem_mod
  rcases hrem_mod with ⟨k, hk⟩
  have hQeq : (Q m : ℤ) = 8 * (L m : ℤ) := by
    unfold Q
    push_cast
    ring
  have hrem_lt : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) < 8 * (L m : ℤ) := by
    rw [← hQeq]
    exact Nat.cast_lt.mpr (Nat.mod_lt _ (Q_pos m))
  have hrem_nonneg : (0 : ℤ) ≤ (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hu0 : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg _
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg _
  have hw0 : (0 : ℤ) ≤ (w : ℤ) := Int.natCast_nonneg _
  have hL_pos : (0 : ℤ) < (L m : ℤ) := by exact_mod_cast L_pos m
  rw [hQeq] at hk
  have hk_range : k = 0 ∨ k = -1 := by
    by_contra hne
    push Not at hne
    have hcases : k ≤ -2 ∨ 1 ≤ k := by omega
    rcases hcases with hle | hge
    · nlinarith
    · nlinarith
  rcases hk_range with rfl | rfl
  · left
    have hlt : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) < 2 * (L m : ℤ) := by linarith
    exact_mod_cast hlt
  · right
    have hgt : 6 * (L m : ℤ) < (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) := by linarith
    exact_mod_cast hgt

/-- `Aset m N r` contains no non-trivial 3-term arithmetic progression with common difference
in `Bset m - Bset m`. -/
theorem not_hasAP_Aset_Bset (m N r : ℕ) :
    ¬ HasAPWithStepInDiff 3 (Aset m N r) (Bset m) := by
  rintro ⟨a, d, hd, hAP, b₁, hb₁, b₂, hb₂, rfl⟩
  rw [Bset, Finset.mem_image] at hb₁ hb₂
  rcases hb₁ with ⟨j, hj, rfl⟩
  rcases hb₂ with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi hj
  have hbi_lt_bj : 8 ^ (exp3 i) < 8 ^ (exp3 j) := by omega
  have hij : i < j := by
    by_contra hge
    have hle : exp3 j ≤ exp3 i := exp3_strictMono.monotone (Nat.le_of_not_lt hge)
    have hpow : 8 ^ (exp3 j) ≤ 8 ^ (exp3 i) := Nat.pow_le_pow_right (by decide) hle
    omega
  have h0 : a ∈ Aset m N r := by
    simpa using hAP 0 (by decide)
  have h1 : a + (8 ^ (exp3 j) - 8 ^ (exp3 i)) ∈ Aset m N r := by
    simpa using hAP 1 (by decide)
  have h2 : a + 2 * (8 ^ (exp3 j) - 8 ^ (exp3 i)) ∈ Aset m N r := by
    simpa using hAP 2 (by decide)
  have hnear := three_ap_phase_near_zero h0 h1 h2
  have hmid := phase_of_diff_in_middle hi hj hij
  omega

/-- For any fixed `x : ℕ`, exactly `L m` shifts `r ∈ {0, ..., Q m - 1}` satisfy
`(x + r) % Q m < L m`. -/
lemma card_good_shifts (m x : ℕ) :
    ((Finset.range (Q m)).filter (fun r => (x + r) % Q m < L m)).card = L m := by
  have hLleQ : L m ≤ Q m := by
    unfold Q
    have := L_pos m
    omega
  have hQpos : 0 < Q m := Q_pos m
  have hxlt : x % Q m < Q m := Nat.mod_lt x hQpos
  let g : ℕ → ℕ := fun t => (Q m + t - x % Q m) % Q m
  have hg_eval : ∀ t < L m, (x + g t) % Q m = t := by
    intro t ht
    have htQ : t < Q m := lt_of_lt_of_le ht hLleQ
    have hadd : x % Q m + (Q m + t - x % Q m) = Q m + t := by omega
    calc
      (x + g t) % Q m
          = (x % Q m + (Q m + t - x % Q m) % Q m) % Q m := by
            dsimp [g]; rw [Nat.add_mod, Nat.mod_mod]
      _ = (x % Q m + (Q m + t - x % Q m)) % Q m := by rw [Nat.add_mod_mod]
      _ = (Q m + t) % Q m := by rw [hadd]
      _ = t := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt htQ]
  have hEq :
      (Finset.range (Q m)).filter (fun r => (x + r) % Q m < L m) =
      (Finset.range (L m)).image g := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hrQ, hlt⟩
      refine ⟨(x + r) % Q m, hlt, ?_⟩
      dsimp [g]
      have hsub : (x % Q m + r) % Q m = (x + r) % Q m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases hxr : x % Q m + r < Q m
      · rw [← hsub, Nat.mod_eq_of_lt hxr]
        have h1 : Q m + (x % Q m + r) - x % Q m = Q m + r := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hrQ]
      · have h2 : (x % Q m + r) % Q m = x % Q m + r - Q m := by
          have hsub_lt : x % Q m + r - Q m < Q m := by omega
          have heq : x % Q m + r = (x % Q m + r - Q m) + Q m := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
        rw [← hsub, h2]
        have h3 : Q m + (x % Q m + r - Q m) - x % Q m = r := by omega
        rw [h3, Nat.mod_eq_of_lt hrQ]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Nat.mod_lt _ hQpos, ?_⟩
      rw [hg_eval t ht]
      exact ht
  have hg_inj : Set.InjOn g (Finset.range (L m)) := by
    intro t₁ ht₁ t₂ ht₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have h1 := hg_eval t₁ ht₁
    have h2 := hg_eval t₂ ht₂
    rw [h] at h1
    omega
  rw [hEq, Finset.card_image_of_injOn hg_inj, Finset.card_range]

/-- Shift averaging: there exists `r < Q m` such that `N ≤ 8 * (Aset m N r).card`. -/
theorem exists_dense_shift (m N : ℕ) :
    ∃ r < Q m, N ≤ 8 * (Aset m N r).card := by
  have hdouble :
      ∑ r ∈ Finset.range (Q m), (Aset m N r).card = N * L m := by
    have h1 :
        ∑ r ∈ Finset.range (Q m), (Aset m N r).card =
        ∑ r ∈ Finset.range (Q m),
          ∑ n ∈ Finset.Icc 1 N, if (R m * n ^ 2 + r) % Q m < L m then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro r _
      unfold Aset
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 :
        ∑ n ∈ Finset.Icc 1 N,
          ∑ r ∈ Finset.range (Q m), (if (R m * n ^ 2 + r) % Q m < L m then 1 else 0) =
        ∑ _n ∈ Finset.Icc 1 N, L m := by
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [← Finset.card_filter]
      exact card_good_shifts m (R m * n ^ 2)
    rw [h2, Finset.sum_const, Nat.card_Icc]
    simp
  by_contra hno
  push Not at hno
  have hlt :
      ∑ r ∈ Finset.range (Q m), 8 * (Aset m N r).card <
      ∑ _r ∈ Finset.range (Q m), N := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Q_pos m).ne') ?_
    intro r hr
    rw [Finset.mem_range] at hr
    exact hno r hr
  rw [← Finset.mul_sum, hdouble, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  unfold Q at hlt
  nlinarith

end Erdos1185
