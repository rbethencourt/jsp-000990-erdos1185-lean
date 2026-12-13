module

public import Erdos1185.SidonExponents
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Quadratic Phase Construction for Erdős #1185

Defines the modulus `Q m = 8 * L m` with `L m = 8 ^ Emax m`, multiplier
`R m = ∑ s ∈ pairExps m, 8 ^ (Emax m - s)`, and lacunary set
`Bset m = {8 ^ (3 ^ j) : j < m}`.

Proves that for every distinct `b₁, b₂ ∈ Bset m` with `b₂ < b₁` and `d = b₁ - b₂`,
the quadratic phase `(2 * R m * d ^ 2) % Q m` lies strictly inside `(3 * L m, 5 * L m)`.
-/

@[expose] public section

namespace Erdos1185

/-- Half-quarter modulus $L(m) = 8^{E_{\max}(m)}$. -/
def L (m : ℕ) : ℕ := 8 ^ (Emax m)

/-- Full modulus $Q(m) = 8 L(m)$. -/
def Q (m : ℕ) : ℕ := 8 * L m

/-- Multiplier $R(m) = \sum_{s \in \mathrm{pairExps}(m)} 8^{E_{\max}(m) - s}$. -/
def R (m : ℕ) : ℕ := ∑ s ∈ pairExps m, 8 ^ (Emax m - s)

/-- The finite set $B(m) = \{8^{3^j} : 0 \le j < m\}$. -/
def Bset (m : ℕ) : Finset ℕ := (Finset.range m).image (fun j => 8 ^ (exp3 j))

/-- The tail sum at exponent $E$: $\sum_{s \in \mathrm{pairExps}(m),\, E < s} 8^{E_{\max}(m) - (s - E)}$. -/
def tailSum (m E : ℕ) : ℕ :=
  ∑ s ∈ (pairExps m).filter (fun s => E < s), 8 ^ (Emax m - (s - E))

lemma L_pos (m : ℕ) : 0 < L m :=
  Nat.pow_pos (by decide : 0 < 8)

lemma Q_pos (m : ℕ) : 0 < Q m := by
  unfold Q
  have := L_pos m
  omega

lemma tailSum_bound (m E : ℕ) : 7 * tailSum m E < L m := by
  unfold tailSum L
  exact tail_sum_bound (Emax m) E (pairExps m) (fun s hs => (pairExps_lt_Emax hs).le)

lemma Bset_card (m : ℕ) : (Bset m).card = m := by
  unfold Bset
  have hmono : StrictMono (fun j : ℕ => 8 ^ (exp3 j)) :=
    fun _ _ h => Nat.pow_lt_pow_right (by decide : 1 < 8) (exp3_strictMono h)
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range]

lemma Bset_subset_Icc {m N : ℕ} (hN : 8 ^ (exp3 m) ≤ N) :
    Bset m ⊆ Finset.Icc 1 N := by
  intro b hb
  rw [Bset, Finset.mem_image] at hb
  rcases hb with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  rw [Finset.mem_Icc]
  refine ⟨Nat.one_le_pow _ _ (by decide), ?_⟩
  have h1 : exp3 j ≤ exp3 m := exp3_strictMono.monotone hj.le
  exact le_trans (Nat.pow_le_pow_right (by decide) h1) hN

/-- Low-exponent terms ($s < E$) are exact multiples of $Q(m) = 8 \cdot 8^{E_{\max}(m)}$. -/
private lemma Q_dvd_low_term {m E s : ℕ} (hs : s < Emax m) (hsE : s < E) :
    Q m ∣ 8 ^ (Emax m - s) * 8 ^ E := by
  have hexp : Emax m - s + E = Emax m + (E - s) := by omega
  have hpos : 1 ≤ E - s := by omega
  have hsplit : E - s = 1 + (E - s - 1) := by omega
  rw [← pow_add, hexp, pow_add, hsplit, pow_add, pow_one]
  refine ⟨8 ^ (E - s - 1), ?_⟩
  unfold Q L
  ring

/-- High-exponent terms ($E < s < E_{\max}(m)$) simplify to $8^{E_{\max}(m) - (s - E)}$. -/
private lemma high_term_eq {m E s : ℕ} (hs : s < Emax m) (hEs : E < s) :
    8 ^ (Emax m - s) * 8 ^ E = 8 ^ (Emax m - (s - E)) := by
  rw [← pow_add]
  congr 1
  omega

/-- Congruence of `R m * 8 ^ E` modulo `Q m` when `E ∉ pairExps m`. -/
lemma R_mul_pow_modEq_of_not_mem (m E : ℕ) (hE : E ∉ pairExps m) :
    ((R m * 8 ^ E : ℕ) : ℤ) ≡ (tailSum m E : ℤ) [ZMOD (Q m : ℤ)] := by
  have hpart : R m * 8 ^ E =
      (∑ s ∈ (pairExps m).filter (fun s => E < s), 8 ^ (Emax m - s) * 8 ^ E) +
      (∑ s ∈ (pairExps m).filter (fun s => ¬ (E < s)), 8 ^ (Emax m - s) * 8 ^ E) := by
    unfold R
    rw [Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not (pairExps m) (fun s => E < s)]
  have hhigh : ∑ s ∈ (pairExps m).filter (fun s => E < s), 8 ^ (Emax m - s) * 8 ^ E =
      tailSum m E := by
    unfold tailSum
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [Finset.mem_filter] at hs
    exact high_term_eq (pairExps_lt_Emax hs.1) hs.2
  have hdvd : Q m ∣ ∑ s ∈ (pairExps m).filter (fun s => ¬ (E < s)), 8 ^ (Emax m - s) * 8 ^ E := by
    refine Finset.dvd_sum ?_
    intro s hs
    rw [Finset.mem_filter] at hs
    have hne : s ≠ E := fun h => hE (h ▸ hs.1)
    have hlt : s < E := by omega
    exact Q_dvd_low_term (pairExps_lt_Emax hs.1) hlt
  rcases hdvd with ⟨k, hk⟩
  rw [hpart, hhigh, hk]
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k : ℤ), ?_⟩
  push_cast
  ring

/-- Congruence of `R m * 8 ^ E` modulo `Q m` when `E ∈ pairExps m`. -/
lemma R_mul_pow_modEq_of_mem (m E : ℕ) (hE : E ∈ pairExps m) :
    ((R m * 8 ^ E : ℕ) : ℤ) ≡ (L m : ℤ) + (tailSum m E : ℤ) [ZMOD (Q m : ℤ)] := by
  have hEmax : E < Emax m := pairExps_lt_Emax hE
  have hpart : R m * 8 ^ E =
      (∑ s ∈ (pairExps m).filter (fun s => E < s), 8 ^ (Emax m - s) * 8 ^ E) +
      (∑ s ∈ (pairExps m).filter (fun s => ¬ (E < s)), 8 ^ (Emax m - s) * 8 ^ E) := by
    unfold R
    rw [Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not (pairExps m) (fun s => E < s)]
  have hhigh : ∑ s ∈ (pairExps m).filter (fun s => E < s), 8 ^ (Emax m - s) * 8 ^ E =
      tailSum m E := by
    unfold tailSum
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [Finset.mem_filter] at hs
    exact high_term_eq (pairExps_lt_Emax hs.1) hs.2
  have hmem_le : E ∈ (pairExps m).filter (fun s => ¬ (E < s)) := by
    rw [Finset.mem_filter]
    exact ⟨hE, Nat.lt_irrefl E⟩
  have hsplit_le :
      ∑ s ∈ (pairExps m).filter (fun s => ¬ (E < s)), 8 ^ (Emax m - s) * 8 ^ E =
      8 ^ (Emax m - E) * 8 ^ E +
      ∑ s ∈ ((pairExps m).filter (fun s => ¬ (E < s))).erase E, 8 ^ (Emax m - s) * 8 ^ E := by
    exact (Finset.add_sum_erase _ _ hmem_le).symm
  have hdiag : 8 ^ (Emax m - E) * 8 ^ E = L m := by
    rw [← pow_add, Nat.sub_add_cancel hEmax.le]
    rfl
  have hdvd : Q m ∣
      ∑ s ∈ ((pairExps m).filter (fun s => ¬ (E < s))).erase E, 8 ^ (Emax m - s) * 8 ^ E := by
    refine Finset.dvd_sum ?_
    intro s hs
    rw [Finset.mem_erase, Finset.mem_filter] at hs
    have hlt : s < E := by omega
    exact Q_dvd_low_term (pairExps_lt_Emax hs.2.1) hlt
  rcases hdvd with ⟨k, hk⟩
  rw [hpart, hhigh, hsplit_le, hdiag, hk]
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k : ℤ), ?_⟩
  push_cast
  ring

/-- Core phase separation: for any two distinct elements $b_1 > b_2$ of $B(m)$, their difference
$d = b_1 - b_2$ satisfies $3 L(m) < (2 R(m) d^2) \bmod Q(m) < 5 L(m)$. -/
theorem phase_of_diff_in_middle {m i j : ℕ} (hi : i < m) (hj : j < m) (hij : i < j) :
    let d := 8 ^ (exp3 j) - 8 ^ (exp3 i)
    3 * L m < (2 * R m * d ^ 2) % Q m ∧ (2 * R m * d ^ 2) % Q m < 5 * L m := by
  intro d
  have hbi_lt_bj : 8 ^ (exp3 i) < 8 ^ (exp3 j) :=
    Nat.pow_lt_pow_right (by decide : 1 < 8) (exp3_strictMono hij)
  have hd_cast : (d : ℤ) = (8 ^ (exp3 j) : ℤ) - (8 ^ (exp3 i) : ℤ) := by
    dsimp [d]
    exact Nat.cast_sub hbi_lt_bj.le
  have hexpand : ((2 * R m * d ^ 2 : ℕ) : ℤ) =
      2 * ((R m * 8 ^ (2 * exp3 j) : ℕ) : ℤ) -
      4 * ((R m * 8 ^ (exp3 i + exp3 j) : ℕ) : ℤ) +
      2 * ((R m * 8 ^ (2 * exp3 i) : ℕ) : ℤ) := by
    push_cast [hd_cast]
    have h1 : (8 : ℤ) ^ (2 * exp3 j) = ((8 : ℤ) ^ (exp3 j)) ^ 2 := by
      rw [mul_comm, pow_mul]
    have h2 : (8 : ℤ) ^ (2 * exp3 i) = ((8 : ℤ) ^ (exp3 i)) ^ 2 := by
      rw [mul_comm, pow_mul]
    have h3 : (8 : ℤ) ^ (exp3 i + exp3 j) = (8 : ℤ) ^ (exp3 i) * (8 : ℤ) ^ (exp3 j) := by
      rw [pow_add]
    rw [h1, h2, h3]
    ring
  have hmod_j := R_mul_pow_modEq_of_not_mem m (2 * exp3 j) (two_mul_exp3_not_mem_pairExps m j)
  have hmod_i := R_mul_pow_modEq_of_not_mem m (2 * exp3 i) (two_mul_exp3_not_mem_pairExps m i)
  have hmod_ij := R_mul_pow_modEq_of_mem m (exp3 i + exp3 j) (exp3_add_mem_pairExps hi hj hij)
  set Tjj : ℕ := tailSum m (2 * exp3 j)
  set Tij : ℕ := tailSum m (exp3 i + exp3 j)
  set Tii : ℕ := tailSum m (2 * exp3 i)
  set Z : ℤ := 4 * (L m : ℤ) + (2 * (Tjj : ℤ) - 4 * (Tij : ℤ) + 2 * (Tii : ℤ))
  have hZ_mod : ((2 * R m * d ^ 2 : ℕ) : ℤ) ≡ Z [ZMOD (Q m : ℤ)] := by
    have hcomb :
        2 * ((R m * 8 ^ (2 * exp3 j) : ℕ) : ℤ) -
        4 * ((R m * 8 ^ (exp3 i + exp3 j) : ℕ) : ℤ) +
        2 * ((R m * 8 ^ (2 * exp3 i) : ℕ) : ℤ) ≡
        2 * (Tjj : ℤ) - 4 * ((L m : ℤ) + (Tij : ℤ)) + 2 * (Tii : ℤ) [ZMOD (Q m : ℤ)] :=
      ((hmod_j.mul_left 2).sub (hmod_ij.mul_left 4)).add (hmod_i.mul_left 2)
    rw [hexpand]
    refine hcomb.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨1, ?_⟩
    dsimp [Z, Q]
    ring
  have hTjj : 7 * (Tjj : ℤ) < (L m : ℤ) := by exact_mod_cast tailSum_bound m (2 * exp3 j)
  have hTij : 7 * (Tij : ℤ) < (L m : ℤ) := by exact_mod_cast tailSum_bound m (exp3 i + exp3 j)
  have hTii : 7 * (Tii : ℤ) < (L m : ℤ) := by exact_mod_cast tailSum_bound m (2 * exp3 i)
  have hZ_lo : 3 * (L m : ℤ) < Z := by
    dsimp [Z]
    linarith
  have hZ_hi : Z < 5 * (L m : ℤ) := by
    dsimp [Z]
    linarith
  have hL_pos : (0 : ℤ) < (L m : ℤ) := by exact_mod_cast L_pos m
  have hrem_mod : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) ≡ Z [ZMOD (Q m : ℤ)] := by
    have h1 : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) ≡ ((2 * R m * d ^ 2 : ℕ) : ℤ) [ZMOD (Q m : ℤ)] := by
      rw [Int.natCast_mod]
      exact Int.mod_modEq _ _
    exact h1.trans hZ_mod
  have hrem_lt : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) < (Q m : ℤ) :=
    Nat.cast_lt.mpr (Nat.mod_lt _ (Q_pos m))
  have hrem_nonneg : (0 : ℤ) ≤ (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hrem_eq_Z : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) = Z := by
    rw [Int.modEq_iff_dvd] at hrem_mod
    rcases hrem_mod with ⟨k, hk⟩
    have hQeq : (Q m : ℤ) = 8 * (L m : ℤ) := by
      unfold Q
      push_cast
      ring
    rw [hQeq] at hk hrem_lt
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hk_le : k ≤ -1 := by omega
        nlinarith
      · have hk_ge : 1 ≤ k := by omega
        nlinarith
    subst hk0
    linarith
  have h1 : 3 * (L m : ℤ) < (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) := by linarith
  have h2 : (((2 * R m * d ^ 2) % Q m : ℕ) : ℤ) < 5 * (L m : ℤ) := by linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Erdos1185
