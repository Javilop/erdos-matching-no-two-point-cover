module

public import EMC.SpectralK
public import EMC.CertificateDefs

@[expose] public section

/-! Scalar bounds on the multipliers of the disjointness kernels. -/

noncomputable section
namespace EMC.Spec
variable {k n j l : ℕ}

theorem ratio_nonneg (k n j : ℕ) : 0 ≤ ratio k n j := by
  unfold ratio
  positivity

theorem ratio_trans (k n : ℕ) (h : j ≤ l) :
    ratio k l j * ratio l n j = ratio k n j := by
  have hl : (l.descFactorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr h).ne'
  unfold ratio
  rw [div_mul_div_cancel₀ hl]

theorem ratio_step (k n j : ℕ) :
    ratio k n (j+1) = ((k-j:ℕ):ℝ) / (n-j:ℕ) * ratio k n j := by
  simp only [ratio, Nat.descFactorial_succ, Nat.cast_mul, div_mul_div_comm]

theorem ratio_antitone (h : k ≤ n) : Antitone (ratio k n) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [ratio_step]
  apply mul_le_of_le_one_left (ratio_nonneg _ _ _)
  by_cases hj : j < n
  · exact (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt hj : (0:ℝ) < (n-j:ℕ))).mpr
      (by exact_mod_cast Nat.sub_le_sub_right h j)
  simp [Nat.sub_eq_zero_of_le (not_lt.mp hj)]

theorem ratio_one (k n : ℕ) : ratio k n 1 = k / (n:ℝ) := by simp [ratio]

theorem abs_signed (k n j : ℕ) : |signed k n j| = ratio k n j := by
  rw [signed, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (ratio_nonneg _ _ _)]

def alpha (k : ℕ) : ℝ := (k:ℝ)/(4*(2*k-1))

theorem mixed_signed (hk : 3 ≤ k) (hj : 1 ≤ j) :
    |signed k (2*k-1) j + alpha k| ≤ 3 * alpha k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 0 < 2*(k:ℝ) - 1 := by linarith
  have ha : 0 ≤ alpha k := by unfold alpha; positivity
  have r1 : ratio k (2*k-1) 1 = 4 * alpha k := by
    rw [ratio_one, alpha, Nat.cast_sub (by omega)]
    push_cast
    field_simp
  rcases hj.eq_or_lt with he | he
  · rw [← he, signed, r1, abs_le]
    constructor <;> linarith
  have r2 : ratio k (2*k-1) 2 = 2 * alpha k := by
    rw [ratio_step, r1, show 2*k-1-1 = 2*(k-1) by omega, Nat.cast_mul]
    have hp : (0:ℝ) < (k-1:ℕ) := by exact_mod_cast (show 0 < k-1 by omega)
    push_cast
    field_simp
    ring
  have ht : |signed k (2*k-1) j| ≤ 2 * alpha k := by
    rw [abs_signed, ← r2]
    exact ratio_antitone (by omega) he
  rw [abs_le] at ht ⊢
  constructor <;> linarith

def gain (k j : ℕ) : ℝ :=
  (signed k (2*k-1) j + alpha k)^2 * (ratio (2*k-1) (2*k) j * ratio (k-1) k j)

def betaSq (k : ℕ) : ℝ := (3*alpha k)^2 * (((k:ℝ)-1)*(2*k-1)/(2*k^2))

theorem gain_bound (hk : 3 ≤ k) (hj : 1 ≤ j) : gain k j ≤ betaSq k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h1 := ratio_antitone (k := 2*k-1) (n := 2*k) (by omega) hj
  have h2 := ratio_antitone (k := k-1) (n := k) (by omega) hj
  have h3 := mul_le_mul h1 h2 (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
  have he : ratio (2*k-1) (2*k) 1 * ratio (k-1) k 1 =
      ((k:ℝ)-1)*(2*k-1)/(2*k^2) := by
    rw [ratio_one, ratio_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have hp : 0 < (k:ℝ) := by linarith
    field_simp
  rw [he] at h3
  exact mul_le_mul (sq_le_sq.mpr ((mixed_signed hk hj).trans (le_abs_self _))) h3
    (mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)) (sq_nonneg _)

end EMC.Spec
