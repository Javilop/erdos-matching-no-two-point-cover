-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

public import EMC.Basic
public import EMC.CertificateDefs

@[expose] public section

/-! Interpolation of the scalar certificate and the tangent estimate on the
third and fourth powers of the linear coefficients. -/

namespace EMC
namespace Square
open Cert Finset

variable {k m w : ℝ}

private lemma segment {l x r : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = l + s * (r - l) := by
  rcases (hl.trans hr).eq_or_lt with h|h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  have hd := sub_pos.mpr h
  refine ⟨(x-l)/(r-l), div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (by linarith), ?_⟩
  rw [div_mul_cancel₀ _ hd.ne']
  ring

private lemma segment_neg {s x y : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hx : x < 0) (hy : y < 0) : (1 - s) * x + s * y < 0 := by
  rcases hs.eq_or_lt with h|h
  · simp [← h, hx]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hx.le)
    (mul_neg_of_pos_of_neg h hy)

/-- Interpolate the first-coefficient constraint. -/
lemma weight (sg : Signs k) (hmLo : mLo k ≤ m) (hmHi : m ≤ mHi k)
    (hwLo : wLo k m ≤ w) : 25 * B1 k m < 17 * w := by
  suffices 25 * B1 k m < 17 * wLo k m by
    exact this.trans_le (mul_le_mul_of_nonneg_left hwLo (by norm_num))
  obtain ⟨s, hs, ht, rfl⟩ := segment hmLo hmHi
  apply sub_neg.mp
  convert segment_neg hs ht (sub_neg.mpr sg.weightLo) (sub_neg.mpr sg.weightHi) using 1
  unfold B1 wLo
  ring

set_option maxHeartbeats 1000000 in
private lemma along (sg : Signs k) {s m₁ m₂ w₁ w₂ : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (h₁ : F k m₁ w₁ < 0) (h₂ : F k m₂ w₂ < 0) :
    F k (m₁ + s * (m₂ - m₁)) (w₁ + s * (w₂ - w₁)) < 0 := by
  have h₀ : 0 ≤ 81 * (b k)^2 * H22 k * s * (1-s) * (w₂-w₁)^2 := by
    have := sg.H22_pos
    have : 0 ≤ 1 - s := sub_nonneg.mpr ht
    positivity
  apply lt_of_le_of_lt _ (segment_neg hs ht h₁ h₂)
  rw [← sub_nonneg]
  convert h₀ using 1
  all_goals try rfl
  unfold F B2
  ring

/-- First interpolate in m along each sloped side, then vertically in w.
No strict separation of the endpoints is required. -/
lemma negative (sg : Signs k) (hmLo : mLo k ≤ m) (hmHi : m ≤ mHi k)
    (hwLo : wLo k m ≤ w) (hwHi : w ≤ wHi k m) : F k m w < 0 := by
  have h : F k m (wLo k m) < 0 ∧ F k m (wHi k m) < 0 := by
    obtain ⟨s, hs, ht, rfl⟩ := segment hmLo hmHi
    constructor
    · convert along sg hs ht sg.cornerLL sg.cornerHL using 2
      unfold wLo
      ring
    · convert along sg hs ht sg.cornerLH sg.cornerHH using 2
      unfold wHi
      ring
  obtain ⟨s, hs, ht, rfl⟩ := segment hwLo hwHi
  simpa only [sub_self, mul_zero, add_zero] using along sg hs ht h.1 h.2

variable {ι : Type*} [Fintype ι] {z : ι → ℝ} {i j : ι} {K B : ℝ}

/-- Bound the signed cubic sum using only the two largest coefficients and
the fraction of the quadratic weight carried by the largest one. -/
lemma cubic (hK : 0 ≤ K) (hw : w = K * ∑ r, z r ^ 2) (hij : z j ≤ z i)
    (hrest : ∀ r, r ≠ i → z r ≤ z j) (hpair : (17 * z i + 8 * z j) / 25 ≤ B)
    (hweight : 25 * (K * z i ^ 2) ≤ 17 * w) :
    K * (∑ r, z r ^ 3) ≤ B * w := by
  classical
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hsum : (∑ r, z r ^ 3) ≤ z j * (∑ r, z r ^ 2) + (z i - z j) * z i ^ 2 := by
    calc
      _ ≤ ∑ r, (z j * z r ^ 2 + if r = i then (z i - z j) * z i ^ 2 else 0) := by
        apply sum_le_sum
        intro r _
        split
        · subst r
          exact le_of_eq (by ring)
        · rename_i hr
          rw [add_zero, pow_succ' (z r) 2]
          exact mul_le_mul_of_nonneg_right (hrest r hr) (sq_nonneg (z r))
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
  calc
    _ ≤ K * (z j * (∑ r, z r ^ 2) + (z i - z j) * z i ^ 2) :=
      mul_le_mul_of_nonneg_left hsum hK
    _ = z j * w + (z i - z j) * (K * z i ^ 2) := by rw [hw]; ring
    _ ≤ (17 * z i + 8 * z j) / 25 * w := by
      linarith only [mul_le_mul_of_nonneg_left hweight (sub_nonneg.mpr hij)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpair hw0

/-- The quadratic tangent estimate, with weights K zᵢ². -/
lemma tangent (sg : Signs k) (hK : 0 ≤ K) (hw : w = K * ∑ r, z r ^ 2)
    (h3 : K * (∑ r, z r ^ 3) ≤ M k * w) :
    P3 k * (K * ∑ r, z r ^ 3) + P4 k * (K * ∑ r, z r ^ 4)
      ≤ (P3 k * M k + P4 k * (M k)^2) * w := by
  have hp : P4 k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) sg.H4_neg.le
  have h4 : 0 ≤ K * (∑ r, z r ^ 4) - 2 * M k * (K * ∑ r, z r ^ 3) + (M k)^2 * w := by
    rw [hw]
    convert mul_nonneg hK (show 0 ≤ ∑ r, (z r ^ 4 - 2 * M k * z r ^ 3 + (M k)^2 * z r ^ 2) by
      apply sum_nonneg
      intro r _
      convert mul_nonneg (sq_nonneg (z r)) (sq_nonneg (z r - M k)) using 1
      ring) using 1
    all_goals try rfl
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  linarith only [mul_nonpos_of_nonpos_of_nonneg hp h4,
    mul_le_mul_of_nonneg_left h3 sg.slope.le]

end Square
end EMC
