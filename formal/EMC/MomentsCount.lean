-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

public import EMC.Basic

@[expose] public section

/-! Counting inclusion monomials on a uniform layer. -/

open Finset
namespace EMC
noncomputable section

variable {α : Type*} [DecidableEq α]

/-- This includes the zero case when the prescribed set is larger than the layer. -/
theorem avg_subset (k : ℕ) {A s : Finset α} (hAs : A ⊆ s) (hk : k ≤ s.card) :
    avg (layer k s) (fun X => if A ⊆ X then (1:ℝ) else 0) =
      (k.descFactorial A.card : ℝ) / s.card.descFactorial A.card := by
  unfold avg layer
  by_cases h : A.card ≤ k
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_filter_powersetCard_subset A s k hAs h,
        card_powersetCard]
    have hp : (s.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hq : (s.card.descFactorial A.card : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.descFactorial_pos.mpr (card_le_card hAs)).ne'
    apply (div_eq_div_iff hp hq).2
    norm_cast
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = A.card.factorial * (s.card.choose A.card * (s.card - A.card).choose (k - A.card)) := by ring
      _ = _ := by rw [← Nat.choose_mul h]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero, zero_div]
    apply div_eq_zero_iff.2
    left
    refine sum_eq_zero fun X hX => if_neg ?_
    intro hAX
    exact h (by simpa [(mem_powersetCard.1 hX).2] using (card_le_card hAX))

variable [Fintype α]

/-- Inclusion probability for a prescribed set of size j. -/
def inclusionProb (n k j : ℕ) : ℝ :=
  (k.descFactorial j : ℝ) / n.descFactorial j

theorem inclusionProb_one (n k : ℕ) : inclusionProb n k 1 = (k : ℝ) / n := by
  simp [inclusionProb]

theorem inclusionProb_diff {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    inclusionProb n k 1 - inclusionProb n k 2 = kap n k := by
  have h₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₂ : (0 : ℝ) < n := by linarith
  have h₃ : (0 : ℝ) < n-1 := by linarith
  rw [inclusionProb_one]
  simp only [inclusionProb, Nat.cast_descFactorial_two, kap]
  field_simp
  ring

theorem kap_pos_nat {n k : ℕ} (hk : 0 < k) (hn : k < n) : 0 < kap n k := by
  have h₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₂ : (k : ℝ) < n := by exact_mod_cast hn
  unfold kap
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h₂))
    (mul_pos (by linarith) (sub_pos.mpr h₁))

theorem lin_as_sum (c : α → ℝ) (X : Finset α) :
    lin c X = ∑ i, c i * (if i ∈ X then (1:ℝ) else 0) := by
  simp [lin, mul_ite]

theorem avg_mul_lin_sum (k : ℕ) (G : Finset α → ℝ) (c : α → ℝ) :
    avg (layer k univ) (fun X => G X * lin c X) =
      ∑ i, c i * avg (layer k univ) (fun X => G X * (if i ∈ X then 1 else 0)) := by
  unfold avg
  simp_rw [lin_as_sum, mul_sum, ← mul_div_assoc]
  rw [sum_comm, ← sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun X _ => by ring

/-- The unnormalized restricted moment. The indicator keeps the original layer normalization. -/
def subMoment (k r : ℕ) (c : α → ℝ) (A : Finset α) : ℝ :=
  avg (layer k univ) fun X => if A ⊆ X then lin c X ^ r else 0

theorem subMoment_empty (k r : ℕ) (c : α → ℝ) :
    subMoment k r c ∅ = avg (layer k univ) (fun X => lin c X ^ r) := by
  simp [subMoment]

theorem subMoment_zero {k : ℕ} (hk : k ≤ Fintype.card α) (c : α → ℝ) (A : Finset α) :
    subMoment k 0 c A = inclusionProb (Fintype.card α) k A.card := by
  simp only [subMoment, pow_zero, inclusionProb]
  simpa using (avg_subset k (subset_univ A) (by simpa using hk))

theorem subMoment_succ (k r : ℕ) (c : α → ℝ) (A : Finset α) :
    subMoment k (r+1) c A = ∑ i, c i * subMoment k r c (insert i A) := by
  have h := avg_mul_lin_sum k (fun X => if A ⊆ X then lin c X ^ r else 0) c
  simp only [ite_mul, zero_mul] at h
  simp only [subMoment, pow_succ]
  refine h.trans ?_
  refine sum_congr rfl fun i _ => ?_
  congr 1
  apply congrArg (avg (layer k univ))
  ext X
  simp [insert_subset_iff, mul_ite, and_comm, ite_and]

theorem subMoment_step (k r : ℕ) (c : α → ℝ) (A : Finset α) :
    subMoment k (r+1) c A = lin c A * subMoment k r c A +
      ∑ i ∈ univ \ A, c i * subMoment k r c (insert i A) := by
  rw [subMoment_succ, ← sum_sdiff (subset_univ A), add_comm]
  congr 1
  rw [lin, sum_mul]
  exact sum_congr rfl fun i hi => by rw [insert_eq_of_mem hi]

theorem sum_outside (f : α → ℝ) (A : Finset α) :
    ∑ i ∈ univ \ A, f i = (∑ i, f i) - ∑ i ∈ A, f i := by
  rw [eq_sub_iff_add_eq]
  exact sum_sdiff (subset_univ A)

theorem subMoment_one {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) (A : Finset α) :
    subMoment k 1 c A = (inclusionProb (Fintype.card α) k A.card -
      inclusionProb (Fintype.card α) k (A.card + 1)) * lin c A := by
  rw [subMoment_step k 0, subMoment_zero hk]
  have h : (∑ i ∈ univ \ A, c i * subMoment k 0 c (insert i A)) =
      (∑ i ∈ univ \ A, c i) * inclusionProb (Fintype.card α) k (A.card+1) := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [subMoment_zero hk, card_insert_of_notMem (mem_sdiff.mp hi).2]
  rw [h, sum_outside, hc, lin]
  ring

end
end EMC
