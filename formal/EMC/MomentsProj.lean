module

public import EMC.MomentsCount

@[expose] public section

/-! Degree-one projection on the uniform layer and its coordinate differences. -/

open Finset
namespace EMC
noncomputable section

variable {α : Type*} [DecidableEq α] [Fintype α]

theorem sum_coeff (k : ℕ) (G : Finset α → ℝ) : ∑ i, coeff k G i = 0 := by
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
    have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hX : ∀ X ∈ layer k (univ : Finset α),
        ∑ i, G X * (if i ∈ X then (1:ℝ) else 0) = G X * k := by
      intro X hX
      rw [← mul_sum]
      simp [(mem_powersetCard.mp hX).2]
    simp only [coeff, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, avg]
    rw [sum_comm, sum_congr rfl hX, ← sum_mul]
    rw [← mul_assoc (Fintype.card α : ℝ), mul_div_cancel₀ _ hn]
    ring

theorem avg_lin {k : ℕ} (hn : k ≤ Fintype.card α) {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (lin c) = 0 := by
  simpa [subMoment_empty, show lin c ∅ = 0 by simp [lin]] using subMoment_one hn hc ∅

theorem avg_coord {k : ℕ} (hn : k ≤ Fintype.card α) (i : α) :
    avg (layer k univ) (fun X => if i ∈ X then (1:ℝ) else 0) =
      (k:ℝ) / Fintype.card α := by
  simpa using avg_subset k (subset_univ {i}) (by simpa using hn)

theorem avg_lin_coord {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) (i : α) :
    avg (layer k univ) (fun X => lin c X * (if i ∈ X then 1 else 0)) =
      kap (Fintype.card α) k * c i := by
  simpa [subMoment, lin, mul_ite, inclusionProb_diff hk hn] using subMoment_one hn.le hc {i}

theorem avg_lin_sq {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => lin c X ^ 2) =
      kap (Fintype.card α) k * ∑ i, c i ^ 2 := by
  simp_rw [sq, avg_mul_lin_sum k (lin c), avg_lin_coord hk hn hc]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem avg_mul_coord {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    (G : Finset α → ℝ) (i : α) :
    avg (layer k univ) (fun X => G X * (if i ∈ X then 1 else 0)) =
      (k : ℝ) / Fintype.card α * avg (layer k univ) G + kap (Fintype.card α) k * coeff k G i := by
  rw [coeff, mul_div_cancel₀ _ (kap_pos_nat hk hn).ne']
  ring

theorem avg_mul_lin {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    (G : Finset α → ℝ) {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => G X * lin c X) =
      kap (Fintype.card α) k * ∑ i, c i * coeff k G i := by
  rw [avg_mul_lin_sum]
  simp_rw [avg_mul_coord hk hn, mul_add, sum_add_distrib]
  rw [← sum_mul, hc, zero_mul, zero_add, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem avg_residual_coord {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    (G : Finset α → ℝ) (i : α) :
    avg (layer k univ) (fun X => (G X - avg (layer k univ) G - lin (coeff k G) X) *
      (if i ∈ X then 1 else 0)) = 0 := by
  have h₁ := avg_mul_coord hk hn G i
  have h₂ := avg_lin_coord hk hn (sum_coeff k G) i
  have h₃ := avg_coord hn.le i
  simp only [avg, sub_mul, sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc] at *
  rw [h₁, h₂, h₃]
  ring

/-- Reindex the part of a sum where just the first of two labels occurs. -/
theorem sum_one_mark {k : ℕ} (hk : 0 < k) (G : Finset α → ℝ) {i j : α} (hij : i ≠ j) :
    (∑ X ∈ layer k univ, if i ∈ X ∧ j ∉ X then G X else 0) =
      ∑ A ∈ layer (k-1) (univ \ {i,j}), G (insert i A) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun A _ => insert i A) (fun X _ => X.erase i) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hs, ha⟩ := mem_powersetCard.mp hA
    have hi : i ∉ A := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
    have hj : j ∉ A := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
    simp [mem_powersetCard, card_insert_of_notMem hi, ha, Nat.sub_add_cancel hk, hij.symm, hj]
  · intro X hX
    obtain ⟨hx, hi, hj⟩ := mem_filter.mp hX
    apply mem_powersetCard.mpr
    refine ⟨?_, by rw [card_erase_of_mem hi, (mem_powersetCard.mp hx).2]⟩
    intro a ha
    obtain ⟨hai, hax⟩ := mem_erase.mp ha
    have haj : a ≠ j := by rintro rfl; contradiction
    simp [hai, haj]
  · intro A hA
    have hi : i ∉ A := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hA).1 h)).2 (by simp)
    exact erase_insert hi
  · intro X hX
    exact insert_erase (mem_filter.mp hX).2.1
  · intros; rfl

theorem one_mark_card_ratio {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    {i j : α} (hij : i ≠ j) :
    ((layer (k-1) (univ \ {i,j})).card : ℝ) / (layer k (univ : Finset α)).card =
      kap (Fintype.card α) k := by
  have hsub := avg_subset k (subset_univ {i,j}) (by simpa using hn.le)
  rw [card_pair hij, card_univ] at hsub
  have h := inclusionProb_diff hk hn
  rw [inclusionProb_one, ← avg_coord hn.le i, inclusionProb, ← hsub] at h
  rw [avg, avg, ← sub_div, ← sum_sub_distrib] at h
  refine Eq.trans ?_ h
  congr 1
  have hmark := sum_one_mark hk (fun _ => 1) hij
  simp only [sum_const, nsmul_eq_mul, mul_one] at hmark
  rw [← hmark]
  refine sum_congr rfl fun X _ => ?_
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [insert_subset_iff, hi, hj]

theorem coeff_sub_eq_delta {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    (G : Finset α → ℝ) (i j : α) : coeff k G i - coeff k G j = delta k i j G := by
  by_cases hij : i = j
  · simp [hij, delta, avg]
  have hp : (0:ℝ) < (layer k (univ : Finset α)).card := by
    rw [layer, card_powersetCard, card_univ]
    exact_mod_cast Nat.choose_pos hn.le
  rw [coeff, coeff, ← sub_div, sub_sub_sub_cancel_right, avg, avg, ← sub_div,
    ← sum_sub_distrib]
  have h : (∑ X ∈ layer k univ, (G X * (if i ∈ X then 1 else 0) -
        G X * (if j ∈ X then 1 else 0))) =
      ∑ A ∈ layer (k-1) (univ \ {i,j}), (G (insert i A) - G (insert j A)) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_one_mark hk G hij, pair_comm i j,
      ← sum_one_mark hk G (Ne.symm hij), ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [hi, hj]
  rw [h, ← one_mark_card_ratio hk hn hij, div_div_div_cancel_right₀ hp.ne']
  rfl

end
end EMC
