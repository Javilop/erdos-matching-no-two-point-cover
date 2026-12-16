module

public import EMC.MomentsProj
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! Passing from swap inequalities to bounds for a single coefficient or the full projection. -/
namespace EMC
open Finset

variable {α : Type*} [Fintype α] [LinearOrder α]
  {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α) {G Z : Finset α → ℝ} {d : ℝ}

include hk hn

theorem coeff_antitone (hG : ShiftMono k G) : Antitone (coeff k G) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  rw [← sub_nonneg, coeff_sub_eq_delta hk hn]
  exact div_nonneg (sum_nonneg fun A hA => sub_nonneg.mpr (hG i j hij A hA)) (by positivity)

theorem coeff_diff_antitone (hZ : ∀ i j, i < j → d * delta k i j G ≤ delta k i j Z) :
    Antitone (fun i => coeff k Z i - d * coeff k G i) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have h := hZ i j hij
  rw [← coeff_sub_eq_delta hk hn, ← coeff_sub_eq_delta hk hn, mul_sub] at h
  linarith

omit hk hn in
private theorem first_nonneg {f : α → ℝ} (hf : Antitone f) (hs : ∑ i, f i = 0)
    (i : α) (hi : ∀ j, i ≤ j) : 0 ≤ f i := by
  have h := sum_le_sum (s := univ) (f := f) (g := fun _ => f i) fun j _ => hf (hi j)
  rw [hs, sum_const, card_univ, nsmul_eq_mul] at h
  let _ : Nonempty α := ⟨i⟩
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem coeff_first_nonneg (hG : ShiftMono k G) (i : α) (hi : ∀ j, i ≤ j) : 0 ≤ coeff k G i :=
  first_nonneg (coeff_antitone hk hn hG) (sum_coeff k G) i hi

theorem coeff_compare_first (hZ : ∀ i j, i < j → d * delta k i j G ≤ delta k i j Z)
    (i : α) (hi : ∀ j, i ≤ j) : d * coeff k G i ≤ coeff k Z i := by
  apply sub_nonneg.mp
  exact first_nonneg (coeff_diff_antitone hk hn hZ)
    (by rw [sum_sub_distrib, ← mul_sum, sum_coeff, sum_coeff, mul_zero, sub_zero]) i hi

theorem avg_Y_mul_lin_ge (hG : ShiftMono k G)
    (hZ : ∀ i j, i < j → d * delta k i j G ≤ delta k i j Z) :
    d * avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) ≤
      avg (layer k univ) (fun X => Z X * lin (coeff k G) X) := by
  have h := ((coeff_antitone hk hn hG).monovary
    (coeff_diff_antitone hk hn hZ)).sum_mul_sum_le_card_mul_sum
  rw [sum_coeff, zero_mul] at h
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  have h' := nonneg_of_mul_nonneg_right h hp
  rw [avg_lin_sq hk hn (sum_coeff k G), avg_mul_lin hk hn Z (sum_coeff k G), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (kap_pos_nat hk hn).le
  rw [← sub_nonneg, mul_sum, ← sum_sub_distrib]
  refine h'.trans_eq (sum_congr rfl fun i _ => ?_)
  ring

end EMC
