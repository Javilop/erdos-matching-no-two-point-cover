-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

/- Modified for a positive cardinality deficit, 16 December 2026.
   Derived from wispiANt, erdos-matching-three, commit 028de0c,
   file EMC/SwapBounds.lean. Licensed under Apache-2.0. -/

public import EMC.Swap
public import EMC.SwapTriple
public import EMC.MomentsCompare
public import EMC.CertificateDefs
public import EMC.Association

@[expose] public section

/-! The interval for the signed mean and the first-coordinate weight bound. -/

namespace EMC
open Finset Cert

private theorem swap_scalar {x m z : ℝ} (hx : 0 < x) (ha : 0 ≤ a x)
    (h₁ : (3*x+1)/(3*x)*κ x*z*(ρ x*z) ≤
      (1-2*ρ x)*a x + 2*ρ x*m - a x*(1 - 2*a x + ρ x*(a x-m)))
    (h₂ : 0 ≤ 1 - 3*a x + 3*ρ x*(a x-m)) :
    mLo x ≤ m ∧ m ≤ mHi x ∧ κ x*z^2 ≤ B1 x m := by
  have hr : 0 < ρ x := by unfold ρ; positivity
  have ht : 0 < (3*x+1)*ρ x/(3*x) := by positivity
  have hκ : 0 < κ x := by unfold κ; positivity
  have he : κ x*z^2 * ((3*x+1)*ρ x/(3*x)) ≤
      ρ x*(2+a x)*m + (a x)^2*(2-ρ x) - 2*ρ x*a x := by
    calc
      _ = (3*x+1)/(3*x)*κ x*z*(ρ x*z) := by ring
      _ ≤ _ := h₁
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · rw [mLo, div_le_iff₀ (by positivity)]
    have h := (mul_nonneg (mul_nonneg hκ.le (sq_nonneg z)) ht.le).trans he
    linarith only [h]
  · rw [mHi, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [h₂]
  · rw [B1, ← inv_div, inv_mul_eq_div]
    exact (le_div_iff₀ ht).mpr he

variable {α : Type*} [Fintype α] [LinearOrder α] {k : ℕ} {F : Finset (Finset α)}

/-- The two mean bounds and the first-coordinate bound follow together from
the signed swap for H, association, and the three-row statistics. -/
theorem swap_bounds (hk : 1 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hF : NoThree F) (hM : ShiftMono k (ind F))
    (ha : avg (layer k univ) (ind F) = a k) (i : α) (hi : ∀ j, i ≤ j) :
    let m := avg (layer k univ) (Y k (ind F))
    mLo k ≤ m ∧ m ≤ mHi k ∧ κ k * coeff k (ind F) i ^ 2 ≤ B1 k m := by
  have hl : k < Fintype.card α := by omega
  have hc := association hk hl hM (shiftMono_H hk hn hM) i
  have hx : 0 < (k:ℝ) := by exact_mod_cast hk
  have hi' := coeff_first_nonneg hk hl hM i hi
  have hb : ρ k * coeff k (ind F) i ≤ coeff k (H k (ind F)) i :=
    coeff_compare_first hk hl (fun _ _ h => delta_H_ge hk hn hF hM h) i hi
  have he : kap (Fintype.card α) k = κ k := by
    rw [kap, κ, hn]
    push_cast
    rw [show (3*(k:ℝ)+1)-k = 2*k+1 by ring, add_sub_cancel_right]
  obtain ⟨h₁,h₂,h₃⟩ := triple_stats hk hn hF
  rw [ha] at h₁ h₂ h₃
  rw [h₂, h₁, ha, he, hn] at hc
  push_cast at hc
  rw [add_sub_cancel_right] at hc
  have ha' : 0 ≤ a k := by
    rw [← ha]
    exact div_nonneg (Finset.sum_nonneg fun X _ => by unfold ind; split <;> norm_num) (by positivity)
  apply swap_scalar hx ha' _ h₃
  have hκ : 0 < κ k := by unfold κ; positivity
  exact le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) hc

end EMC
