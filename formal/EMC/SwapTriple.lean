module

public import EMC.SwapAvg

@[expose] public section

/-! Double-failure statistics and the probability of no successes. -/

namespace EMC
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {F : Finset (Finset α)}

private def both (k : ℕ) (g : Finset α → ℝ) (X : Finset α) :=
  avg (layer k (univ \ X)) fun B => g B * avg (layer k ((univ \ X) \ B)) g

private theorem both_mean (hn : Fintype.card α = 3*k+1) (g : Finset α → ℝ) :
    avg (layer k univ) (both k g) = avg (layer k univ) (fun X => g X * K k univ g X) := by
  unfold both K
  rw [avg_disj_comm univ k k (fun X B => g B * avg (layer k ((univ \ X) \ B)) g)]
  refine avg_congr fun B hB => ?_
  have he (X : Finset α) : (univ \ X) \ B = (univ \ B) \ X := by
    ext z
    simp only [mem_sdiff]
    tauto
  have hc := (mem_powersetCard.mp hB).2
  simp_rw [he, avg_mul_left]
  rw [avg_disj_marginal _ _ _ (by rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega)]

private theorem both_zero (hF : NoThree F) (X : Finset α) :
    ind F X * both k (ind F) X = 0 := by
  by_cases hx : X ∈ F
  · have he : both k (ind F) X = 0 := by
      unfold both avg
      refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun B hB => ?_))
      by_cases hb : B ∈ F
      · have hd := (mem_powersetCard.mp hB).1
        refine mul_eq_zero.mpr (.inr (div_eq_zero_iff.mpr (.inl (sum_eq_zero fun C hC => ?_))))
        have hc := (mem_powersetCard.mp hC).1
        have hn : C ∉ F := fun h => hF ⟨X,hx,B,hb,C,h,
          disjoint_sdiff.mono_right hd, disjoint_sdiff.mono_right (hc.trans sdiff_subset),
          disjoint_sdiff.mono_right hc⟩
        simp [ind,hn]
      simp [ind,hb]
    rw [he, mul_zero]
  simp [ind,hx]

private theorem fail_formula (hn : Fintype.card α = 3*k+1) (g : Finset α → ℝ)
    {X : Finset α} (hX : X ∈ layer k univ) :
    H k g X = 1 - 2 * K k univ g X + both k g X := by
  let s := univ \ X
  have hc : s.card = 2*k+1 := by
    have hx := (mem_powersetCard.mp hX).2
    rw [show s = univ \ X from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have hs : (layer k s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have he : H k g X = avg (layer k s) (fun B =>
      1 - g B - avg (layer k (s \ B)) g + g B * avg (layer k (s \ B)) g) := by
    refine avg_congr fun B hB => ?_
    obtain ⟨hb,hb'⟩ := mem_powersetCard.mp hB
    have hu : (layer k (s \ B)).Nonempty := powersetCard_nonempty.mpr (by
      rw [card_sdiff_of_subset hb, hb']; unfold s at hc; omega)
    rw [avg_mul_left, avg_sub, avg_const hu]
    unfold s
    ring
  rw [he, avg_add, avg_sub, avg_sub, avg_const hs, avg_disj_marginal s k k (by omega)]
  unfold both K s
  ring

private theorem pair_mean (hk : 1 ≤ k) (g : Finset α → ℝ) :
    avg (layer k univ) (fun X => g X * K k univ g X) =
      ((k:ℝ)/(2*k+1)) * (avg (layer k univ) g - avg (layer k univ) (Y k g)) := by
  rw [← avg_sub, ← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [Y,U]
  have hh : 0 < (k:ℝ) := by exact_mod_cast hk
  field_simp
  ring

private theorem fail_nonneg (F : Finset (Finset α)) (X : Finset α) :
    0 ≤ H k (ind F) X := by
  have h (A : Finset α) : 0 ≤ 1 - ind F A := by
    unfold ind
    split <;> norm_num
  refine div_nonneg (sum_nonneg fun B _ => ?_) (by positivity)
  exact div_nonneg (sum_nonneg fun C _ => mul_nonneg (h B) (h C)) (by positivity)

/-- Mean failure, its correlation with a first success, and nonnegativity of
the probability that all three rows fail. -/
theorem triple_stats (hk : 1 ≤ k) (hn : Fintype.card α = 3*k+1) (hF : NoThree F) :
    let T := layer k (univ : Finset α)
    let G := ind F
    let a := avg T G
    let m := avg T (Y k G)
    let r := (k:ℝ)/(2*k+1)
    avg T (H k G) = 1 - 2*a + r*(a-m) ∧
    avg T (fun X => G X * H k G X) = (1-2*r)*a + 2*r*m ∧
    0 ≤ 1 - 3*a + 3*r*(a-m) := by
  intro T G a m r
  have hT : T.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  have hp : avg T (fun X => G X * K k univ G X) = r * (a-m) := pair_mean hk G
  have h₁ : avg T (H k G) = 1 - 2*a + r*(a-m) := by
    have he := avg_congr (A := T) (fun _ h => fail_formula hn G h)
    rw [he, avg_add, avg_sub, avg_mul_left, avg_const hT, both_mean hn, hp]
    rw [show avg T (K k univ G) = a from avg_disj_marginal univ k k
      (by rw [card_univ]; omega) G]
  have h₂ : avg T (fun X => G X * H k G X) = (1-2*r)*a + 2*r*m := by
    have he : avg T (fun X => G X * H k G X) =
        avg T (fun X => G X - 2 * (G X * K k univ G X)) := by
      refine avg_congr fun X hX => ?_
      have hz : G X * both k G X = 0 := both_zero hF X
      rw [fail_formula hn G hX]
      linarith only [hz]
    rw [he, avg_sub, avg_mul_left, hp]
    change a - 2 * (r * (a-m)) = _
    ring
  refine ⟨h₁,h₂,?_⟩
  have hm : avg T (fun X => G X * H k G X) ≤ avg T (H k G) := by
    refine avg_mono fun X _ => mul_le_of_le_one_left (fail_nonneg F X) ?_
    unfold G ind
    split <;> norm_num
  linarith only [h₁,h₂,hm]

end
end EMC
