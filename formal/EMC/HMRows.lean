module

public import EMC.HMDecay

@[expose] public section

/-! The maximum row sum of the kernel of common disjoint extensions. -/
namespace EMC.HM
open Finset
variable {α : Type*} [DecidableEq α] {S E : Finset α} {k : ℕ} {T : Finset (Finset α)}

lemma sphere (e : E ∈ T) (ht : T ⊆ layer k S) (hs : S.card=3*k-1)
    (hk : 10 ≤ k) (d : ℕ) :
    (T.filter fun F => (E \ F).card=d).card ≤ k.choose d * (2*k-1).choose d := by
  obtain ⟨es,ec⟩ := mem_powersetCard.mp (ht e)
  let U := (layer d E) ×ˢ (layer d (S \ E))
  have he : U.card = k.choose d * (2*k-1).choose d := by
    unfold U layer
    rw [card_product, card_powersetCard, card_powersetCard, card_sdiff_of_subset es, hs,ec,
      show 3*k-1-k=2*k-1 by omega]
  rw [← he]
  apply card_le_card_of_injOn (fun F => (E \ F,F \ E))
  · intro F hF
    obtain ⟨h,c⟩ := mem_filter.mp hF
    obtain ⟨fs,fc⟩ := mem_powersetCard.mp (ht h)
    have h₁ := card_sdiff_add_card E F
    have h₂ := card_sdiff_add_card F E
    rw [union_comm F E] at h₂
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,c⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff fs Subset.rfl,show (F \ E).card = d by omega⟩⟩
  · intro A _ B _ heq
    have h₁ : E \ A = E \ B := congrArg Prod.fst heq
    have h₂ : A \ E = B \ E := congrArg Prod.snd heq
    ext x
    by_cases h : x ∈ E
    · apply not_iff_not.mp
      simpa [mem_sdiff,h] using (show x ∈ E \ A ↔ x ∈ E \ B by rw [h₁])
    · simpa [mem_sdiff,h] using (show x ∈ A \ E ↔ x ∈ B \ E by rw [h₂])

lemma close_sum (e : E ∈ T) (ht : T ⊆ layer k S) (hs : S.card=3*k-1)
    (hk : 10 ≤ k) (d v : ℕ) :
    (∑ F ∈ T, if (E \ F).card=d then v else 0) ≤ (k.choose d * (2*k-1).choose d)*v := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (sphere e ht hs hk d)

lemma common_card {F : Finset α} (hu : E ∈ layer k S) (hv : F ∈ layer k S)
    (hs : S.card=3*k-1) (hk : 10 ≤ k) :
    (layer (k-1) (S \ (E ∪ F))).card = (2*k-1-(E \ F).card).choose (k-1) := by
  obtain ⟨es,ec⟩ := mem_powersetCard.mp hu
  obtain ⟨fs,fc⟩ := mem_powersetCard.mp hv
  rw [layer,card_powersetCard,card_sdiff_of_subset (union_subset es fs)]
  congr 1
  have := card_sdiff_add_card E F
  omega

lemma row_estimate (e : E ∈ T) (ht : T ⊆ layer k S) (hs : S.card=3*k-1)
    (hk : 10 ≤ k) :
    32 * (∑ F ∈ T, (layer (k-1) (S \ (E ∪ F))).card) ≤
      (4*T.card + 5*k^4) * D k := by
  let c (F : Finset α) := 4 + (if (E \ F).card=0 then 28 else 0) +
    (if (E \ F).card=1 then 16 else 0) + (if (E \ F).card=2 then 5 else 0)
  rw [mul_sum]
  have h : (∑ F ∈ T, c F) ≤ 4*T.card + 5*k^4 := by
    have h₀ := close_sum e ht hs hk 0 28
    have h₁ := close_sum e ht hs hk 1 16
    have h₂ := close_sum e ht hs hk 2 5
    rw [Nat.choose_zero_right,Nat.choose_zero_right] at h₀
    rw [Nat.choose_one_right,Nat.choose_one_right] at h₁
    simp only [c, sum_add_distrib, sum_const, smul_eq_mul]
    linarith only [h₀,h₁,h₂,row_coeff hk]
  refine le_trans ?_ (Nat.mul_le_mul_right (D k) h)
  rw [sum_mul]
  apply sum_le_sum
  intro F hF
  rw [common_card (ht e) (ht hF) hs hk]
  exact kernel_bound hk (E \ F).card

lemma rows_total (ht : T ⊆ layer k S) (hs : S.card=3*k-1) (hk : 10 ≤ k) :
    32 * (∑ E ∈ T, ∑ F ∈ T, (layer (k-1) (S \ (E ∪ F))).card) ≤
      T.card * ((4*T.card + 5*k^4)*D k) := by
  rw [mul_sum, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ e => row_estimate e ht hs hk
end EMC.HM
