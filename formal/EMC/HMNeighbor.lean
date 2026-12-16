module

public import EMC.Marked
public import EMC.HMSize

@[expose] public section
open Finset UniformEMC

namespace EMC.HM
variable {α : Type*} [DecidableEq α] {k : ℕ}

lemma union_sum {β : Type*} [DecidableEq β] {A B C : Finset β} {f : β → ℝ}
    (h : Disjoint A B) (ha : A ⊆ C) (hb : B ⊆ C) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ A, f a) + ∑ b ∈ B, f b ≤ ∑ c ∈ C, f c := by
  rw [← sum_union h]
  exact sum_le_sum_of_subset_of_nonneg (union_subset ha hb) (fun u _ _ => hf u)

def special (k : ℕ) (U : Finset α) (a : α) : Finset (Finset α) :=
  (layer (k-2) (U.erase a)).image (insert a)

lemma special_mem {U : Finset α} {a : α} (hk : 2 ≤ k) (ha : a ∈ U)
    {A : Finset α} (hA : A ∈ special k U a) : A ∈ layer (k-1) U ∧ a ∈ A := by
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
  have hn : a ∉ B := fun h => notMem_erase a U (hs h)
  exact ⟨mem_powersetCard.mpr ⟨insert_subset ha (hs.trans (erase_subset ..)), by
    rw [card_insert_of_notMem hn, hc];omega⟩,mem_insert_self ..⟩

lemma layer_balance (hk : 2 ≤ k) :
    (2*k-2).choose (k-1) ≤ 2*(2*k-2).choose (k-2) := by
  have h := Nat.choose_succ_right_eq (2*k-2) (k-2)
  rw [show k-2+1=k-1 by omega, show 2*k-2-(k-2)=k by omega] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0<k-1 by omega)
  rw [h, mul_comm 2 ((2*k-2).choose (k-2)), mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma edge_average {U : Finset α} {a : α} {f : Finset α → ℝ}
    (hk : 2 ≤ k) (hu : U.card = 2*k-1) (ha : a ∈ U)
    (test : ∀ A ⊆ U, ∀ B ⊆ U \ A, 1 ≤ f A + f B) :
    1 ≤ avg (layer (k-1) (U.erase a)) f +
        avg (layer (k-2) (U.erase a)) (fun B => f (insert a B)) := by
  let H := U.erase a
  have hc : H.card = 2*k-2 := by rw [show H=U.erase a from rfl,card_erase_of_mem ha,hu];omega
  have hn : (layer (k-1) H).Nonempty := powersetCard_nonempty.mpr (by omega)
  change 1 ≤ avg (layer (k-1) H) f + avg (layer (k-2) H) _
  rw [← avg_disj_marginal H (k-1) (k-2) (by omega), ← avg_add, ← avg_const hn 1]
  apply avg_mono
  intro A hA
  obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hA
  have hn' : (layer (k-2) (H \ A)).Nonempty := by
    apply powersetCard_nonempty.mpr
    rw [card_sdiff_of_subset hs]
    omega
  rw [← avg_const hn' 1, ← avg_const hn' (f A), ← avg_add]
  apply avg_mono
  intro B hB
  have hsub := (mem_powersetCard.mp hB).1
  apply test A (hs.trans (erase_subset ..)) (insert a B)
  refine insert_subset (mem_sdiff.mpr ⟨ha,fun z => notMem_erase a U (hs z)⟩) ?_
  intro x hx
  obtain ⟨hm,hx'⟩ := mem_sdiff.mp (hsub hx)
  exact mem_sdiff.mpr ⟨mem_of_mem_erase hm, hx'⟩

lemma one_special {U : Finset α} {a : α} {f : Finset α → ℝ}
    (hk : 2 ≤ k) (hu : U.card = 2*k-1) (ha : a ∈ U) (hf : ∀ A, 0 ≤ f A)
    (test : ∀ A ⊆ U, ∀ B ⊆ U \ A, 1 ≤ f A + f B) :
    (↑((2*k-2).choose (k-1)) : ℝ) ≤
      (∑ A ∈ layer (k-1) U, f A) + ∑ B ∈ special k U a, f B := by
  let X := layer (k-1) (U.erase a)
  let Y := layer (k-2) (U.erase a)
  have hc : (U.erase a).card = 2*k-2 := by rw [card_erase_of_mem ha,hu];omega
  have hX : X.card = (2*k-2).choose (k-1) := by unfold X layer; rw [card_powersetCard,hc]
  have hY : Y.card = (2*k-2).choose (k-2) := by unfold Y layer; rw [card_powersetCard,hc]
  have hp : (0:ℝ) < X.card := by rw [hX]; exact_mod_cast Nat.choose_pos (show k-1 ≤ 2*k-2 by omega)
  have hq : (0:ℝ) < Y.card := by rw [hY]; exact_mod_cast Nat.choose_pos (show k-2 ≤ 2*k-2 by omega)
  have hb : (X.card:ℝ) ≤ 2 * Y.card := by rw [hX,hY]; exact_mod_cast layer_balance hk
  let v : Finset α → ℝ := fun B => f (insert a B)
  have he : (∑ B ∈ special k U a, f B) = ∑ B ∈ Y, v B := by
    apply sum_image
    intro B hB C hC heq
    have hb' : a ∉ B := fun h => notMem_erase a U ((mem_powersetCard.mp hB).1 h)
    have hc' : a ∉ C := fun h => notMem_erase a U ((mem_powersetCard.mp hC).1 h)
    simpa [hb',hc'] using congrArg (fun T : Finset α => T.erase a) heq
  have hs : (∑ A ∈ X, f A) + ∑ B ∈ special k U a, f B ≤ ∑ A ∈ layer (k-1) U, f A := by
    apply union_sum _ _ (fun B hB => (special_mem hk ha hB).1) hf
    · exact disjoint_left.mpr fun A hA hB =>
        notMem_erase a U ((mem_powersetCard.mp hA).1 (special_mem hk ha hB).2)
    · intro A hA
      obtain ⟨h,c⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨h.trans (erase_subset ..),c⟩
  have h0 : 0 ≤ avg Y v := div_nonneg (sum_nonneg (fun _ _ => hf _)) hq.le
  have h1 : 1 ≤ avg X f + avg Y v := edge_average hk hu ha test
  have hx : (X.card:ℝ)*avg X f = ∑ A ∈ X, f A := mul_div_cancel₀ _ hp.ne'
  have hy : (Y.card:ℝ)*avg Y v = ∑ B ∈ Y, v B := mul_div_cancel₀ _ hq.ne'
  rw [← hX]
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_right hb h0,
    hx,hy,hs,he]

lemma two_special {U V S : Finset α} {a b : α} {f : Finset α → ℝ}
    (hk : 2 ≤ k) (hu : U.card = 2*k-1) (hv : V.card = 2*k-1)
    (hs : U ⊆ S) (ht : V ⊆ S) (ha : a ∈ U \ V) (hb : b ∈ V \ U) (hf : ∀ A, 0 ≤ f A)
    (test : ∀ A ⊆ U, ∀ B ⊆ U \ A, 1 ≤ f A + f B)
    (test' : ∀ A ⊆ V, ∀ B ⊆ V \ A, 1 ≤ f A + f B) :
    (↑((2*k-2).choose (k-1)) : ℝ) ≤ ∑ A ∈ layer (k-1) S, f A := by
  have step (X Y : Finset α) (x : α) (hx : x ∈ X \ Y)
      (hs' : X ⊆ S) (ht' : Y ⊆ S) :
      (∑ A ∈ layer (k-1) Y, f A) + ∑ B ∈ special k X x, f B ≤ ∑ A ∈ layer (k-1) S, f A := by
    obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
    apply union_sum _ _ _ hf
    · exact disjoint_left.mpr fun A hA hB => hx₂ ((mem_powersetCard.mp hA).1 (special_mem hk hx₁ hB).2)
    · intro A hA
      obtain ⟨h,c⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨h.trans ht',c⟩
    · intro A hA
      obtain ⟨h,c⟩ := mem_powersetCard.mp (special_mem hk hx₁ hA).1
      exact mem_powersetCard.mpr ⟨h.trans hs',c⟩
  have h₁ := one_special hk hu (mem_sdiff.mp ha).1 hf test
  have h₂ := one_special hk hv (mem_sdiff.mp hb).1 hf test'
  linarith only [h₁,h₂,step U V a ha hs ht,step V U b hb ht hs]
end EMC.HM
