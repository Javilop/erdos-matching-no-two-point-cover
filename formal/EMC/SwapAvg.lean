module

public import EMC.Basic

@[expose] public section

/-! Conditioning a uniform layer on a point, and exchanging rows sampled without replacement. -/

namespace EMC
open Finset

variable {α : Type*} [DecidableEq α]

private theorem disj_layer (s A : Finset α) (l : ℕ) :
    layer l (s \ A) = (layer l s).filter (Disjoint A) := by
  ext B
  simp only [layer, mem_powersetCard, mem_filter, Finset.subset_iff, mem_sdiff,
    Finset.disjoint_left]
  grind

private theorem sum_disj_comm (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    ∑ A ∈ layer k s, ∑ B ∈ layer l (s \ A), f A B =
    ∑ B ∈ layer l s, ∑ A ∈ layer k (s \ B), f A B := by
  simp_rw [disj_layer, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun A _ => by simp only [disjoint_comm]

private theorem sum_disj_one (s : Finset α) (k l : ℕ) :
    ∑ A ∈ layer k s, ∑ _B ∈ layer l (s \ A), (1 : ℝ) =
      ((s.card - k).choose l : ℝ) * (s.card.choose k : ℝ) := by
  rw [mul_comm]
  refine trans (b := ∑ _A ∈ layer k s, ((s.card - k).choose l : ℝ)) ?_ ?_
  · refine sum_congr rfl fun A hA => ?_
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
    simp [layer, card_sdiff_of_subset hs, hc]
  simp [layer]

private theorem avg_disj_num (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) (f A)) =
      (∑ A ∈ layer k s, ∑ B ∈ layer l (s \ A), f A B) /
        (((s.card - k).choose l : ℝ) * (s.card.choose k : ℝ)) := by
  rw [div_mul_eq_div_div]
  simp only [avg, layer, card_powersetCard]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
  rw [card_sdiff_of_subset hs, hc]

/-- Symmetry of the uniform disjoint pair, allowing the two sizes to differ. -/
theorem avg_disj_comm (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) (f A)) =
    (avg (layer l s) fun B => avg (layer k (s \ B)) fun A => f A B) := by
  rw [avg_disj_num, avg_disj_num s l k (fun B A => f A B), sum_disj_comm,
    ← sum_disj_one s k l, sum_disj_comm s k l (fun _ _ => 1), sum_disj_one]

private theorem sum_as_avg {β : Type*} (S : Finset β) (f : β → ℝ) :
    ∑ b ∈ S, f b = (S.card : ℝ) * avg S f := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  rw [avg, mul_div_cancel₀ _ hc]

/-- Condition on whether a uniform set contains one specified point. -/
theorem avg_insert (s : Finset α) (x : α) (hx : x ∉ s) (k : ℕ) (hk : 1 ≤ k)
    (f : Finset α → ℝ) :
    avg (layer k (insert x s)) f =
      ((k : ℝ) / (s.card + 1)) * avg (layer (k-1) s) (fun A => f (insert x A)) +
      (1 - (k : ℝ) / (s.card + 1)) * avg (layer k s) f := by
  obtain _ | k := k
  · omega
  rw [Nat.succ_sub_one]
  by_cases h : k ≤ s.card
  · have hinj : Set.InjOn (insert x) (s.powersetCard k : Set (Finset α)) := by
      intro a ha b hb he
      have ha' : x ∉ a := fun h => hx ((mem_powersetCard.mp ha).1 h)
      have hb' : x ∉ b := fun h => hx ((mem_powersetCard.mp hb).1 h)
      simpa only [erase_insert ha', erase_insert hb'] using congrArg (fun t : Finset α => t.erase x) he
    have hd : Disjoint (s.powersetCard k.succ) ((s.powersetCard k).image (insert x)) := by
      refine disjoint_left.mpr fun A hA hm => ?_
      obtain ⟨B, _, rfl⟩ := mem_image.mp hm
      exact hx ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))
    have hden : (↑((s.card + 1).choose k.succ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero (Nat.succ_le_succ h)
    have hp : ((s.card.choose k) : ℝ) =
        ((s.card + 1).choose k.succ : ℝ) * (k.succ : ℝ) / (s.card + 1) := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact_mod_cast Nat.add_one_mul_choose_eq s.card k
    have hq : ((s.card.choose k.succ) : ℝ) =
        ((s.card + 1).choose k.succ : ℝ) - (s.card.choose k : ℝ) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast (Nat.choose_succ_succ s.card k).symm
    unfold layer
    rw [avg, card_powersetCard, card_insert_of_notMem hx, powersetCard_succ_insert hx,
      sum_union hd, sum_image hinj, sum_as_avg, sum_as_avg, card_powersetCard, card_powersetCard,
      hq, hp, div_eq_iff hden]
    ring
  · have h₀ : (insert x s).card < k.succ := by rw [card_insert_of_notMem hx]; omega
    simp [layer, powersetCard_eq_empty.mpr h₀, powersetCard_eq_empty.mpr (show s.card < k by omega),
      powersetCard_eq_empty.mpr (show s.card < k.succ by omega), avg]

section
variable {β : Type*} {A : Finset β} {f g : β → ℝ}

theorem avg_const (h : A.Nonempty) (x : ℝ) : avg A (fun _ => x) = x := by
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp [avg, ha]

theorem avg_congr (h : ∀ x ∈ A, f x = g x) : avg A f = avg A g := by
  rw [avg, avg, sum_congr rfl h]

theorem avg_mono (h : ∀ x ∈ A, f x ≤ g x) : avg A f ≤ avg A g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_add (A : Finset β) (f g : β → ℝ) :
    (avg A fun x => f x + g x) = avg A f + avg A g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

theorem avg_sub (A : Finset β) (f g : β → ℝ) :
    (avg A fun x => f x - g x) = avg A f - avg A g := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

theorem avg_mul_left (A : Finset β) (c : ℝ) (f : β → ℝ) :
    (avg A fun x => c * f x) = c * avg A f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

theorem avg_mul_right (A : Finset β) (c : ℝ) (f : β → ℝ) :
    (avg A fun x => f x * c) = avg A f * c := by
  rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]

end

/-- The second row alone is uniform on its layer. -/
theorem avg_disj_marginal (s : Finset α) (k l : ℕ) (h : k+l ≤ s.card) (f : Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) f) = avg (layer l s) f := by
  rw [avg_disj_comm s k l (fun _ => f)]
  refine avg_congr fun B hB => avg_const ?_ _
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
  apply powersetCard_nonempty.mpr
  rw [card_sdiff_of_subset hs, hc]
  omega

end EMC
