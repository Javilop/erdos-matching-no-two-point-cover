-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

public import EMC.SwapAvg

@[expose] public section

/-!
Signed swaps on the critical layer. The first swap cancels a bilinear term by
symmetry. For the second one we condition a disjoint pair on which row uses the
remaining marked point, and then integrate out the first row.
-/

open Finset
namespace EMC
noncomputable section

variable {α : Type*} [LinearOrder α] [Fintype α] {k : ℕ}
  {F : Finset (Finset α)} {i j : α}

private theorem swap_card (hn : Fintype.card α = 3*k+1) (hij : i < j)
    {A : Finset α} (hA : A ∈ layer (k-1) (univ \ {i,j})) :
    ((univ \ {i,j}) \ A).card = 2*k := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  rw [card_sdiff_of_subset hs, hc, card_sdiff_of_subset (subset_univ _),
    card_univ, hn, card_pair hij.ne]
  omega

private theorem swap_sdiff (hij : i < j)
    {A : Finset α} (hA : A ∈ layer (k-1) (univ \ {i,j})) :
    univ \ insert i A = insert j ((univ \ {i,j}) \ A) ∧
    univ \ insert j A = insert i ((univ \ {i,j}) \ A) := by
  have hs := (mem_powersetCard.mp hA).1
  simp only [subset_iff, mem_sdiff, mem_univ, mem_insert, mem_singleton] at hs
  constructor <;> ext x <;> simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton] <;> grind

omit [Fintype α] in
/-- In the presence of one member, two other disjoint rows cannot both succeed. -/
private theorem swap_cap (hF : NoThree F) {X s : Finset α}
    (hX : X ∈ F) (hxs : Disjoint X s) (hs : s.card = 2*k) :
    avg (layer k s) (ind F) ≤ 1/2 := by
  have hn : (layer k s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hineq : (avg (layer k s) fun A => ind F A + avg (layer k (s \ A)) (ind F)) ≤
      avg (layer k s) (fun _ => 1) := by
    refine avg_mono fun A hA => ?_
    obtain ⟨ha, hc⟩ := mem_powersetCard.mp hA
    have hn' : (layer k (s \ A)).Nonempty := powersetCard_nonempty.mpr (by
      rw [card_sdiff_of_subset ha]; omega)
    rw [← avg_const hn' (ind F A), ← avg_add, ← avg_const hn' 1]
    refine avg_mono fun B hB => ?_
    have hb := (mem_powersetCard.mp hB).1
    by_cases h₁ : A ∈ F
    · have h₂ : B ∉ F := fun h => hF ⟨X,hX,A,h₁,B,h,hxs.mono_right ha,
        hxs.mono_right (hb.trans sdiff_subset), disjoint_sdiff.mono_right hb⟩
      simp [ind,h₁,h₂]
    simp only [ind, if_neg h₁, zero_add]
    split <;> norm_num
  rw [avg_add, avg_disj_marginal s k k (by omega), avg_const hn] at hineq
  linarith

private theorem swap_weight (hF : NoThree F) (hM : ShiftMono k (ind F)) (hij : i < j)
    {A : Finset α} (hA : A ∈ layer (k-1) (univ \ {i,j}))
    (hn : Fintype.card α = 3*k+1) :
    let d := ind F (insert i A) - ind F (insert j A)
    d * avg (layer k ((univ \ {i,j}) \ A)) (ind F) ≤ d / 2 := by
  intro d
  have hd : 0 ≤ d := sub_nonneg.mpr (hM i j hij A hA)
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  have hi : insert i A ∈ F := by
    by_contra hc
    simp only [d, ind, if_neg hc] at h
    split at h <;> norm_num at h
  have hdis : Disjoint (insert i A) ((univ \ {i,j}) \ A) := by
    simp only [Finset.disjoint_left, mem_insert, mem_sdiff, mem_singleton]
    grind
  have hm := mul_le_mul_of_nonneg_left (swap_cap hF hi hdis (swap_card hn hij hA)) hd
  linarith

private theorem swap_U (hk : 1 ≤ k) (g : Finset α → ℝ) (X s : Finset α)
    (x : α) (hx : x ∉ s) (hs : s.card = 2*k) (hX : univ \ X = insert x s) :
    U k g X = 1 - avg (layer (k-1) s) (fun B => g (insert x B)) -
      (((k:ℝ)+1)/k) * avg (layer k s) g := by
  rw [U, K, hX, avg_insert s x hx k hk, hs]
  push_cast
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  field_simp
  ring

/-- Gain for the signed success statistic after cancelling the two cross terms. -/
theorem delta_Y_ge (hk : 1 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hF : NoThree F) (hM : ShiftMono k (ind F)) (hij : i < j) :
    (((k : ℝ)-1)/(2*k)) * delta k i j (ind F) ≤ delta k i j (Y k (ind F)) := by
  let s := univ \ {i,j}
  let f (A : Finset α) := ind F (insert i A)
  let g (A : Finset α) := ind F (insert j A)
  let V (A : Finset α) := avg (layer k (s \ A)) (ind F)
  let T := layer (k-1) s
  have hcomm :
      (avg T fun A => f A * avg (layer (k-1) (s \ A)) g) =
      (avg T fun A => g A * avg (layer (k-1) (s \ A)) f) := by
    simp_rw [← avg_mul_left]
    rw [avg_disj_comm s (k-1) (k-1) (fun A B => f A * g B)]
    exact avg_congr fun B _ => avg_congr fun A _ => mul_comm _ _
  rw [delta, delta, ← avg_mul_left]
  apply le_of_add_le_add_right (a := avg T fun A => f A * avg (layer (k-1) (s \ A)) g)
  conv_lhs => rhs; rw [hcomm]
  rw [← avg_add, ← avg_add]
  refine avg_mono fun A hA => ?_
  obtain ⟨hx, hy⟩ := swap_sdiff hij hA
  have hc := swap_card hn hij hA
  have hh : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw : (f A - g A) * V A ≤ (f A - g A)/2 := swap_weight hF hM hij hA hn
  rw [Y, Y, swap_U hk _ _ _ _ (by simp) hc hx, swap_U hk _ _ _ _ (by simp) hc hy]
  dsimp [f,g,V,s] at hw ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ (k:ℝ)+1 by positivity)]

omit [Fintype α] in
/-- Split the pair by the position of the distinguished point. The first two terms
coincide by row symmetry. The last term is the case where neither row uses it. -/
private theorem swap_pair_insert (hk : 1 ≤ k) (s : Finset α) (x : α) (hx : x ∉ s)
    (hs : s.card = 2*k) (w : Finset α → ℝ) :
    (avg (layer k (insert x s)) fun B =>
      avg (layer k (insert x s \ B)) fun C => w B * w C) =
    2 * ((k:ℝ)/(2*k+1)) * (avg (layer (k-1) s) fun B =>
      w (insert x B) * avg (layer k (s \ B)) w) +
    (1 / (2*(k:ℝ)+1)) * (avg (layer k s) fun B => w B * avg (layer k (s \ B)) w) := by
  have h₁ :
      (avg (layer (k-1) s) fun B =>
        avg (layer k (insert x s \ insert x B)) fun C => w (insert x B) * w C) =
      (avg (layer (k-1) s) fun B => w (insert x B) * avg (layer k (s \ B)) w) := by
    simp_rw [insert_sdiff_insert, sdiff_insert_of_notMem hx, avg_mul_left]
  have h₂ :
      (avg (layer k s) fun B =>
        avg (layer k (insert x s \ B)) fun C => w B * w C) =
      (avg (layer k s) fun B =>
        ((k:ℝ)/(k+1)) * (avg (layer (k-1) (s \ B)) fun C => w (insert x C) * w B) +
        (1-(k:ℝ)/(k+1)) * (w B * avg (layer k (s \ B)) w)) := by
    refine avg_congr fun B hB => ?_
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
    have hxb : x ∉ B := fun h => hx (hb h)
    have he : insert x s \ B = insert x (s \ B) := by
      ext z
      simp only [mem_sdiff, mem_insert]
      grind
    have hcard : (s \ B).card = k := by rw [card_sdiff_of_subset hb]; omega
    rw [he, avg_insert _ _ (by simp [hx]) k hk, hcard, avg_mul_left (layer k _)]
    rw [avg_mul_left, avg_mul_right, mul_comm (w B)]
  rw [avg_insert s x hx k hk, hs, h₁, h₂, avg_add, avg_mul_left, avg_mul_left,
    avg_disj_comm s k (k-1) (fun B C => w (insert x C) * w B)]
  simp_rw [avg_mul_left]
  push_cast
  field_simp
  ring

private theorem swap_H (hk : 1 ≤ k) (hn : Fintype.card α = 3*k+1) (hij : i < j)
    (g : Finset α → ℝ) {A : Finset α} (hA : A ∈ layer (k-1) (univ \ {i,j})) :
    H k g (insert i A) - H k g (insert j A) =
      2 * ((k:ℝ)/(2*k+1)) * (avg (layer (k-1) ((univ \ {i,j}) \ A)) fun B =>
        (g (insert i B) - g (insert j B)) *
        avg (layer k (((univ \ {i,j}) \ A) \ B)) (fun C => 1 - g C)) := by
  have hc := swap_card hn hij hA
  obtain ⟨hx, hy⟩ := swap_sdiff hij hA
  rw [H,H,hx,hy,swap_pair_insert hk _ j (by simp) hc (fun C => 1-g C),
    swap_pair_insert hk _ i (by simp) hc (fun C => 1-g C), add_sub_add_right_eq_sub,
    ← mul_sub, ← avg_sub]
  congr 1
  apply avg_congr
  intros
  ring

/-- Double failure becomes more likely at each individual shift. -/
theorem shiftMono_H (hk : 1 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hM : ShiftMono k (ind F)) : ShiftMono k (H k (ind F)) := by
  intro i j hij A hA
  apply sub_nonneg.mp
  rw [swap_H hk hn hij _ hA]
  apply mul_nonneg (by positivity)
  refine div_nonneg (sum_nonneg fun B hB => ?_) (by positivity)
  have hb := mem_powersetCard.mp hB
  have hm : B ∈ layer (k-1) (univ \ {i,j}) :=
    mem_powersetCard.mpr ⟨hb.1.trans sdiff_subset, hb.2⟩
  refine mul_nonneg (sub_nonneg.mpr (hM i j hij B hm)) ?_
  refine div_nonneg (sum_nonneg fun C _ => ?_) (by positivity)
  simp only [ind]
  split <;> norm_num

omit [Fintype α] in
/-- After the two unmarked rows of size k-1 are exchanged, integrating out one
of them leaves the last row uniform on all 2k remaining points. -/
private theorem swap_integrate (s : Finset α) (D w : Finset α → ℝ)
    (h : ∀ B ∈ layer (k-1) s, (s \ B).card = 2*k) :
    (avg (layer (k-1) s) fun A => avg (layer (k-1) (s \ A)) fun B =>
      D B * avg (layer k ((s \ A) \ B)) w) =
    (avg (layer (k-1) s) fun B => D B * avg (layer k (s \ B)) w) := by
  rw [avg_disj_comm s (k-1) (k-1) (fun A B => D B * avg (layer k ((s \ A) \ B)) w)]
  refine avg_congr fun B hB => ?_
  have he (A : Finset α) : (s \ A) \ B = (s \ B) \ A := by
    ext z
    simp only [mem_sdiff]
    tauto
  simp_rw [he, avg_mul_left]
  rw [avg_disj_marginal _ _ _ (by rw [h B hB]; omega)]

/-- Signed difference of double-failure probabilities. -/
theorem delta_H_ge (hk : 1 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hF : NoThree F) (hM : ShiftMono k (ind F)) (hij : i < j) :
    ((k : ℝ)/(2*k+1)) * delta k i j (ind F) ≤ delta k i j (H k (ind F)) := by
  let s := univ \ {i,j}
  let D (B : Finset α) := ind F (insert i B) - ind F (insert j B)
  let w (C : Finset α) := 1 - ind F C
  let T := layer (k-1) s
  let r := ((k:ℝ)/(2*k+1))
  have he : delta k i j (H k (ind F)) =
      avg T (fun A => 2 * r * (avg (layer (k-1) (s \ A)) fun B =>
      D B * avg (layer k ((s \ A) \ B)) w)) := by
    exact avg_congr fun A hA => swap_H hk hn hij _ hA
  rw [he, avg_mul_left, swap_integrate s D w (fun _ => swap_card hn hij)]
  rw [delta, ← avg_mul_left, ← avg_mul_left]
  refine avg_mono fun B hB => ?_
  have hw : D B * avg (layer k (s \ B)) (ind F) ≤ D B / 2 := swap_weight hF hM hij hB hn
  have hn' : (layer k (s \ B)).Nonempty := powersetCard_nonempty.mpr (by
    rw [swap_card hn hij hB]; omega)
  change r * D B ≤ 2 * r * (D B * avg (layer k (s \ B)) (fun C => 1 - ind F C))
  rw [avg_sub, avg_const hn']
  have hr : 0 ≤ r := by unfold r; positivity
  linarith only [mul_le_mul_of_nonneg_left hw hr]

end
end EMC
