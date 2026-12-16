module

public import EMC.SwapAvg
public import EMC.MomentsProj

@[expose] public section

/-! # Association on one layer

Conditioning on the least point of the ground set preserves the order of means.
Induction gives nonnegative covariance. Keeping the contribution of the first
conditioning step gives a stronger estimate in terms of the two linear coefficients.
-/

open Finset
namespace EMC
noncomputable section

variable {α : Type*} [LinearOrder α] [DecidableEq α] {k : ℕ} {f g : Finset α → ℝ}

namespace Association

private def OrderedOn (s : Finset α) (k : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ A : Finset α, A ⊆ s → A.card + 1 = k → i ∉ A → j ∉ A →
    f (insert j A) ≤ f (insert i A)

private lemma of_shift [Fintype α] (hf : ShiftMono k f) :
    OrderedOn univ k f := by
  intro i _ j _ hij A _ hc hi hj
  refine hf i j hij A (mem_powersetCard.mpr ⟨?_, by omega⟩)
  intro x hx
  have xi : x ≠ i := by rintro rfl; exact hi hx
  have xj : x ≠ j := by rintro rfl; exact hj hx
  simp [xi, xj]

variable {s : Finset α} {x : α}

private lemma restrict (hf : OrderedOn (insert x s) k f) :
    OrderedOn s k f := by
  intro i hi j hj hij A hA
  exact hf i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij A
    (hA.trans (subset_insert _ _))

private lemma link (hx : x ∉ s) (hf : OrderedOn (insert x s) k f) :
    OrderedOn s (k-1) (fun A => f (insert x A)) := by
  intro i hi j hj hij A hA hc ia ja
  have ix : i ≠ x := by rintro rfl; exact hx hi
  have jx : j ≠ x := by rintro rfl; exact hx hj
  have xa : x ∉ A := fun h => hx (hA h)
  simp only [insert_comm x j, insert_comm x i]
  exact hf i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij (insert x A)
    (insert_subset_insert x hA) (by rw [card_insert_of_notMem xa]; omega)
    (by simp [ix, ia]) (by simp [jx, ja])

omit [LinearOrder α] in
private lemma complement_avg (s : Finset α) (hk : k ≤ s.card) (f : Finset α → ℝ) :
    avg (layer k s) f = avg (layer (s.card-k) s) (fun C => f (s \ C)) := by
  have hm {m l : ℕ} (he : s.card-m = l) (X) (hX : X ∈ layer m s) : s \ X ∈ layer l s := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs, hc, he]⟩
  have hi {m : ℕ} (X) (hX : X ∈ layer m s) : s \ (s \ X) = X :=
    Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hX).1
  rw [avg, avg, layer, layer, card_powersetCard, card_powersetCard, Nat.choose_symm hk]
  congr 1
  exact sum_bij' (fun X _ => s \ X) (fun X _ => s \ X)
    (hm rfl) (hm (by omega)) hi hi (fun X hX => by rw [hi _ hX])

/-- A uniformly sampled (k-1)-subset of a random k-set is uniform. Replace the
discarded point by the least point to compare the two means. -/
private lemma means (hx : ∀ y ∈ s, x < y) (hk : 1 ≤ k) (hs : k ≤ s.card)
    (hf : OrderedOn (insert x s) k f) :
    avg (layer k s) f ≤ avg (layer (k-1) s) (fun A => f (insert x A)) := by
  rw [complement_avg s hs, ← avg_disj_marginal s (s.card-k) (k-1) (by omega)]
  apply avg_mono
  intro C hC
  have hX : (s \ C).card = k := by
    obtain ⟨h, hc⟩ := mem_powersetCard.mp hC
    rw [card_sdiff_of_subset h, hc]
    omega
  have hne : (layer (k-1) (s \ C)).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const hne (f (s \ C))]
  refine avg_mono fun A hA => ?_
  obtain ⟨h, hc⟩ := mem_powersetCard.mp hA
  obtain ⟨j, hj, ja⟩ := exists_mem_notMem_of_card_lt_card (show A.card < (s \ C).card by omega)
  have hj' : j ∈ s := (mem_sdiff.mp hj).1
  have xa : x ∉ A := fun hm => (lt_irrefl x) (hx x (mem_sdiff.mp (h hm)).1)
  have he : insert j A = s \ C := eq_of_subset_of_card_le (insert_subset hj h)
    (by rw [card_insert_of_notMem ja]; omega)
  have hh := hf x (mem_insert_self _ _) j (mem_insert_of_mem hj') (hx _ hj') A
    (h.trans (sdiff_subset.trans (subset_insert _ _))) (by omega) xa ja
  rwa [he] at hh

private def cov (s : Finset α) (k : ℕ) (f g : Finset α → ℝ) : ℝ :=
  avg (layer k s) (fun X => f X * g X) - avg (layer k s) f * avg (layer k s) g

private def gap (s : Finset α) (x : α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  avg (layer (k-1) s) (fun A => f (insert x A)) - avg (layer k s) f

omit [LinearOrder α] in
private lemma condition (hx : x ∉ s) (hk : 1 ≤ k) (hs : k ≤ s.card)
    (h₀ : 0 ≤ cov s k f g)
    (h₁ : 0 ≤ cov s (k-1) (fun A => f (insert x A)) (fun A => g (insert x A))) :
    (k:ℝ) / (s.card+1) * (1 - (k:ℝ) / (s.card+1)) * gap s x k f * gap s x k g ≤
      cov (insert x s) k f g := by
  have hp : 0 ≤ (k:ℝ) / (s.card+1) := by positivity
  have hq : 0 ≤ 1 - (k:ℝ) / (s.card+1) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (show k ≤ s.card+1 by omega)
  unfold cov at *
  unfold gap
  rw [avg_insert s x hx k hk, avg_insert s x hx k hk f, avg_insert s x hx k hk g]
  linarith only [mul_nonneg hp h₁, mul_nonneg hq h₀]

private lemma nonneg (s : Finset α) (hf : OrderedOn s k f) (hg : OrderedOn s k g) :
    0 ≤ cov s k f g := by
  induction s using Finset.induction_on_min generalizing k f g with
  | empty =>
    cases k <;> simp [cov, avg, layer]
  | insert x s hlt ih =>
    have hx : x ∉ s := fun h => lt_irrefl _ (hlt _ h)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [cov, avg, layer]
    by_cases hs : k ≤ s.card
    · refine le_trans ?_ (condition hx hk hs (ih (restrict hf) (restrict hg))
        (ih (link hx hf) (link hx hg)))
      have hq : 0 ≤ 1 - (k:ℝ) / (s.card+1) := by
        rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast (show k ≤ s.card+1 by omega)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hq)
        (sub_nonneg.mpr (means hlt hk hs hf))) (sub_nonneg.mpr (means hlt hk hs hg))
    · rcases (show k = (insert x s).card ∨ (insert x s).card < k by
        rw [card_insert_of_notMem hx]; omega) with rfl | h
      · simp [cov, avg, layer]
      · simp [cov, avg, layer, powersetCard_eq_empty.mpr h]

variable [Fintype α]

omit [LinearOrder α] in
private lemma gap_eq (hx : x ∉ s) (hs : insert x s = univ)
    (hc : (s.card : ℝ) + 1 = Fintype.card α) (hk : 0 < k) (hn : k < Fintype.card α)
    (f : Finset α → ℝ) :
    (k:ℝ) / Fintype.card α * (1 - (k:ℝ) / Fintype.card α) * gap s x k f =
    kap (Fintype.card α) k * coeff k f x := by
  have ha (g : Finset α → ℝ) := avg_insert s x hx k hk g
  simp only [hs, hc] at ha
  have hi : avg (layer k s) (fun A => f A * (if x ∈ A then 1 else 0)) = 0 := by
    unfold avg
    apply div_eq_zero_iff.mpr
    left
    exact sum_eq_zero fun A hA => by simp [show x ∉ A from fun h => hx ((mem_powersetCard.mp hA).1 h)]
  have h := avg_mul_coord hk hn f x
  rw [ha, ha f, hi] at h
  simp only [mem_insert_self, ite_true, mul_one] at h
  unfold gap
  linarith only [h]

omit [LinearOrder α] [DecidableEq α] [Fintype α] in
private lemma gap_scale {n : ℕ} (hk : 0 < k) (hn : k < n) :
    (k:ℝ) / n * (1 - (k:ℝ) / n) * ((n:ℝ) / (n - 1)) = kap n k := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp : 0 < (n:ℝ) := by linarith
  have hq : 0 < (n:ℝ) - 1 := by linarith
  unfold kap
  field_simp

end Association

open Association

variable [Fintype α]

/-- Shift-increasing functions have nonnegative covariance on a uniform layer. -/
theorem association_nonneg (hf : ShiftMono k f) (hg : ShiftMono k g) :
    0 ≤ avg (layer k univ) (fun X => f X * g X) -
      avg (layer k univ) f * avg (layer k univ) g :=
  Association.nonneg univ (of_shift hf) (of_shift hg)

/-- Keep the covariance of the conditional means when conditioning on one coordinate. -/
theorem association (hk : 0 < k) (hn : k < Fintype.card α)
    (hf : ShiftMono k f) (hg : ShiftMono k g) (i : α) :
    (Fintype.card α : ℝ) / (Fintype.card α - 1) * kap (Fintype.card α) k *
      coeff k f i * coeff k g i ≤
    avg (layer k univ) (fun X => f X * g X) - avg (layer k univ) f * avg (layer k univ) g := by
  let s := univ.erase i
  have hi : i ∉ s := notMem_erase _ _
  have hs : insert i s = univ := insert_erase (mem_univ _)
  have hcn : s.card + 1 = Fintype.card α := by
    rw [← card_insert_of_notMem hi, hs, card_univ]
  have hc : (s.card:ℝ) + 1 = Fintype.card α := by exact_mod_cast hcn
  have hF : OrderedOn (insert i s) k f := hs.symm ▸ of_shift hf
  have hG : OrderedOn (insert i s) k g := hs.symm ▸ of_shift hg
  have h := condition hi hk (by omega) (Association.nonneg _ (restrict hF) (restrict hG))
    (Association.nonneg _ (link hi hF) (link hi hG))
  rw [hs, hc, gap_eq hi hs hc hk hn f] at h
  refine le_trans (le_of_eq ?_) h
  have hg' : gap s i k g = (Fintype.card α : ℝ) / (Fintype.card α - 1) * coeff k g i := by
    have hp : (0:ℝ) < (k:ℝ) / Fintype.card α * (1 - (k:ℝ) / Fintype.card α) := by
      have hn' : (k:ℝ) < Fintype.card α := by exact_mod_cast hn
      have hpos : (0:ℝ) < Fintype.card α := lt_trans (by positivity) hn'
      exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hpos).mpr hn'))
    apply mul_left_cancel₀ hp.ne'
    rw [gap_eq hi hs hc hk hn g, ← mul_assoc, gap_scale hk hn]
  rw [hg']
  ring

end
end EMC
