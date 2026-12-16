module

public import EMC.SpectralResidual
public import EMC.MomentsProj

@[expose] public section

/-! # Projections of the residuals against linear and quadratic functions -/

open Finset
noncomputable section
namespace EMC.Spec
open Cert

variable {α : Type*} [DecidableEq α] {k j : ℕ} {f : Finset α → ℝ}

theorem Van.mean {s : Finset α} (hf : Van s k j f) (h : 0 < j) :
    avg (layer k s) f = 0 := by
  simpa [dot, inc] using hf ∅ (empty_subset _) (by simpa)

theorem restricted_lin (b : α → ℝ) {s : Finset α} (hk : k ≤ s.card) :
    avg (layer k s) (lin b) = k / (s.card:ℝ) * lin b s := by
  have he (X) (hX : X ∈ layer k s) :
      lin b X = ∑ i ∈ s, b i * (if i ∈ X then (1:ℝ) else 0) := by
    have hh : s.filter (· ∈ X) = X :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powersetCard.mp hX).1)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, hh, lin]
  rw [avg_congr he]
  unfold avg
  rw [sum_comm, sum_div, lin, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, mul_div_assoc, mul_comm]
  have h := avg_subset k (singleton_subset_iff.mpr hi) hk
  simp only [avg, singleton_subset_iff, card_singleton, Nat.descFactorial_one] at h
  rw [h]

variable [Fintype α]

theorem Van.lin_mul (hf : Van univ k (j+1) f) (b : α → ℝ) :
    Van univ k j (fun X => f X * lin b X) := by
  intro B _ hc
  have he (i : α) :
      avg (layer k univ) (fun X => (f X * inc B X) * (if i ∈ X then 1 else 0)) = 0 := by
    have hi := hf (insert i B) (subset_univ _) (by have := card_insert_le i B; omega)
    refine Eq.trans ?_ hi
    apply avg_congr
    intro X _
    simp [inc, insert_subset_iff, mul_ite, ite_and]
  simp only [dot]
  simp_rw [mul_right_comm (f _) (lin b _), avg_mul_lin_sum, he, mul_zero, sum_const_zero]

def rem (k : ℕ) (G : Finset α → ℝ) (X : Finset α) :=
  G X - a k - lin (coeff k G) X

theorem van_rem (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) {G : Finset α → ℝ}
    (ha : avg (layer k univ) G = a k) : Van univ k 2 (rem k G) := by
  have hne : (layer k (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  intro B _ hc
  rcases Nat.eq_zero_or_pos B.card with h | h
  · rw [card_eq_zero.mp h]
    simp only [dot, inc, empty_subset, ↓reduceIte, mul_one, rem, avg_sub, ha,
      avg_const hne, avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G), sub_self]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : B.card = 1)
  simpa only [dot, inc, rem, singleton_subset_iff, ha] using
    avg_residual_coord (by omega : 0 < k) (by omega) G i

theorem T_rem (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) (G : Finset α → ℝ)
    (X : Finset α) (hX : X ∈ layer k univ) :
    T k univ (rem k G) X = U k G X - c k - lin (coeff k G) X := by
  have hc : (univ \ X).card = 2*k+1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, (mem_powersetCard.mp hX).2]
    omega
  have h : k ≤ (univ \ X).card := by omega
  have he : k / ((univ \ X).card:ℝ) = ρ k := by rw [hc, ρ]; push_cast; rfl
  have hl : lin (coeff k G) (univ \ X) = -lin (coeff k G) X := by
    rw [lin, sum_outside, sum_coeff, zero_sub]; rfl
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hρ : 0 < ρ k := by unfold ρ; positivity
  unfold T K rem
  rw [avg_sub, avg_sub, avg_const (powersetCard_nonempty.mpr h), restricted_lin _ h, he, hl]
  change _ = 1 - avg (layer k (univ \ X)) G / ρ k - (1 - a k / ρ k) - _
  field_simp
  ring


theorem Van.congr {g : Finset α → ℝ} (hf : Van univ k j f)
    (h : ∀ X ∈ layer k univ, f X = g X) : Van univ k j g := by
  intro B hB hc
  exact Eq.trans (avg_congr (fun X hX => congrArg (· * inc B X) (h X hX).symm)) (hf B hB hc)

theorem Van.recover {x w : ℝ} {b : α → ℝ} {G : Finset α → ℝ}
    (hf : Van univ k 2 (fun X => G X - x - lin b X))
    (hne : (layer k (univ : Finset α)).Nonempty)
    (hL : avg (layer k univ) (lin b) = 0)
    (hw : avg (layer k univ) (fun X => lin b X ^ 2) = w) :
    avg (layer k univ) G = x ∧ dot (layer k univ) G (lin b) = w := by
  have h := hf.mean (by decide)
  rw [avg_sub, avg_sub, avg_const hne, hL] at h
  have h' := (hf.lin_mul b).mean (by decide)
  simp only [sub_mul, ← sq, avg_sub, avg_mul_left, hL, hw] at h'
  exact ⟨by linarith, by unfold dot; linarith⟩

omit [DecidableEq α] [Fintype α] in
theorem dot_congr {A : Finset α} {g h : α → ℝ}
    (hh : ∀ X ∈ A, g X = h X) (u : α → ℝ) : dot A g u = dot A h u :=
  avg_congr (fun X hX => congrArg (· * u X) (hh X hX))

theorem residual_dot {β : Type*} {A : Finset β} {g h L : β → ℝ} {x y w : ℝ}
    (hne : A.Nonempty) (hL : avg A L = 0) (hw : avg A (fun X => L X ^ 2) = w)
    (hg : avg A g = x) (hh : avg A h = y) (hgL : dot A g L = w) (hhL : dot A h L = w) :
    dot A (fun X => g X - x - L X) (fun X => h X - y - L X) =
      dot A g h - x * y - w := by
  have hh' : dot A L h = w := (comm _ _ _).trans hhL
  unfold dot at *
  simp only [sq] at hw
  simp only [sub_mul, mul_sub, avg_sub, avg_mul_right, avg_mul_left,
    hg, hh, hL, hw, hgL, hh', avg_const hne]
  ring

theorem projection (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {G : Finset α → ℝ} {w : ℝ} (hf : Van univ k 2 (rem k G))
    (hw : avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) = w) :
    avg (layer k univ) (fun X => (U k G X + d k * G X) * lin (coeff k G) X ^ 2) =
      (c k + d k * a k) * w + (1 + d k) * avg (layer k univ) (fun X => lin (coeff k G) X ^ 3) := by
  have hv := residual_quadratic hk (by rw [card_univ, hn]) hf
  let L := lin (coeff k G)
  have hz := ((hv.lin_mul (coeff k G)).lin_mul (coeff k G)).mean (by decide)
  have he :
      avg (layer k univ) (fun X => (U k G X + d k * G X) * (L X)^2 -
        (c k + d k * a k) * (L X)^2 - (1+d k) * (L X)^3) = 0 := by
    refine Eq.trans ?_ hz
    apply avg_congr
    intro X hX
    rw [T_rem hk hn G X hX, rem]
    unfold L
    ring
  unfold L at he
  rw [avg_sub, avg_sub, avg_mul_left _ (c k + d k * a k), avg_mul_left _ (1+d k), hw] at he
  linarith

end EMC.Spec
