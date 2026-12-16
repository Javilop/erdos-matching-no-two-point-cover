-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

public import EMC.SpectralCore
public import EMC.MomentsCount
public import EMC.SwapAvg

@[expose] public section

/-! # Leading multipliers for disjoint averages -/

open Finset
noncomputable section
namespace EMC.Spec

def ratio (k n j : ℕ) : ℝ := (k.descFactorial j : ℝ) / n.descFactorial j
def signed (k n j : ℕ) : ℝ := (-1:ℝ)^j * ratio k n j

variable {α : Type*} [DecidableEq α] {s B : Finset α} {k l j : ℕ}
    {f : Finset α → ℝ}

theorem dotK (s : Finset α) (k l : ℕ) (f g : Finset α → ℝ) :
    dot (layer l s) (K k s f) g = dot (layer k s) (K l s g) f := by
  have h := avg_disj_comm s l k (fun X Y => f Y * g X)
  simp only [avg_mul_right, avg_mul_left] at h
  simpa only [dot, K, mul_comm] using h

theorem Kinc (hl : l ≤ s.card - k) {X : Finset α} (hX : X ∈ layer k s) :
    K l s (inc B) X = ratio l (s.card - k) B.card * inc B (s \ X) := by
  have he := card_sdiff_of_subset (mem_powersetCard.mp hX).1
  rw [(mem_powersetCard.mp hX).2] at he
  by_cases h : B ⊆ s \ X
  · rw [show inc B (s \ X) = 1 from if_pos h, mul_one, K]
    unfold inc ratio
    simpa only [he] using avg_subset l h (by omega)
  rw [show inc B (s \ X) = 0 from if_neg h, mul_zero]
  unfold K avg
  rw [sum_eq_zero, zero_div]
  exact fun Y hY => if_neg (fun hBY => h (hBY.trans (mem_powersetCard.mp hY).1))

theorem complement_inc (hB : B ⊆ s) (X : Finset α) :
    inc B (s \ X) = ∑ C ∈ B.powerset, (-1:ℝ)^C.card * inc C X := by
  have he : (B.powerset.filter fun C => C ⊆ X) = (B ∩ X).powerset := by
    ext C
    simp [subset_inter_iff]
  have he' : ((B ∩ X : Finset α) = ∅) ↔ B ⊆ s \ X := by
    simp [subset_sdiff, hB, disjoint_iff_inter_eq_empty]
  simp only [inc, mul_ite, mul_one, mul_zero, ← sum_filter, he, ← he']
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := B ∩ X)).symm

theorem dot_sum {ι : Type*} (s : Finset ι) {β : Type*} (A : Finset β)
    (g : ι → β → ℝ) (h : β → ℝ) :
    dot A (fun X => ∑ i ∈ s, g i X) h = ∑ i ∈ s, dot A (g i) h := by
  simp only [dot, avg, sum_mul, ← sum_div]
  rw [sum_comm]

theorem Van.dotK_inc (hf : Van s k j f) (hl : l ≤ s.card-k) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer l s) (K k s f) (inc B) =
      signed l (s.card-k) B.card * dot (layer k s) f (inc B) := by
  rw [dotK]
  have he : dot (layer k s) (K l s (inc B)) f =
      dot (layer k s) (fun X => ratio l (s.card-k) B.card *
        ∑ C ∈ B.powerset, (-1:ℝ)^C.card * inc C X) f := by
    exact avg_congr fun X hX => by rw [Kinc hl hX, complement_inc hB]
  rw [he, scale, dot_sum, sum_eq_single_of_mem B (mem_powerset_self B)]
  · rw [scale, comm _ (inc B), signed]
    ring
  intro C hC hn
  have h := mem_powerset.mp hC
  rw [scale, comm _ (inc C), hf C (h.trans hB) (by
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hn⟩)
    omega), mul_zero]

theorem Van.applyK (hf : Van s k j f) (hl : l ≤ s.card-k) : Van s l j (K k s f) := by
  intro B hB hc
  rw [hf.dotK_inc hl hB hc.le, hf _ hB hc, mul_zero]

theorem Van.centered (h : avg (layer k s) f = 0) : Van s k 1 f := by
  intro B hB hc
  have hb : B = ∅ := card_eq_zero.mp (by omega)
  simpa [dot, inc, hb] using h

theorem Van.lead {g : Finset α → ℝ} (hf : Van s k j f) (r : ℕ → ℝ)
    (h : ∀ B ⊆ s, B.card ≤ j → dot (layer k s) g (inc B) =
      r B.card * dot (layer k s) f (inc B)) : Van s k (j+1) (fun X => g X - r j * f X) := by
  intro B hB hc
  rw [sub, scale, h B hB (by omega)]
  rcases (Nat.le_of_lt_succ hc).eq_or_lt with he | he
  · rw [he, sub_self]
  rw [hf B hB he, mul_zero, mul_zero, sub_self]

end EMC.Spec
