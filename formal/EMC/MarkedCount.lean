-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

/- Modified for a positive cardinality deficit, 16 December 2026.
   Derived from wispiANt, erdos-matching-three, commit 028de0c,
   file EMC/MarkedCount.lean. Licensed under Apache-2.0. -/

public import EMC.MomentsProj
public import EMC.SwapAvg
public import EMC.Upstream.Bookkeeping
public import EMC.CertificateDefs

@[expose] public section

/-! Uniform counting for the marked-pair estimate. The unmarked ground set has
size 3k−1, so the two adjacent layers have a cardinality ratio of exactly 2. -/

namespace EMC.Marked
open Finset UniformEMC

variable {n k : ℕ} {i j : Fin n} {F : Finset (Finset (Fin n))}

noncomputable def miss (F : Finset (Finset (Fin n))) (i : Fin n) (X : Finset (Fin n)) :=
  1 - ind F (insert i X)

noncomputable def R (F : Finset (Finset (Fin n))) (i j : Fin n) (X : Finset (Fin n)) :=
  (miss F i X + miss F j X) / 2

abbrev ground (i j : Fin n) := ({i,j} : Finset (Fin n))ᶜ

lemma ground_card (hij : i ≠ j) : (ground i j).card = n-2 := by
  rw [ground, card_compl, card_pair hij, Fintype.card_fin]

lemma sum_miss (F : Finset (Finset (Fin n))) (k : ℕ) (i j : Fin n) :
    (∑ X ∈ layer (k-1) (ground i j), miss F i X) = (missing F k i j).card := by
  have hm : ∀ X, miss F i X = if insert i X ∉ F then (1:ℝ) else 0 := by
    intro X
    by_cases h : insert i X ∈ F <;> simp [miss, ind, h]
  simp only [hm, missing, layer, ground, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma sum_outside (hs : ∀ X ∈ F, X.card = k) (i j : Fin n) :
    (∑ X ∈ layer k (ground i j), ind F X) = (dPart F i j).card := by
  have h : (layer k (ground i j)).filter (· ∈ F) = dPart F i j := by
    ext X
    rw [mem_filter, mem_powersetCard, subset_pair_compl, mem_dPart]
    exact ⟨fun p => ⟨p.2, p.1.1⟩, fun p => ⟨⟨p.2, hs X p.1⟩, p.1⟩⟩
  simp only [ind, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]

lemma outside_pos (hn : n = 3*k+1) (hk : 3 ≤ k) (hs : ∀ X ∈ F, X.card = k)
    (hij : i ≠ j) (hd : (dPart F i j).Nonempty) :
    0 < avg (layer k (ground i j)) (ind F) := by
  rw [avg, sum_outside hs, layer, card_powersetCard, ground_card hij]
  exact div_pos (by exact_mod_cast card_pos.mpr hd)
    (by exact_mod_cast Nat.choose_pos (show k ≤ n-2 by omega))

lemma mean_R (F : Finset (Finset (Fin n))) (i j : Fin n) (s : Finset (Finset (Fin n))) :
    avg s (R F i j) = (avg s (miss F i) + avg s (miss F j)) / 2 := by
  simp only [avg, R, ← sum_div, sum_add_distrib]
  ring

lemma mean_le_outside (hn : n = 3*k+1) (hk : 3 ≤ k) (hs : ∀ X ∈ F, X.card = k)
    {loss : ℕ} (hcard : n.choose k ≤ F.card + (n-2).choose k + loss) (hij : i ≠ j) :
    avg (layer (k-1) (ground i j)) (R F i j) ≤ avg (layer k (ground i j)) (ind F) + (loss : ℝ) / (n-2).choose k := by
  have hratio : (n-2).choose k = 2 * (n-2).choose (k-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k by omega)
    have h := Nat.choose_succ_right_eq (n-2) (k-1)
    rw [Nat.sub_add_cancel (by omega), show n-2-(k-1) = 2*k by omega] at h
    rw [h]
    ring
  have h := card_bookkeeping (by omega : 1 ≤ k) hs hij
  have hsum : (missing F k i j).card + (missing F k j i).card ≤ (dPart F i j).card + loss := by omega
  have hj' : (∑ X ∈ layer (k-1) (ground i j), miss F j X) = (missing F k j i).card := by
    rw [ground, pair_comm]
    exact sum_miss F k j i
  rw [mean_R, avg, avg, avg, sum_miss, hj', sum_outside hs,
    layer, layer, card_powersetCard, card_powersetCard, ground_card hij, hratio,
    Nat.cast_mul, Nat.cast_ofNat, ← add_div, ← div_mul_eq_div_div, mul_comm (2:ℝ), ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hsum) (by positivity)

private lemma cap_identity (hn : n = 3*k+1) (hk : 3 ≤ k) :
    (k:ℝ) / n - (k:ℝ) / n * Cert.a k =
      kap n k * (2*k/(3*(k:ℝ)+1)*(1+Cert.ε k)) := by
  have : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [hn, Cert.a, kap]
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  ring

lemma coeff_cap (hn : n = 3*k+1) (hk : 3 ≤ k) (hij : i ≠ j)
    (havg : avg (layer k univ) (ind F) = Cert.a k) :
    coeff k (ind F) i ≤ 2*k/(3*(k:ℝ)+1)*(1+Cert.ε k) - avg (layer (k-1) (ground i j)) (miss F i) := by
  have hk₀ : 0 < k := by omega
  have hn₀ : k < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h₀ : avg (layer k univ) (fun X => if i ∈ X ∧ j ∉ X then 1 - ind F X else 0)
      ≤ avg (layer k univ) (fun X => (if i ∈ X then 1 else 0) -
        ind F X * (if i ∈ X then 1 else 0)) := by
    apply avg_mono
    intro X hX
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> by_cases h : X ∈ F <;> simp [hi, hj, ind, h]
  have hmark : avg (layer k univ) (fun X => if i ∈ X ∧ j ∉ X then 1 - ind F X else 0)
      = kap (Fintype.card (Fin n)) k * avg (layer (k-1) (ground i j)) (miss F i) := by
    have hc : ((layer (k-1) (ground i j)).card : ℝ) ≠ 0 := by
      rw [layer, card_powersetCard, ground_card hij]
      exact_mod_cast Nat.choose_ne_zero (show k-1 ≤ n-2 by omega)
    rw [avg, sum_one_mark hk₀ (fun X => 1 - ind F X) hij, avg, ← one_mark_card_ratio hk₀ hn₀ hij]
    change _ = (↑(layer (k-1) (ground i j)).card : ℝ) / _ * _
    rw [div_mul_div_comm, mul_comm (↑(layer k (univ : Finset (Fin n))).card : ℝ),
      mul_div_mul_left _ _ hc]
    rfl
  rw [hmark, avg_sub, avg_coord hn₀.le, avg_mul_coord hk₀ hn₀, havg, Fintype.card_fin] at h₀
  have hp := kap_pos_nat hk₀ hn₀
  rw [Fintype.card_fin] at hp
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₀, cap_identity hn hk]

end EMC.Marked
