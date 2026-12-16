module

public import EMC.MomentsCompare
public import EMC.CertificateDefs

@[expose] public section

/-! Third and fourth moments on the uniform layer.
We compute restricted moments recursively, adjoining one prescribed element to the set
of indices already required. Each step uses only sums over the remaining indices.
Writing inclusion probabilities as falling factorials also covers rank three. -/

open Finset
namespace EMC
noncomputable section

variable {α : Type*} [DecidableEq α] [Fintype α]

private def outsidePow (c : α → ℝ) (A : Finset α) (r : ℕ) :=
  ∑ i ∈ univ \ A, c i ^ r

private theorem outsidePow_insert (c : α → ℝ) {A : Finset α} {i : α} (hi : i ∉ A) (r : ℕ) :
    outsidePow c (insert i A) r = outsidePow c A r - c i ^ r := by
  rw [outsidePow, outsidePow, sum_outside, sum_outside, sum_insert hi]
  ring

private theorem outside_first {c : α → ℝ} (hc : ∑ i, c i = 0) (A : Finset α) :
    ∑ i ∈ univ \ A, c i = -lin c A := by
  rw [sum_outside, hc, zero_sub]
  rfl

private theorem subMoment_two {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) (A : Finset α) :
    let p := inclusionProb (Fintype.card α) k
    let j := A.card
    subMoment k 2 c A = (p j - 2*p (j+1) + p (j+2)) * lin c A ^ 2 +
      (p (j+1) - p (j+2)) * outsidePow c A 2 := by
  let p := inclusionProb (Fintype.card α) k
  let j := A.card
  have hs : ∑ i ∈ univ \ A, c i * subMoment k 1 c (insert i A) =
      (p (j+1) - p (j+2)) * (outsidePow c A 2 + lin c A * ∑ i ∈ univ \ A, c i) := by
    rw [outsidePow, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_sdiff.mp hi).2
    rw [subMoment_one hk hc, card_insert_of_notMem hi', lin, sum_insert hi', lin]
    unfold p j
    ring
  dsimp only
  rw [subMoment_step k 1, subMoment_one hk hc, hs, outside_first hc]
  unfold p j
  ring

private theorem subMoment_three {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) (A : Finset α) :
    let p := inclusionProb (Fintype.card α) k
    let j := A.card
    subMoment k 3 c A = (p j - 3*p (j+1) + 3*p (j+2) - p (j+3)) * lin c A ^ 3 +
      3 * (p (j+1) - 2*p (j+2) + p (j+3)) * lin c A * outsidePow c A 2 +
      (p (j+1) - 3*p (j+2) + 2*p (j+3)) * outsidePow c A 3 := by
  let p := inclusionProb (Fintype.card α) k
  let j := A.card
  let a := p (j+1) - 2*p (j+2) + p (j+3)
  let b := p (j+2) - p (j+3)
  have hs : ∑ i ∈ univ \ A, c i * subMoment k 2 c (insert i A) =
      (a * lin c A ^ 2 + b * outsidePow c A 2) * (∑ i ∈ univ \ A, c i) +
      2*a*lin c A * outsidePow c A 2 + (a-b) * outsidePow c A 3 := by
    conv_rhs =>
      arg 1; arg 2; rw [outsidePow]
    conv_rhs =>
      arg 2; rw [outsidePow]
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_sdiff.mp hi).2
    rw [subMoment_two hk hc, card_insert_of_notMem hi', outsidePow_insert c hi', lin,
      sum_insert hi', lin]
    unfold a b p j
    ring
  dsimp only
  rw [subMoment_step k 2, subMoment_two hk hc, hs, outside_first hc]
  unfold a b p j
  ring

theorem lin_cube {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) :
    let p := inclusionProb (Fintype.card α) k
    avg (layer k univ) (fun X => lin c X ^ 3) =
      (p 1 - 3*p 2 + 2*p 3) * ∑ i, c i ^ 3 := by
  simpa [subMoment_empty, show lin c ∅ = 0 by simp [lin], outsidePow]
    using subMoment_three hk hc ∅

theorem lin_fourth {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) :
    let p := inclusionProb (Fintype.card α) k
    avg (layer k univ) (fun X => lin c X ^ 4) =
      3*(p 2 - 2*p 3 + p 4) * (∑ i, c i ^ 2) ^ 2 +
        (p 1 - 7*p 2 + 12*p 3 - 6*p 4) * ∑ i, c i ^ 4 := by
  let p := inclusionProb (Fintype.card α) k
  have h : ∀ i, c i * subMoment k 3 c {i} =
      3*(p 2 - 2*p 3 + p 4) * (∑ j, c j ^ 2) * c i ^ 2 +
      (p 1 - 7*p 2 + 12*p 3 - 6*p 4) * c i ^ 4 +
      (p 2 - 3*p 3 + 2*p 4) * (∑ j, c j ^ 3) * c i := by
    intro i
    rw [subMoment_three hk hc]
    simp only [card_singleton, lin, sum_singleton, outsidePow, sum_outside]
    unfold p
    ring
  dsimp only
  rw [← subMoment_empty, subMoment_succ k 3]
  simp only [insert_empty_eq, h, sum_add_distrib, ← mul_sum, hc]
  unfold p
  ring

omit [DecidableEq α] in
theorem kap_critical {k : ℕ} (hn : Fintype.card α = 3*k+1) :
    kap (Fintype.card α) k = Cert.κ k := by
  rw [hn, kap, Cert.κ]
  push_cast
  ring_nf

theorem avg_lin_sq_critical {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => lin c X ^ 2) = Cert.κ k * ∑ i, c i ^ 2 := by
  rw [avg_lin_sq (by omega) (by omega) hc, kap_critical hn]

private theorem prob_succ {n k j : ℕ} (hjk : j ≤ k) (hjn : j ≤ n) :
    inclusionProb n k (j+1) = inclusionProb n k j * (k-j : ℝ) / (n-j : ℝ) := by
  rw [inclusionProb, inclusionProb, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjk, Nat.cast_sub hjn]
  rw [div_mul_eq_div_div]
  ring

private theorem probs_critical {k : ℕ} (hk : 3 ≤ k) :
    let p := inclusionProb (3*k+1) k
    p 1 = Cert.p₁ k ∧ p 2 = Cert.p₂ k ∧ p 3 = Cert.p₃ k ∧ p 4 = Cert.p₄ k := by
  dsimp only
  rw [prob_succ (show 3 ≤ k from hk) (by omega), prob_succ (show 2 ≤ k by omega) (by omega),
      prob_succ (show 1 ≤ k by omega) (by omega), inclusionProb_one]
  unfold Cert.p₄ Cert.p₃ Cert.p₂ Cert.p₁
  push_cast
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> ring_nf

theorem lin_cube_critical {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => lin c X ^ 3) =
      Cert.H3 k * (Cert.κ k * ∑ i, c i ^ 3) := by
  have hp := (kap_pos_nat (show 0 < k by omega) (show k < Fintype.card α by omega))
  rw [kap_critical hn] at hp
  obtain ⟨h₁,h₂,h₃,_⟩ := probs_critical hk
  rw [lin_cube (by omega) hc, hn, h₁, h₂, h₃, Cert.H3, ← mul_assoc, div_mul_cancel₀ _ hp.ne']

theorem lin_fourth_critical {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => lin c X ^ 4) =
      Cert.H22 k * (Cert.κ k * ∑ i, c i ^ 2) ^ 2 +
      Cert.H4 k * (Cert.κ k * ∑ i, c i ^ 4) := by
  have hp := (kap_pos_nat (show 0 < k by omega) (show k < Fintype.card α by omega))
  rw [kap_critical hn] at hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := probs_critical hk
  rw [lin_fourth (by omega) hc, hn, h₁, h₂, h₃, h₄, Cert.H22, Cert.H4, mul_pow,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne'), ← mul_assoc _ (Cert.κ k),
    div_mul_cancel₀ _ hp.ne']

end
end EMC
