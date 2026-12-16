module

public import EMC.HMRows

@[expose] public section

/-! Second moment of the disjoint incidence degree. -/
namespace EMC.HM
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ} {T : Finset (Finset α)}

def link (S E A : Finset α) : ℝ := if A ⊆ S \ E then 1 else 0
def degree (S : Finset α) (T : Finset (Finset α)) (A : Finset α) : ℝ :=
  ∑ E ∈ T, link S E A

lemma restricted (S E : Finset α) (r : ℕ) (f : Finset α → ℝ) :
    (∑ A ∈ layer r S, f A * link S E A) = ∑ A ∈ layer r (S \ E), f A := by
  have he : (layer r S).filter (fun A => A ⊆ S \ E) = layer r (S \ E) := by
    ext A
    rw [mem_filter, mem_powersetCard,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans sdiff_subset,h.2⟩,h.1⟩⟩
  simp only [link,mul_ite,mul_one,mul_zero,← sum_filter, he]

lemma common_sum (S E F : Finset α) (r : ℕ) :
    (∑ A ∈ layer r S, link S E A * link S F A) =
      (↑((layer r (S \ (E ∪ F))).card) : ℝ) := by
  have he (A : Finset α) :
      link S E A * link S F A = 1 * link S (E ∪ F) A := by
    have hu : A ⊆ S \ (E ∪ F) ↔ A ⊆ S \ E ∧ A ⊆ S \ F := by
      simp only [Finset.subset_iff, mem_sdiff,mem_union]
      grind
    by_cases h : A ⊆ S \ E <;> by_cases q : A ⊆ S \ F <;> simp [link,hu,h,q]
  simp_rw [he]
  rw [restricted S _ _ (fun _ => 1),sum_const,nsmul_eq_mul,mul_one]

lemma moment_eq (S : Finset α) (T : Finset (Finset α)) (r : ℕ) :
    (∑ A ∈ layer r S, (degree S T A)^2) =
      (↑(∑ E ∈ T, ∑ F ∈ T, (layer r (S \ (E ∪ F))).card) : ℝ) := by
  simp only [degree, pow_two, sum_mul_sum, Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  rw [sum_comm]
  exact sum_congr rfl fun F _ => common_sum S E F r

lemma first_estimate {f : Finset α → ℝ}
    (low : ∀ E ∈ T, (D k:ℝ) ≤ 2*∑ A ∈ layer (k-1) (S \ E), f A) :
    (T.card : ℝ) * D k ≤ 2 * ∑ A ∈ layer (k-1) S, f A * degree S T A := by
  simp only [degree, mul_sum]
  rw [sum_comm]
  have h := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at h
  simp_rw [← restricted S _ (k-1) f, mul_sum] at h
  exact h

lemma cs_estimate {f : Finset α → ℝ}
    (ht : T ⊆ layer k S) (hs : S.card=3*k-1) (hk : 10 ≤ k)
    (low : ∀ E ∈ T, (D k:ℝ) ≤ 2*∑ A ∈ layer (k-1) (S \ E), f A)
    (hf : ∀ A, 0 ≤ f A) (hf' : ∀ A, f A ≤ 1) :
    32 * (T.card:ℝ) * D k ≤
      (4*(T.card:ℝ) + 5*k^4) * (4 * ∑ A ∈ layer (k-1) S, f A)
      ∨ T.card = 0 := by
  by_cases hz : T.card = 0
  · exact Or.inr hz
  left
  let L := layer (k-1) S
  have h₁ := first_estimate low
  have h₂ : (∑ A ∈ L, f A ^ 2) ≤ ∑ A ∈ L, f A := by
    exact sum_le_sum fun A _ => by nlinarith only [hf A,hf' A]
  have h₃ : 32 * (∑ A ∈ L, (degree S T A)^2) ≤ (T.card:ℝ)*((4*T.card+5*k^4)*D k) := by
    rw [moment_eq]
    exact_mod_cast rows_total ht hs hk
  have hp : (0:ℝ)< T.card* (D k:ℝ) :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast D_pos (k:=k) (by omega))
  apply le_of_mul_le_mul_left _ hp
  have hm := Finset.sum_mul_sq_le_sq_mul_sq L f (degree S T)
  have hc := (pow_le_pow_left₀ hp.le h₁ 2)
  have hr := mul_le_mul_of_nonneg_right h₂
    (sum_nonneg (s:=L) (fun A _ => sq_nonneg (degree S T A)))
  have ht' := mul_le_mul_of_nonneg_left h₃
    (sum_nonneg (s:=L) (fun A _ => hf A))
  change (_:ℝ) ≤ (T.card* (D k:ℝ)) * ((4*(T.card:ℝ)+5*k^4)*(4*∑ A ∈ L, f A))
  change ((_ : ℝ) ≤ (2 * ∑ A ∈ L, f A * degree S T A)^2) at hc
  linarith only [hm,hc,hr,ht']
end
end EMC.HM
